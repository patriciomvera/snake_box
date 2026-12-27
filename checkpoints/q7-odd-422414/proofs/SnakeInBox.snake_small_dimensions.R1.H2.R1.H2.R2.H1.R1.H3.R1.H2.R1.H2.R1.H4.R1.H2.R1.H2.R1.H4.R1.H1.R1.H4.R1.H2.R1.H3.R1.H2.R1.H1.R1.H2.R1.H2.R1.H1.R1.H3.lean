import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2546919 : Store4 := (node (node (node (node (node (lf 155659) (lf 106114751783081) (lf 1777753) (lf 3342667)) (node (lf 5570256915) (lf 66524816023593) (lf 133056343867619) (lf 113259361976336)) (node (lf 35736342749209) (lf 12027664488512367419458) (lf 62129722695729) (lf 1523747)) (node (lf 3288670217) (lf 1712209) (lf 3326211) (lf 136352327729216))) (node (node (lf 1812062219) (lf 133603213615283) (lf 136904298930391) (lf 3375457)) (node (lf 118209782210711) (lf 103366643761306) (lf 1612345848116068390) (lf 548888)) (node (lf 106113677910173) (lf 5973352521) (lf 134156727894194) (lf 117659421818926)) (node (lf 129205167038635) (lf 114912858284177) (lf 3440927) (lf 126457662455886))) (node (node (lf 43433863536651) (lf 16443187381) (lf 6510321741) (lf 3211625)) (node (lf 119859250954395) (lf 1581121) (lf 108807456308923179341512744) (lf 105563585773596)) (node (lf 434217) (lf 119860593524939) (lf 1693419987324829752) (lf 123157516910646)) (node (lf 11879686285) (lf 133605361361107) (lf 3440943) (lf 1876186))) (node (node (lf 114910844559501) (lf 101167352037526) (lf 1585320401323098192) (lf 3506553)) (node (lf 1302559) (lf 581699) (lf 129207851638955) (lf 12483543070)) (node (lf 10847144907794660253730) (lf 14027432077) (lf 7852630077) (lf 15436562534)) (node (lf 96768768655502) (lf 14564368533) (lf 3473729) (lf 16107044965)))) (node (node (node (lf 1237129) (lf 132504104607919) (lf 66526963769431) (lf 3490127)) (node (lf 1237015) (lf 106115288719529) (lf 893029) (lf 15369109520)) (node (lf 53330676293663) (lf 13893181639) (lf 1657386792259289136) (lf 14362001443)) (node (lf 12416524455) (lf 62127843434569) (lf 3514795) (lf 15033172035))) (node (node (lf 5033517067) (lf 1482805) (lf 1117015867454554312) (lf 3514795)) (node (lf 84628054252200188107210772) (lf 4362575925) (lf 127558852821158) (lf 15033171992)) (node (lf 123708011454623) (lf 15638012103) (lf 8121131093) (lf 15369355310)) (node (lf 128655344107691) (lf 132506252353741) (lf 3178789) (lf 136353267253326))) (node (node (lf 13892722831) (lf 31339772698647) (lf 123709890977997) (lf 3285391)) (node (lf 51131384569883) (lf 1441187618913452080) (lf 132506789404873) (lf 14631010332)) (node (lf 1417385) (lf 1679437) (lf 136905641238745) (lf 15704965174)) (node (lf 1433647) (lf 133055538430163) (lf 3277107) (lf 1982682))) (node (node (lf 7674638247921714299016) (lf 31339772813337) (lf 15101305049) (lf 3391869)) (node (lf 1288046537603203086) (lf 696397) (lf 129207784521898) (lf 117658348077086)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 2040049) (lf 16644522104)) (node (lf 62125695688749) (lf 48934106587159) (lf 3178821) (lf 16644874360)))) (node (node (node (lf 1368207) (lf 106114751733905) (lf 66526963769429) (lf 3293523)) (node (lf 47830836387863) (lf 1116994424628740264) (lf 1941733) (lf 16241524752)) (node (lf 35736342732817) (lf 127008023109831) (lf 16175177937) (lf 1916963)) (node (lf 15637815465) (lf 62128917192781) (lf 3178773) (lf 16107044931))) (node (node (lf 112161730035853) (lf 4094074901) (lf 120960977617098) (lf 3309923)) (node (lf 17044376608779) (lf 106115557187757) (lf 1908841) (lf 16107044888)) (node (lf 123708011454609) (lf 15638012041) (lf 134706483601589) (lf 16241770542)) (node (lf 3020251149) (lf 132506252353681) (lf 3309861) (lf 15369683030))) (node (node (lf 11745353871) (lf 1396146124410372118) (lf 123709890928797) (lf 3482023)) (node (lf 103914386186381) (lf 11806208974138999439392) (lf 136905372803273) (lf 126454307012636)) (node (lf 1876141) (lf 7315529805) (lf 136904835801273) (lf 12886425664)) (node (lf 1360113478899417102) (lf 5704933397) (lf 3424567) (lf 126458870415456))) (node (node (lf 1543675923) (lf 66524816023607) (lf 15101272225) (lf 9663873040)) (node (lf 87971601760398) (lf 1876169) (lf 13429734148748914294828) (lf 15369224222)) (node (lf 12282355879) (lf 1504246261309063182) (lf 1974465) (lf 14631305280)) (node (lf 62126769446959) (lf 1540279456911376406) (lf 3293509) (lf 16108044400)))) (node (node (node (lf 1630375) (lf 1466419) (lf 66526963769369) (lf 3473751)) (node (lf 47832446984211) (lf 103916399583387) (lf 57731273482279) (lf 11677319192)) (node (lf 53328528744465) (lf 1646665) (lf 1085497268139327664) (lf 12483674158)) (node (lf 1400875) (lf 132505178595533) (lf 3244315) (lf 14631419982))) (node (node (lf 43432789811215) (lf 12685058227) (lf 120410617757850) (lf 3457383)) (node (lf 120409073885339) (lf 106115557138589) (lf 66527500755017) (lf 10469269532)) (node (lf 319523) (lf 120410416455883) (lf 66528306077753) (lf 12214362166)) (node (lf 12684992683) (lf 47834460741651) (lf 3162411) (lf 16242098262))) (node (node (lf 1187857) (lf 100617327796375) (lf 1008927827197264028) (lf 3375481)) (node (lf 8117414157133615939732) (lf 12953526449) (lf 9150666052578913616040) (lf 136349911810076)) (node (lf 30239724216359) (lf 15906480331) (lf 958525) (lf 1786042)) (node (lf 97318524477583) (lf 14832804051) (lf 3350935) (lf 136354475212896))) (node (node (lf 1812127763) (lf 35737953542169) (lf 13060754226330580041762) (lf 100065222246416)) (node (lf 18144022470673) (lf 1630279) (lf 1080994218402152652) (lf 16241639454)) (node (lf 1384489) (lf 936862535504150670) (lf 3187075) (lf 126456722931776)) (node (lf 62126769446929) (lf 118761685926086) (lf 3293511) (lf 136355548954736))))) (node (node (node (node (lf 548875) (lf 97318524493969) (lf 53332287348821) (lf 3359055)) (node (lf 5570453523) (lf 66524816023577) (lf 133056612303075) (lf 117657408552976)) (node (lf 53328528793625) (lf 12027736550504451858498) (lf 1657386792527921232) (lf 12885426211)) (node (lf 7046832169) (lf 53331750412365) (lf 3350935) (lf 13825065027))) (node (node (lf 2885804043) (lf 133603213631667) (lf 136903762043081) (lf 3440993)) (node (lf 14429905047) (lf 102816283967642) (lf 1612345298024710182) (lf 13825064984)) (node (lf 123705863954589) (lf 7047094345) (lf 134156727763122) (lf 14631157806)) (node (lf 129205167055019) (lf 132506252353743) (lf 3473695) (lf 15705161806))) (node (node (lf 43433863667727) (lf 12685058197) (lf 53332555702301) (lf 3309929)) (node (lf 119859250970779) (lf 35738222010417) (lf 108807751456828358694338600) (lf 10469531676)) (node (lf 434221) (lf 128656686547147) (lf 16712114409) (lf 12214640694)) (node (lf 15906250925) (lf 133605361377491) (lf 3457327) (lf 15436824678))) (node (node (lf 114910844690577) (lf 100617260679318) (lf 1585320401323098144) (lf 3539321)) (node (lf 1288047087694594070) (lf 614467) (lf 129758144512202) (lf 105563719991326)) (node (lf 10847144912192706764834) (lf 15906611405) (lf 7852499005) (lf 1917114)) (node (lf 96218677297294) (lf 16443482325) (lf 3506497) (lf 16108003440)))) (node (node (node (lf 1368201) (lf 132503030849681) (lf 53332287348761) (lf 3539279)) (node (lf 17044108140563) (lf 136902151184567) (lf 958565) (lf 126453501706256)) (node (lf 18143888220177) (lf 127008023060679) (lf 13577312604388730732592) (lf 1785891)) (node (lf 15637749927) (lf 62128917192783) (lf 3547567) (lf 827459))) (node (node (lf 95118293082253) (lf 3825639475) (lf 121510733439179) (lf 3539297)) (node (lf 84628054252200188107210760) (lf 4362575917) (lf 1044962122311188646) (lf 1875992)) (node (lf 106113677893777) (lf 14564335817) (lf 8121131061) (lf 126455514972206)) (node (lf 1417261) (lf 123709085556881) (lf 3195173) (lf 14631485526))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 123709890977949) (lf 3375473)) (node (lf 51131384569877) (lf 1441187618913452064) (lf 132506789404841) (lf 123155772080156)) (node (lf 1482921) (lf 5436448843) (lf 16712016089) (lf 131953610063926)) (node (lf 26941189316623) (lf 5973385299) (lf 3309875) (lf 16644784248))) (node (node (lf 7674638256168252850316) (lf 66524279136309) (lf 15101305041) (lf 3416479)) (node (lf 88521357615255) (lf 11953940565911115726914) (lf 1941613) (lf 14631026718)) (node (lf 12282306727) (lf 1695823) (lf 2040033) (lf 12885450816)) (node (lf 35737416622121) (lf 48934106488855) (lf 3195205) (lf 15705358438)))) (node (node (node (lf 1630351) (lf 132503030800529) (lf 53332287332377) (lf 3342675)) (node (lf 47832447000599) (lf 1116998273120764072) (lf 2007269) (lf 136349106503696)) (node (lf 53328528777233) (lf 14430101703) (lf 16175177905) (lf 16107044899)) (node (lf 12416524425) (lf 62128917192777) (lf 3424537) (lf 1982531))) (node (node (lf 1171471) (lf 7852236853) (lf 120960977617050) (lf 3342691)) (node (lf 1270030489893355530) (lf 106115557187741) (lf 66528037642343) (lf 1982488)) (node (lf 1008894837821505680) (lf 8560262142083443769480) (lf 1117027414004498612) (lf 136351119769646)) (node (lf 4094042157) (lf 8855446076609906966728) (lf 3326245) (lf 126458199326806))) (node (node (lf 13892837519) (lf 101717107957927) (lf 123709890863261) (lf 3506545)) (node (lf 121508719730843) (lf 12953559225) (lf 9150666052579048063144) (lf 15704752156)) (node (lf 1876149) (lf 7315628109) (lf 1121530463204868280) (lf 1523779)) (node (lf 1360113478899384334) (lf 6241853525) (lf 3473719) (lf 15705309280))) (node (node (lf 1812111379) (lf 31339772715033) (lf 15101206689) (lf 85771570872336)) (node (lf 87421510402190) (lf 1745101) (lf 132507057873101) (lf 126454441230366)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 1843393) (lf 123158187999296)) (node (lf 62125695688721) (lf 1540278906820018198) (lf 3342661) (lf 1982698)))) (node (node (node (lf 891803995751956616) (lf 1378130076700524562) (lf 123709622509781) (lf 3490135)) (node (lf 47832447049751) (lf 102816351084699) (lf 57731273252903) (lf 12214255640)) (node (lf 53330676293657) (lf 5436416071) (lf 134706483716307) (lf 105564793733166)) (node (lf 1342096881098178570) (lf 114912858316945) (lf 3326235) (lf 123159127523406))) (node (node (lf 43433863553039) (lf 16443154611) (lf 1810525) (lf 3506535)) (node (lf 120409073901723) (lf 106115557073053) (lf 66527500754985) (lf 95667980976156)) (node (lf 352291) (lf 129206509478091) (lf 1693419988130267224) (lf 113261912113206)) (node (lf 11611234445) (lf 1522262859110170642) (lf 3244331) (lf 136353804124246))) (node (node (lf 26940249612303) (lf 828762948696850582) (lf 995415378645057692) (lf 3424633)) (node (lf 8117414157133615939724) (lf 12953526433) (lf 130307900334283) (lf 10603487262)) (node (lf 56628003282983) (lf 13758980237) (lf 893021) (lf 15033909344)) (node (lf 792729753094504590) (lf 16443416787) (lf 3375425) (lf 15435874405))) (node (node (lf 3422740499) (lf 66524816023605) (lf 1594329250314862626) (lf 12483428368)) (node (lf 35736342749213) (lf 47834058006599) (lf 1080994218402152620) (lf 136350046027806)) (node (lf 3288670247) (lf 114363102478478) (lf 3227907) (lf 15705047104)) (node (lf 106114751783085) (lf 118761685926038) (lf 3162443) (lf 16644980856))))) (node (node (node (node (lf 1161964990027153418) (lf 132503030849705) (lf 66526426882133) (lf 3440975)) (node (lf 10182981059645553156114) (lf 106115288719541) (lf 827491) (lf 14630912016)) (node (lf 35736342749201) (lf 118211393167559) (lf 1657386792527921200) (lf 548899)) (node (lf 7046897705) (lf 62127843434573) (lf 3449251) (lf 14362001475))) (node (node (lf 5033287691) (lf 102266796671155) (lf 136904298930377) (lf 3473761)) (node (lf 117659959279767) (lf 1548349) (lf 128108608413863) (lf 14362001432)) (node (lf 106113677910161) (lf 14027399367) (lf 133605831098546) (lf 123156980039726)) (node (lf 102266259734699) (lf 123709085573265) (lf 3490079) (lf 131955220676686))) (node (node (lf 10671497359) (lf 16443220149) (lf 6510321693) (lf 3342697)) (node (lf 1286173) (lf 35738222010401) (lf 108807751488355205353373736) (lf 113260167282716)) (node (lf 827437) (lf 128657491853515) (lf 16712114393) (lf 15369420854)) (node (lf 15906349229) (lf 119861130461395) (lf 3506479) (lf 1917146))) (node (node (lf 6493974569610265067656) (lf 1515577) (lf 1585320401323032608) (lf 3187075)) (node (lf 1288047087694594062) (lf 680003) (lf 129758144512170) (lf 10603749406)) (node (lf 100617059377319) (lf 14832738445) (lf 7315628093) (lf 16107651184)) (node (lf 1450033) (lf 14832803989) (lf 3522881) (lf 1982565)))) (node (node (node (lf 1630345) (lf 106114751766673) (lf 66526426882121) (lf 3162451)) (node (lf 30238247673875) (lf 136901614297257) (lf 1876195) (lf 15704653840)) (node (lf 35736342732825) (lf 14430052551) (lf 16175177961) (lf 15033172003)) (node (lf 12416589993) (lf 53331750412305) (lf 3383707) (lf 15435874371))) (node (node (lf 112710479126669) (lf 7852171315) (lf 121510733373595) (lf 3162467)) (node (lf 1269787) (lf 4362575901) (lf 127558852591782) (lf 15435874328)) (node (lf 123705863938193) (lf 15638077641) (lf 136905641320661) (lf 15704899630)) (node (lf 3288703019) (lf 132506252353737) (lf 3227941) (lf 123159664394326))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 121510733455517) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 1441187618913386528) (lf 136904835915977) (lf 10469810204)) (node (lf 1876137) (lf 6241755211) (lf 16712016057) (lf 16241836086)) (node (lf 11142049619144025096206) (lf 6241820755) (lf 3326259) (lf 15033213024))) (node (node (lf 7674638256168252850312) (lf 35737953558569) (lf 15101304993) (lf 3506557)) (node (lf 87971601793174) (lf 1679561) (lf 7584194637) (lf 123155906297886)) (node (lf 127005875314855) (lf 44535523106831) (lf 2040001) (lf 113262583201856)) (node (lf 62125695688745) (lf 1540279456911474758) (lf 3227973) (lf 131956831289446)))) (node (node (node (lf 1368215) (lf 8855301943827497320616) (lf 66526963769417) (lf 3359063)) (node (lf 30238650327059) (lf 103916399648939) (lf 1892455) (lf 10469212184)) (node (lf 53330676293661) (lf 15503843527) (lf 16175145169) (lf 1982499)) (node (lf 15637881001) (lf 62128917192721) (lf 3490073) (lf 16643981379))) (node (node (lf 17043571204107) (lf 7852171285) (lf 120960977551514) (lf 3359079)) (node (lf 102815008792731) (lf 103916399665309) (lf 62129454243913) (lf 16643981336)) (node (lf 1008911880453079196) (lf 1663051) (lf 1117027413064843444) (lf 12483739702)) (node (lf 7315365933) (lf 8855446076609772716176) (lf 3162407) (lf 15705227350))) (node (node (lf 13892968591) (lf 101717107957911) (lf 1008927827197329612) (lf 3539313)) (node (lf 6936696433977169445004) (lf 12953559217) (lf 8855486620552901755048) (lf 131951865233436)) (node (lf 125356406571176) (lf 14027432139) (lf 958573) (lf 13825949774)) (node (lf 1360112928808026126) (lf 7852499029) (lf 3506487) (lf 131956428636256))) (node (node (lf 3422724115) (lf 66524279136297) (lf 1013430876934635680) (lf 86871082516496)) (node (lf 1318945) (lf 1876173) (lf 132507057873069) (lf 15704768542)) (node (lf 15503581351) (lf 1504245711217672206) (lf 136355549806784) (lf 12885729344)) (node (lf 62126769446957) (lf 119311441748119) (lf 3211591) (lf 16644915320)))) (node (node (node (lf 11342585993) (lf 102816619602099) (lf 136903762043093) (lf 3539287)) (node (lf 12282224791) (lf 103366643826858) (lf 1612345848116297798) (lf 1523736)) (node (lf 53330676293649) (lf 5973286983) (lf 133605898215603) (lf 11677491246)) (node (lf 102816082665643) (lf 123709085573321) (lf 3522845) (lf 13825253454))) (node (node (lf 25840603750411) (lf 12685090997) (lf 6510321749) (lf 3539303)) (node (lf 102265185861787) (lf 864795044787683500) (lf 66528037642313) (lf 100066027552796)) (node (lf 417827) (lf 129207314784459) (lf 1693419988130267192) (lf 117659958689846)) (node (lf 15906218155) (lf 120410953392339) (lf 3326251) (lf 15034171488))) (node (node (lf 44532435656719) (lf 101167352135846) (lf 1008927826794610844) (lf 3449251)) (node (lf 8117414155484147122316) (lf 12953460897) (lf 130307900334251) (lf 95668115193886)) (node (lf 56628540153895) (lf 14832771277) (lf 892989) (lf 1523813)) (node (lf 96768768688294) (lf 14832836821) (lf 3408193) (lf 15436914790))) (node (node (lf 5570224147) (lf 66524279119897) (lf 133606435250403) (lf 105562780467216)) (node (lf 53328528793629) (lf 56630151028807) (lf 1080994217999302828) (lf 11677319203)) (node (lf 3825541159) (lf 114363102445710) (lf 3285391) (lf 131954281152576)) (node (lf 97318524526737) (lf 118761685827734) (lf 3244363) (lf 97318524526737))))) (node (node (node (node (lf 1171593) (lf 106114751783057) (lf 53332287348809) (lf 3457359)) (node (lf 14228553877) (lf 136901614297269) (lf 860261) (lf 123154966773776)) (node (lf 53328528793617) (lf 127007486189767) (lf 1657386792527724592) (lf 13825064995)) (node (lf 11879653543) (lf 53331750412361) (lf 3482023) (lf 1785923))) (node (node (lf 2885902347) (lf 133053122248883) (lf 1008925627905638600) (lf 3490145)) (node (lf 48930482233367) (lf 35738221977629) (lf 127558852821190) (lf 1785880)) (node (lf 123705863954577) (lf 14564270279) (lf 2007157) (lf 11677769774)) (node (lf 128654538801323) (lf 132505178595473) (lf 3522847) (lf 16242032718))) (node (node (lf 11745239183) (lf 1499191) (lf 123709890978005) (lf 3309933)) (node (lf 33537051025429) (lf 35737953509409) (lf 136905372803303) (lf 117658213859356)) (node (lf 10773348927599370633250) (lf 128657491869899) (lf 16712114361) (lf 126456051843126)) (node (lf 15906218125) (lf 133055269994707) (lf 3522863) (lf 16107913328))) (node (node (lf 7674566190327676371080) (lf 35737953558581) (lf 1585320401054597152) (lf 3219847)) (node (lf 1288047087694561294) (lf 811075) (lf 129758144315562) (lf 113260301500446)) (node (lf 11745435815) (lf 15906480269) (lf 1711431637323710524) (lf 1982650)) (node (lf 35737416622125) (lf 1761367) (lf 3547567) (lf 1982693)))) (node (node (node (lf 1237135) (lf 132503030833297) (lf 66526426882073) (lf 3277139)) (node (lf 30238650343447) (lf 864792845495992488) (lf 1908965) (lf 131951059927056)) (node (lf 53328528777241) (lf 15503794375) (lf 132507057856689) (lf 15435874339)) (node (lf 11879653513) (lf 62127843434513) (lf 3457297) (lf 1916995))) (node (node (lf 112161729937549) (lf 4094107701) (lf 120410684874907) (lf 3260771)) (node (lf 17044376608787) (lf 106115557187765) (lf 127008761233574) (lf 1916952)) (node (lf 123708011454621) (lf 15638143177) (lf 136905641320629) (lf 131953073193006)) (node (lf 4094009387) (lf 123709085524113) (lf 3260709) (lf 14362124374))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 121510733389981) (lf 3457393)) (node (lf 103914654638235) (lf 1441187618644951072) (lf 136904835915945) (lf 15369207836)) (node (lf 1482925) (lf 5167996941) (lf 16711884985) (lf 136351656640566)) (node (lf 1360113478899417126) (lf 7852433491) (lf 3359031) (lf 15369764960))) (node (node (lf 7674638256168252833928) (lf 35737953558553) (lf 15101272273) (lf 3383707)) (node (lf 87971601793166) (lf 1745097) (lf 7584194605) (lf 10604027934)) (node (lf 15503532199) (lf 1504246261309063238) (lf 1974497) (lf 117660629778496)) (node (lf 35737416622097) (lf 1540279456911474710) (lf 3260741) (lf 136354877866086)))) (node (node (node (lf 1630359) (lf 8855301943827363070096) (lf 53332287234073) (lf 3424599)) (node (lf 47830836371475) (lf 103916399648923) (lf 57731273482311) (lf 10603446296)) (node (lf 35736342700049) (lf 15503909063) (lf 16175145137) (lf 100067235512366)) (node (lf 15637749897) (lf 123709085573325) (lf 3522841) (lf 117661569302606))) (node (node (lf 25840603766799) (lf 12416622771) (lf 990912328639266970) (lf 3424615)) (node (lf 120407194837147) (lf 103916399599773) (lf 62129454243881) (lf 86871887822876)) (node (lf 1008911880453062800) (lf 1486229663507824650) (lf 2039929) (lf 105565330604086)) (node (lf 11879686315) (lf 1728595) (lf 3309863) (lf 131955757547606))) (node (node (lf 113811198828687) (lf 101717107859607) (lf 1008927827197329564) (lf 3252619)) (node (lf 8117288054694580748428) (lf 12953559201) (lf 9150634525732254580904) (lf 16241623068)) (node (lf 1368103) (lf 14832738507) (lf 958557) (lf 14362820694)) (node (lf 97318524510375) (lf 14564368595) (lf 3522871) (lf 16242180192))) (node (node (lf 5570207763) (lf 66524279136281) (lf 1859683) (lf 95667175669776)) (node (lf 18144022470681) (lf 125358554317000) (lf 130307900154029) (lf 131951999451166)) (node (lf 15503646887) (lf 114363102478534) (lf 3162371) (lf 15369502784)) (node (lf 62126769446953) (lf 118211661586583) (lf 3227975) (lf 16242311280)))) (node (node (node (lf 13490069641) (lf 133602945179827) (lf 123709622509769) (lf 3318163)) (node (lf 14429708439) (lf 103366643826842) (lf 1612345848116297766) (lf 12885426200)) (node (lf 88521357631633) (lf 7047028807) (lf 134156727894226) (lf 113261375242286)) (node (lf 129204361732267) (lf 132505178595529) (lf 3359007) (lf 15369617486))) (node (node (lf 43432789794827) (lf 12416622741) (lf 53332555767837) (lf 3178857)) (node (lf 119857371906203) (lf 864795044384964764) (lf 66528037642281) (lf 12483526684)) (node (lf 811043) (lf 129207314800843) (lf 1693419988130136120) (lf 14631223350)) (node (lf 12685025453) (lf 133605092925651) (lf 3359023) (lf 1785957))) (node (node (lf 82209907429036952849072140) (lf 101167352135830) (lf 1843297) (lf 3473785)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 130307900137643) (lf 100066161770526)) (node (lf 56628540203047) (lf 15906513101) (lf 761917) (lf 1876154)) (node (lf 96768768688270) (lf 16443449557) (lf 3440961) (lf 1917157))) (node (node (lf 3422773267) (lf 35737953443865) (lf 128658297356515) (lf 9664225296)) (node (lf 18144022437905) (lf 56630687948871) (lf 1974385) (lf 12214255651)) (node (lf 3825606697) (lf 113813011087502) (lf 3293443) (lf 16241918016)) (node (lf 132503030849709) (lf 118211594469526) (lf 3293515) (lf 132503030849709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c923fec3c307f1 0x1c6a3ffc68703e6 0x19f2400c1f303f2 0x2006400867703e2) (w 0xbda401c38b06dd 0xc941bd48058656 0x2004284480786fe 0x202e01b81d09013)) (q (w 0x176c406c66f0c69 0x167e337859e901f 0x204e07188118bb6 0x18dc40ac65d0b81) (w 0x1f4425987d8902f 0x206e33785da9033 0x179240ec39b06f5 0x19742d045e58b16))) (q (q (w 0x16242f1481f8c6e 0xa7a410c5a5059e 0x197432d4823815a 0x1932413c5df104b) (w 0x10a2414c65b0cba 0x11f4253482b8656 0x20be33785be905b 0x196c418c65d0c45)) (q (w 0x14fc41ac4671067 0x20e60848466906f 0x188241dc4b30a75 0x20fe073883d8b3e) (w 0x20ea420c66f0cb1 0x19bc3104843904a 0x211e4068658908b 0x16fa424c5870c71)))) (q (q (q (w 0x21042e7484b9036 0x213e125853d109b 0x10c2428c4190d49 0x62c26c4853867e) (w 0x215e1e1843090ab 0x201242cc00f06f9 0x21761be885b86aa 0xbda42fc66f0c95)) (q (w 0x169a1cdc39b0742 0x68c0f145a78b16 0x73a431c17110c3 0x154431486582be) (w 0x219e417864a90c7 0xa72434c40f0d51 0x7c4167486b8446 0x170c32885a290db))) (q (q (w 0x21c617c837e90df 0x21ce36e81a30dc1 0xdfa43ac1190d3d 0x65412e485d90ba) (w 0x202243bc16d095a 0x41434348098966 0x5d425648798212 0x21f61d2837c90f7)) (q (w 0x92a43fc12701e1 0xf7c28f488184e2 0x14d2441c3bf07f6 0x217c31a48858482) (w 0x1412443c5030c6b 0x222e2a088899052 0x208a446c86f01c9 0x168c16580e5054a))))) (q (q (q (q (w 0x170c2c685870bb6 0x23c073458d8b7e 0x8dc11245bf8206 0x223e16d80f09047) (w 0x1b4a448c12901e1 0x224e36486c5067e 0x12a244ac3d710b5 0x2044073489782e6)) (q (w 0x3ba44dc2cd1133 0x18a4313489d80ae 0x181a450c5e3113f 0x18a430448a38ca2) (w 0x1742453c5c5114b 0x20f423248a98b0a 0xbac2c185f29157 0xe7417b48ad8b66))) (q (q (w 0x22c61888376915f 0x170a457c449115d 0x17840e985c38b0e 0x22d61cb82f69167) (w 0x14fa45bc66f0b9d 0x22dc2ed48b9904e 0x175245ec24f1177 0x169412788bf8b12)) (q (w 0x230e32e86169183 0x231e1f888c58b42 0x1964464c66f0c29 0x233645485a09197) (w 0x233e284858b0ca9 0x23462d288bf04a1 0x74c2c5c58b0b8d 0x2356461860491a7)))) (q (q (q (w 0x1eea46bc37307e2 0x23663b7873d04e2 0x1d3a46dc17304c5 0x23763a0873d0812) (w 0x19a246fc8c90c41 0x16242d246698cd6 0x169640d86148b13 0x1d043b982710fb1)) (q (w 0x206e0fd81548cd7 0x16bc10d857d0b91 0x16be3d881548afb 0x16ca470c5e905d5) (w 0x14822c1c1470b06 0x238e24685b38926 0x3ca472c8a10599 0x68c0ee48e78176))) (q (q (w 0x23ae0d184e691d3 0x1392476c05701e5 0x15b435a48ef88fa 0x23ce337860291e3) (w 0x23de1b988f58c42 0xdcc47cc8a30b45 0x5a426584ac91f7 0x23fe424861891fb)) (q (w 0x39a2e8c8150ba1 0x205636e871f11f6 0x181247dc8c701cd 0x235c37349018cba) (w 0x5cc25648d78dd2 0x1be411186e09207 0x1e04259877c920b 0x1aea483c56b0ade)))))) (q (q (q (q (q (w 0xab43694909855a 0x243641080e69217 0x181c1f883730f2d 0x168c2c285870c2e) (w 0x161646b80e70b42 0x235e24684930a3d 0x243e0e9886f01cd 0x2446157821d0539)) (q (w 0x1cca489c5870c9d 0x139a48ac7210812 0xed248bc1b9038a 0xdf248cc2ef05e6) (w 0x53c148491b862a 0x7bc167491d8292 0x24861db8438923f 0xd0a491c3550689))) (q (q (w 0x2496219843906ae 0x249e39f815f0f85 0x1502494c2190539 0xe041be492b8cb2) (w 0x8dc11e829e925b 0x24c608d86a4925f 0x15da499c5d103a9 0x51c00285a90cca)) (q (w 0x24de20c853e926b 0x1aa249cc84d0a7d 0xb3249dc7d904ee 0x1249ec1d11096) (w 0xdf22bbc5790aee 0x21342a04579802e 0x6dc0d4484d849e 0x24fe14186a48353)))) (q (q (q (w 0xb2a4a0c3d908b9 0x9c435a4943854a 0x9c438d494584de 0x2ec21949478e2e) (w 0x252e1cf82f69293 0x24da4a6c33f09c5 0x57c251493784ee 0x12062468480929f)) (q (w 0x174a4a8c05301e1 0xcfc1bf49538b0e 0xb3c45d888092ab 0x2566259854092af) (w 0x142442fc85f0c05 0x161e2c385e092b7 0x193a4aec1a303bd 0x193e16785878b0e))) (q (q (w 0x7424afc2710dc5 0x9bc35449618066 0x259645d824c92c7 0x6fc0ef49678596) (w 0x61c0ef49698372 0x254e4a9863892d7 0xdf24b6c3c10861 0x219c0e8496f873e)) (q (w 0x1836332860c90cf 0x19942fd49718bd2 0x25ce04986a88bf7 0x10e2457c447115d) (w 0x12c42a04975867e 0x1cbc0f7868e92ef 0x25ee0e481f112f3 0xdfa4bcc80112f1))))) (q (q (q (q (w 0x11cc1be497d80a6 0x260613b878092ff 0x14c4c1c01501e5 0x261e008837c930b) (w 0x10e24c4c42f01e5 0x197431b498b8786 0x263e188837e931b 0xbda4c8c4490869)) (q (w 0x112421849938892 0x265e00c83fe932b 0xf7417b4999802a 0x267602b837a9337) (w 0xff24cfc0530ed9 0xc9c1fd49a18032 0x210642086029347 0x85a4d2c3570865))) (q (q (w 0x22541fe49a7829e 0x106c20f82f6912b 0x26ae18983fe9353 0xa4a4d6c5d1039d) (w 0xf6417b49af8292 0x26ce22389929363 0x14fa4dac46d01d9 0x86415149b7881e)) (q (w 0x12844a9824e9373 0x26ee2b5877292a7 0x22d24dec5270a79 0x219c28348b5873a) (w 0x26fe02b837e90cf 0x14d22e3c8cf0b8d 0xeb417b48cf848a 0x270623b8520875b)))) (q (q (q (w 0xa8a4e1c22304c5 0xac415049c58446 0x22b64568146938f 0x11fa4e4c15f0d59) (w 0x2394231447f891a 0x115c179845891cb 0x11661ca846688af 0xfea4e5c6290ca5)) (q (w 0xf8c28f49cd8786 0x27461e08433139f 0x22d44e9c33f06ed 0x1cac17f871f13ab) (w 0x275e17c872908fa 0x2424056844b0865 0x177c2d082cb01c6 0x276e205846293b3))) (q (q (w 0xb3a4d1c9a307fd 0x1ccc4a3824d1176 0x19e24eec7170e36 0x51a4efc717006e) (w 0x2786116857d8afa 0x278e07188c507dd 0x10ec071883d08c5 0xf0c4c58431015a)) (q (w 0x26964d2843893cb 0x14924f3c09101c5 0xc9425649e98446 0xd0c21849eb865a) (w 0x93446680e693db 0x27c615682ca93df 0xa7a45cc8b90595 0x138415149f38176))))))) (q (q (q (q (q (q (w 0x11824fac0bb0872 0xe2c1b889f791ea 0x27ee46f846693f3 0xea41d649fd87e2) (w 0x8ec122829c8753 0x27fe41e8466875b 0xe41c68a0181ca 0x20d641a85409407)) (q (w 0x231a502c4b30832 0x281e4f380910816 0x2826037800700d5 0x78a505c31107fd) (w 0x2004167496b92d6 0x283e026837c941b 0x14824e5c9cb0c4d 0xe4c2814a118446))) (q (q (w 0x2d407744b5896a 0x3ba509c04d023e 0xf0c3914a15816e 0x13d426c4a178e62) (w 0x2866298852d02aa 0xdba50dc1030d31 0x287e2338a1d91ea 0x93245fc8bf0c35)) (q (w 0x20c42314a21919a 0x231407348318c2e 0x27fc0714a2387de 0x289e1c58502944b) (w 0x26c463c8c701c5 0x28ae26584a89453 0x19da516c38708cd 0x3f435d4a2f871a)))) (q (q (q (w 0x28ce50d84629463 0xbaa50dca1b0db9 0x281c34c45f38be6 0x1c6c08d8698946b) (w 0x2e451880e2946f 0x28c42314a39815a 0x1a62518c43b089a 0x5bc5154a3b881e)) (q (w 0x12a251ec15509fa 0x29062538a3f8032 0x14c451e81491432 0x2866179847d0a3e) (w 0x12cc24e88470a81 0x173e42285ce9487 0x251c084824d08c6 0x1272422c7170e36))) (q (q (w 0x46c4fe4887910e 0x291e34c8a458126 0x1c92524c40b0d31 0xe2c4434a4b8ad6) (w 0x18a430d4a4d8966 0x20a64148502949f 0x1cac39784b31076 0x18ac2f289f094a3)) (q (w 0x175e2f385d694a7 0x29561fc801707f5 0x295e1bd801306ed 0xdfa52cca490e41) (w 0x296e4d58313001e 0x1241bf82f9110d 0x12cc52b8381076a 0x294e529846294bb))))) (q (q (q (q (w 0x1c6c2a9811504ca 0x13f40a4856d09aa 0x297e2b486bb0e52 0x297438f82ff1499) (w 0xb2a526c7250e5e 0x19b424e85670a72 0x189c31485e30c76 0x45438f846305fe)) (q (w 0x144438d8a571212 0x1aec2758a4d0ae2 0x1cac52f87330e4a 0x26c36e45398e4a) (w 0x11dc52485388cdb 0x1c9452a851f0e42 0x113422383dd07c6 0x1c8c17984310876))) (q (q (w 0x1cbc1c58a508a73 0x242408488b8949b 0x89405d80b90dba 0x1c62528c71b128e) (w 0x15c45288a5d8446 0x14b43998915149a 0x293627585270a62 0x197404d80fb13b1)) (q (w 0x2e432d86dd0d76 0x251c112853d0176 0x12cc52e871b0e2e 0x1c942b785730e5e) (w 0x29543998721149a 0x149c29883df0a5a 0x147c29289d10e3e 0x1c8c29c84db067e)))) (q (q (q (w 0x3f451a45398e56 0x140c4e584608cb7 0x28d600b80f293b3 0x295a526c12501e1) (w 0xa6c0d24a5d8746 0x28c451c843294bf 0x19bc32e86210b42 0x26c1f886150c2e)) (q (w 0x43c41883f09463 0x113435d86990126 0x1b7405d84330876 0x14e2418c7171462) (w 0x1c6a29cc7291432 0x1ac33b4a198ada 0xcc02d80f503ca 0x19dc02686dc80b7))) (q (q (w 0x298600b82609463 0xe2c2834a638032 0x299e00a825e94cb 0x10c43914a6984ba) (w 0x14e417b836306b2 0x16c1b945398e52 0x192c30284670a0e 0x185c337865d0c42)) (q (w 0x29241c583ed0c2a 0x185e04d80e280b7 0x1c7c17f83b700b5 0xd641af836714ae) (w 0xbdc279872f0e4a 0xf0c39087290782 0x13ac39585390e46 0x1a62535c56b00b7)))))) (q (q (q (q (q (w 0x19942f44a6d8506 0x11ec2f4c2eb0c5a 0x20ec24e83890a52 0x192c32c863b0a06) (w 0x185430d866f0c52 0x28ec17f84b307da 0x285c3908a570e3e 0x1c741a4835906be)) (q (w 0xedc27587270dfa 0x29ac399872f0a72 0xf0439143898e56 0xe2429c861b85ee) (w 0x28ec1f643898e52 0x16c2b783889477 0xe26259849c80b7 0x982535c33506dd))) (q (q (w 0x230c1f74a6f831a 0xa2412e4a718c46 0xbdc27b815494e7 0x13a253ac3db0a5e) (w 0x297c21a4a77834a 0xd641b184f709d2 0x297e23e83c105ee 0x12a22f6c5ed05d5)) (q (w 0x29d453cc4cf02de 0x1ca43918a5f0a42 0x29d602d847d0a72 0x12ba53dc315095d) (w 0x28fa42ac4a710aa 0x148429a814b09b2 0x215439183c114be 0x11f429c872914ea)))) (q (q (q (w 0x261c2574a5f80b6 0x29da53ac47d062a 0x132c0aa82210682 0x29d253bc47d1482) (w 0xf6c2908a770a22 0x13d427982f70782 0x11f429c872914be 0x27c50d405b80b6)) (q (w 0x23c4e187168a73 0x2ec36e89e50112 0x295420089990e32 0x113c35d8699021e) (w 0x1c8c4d2833d0862 0x2796525872905ee 0x22d450dc33b14ad 0xcf44ca4a5f85ee))) (q (q (w 0x135253ac723132b 0x196c36e4a778316 0x2b439087190176 0xbfc39482f7134a) (w 0xd7435d8a570e3e 0x1c8c19e8431089e 0x2794390872905ee 0x118232dca4b0e56)) (q (w 0x296a4f2c3f111be 0x292e39482f70676 0xbf42f8c5f105d5 0x11dc2d8849d0c3e) (w 0x14ac0bf851f028e 0x150428485270a52 0x198431d86531076 0x118427786270c52))))) (q (q (q (q (w 0x19861c584b313b2 0x10ec391833d0861 0x1c7c52a84010cc2 0x1bf438e87251496) (w 0xbdc1a4872b0e4e 0x196c399872f0e52 0x149411d85349497 0x29d45254a7d8a3e)) (q (w 0x1982525c72905ee 0x295c392871f122a 0x10c421d835d0892 0x1c745258723067a) (w 0xd2439587270dfa 0x1ccc397872905ee 0x434165465b8cb6 0x3f423146618506))) (q (q (w 0x42408e8a309497 0xdc447a84649463 0x15a42148a5494eb 0x1c8c19e84310892) (w 0x29fe32d872905ee 0xf441dd897105d5 0xfb41f884b900e2 0x167430a849d019a)) (q (w 0x18a42f3866f0c76 0xbfc313862b0c42 0x295c48a871f08c6 0xab408a8a7f0e42) (w 0x15c435d87250e36 0x10ec227835d0892 0x1c744d28431015a 0x138c23b83490e4e)))) (q (q (q (w 0x1c8c2b48733067a 0x16c39482f70cb6 0x23dc23340718e56 0x19bc3018802819b) (w 0x185620e8a548b3b 0x10e4313c29b0e31 0x1004523465b89ce 0x10ec07a846491ef)) (q (w 0x1b7405d843301da 0x99412680890136 0x88c38b88f70aa6 0x18ec24e84b10e32) (w 0x194431486210ba6 0x180c30386090cde 0x1c7c17f838b1006 0x11dc32d8335067e))) (q (q (w 0x14b429182190a3e 0x1cbc38d86150e42 0x15ac2b4856d0e4a 0x1c4395805b0e46) (w 0x18564fb88028c0f 0x1c5c47bc09b0499 0x25c610c87190446 0x210640188411075)) (q (w 0x138a4fbc41b14a9 0xe243974a478682 0x209c1654a7f8e56 0x25c436e4a818a82) (w 0x88c05d85d3128e 0x29fc31c87190ca2 0x10cc429871f05fe 0x1cac2b78573088e)))))))) (q (q (q (q (q (q (q (w 0x25c628f84770a46 0x1c7c32dc33f0cb5 0x1c6411188309507 0x2a0c418c72305fe) (w 0x148c4b88725122a 0x181c399807100b6 0x2a0e39087230e56 0x251c23b89e90e31)) (q (w 0x196431d853d14fe 0x180c304866f0c52 0x1cac39784b306de 0xa0c48488b88c13) (w 0x1a6407a812d081e 0xe041c784750cee 0x15cc397871b0c12 0x182639582ff0ade))) (q (q (w 0x135c28c8381143d 0x1b740a481bf0212 0xa744fa80b9057e 0x20c429284e10e32) (w 0x181c038805b0e52 0x1c6c39582ff066a 0x210439787230ae2 0xbfc3048725122a)) (q (w 0x10cc42983350e3e 0x149c29883e30862 0x181c39980711506 0x182639087230e56) (w 0x29fc40189010c6d 0x20c438f46378e5e 0x148c4b888530e4a 0x182420083df07ba)))) (q (q (q (w 0x1ccc038872b0e42 0x2892304c7230c0e 0x22404f86dd0206 0x2b431b82f907fe) (w 0x10c42198699066a 0x29541c5840107ba 0x1c9430387330e3e 0x1c4391860913ee)) (q (w 0x196c397851f08ee 0x196e291872300b6 0x1b7404785571089 0x88c05d871714a2) (w 0x10cc34c87190442 0x86452a840107ba 0x1ccc291865b0ae2 0x18244fb87250c0e))) (q (q (w 0x2952303c0710e46 0x1824303865b87be 0x111c429407180e2 0x1826159829e8c0f) (w 0xe2c30a4831816a 0xcfc21d871f05fe 0x185621c8433066a 0x2902420c2ff1005)) (q (w 0xa6c0d2814909b2 0x215418a83410866 0x147c17983e30a5a 0x6e40d248458a4a) (w 0x15bc4224901852a 0x15ac53e48458e52 0x11f42718729108a 0x211602d807111de))))) (q (q (q (q (w 0x290448a84b10a75 0x189c4e849718e66 0x189e17983410a4a 0x1c8a4fac31107f1) (w 0x23bc3138a51867e 0x1c402d847d09c6 0x196418b89708c4f 0xbe440186030cde)) (q (w 0x1c7c397872910aa 0x180c2a18a408c07 0x29f2301c51f0a4e 0xbdc19d86030ad2) (w 0x1ca442287250c4e 0x1c423e84e3066a 0x186451d407180b6 0x180e53f86390ca2))) (q (q (w 0x392313c2831171 0xbe41b946398072 0x211613782ce8cdf 0x2212299c4930a65) (w 0x124c29a48858926 0x134e24784d28a6b 0x136226ac48f09a9 0x124427e44d9891e)) (q (w 0x13e624884f889fb 0x135a27dc49109f5 0x15cc48344d7891e 0x25c61608978920f) (w 0x1302467c3e3119d 0xb8418144c1890e 0xcde17183368607 0x130a0cdc13b0335)))) (q (q (q (w 0x121c26244c3890e 0x86e09e821a898b 0xeea278c48909e1 0x4e40b143bb85ca) (w 0x58609c816082c7 0x11e2180c2e10601 0x4fc23d4479827e 0x122e24589e088f7)) (q (w 0x124bcc40b1489 0x1604002457f8afe 0x162bd80048b03 0x51a2bdc5a9028d) (w 0x16b40a345a98b56 0x51e2d881468b57 0xbaa2d6c5eb05d5 0x19742c942eb8bde))) (q (q (w 0x163e328858e8b27 0x165a2cac6290b29 0x199431645978bce 0x16d633285b48b63) (w 0x16a22dcc6650b71 0x199c2d645a98cce 0x179e32b85f68b5b 0x16aa002c6570009)) (q (w 0x195c2f645ab8cae 0x17b6324862e8bd7 0x17e2175c64905d5 0x187c2ff45ef8c3e) (w 0x17e630f86108bef 0x17c22bfc61f0afd 0x17642cd45f18c3e 0x16f62ec85bc8b37)))))) (q (q (q (q (q (w 0x16022e6c5d90b99 0xb9c23c45818bb2 0x11ee173847a88f3 0x11ea23cc48508f1) (w 0x1234241447b890a 0x121624988ce8907 0x280a245c13d0915 0x40c50345d9820e)) (q (w 0x18462488a3c8bff 0x1c230fc8ff0939 0x17c230dc7290c36 0x11ea314c40d080a) (w 0x180c399462d8c62 0x138c23b856f0ad6 0x1c8427189d7067a 0x16c39183c3067a))) (q (q (w 0x186c1798071076e 0xc542b588548c07 0xbdc1e083410ade 0x19260bb82248c5f) (w 0x2154328c3170789 0xbcc19e856f0ad6 0x138c03887290c5e 0x180e301805b08fa)) (q (w 0x22b2317c01104c5 0x69a32bc4b90976 0x1976151829f0372 0x141a332c5e50599) (w 0x172a333c2cd0b0e 0xce452b48cf8afe 0x180e301872c93af 0xcc1f888d506e9)))) (q (q (q (w 0xf644e749e18112 0x14841ed8524939f 0x281e47c80e49407 0x39436e4a3b86ea) (w 0x29161a28376947b 0xb32541c2ab0b05 0x3c2542c8011212 0x244c2834a87802e)) (q (w 0x2a2e0ca84d89513 0x2a3616788270a81 0xe3c503ca0706e1 0x8644e04a8f8072) (w 0x2b41db84329383 0x2444f14a9187de 0x2a5618b83fe9527 0xb3a54bc5e50595))) (q (q (w 0x6f427e4a6d94da 0x138c54dc4e91533 0x2a7e04483fc953b 0x288a550c09307dd) (w 0x2a8e207809101fe 0x13c627885f10c8d 0x16a62d486410981 0x3c2320c33f0869)) (q (w 0x180c3984647808a 0x2a9e2178a56954b 0x1a6436e80391545 0x2740784aa38252) (w 0x13bc27688ac9553 0x2ab604480ec9557 0xcd4557c0ad0869 0xedc19a84309563))))) (q (q (q (q (w 0x2a7619f8a9c9567 0x2ad616785870a11 0x4bc38d880114d9 0x37a536c12d01ea) (w 0x4c1ff4ab7810e 0x2aee0c284c09573 0xb2a55ec2f30851 0x17e43184abf8236)) (q (w 0x28de2b88a368bf3 0x138a560c47d14f9 0x942c04ac388fa 0xeea562c37306de) (w 0x2b1e1f683f100fa 0x1f41dd8ac50c25 0x20b203ec3ed07e2 0xbaa564c05b0992))) (q (q (w 0xedc30780710632 0x1c7439383ed158e 0xf0403842eb8e62 0x20b2307c72905ee) (w 0x2aec29f4acb861e 0xcf42714abb8a76 0x9419b4acd89e6 0x2a52567c37306de)) (q (w 0xc9c2144ad18146 0x2b561e18a5495a7 0x183a56bc5830c89 0x13245618ad9867a) (w 0x16a56dc82d1592 0x10ac56ecac3061e 0x28de51b846295bf 0x2b8616588a108c5)))) (q (q (q (w 0x1ca456082ef00e1 0x20b419783f895c7 0x1802572c0710616 0xcd41b84ac5958a) (w 0x2ec07984350066 0x22404d86dd15cf 0x2ec51c86dc95d3 0x2ba41f783b70866)) (q (w 0x18842d388f31192 0xc3c3074a398c56 0x2b6e56d8add067a 0x16c0de82ed09f9) (w 0x2b7623e8ac309d2 0x155c1f788cb0a75 0x28e436e84610136 0x4400a871701e6))) (q (q (w 0x20b425784b102ee 0xcf4217860f061e 0x2b8c1db871915ba 0x11f448a87210e66) (w 0x1cc456d872f0716 0x2b6e18784ae9473 0x444c14ae982ee 0x10bc307830f095e)) (q (w 0x2b72575c47d067a 0x10ac56f8ac31592 0x28e63988a3915c6 0x1cb2538ca7108c5) (w 0xbbc29a4a399472 0x11fc27083ad00e2 0x2b2611189e90a46 0x3f45648a290e2d))))))) (q (q (q (q (q (q (w 0x2e405d86bb0dba 0xbfc2198431015a 0x1cc451c87190e56 0x20ea564c721122a) (w 0x209403e83ed079e 0x188431188f31192 0x2b7e17f838b08c2 0x117424280b9053d)) (q (w 0x88c17682ef0a46 0x2bb6396871900e2 0x27840764aef88be 0x28bc50f49e181de) (w 0x27864f080f5023e 0xfc446186231465 0xbfc4f086dd0136 0x1cac21d8aef0e2e))) (q (q (w 0xcd439089151472 0xbbc22e80b90872 0x1cc4396807105da 0x278638c845f1592) (w 0x1484517c2450a69 0x10d414f82a309c2 0x11145254a338446 0x2e405d86bb0dba)) (q (w 0x3d40f2806c9497 0x14fc2ac82cb0592 0x18742f2871b128e 0x7c2b888c90cb2) (w 0xcc1c0838d0cee 0xdd41b7860f0e5e 0x28cc19a833d1082 0x1cc41e08733086a)))) (q (q (q (w 0x292c39686191146 0xfb446186230e32 0x1cac17f89e1076e 0x2b2648a87211472) (w 0x230c311843b146d 0x2b2421d8adf0e5e 0xbfc4f083b707da 0x1bf438e8a390e56)) (q (w 0x1c8c48a87210e66 0x2b0c1ab8a46922b 0x2241ff49e188fa 0xff251cc2f9146f) (w 0x8e41134ac9862e 0x2bbe15182a115bf 0x38c2cf86211495 0x1c419383ff0112))) (q (q (w 0x3f40568ad50802 0x2ec36e80b90d76 0x2af2525c3c30866 0x292c4f68abd85da) (w 0x1cc41e18ad50e32 0x292e48a845f06d6 0x2772578c8ab01c5 0x14640f285711372)) (q (w 0xcac19780890a72 0x136c18683f907fe 0x117405c898b09c2 0x1c417682ef14fa) (w 0x117c3948aed0e5a 0x9dc50249b98786 0xffc29c869913bb 0x262c19a863705f2))))) (q (q (q (q (w 0x29f422e84770172 0x2b9417682ef0e56 0x2bb438b872d00e2 0xf0c22f87330e52) (w 0x1cc44dc872f0716 0x1c8c48a8a4b0e32 0x14e42b787248a73 0x24561db83ec8c6f)) (q (w 0x19824dcca850e35 0x26e2330c6bb1212 0x19dc35d871b0222 0x26e633086989213) (w 0x20b43954a4b8e36 0x1cac416872c950b 0xebc19683251012 0x13f2572c6030702))) (q (q (w 0x29b45254aed8342 0x2b742158ac09497 0x17943304a6d8e52 0x10042a086990cc6) (w 0x24242c388088cc3 0x11d2484c381075e 0x2452579c32f065a 0x2e432c84331192)) (q (w 0x1a6414186610a82 0x23cc53546618802 0x2b9405c864b086a 0x198423a83811212) (w 0x2b2c39582ff0966 0x1c64390873315e6 0x18dc38d872f0c06 0x1c9439187310e5a)))) (q (q (q (w 0x112c4dc46618a72 0x2bb427149098e36 0x29f421589b989d2 0x176c4068a7f08ee) (w 0x29b439582ff1212 0x1c8439987290cc2 0xbb438c872d0e46 0x1c94398860305de)) (q (w 0xa82330c6370a72 0x1982535c2b10342 0x198629c87250ae6 0x251c575866d049d) (w 0x10bc0ab8a330e2e 0x2b74560847d15b6 0x19b617787330e52 0xe144a3c4ed0a05))) (q (q (w 0xedc1f686291467 0x11dc23d8a7d0c62 0x1cac17f84b314fe 0x1c7439387290cda) (w 0x1c8c38c872d0e42 0x22dc398860305de 0x244c2ed880d1192 0x1cbc3308a4b0bc2)) (q (w 0x1ccc29c87250c6e 0xbac294883a8cdb 0x11ec3188a330c52 0x1cac17f84b314fe) (w 0x2094489866d14da 0x177c2f088c9101a 0x1c743938a4b0bb6 0x1cb439187210e66)))))) (q (q (q (q (q (w 0x1c94398860305de 0x198431b872f0a72 0xbfc571872a8cdb 0xe3c5518815076e) (w 0x1a6433b80910072 0x19b409481310dba 0x18dc397866101ea 0xdac39087310e5a)) (q (w 0x4c629c87250e66 0x180c20f8ad50e45 0x14e439281310e62 0x14e6111825c8263) (w 0x18de227844d05ed 0x138c27483631531 0x17ee2fd88e08cc3 0xbfc1a6866d959e))) (q (q (w 0xf4c1c58841080e 0x292e18683fc902b 0x129a42fc85f0a0d 0x15a43974a6d8032) (w 0x108c20e82f69533 0x13a427b81a49547 0x13342534acb89c6 0x10f4201846095c7)) (q (w 0xf741ae880495cb 0x2bae1e38430900b 0x27f2576c2270539 0x1802579c1030122) (w 0xe44864af58b02 0x2a961778aa495ef 0x290238dca0d0e35 0xca41fc4a0d88fa)))) (q (q (q (w 0x2b7257cc3c300e2 0x2a5a56cc4cd15b2 0x23c0714a97854a 0xd8c1ac843095f7) (w 0x2bfe1ae82f695fb 0x1cb2580c223053d 0x4c41e1842300e2 0x2b3a581c7310e46)) (q (w 0x11dc2714b058716 0xfb430c8849093a 0xcf4561872b05fe 0x1c402d860f076e) (w 0xcbc396805b8e46 0x1c8439884010962 0x2ec30a40719606 0x100434c8af30dba))) (q (q (w 0x2b3c25a85fa960f 0x1184572834d0ab6 0x228c48986231082 0xedc1f686191186) (w 0x1c9c1c58719160e 0x1c8c20087250e3a 0x1c4506872b05fe 0x2a6458187210e62)) (q (w 0x2b9403e40718262 0x1c6038872c8bf7 0x2a1617c82ff1509 0x2b3c1f683b91589) (w 0x13b447988c905d6 0x1c7423089d90c42 0x2b161c5872d0dfa 0x2b122f4c5e908f5))))) (q (q (q (q (w 0x2b6439582ff1492 0x2be439084b109fe 0x16a562c72d0e46 0x1c8425884d11492) (w 0x17ea02dc72315f2 0x23cc464889f102a 0xbfc281864b0ca6 0xe2c562872b0ab6)) (q (w 0x1c8402d872f15b2 0x1c7439384b115f2 0x16e39687230dfa 0xba41dc8af5066d) (w 0xdcc03e83ed004a 0x188447988c91006 0x3ba012c38b08c2 0x42435d86dd0172))) (q (q (w 0x9203ec0f5022a 0x2a1437e871d1492 0x1cb43918ad50e42 0x4c4392807100b6) (w 0x960988a990e62 0xcd425a8add0e55 0x228c48988030cda 0x13fc396871d0e4e)) (q (w 0x292417542e98716 0x10f42ad82e90c32 0x2b543908a850882 0x16c3968723004a) (w 0x1cc4098872500e2 0x29a2012c1311532 0x16c42bd405b8446 0x15ac012407188f6)))) (q (q (q (w 0x47c07740258262 0xbcc5754131809a 0x129a174ca9d0cc2 0x13407743b98622) (w 0x1b7435d8677016e 0x3d4081810f0232 0xf5c42944b58d32 0xcc0298a3c89a3)) (q (w 0x1a660de81a48bf7 0x1bf6189885907f9 0xba2393c40b1541 0x28c403e42e9867e) (w 0x20564e5850680fb 0x10d2268c3dd09a1 0x216619f8853154e 0x2b41f685fb10e1))) (q (q (w 0xcfc4298435076e 0x145419688548bf7 0x20ce419846290e3 0x39a2d6c5ad0be9) (w 0x12d439145f58136 0x285e50b8a5a896b 0x154c2b682650e35 0x117405c86150a36)) (q (w 0x183c177832d0742 0x295c330835d100a 0x1cbc39287290bf6 0x1c7c19f8add0e56) (w 0x1f450c460f804a 0xcfc50b87210c1e 0x169c46487190e46 0x1c9431586210bca))))))))) (q (q (q (q (q (q (q (q (w 0x1f639880250e3e 0x1c7c03e84b508c5 0x1ccc3968725004a 0x183e1ab899a80fb) (w 0x1c8c396833f15b9 0x1cc4012871f0c2b 0xf0c19f8a5a8e33 0x1c7c391872d0e37)) (q (w 0xbaa50bc731004a 0xe041c8837705f2 0x20ec2aa852913b2 0x188431188c9104a) (w 0xbae391833f0966 0xe541bd80490ced 0xcfc17584610702 0x1cac39780250e3e))) (q (q (w 0x285c390872d0e46 0x1f603e87250e32 0x1cb4391871b14b1 0x1cc403e80250e3e) (w 0x14b428f407d8e4a 0xcee19d881c85d7 0x295a33bc3991295 0xe6430d471994a2)) (q (w 0x1cb4012871f0e32 0x186e29385228733 0x9438f8a5106ed 0x9438f839f0612) (w 0xdf21ccc3990e5a 0xe6439847198612 0xd5c4d8407d80fa 0x1cae20484668733)))) (q (q (q (w 0x17ea397c2f91259 0x18ac31085a71192 0x21641c0872508ce 0x9438f807d0876) (w 0x2244968a248bf7 0x1b7418989ab001e 0x100421980ad016e 0x1aec21d8ad50786)) (q (w 0x1cc4012871f088a 0x1f6392807d0e46 0x20760bb83150959 0x1f439085fb0e59) (w 0x1f43908a490e46 0xcbc42a407d8e4a 0xc1c57145fb894e 0x26c61c08a249297))) (q (q (w 0x116450bc9cb0a11 0x12d438f4a19872a 0x1f6392807d004a 0x1ff225ac4b30a11) (w 0x203c53f4305860a 0xddc23b890905f2 0x1c8c42c833f153a 0x15ac39986150e5a)) (q (w 0x180c17685730ade 0x1f455288b50e62 0x9639480250e3e 0x116203ec08f13dd) (w 0x127230ac395102a 0x64426c471f88f6 0x14a45554729865e 0xd6c017472d8a56))))) (q (q (q (q (w 0x205623e88548e67 0x68c0f0817508fd 0x242604f80f290b3 0xff2518c56b0e81) (w 0xcfc3a44a3d8626 0x16e40cd4a498e7e 0x78438b4a518af6 0x1d1a52cc1e503e2)) (q (w 0x2a162598a7f895a 0x189448985090962 0x1d043a788dd08ce 0x2a8608d869a9533) (w 0x19e408f84450d79 0xa8439a4aa5871a 0x1cfa553c2cd054a 0x742562c7350176))) (q (q (w 0x19943054ad98332 0x11b435e8ae7055a 0x1cfc07680f50246 0x25ec1c78ac50e6a) (w 0x15cc2b787370e96 0x2a9a236c6790e2e 0x19962f2858b15b2 0x1d2c553c5710e6d)) (q (w 0x1d2a56cc1f303de 0x2a662b685711532 0x2b7621d84350e7d 0x18ac1b88465066a) (w 0x2a6439b86650c16 0x2b143a080ed01ea 0x1d041c68ad907ce 0x1cec38b867908da)))) (q (q (q (w 0x14402280110026 0x11b6019800f00a6 0x2392529c44514a5 0x1a6a571c2ad088a) (w 0x1d3a573c74f081e 0x27c42b48aeb8506 0x18ac0f885e50e96 0xab4222846311ca)) (q (w 0x49434d86bd0e6e 0x12c453f4af5823e 0x178448985091012 0xa0c1c78117059e) (w 0x4c34d873b0cf2 0x72402980450022 0x1d2c0f8856b0e9e 0x29fe2b987370ade))) (q (q (w 0x19943158add08c9 0xcbc54246659542 0x1d3c3a584290a12 0x1cda542c56d0ae2) (w 0xdc419a8a850cca 0x188431288f31226 0xcc07680f508ce 0xff41eb84010022)) (q (w 0x11b439e800f07fe 0x14c39d838d0026 0x19e456c8a7f0e82 0x332236cac5008a) (w 0xfec1ff840105f2 0x29fe0d182a28ccb 0x11b623680510e2d 0x782542c47d09d1)))))) (q (q (q (q (q (w 0xdf439d4aa1840e 0x2be62b6873695bb 0xc4c1fe83d710b9 0x106457a4b039356) (w 0x1c5c3a585690e9e 0x3d423681e114b2 0x79434d81250e6e 0x12f425f8aaa94b3)) (q (w 0x25664ac8746897b 0x78438b8ad91531 0xe5404f8015002e 0xb743a0874b0cf2) (w 0x3cc2b98571024a 0x11b456280ef01ea 0xb342ae86149533 0x179454c873703f2))) (q (q (w 0x3bc07a84590c56 0x27c39e869b0816 0x11662368ac501e6 0x2142c8860d0775) (w 0x14fc11a83d100ee 0x232441280a907de 0x18ac31086230b2e 0x2b7203bc40b08ce)) (q (w 0xa0c03b8381071a 0x11643a585690e9e 0x22402c8137018a 0x2a6439b80ef01ea) (w 0x1a6c04f873d002e 0x117c2368ac501e6 0xab414182d080ef 0x15a4315874f0bca)))) (q (q (q (w 0xe2c552874b08c6 0x3d41c0837d0e76 0x102c00b8a990e6e 0x27c39e8a590d36) (w 0x47c35e80f3002a 0x2b1407780770cf2 0xab4166408588da 0x296454c8737046b)) (q (w 0x19e408f86bd002a 0x119c31585e500ee 0x3d434d840b010a 0x3cc04f873d01de) (w 0x12f203bc46d158a 0x150428385290a56 0x178441289130a7e 0x1cec168838f0bbe))) (q (q (w 0xab4207828303f2 0x1d2c33c837d0d7a 0x49c23981230e9e 0x1dc3a0856b0ade) (w 0x27c00b873d0d36 0x3cc3a186ff0e72 0x11b456280ef01ea 0x2b8203bca990e6e)) (q (w 0x742042c4190506 0xaa416542d19096 0x7ac2bd43d184f6 0x114417b445983ce) (w 0x2ec21c445188a6 0xa8411c82a288db 0x164605c82a0897b 0x147a52cc5690e95))))) (q (q (q (q (w 0x7821efc3df07ae 0x24434d4a99808e 0x2b1610581de954b 0xf7a56cc1a30541) (w 0x1dc36f4add88fa 0x2bd646f883895c3 0x264a583c01903c5 0x6a40f1499387ba)) (q (w 0x24447d41a983c2 0x2c2610581e091f7 0x2c2e05a812301dd 0x24aa586c05706f9) (w 0x88414e492b9192 0x13941ac8340961f 0x127a589c4e91623 0x23d41b8480f901e))) (q (q (w 0x2c563a2815491eb 0x2a360f884b31519 0x211e2a088470941 0x276431185551085) (w 0x2a6a421c4b308c2 0xbda4eccac308fa 0x11f456e8a41065e 0x88429785209537)) (q (w 0x2c5e0b481dc95bb 0x2c660ef801103b9 0x8b611685cb0435 0x1d6c2e5c2230fad) (w 0x2c7615282cc9637 0x2c7e189804906f9 0x2c8617b83dd0865 0x141a591c39f06ed)))) (q (q (q (w 0x18d424f4b2589d6 0x2c9e00a83fc8c6b 0x12bc25881571099 0x171c0e94b29894e) (w 0xc9c4d28b208b8f 0xafa590c3ff07f6 0x2cb60df8b2b8472 0x2bfa45ec8bd059d)) (q (w 0x2bfe21c843507b2 0x8ec1124b2f864a 0xdf2598c5250a3e 0x2cce4df89239246) (w 0x149244ac89506f9 0x8ec2924b358786 0x24d259bc3c30a3e 0x8942924b39835e))) (q (q (w 0x98259dc3c3166e 0xa7c3ab4b3d82e6 0x9bc45e4b3f854a 0x2d0608d86a6917b) (w 0x1d025a1c09f01e1 0xf5c1fe496392c6 0x1a1a5a2c3131356 0x7c40f787d5074e)) (q (w 0x2aa60298aa8968f 0x89a5a4c0531235 0x2d2e15082a3055e 0x1a66274869909c5) (w 0xb7a5a6c311095d 0x2cbc1bd42918522 0xc2c17b4b2f86fe 0x144628884e6969f))))))) (q (q (q (q (q (q (w 0xc025a8c5b90af5 0x22f22d6c2e10b5a 0xee43ee4b5383e2 0x21121dcc48d091e) (w 0x2254505484583e2 0x73a44ac311131e 0xca41fe498f9096 0x22dc1254b55865e)) (q (w 0x198421a4b578bb6 0x7160e284fc96b3 0x2d6e0088013095d 0x12ba5aec2a51279) (w 0x2740794b5f802e 0x2d8e5658a9c96c3 0x9824b0c19912c1 0xf641e34b65813a))) (q (q (w 0x2d9e0af87d0878f 0x98a4b7c30912dd 0x2dae0f18b698536 0xd66272835909d1) (w 0x2db601d80430ce9 0x2db437380370d01 0x2dbe17f837296db 0x1d025b8c38f0a11)) (q (w 0x23d42334b6796ce 0x26c44d48f58716 0x2dd604d83ee96e7 0x1dcc37181070cf9) (w 0x264619e899096ef 0x118a5bcc0b501d9 0x23c4864b7b888a 0x13d627a84e496fb)))) (q (q (q (w 0xdc25bfc09b13dd 0x7c43b64b818716 0x13a421783409707 0xa825c2c29b06b2) (w 0x7161ac84e5038a 0x2e1e3b680430dc5 0x148428f8b850389 0x13ac42f8802970b)) (q (w 0xe2c27484e5066a 0x1a44103877e90bf 0x2e2e3f381549713 0x2e2a40dc2011035) (w 0x5525c6c20103f6 0x2ec1514b8f8ebe 0x2e4e0ce8b189723 0x5525cac6f102aa))) (q (q (w 0x1ddc0aa4b978de2 0x148450188849733 0x2e762b787729737 0x12ba5cfc8330a7d) (w 0xbfc3b74ba188fa 0x11f42544ba38ef2 0x2e9e11e829c974b 0x2ea60c6818903b9)) (q (w 0x6a25d5c3d90789 0xa825d6c1e3033e 0x2e9a5d7c19d12d2 0x6240ed4ba7846e) (w 0xe543d24bb1831a 0x106434a4bb3871a 0x10643534bb58db2 0x2d5426b4bb78f96))))) (q (q (q (q (w 0x2ee61ca8a0489af 0x2ee25ddc23704c5 0x444474bb98232 0x2ef64798370911f) (w 0x2efe04f805101e5 0x5c41314bc18176 0x2f160b881e29787 0x26a25e3c0bb0541)) (q (w 0x11143644bc99322 0x2f3617f873a9797 0xc25e7c2ff0e8d 0xd86032806d06c2) (w 0x3c2589c1a31625 0x68c2744bd1802a 0x12342478a4097a7 0x279620589e497ab))) (q (q (w 0x2f5e17682ef08b5 0x7825eccbcb0f79 0x59c54c4bdb82ea 0x2f7e0ce8b9717bb) (w 0x2f7e5ef804703bd 0x59c5f0c04703b5 0x2d5c1644be38406 0xeac1d782f697cb)) (q (w 0x3c00a81e08757 0x5240a78b9497cf 0xe2c2324b958386 0x2fae259850497d3) (w 0x23541b74bed83e2 0x9bc34b48d587da 0x46c34b4bef8dbe 0x2fce05c843297e3)))) (q (q (q (w 0x15440ca832f09b1 0x1adc08786968aa3 0x2fde26784a897eb 0x29f25fcc19504c1) (w 0xd061a082f30ca2 0x2fee23e83150de2 0x147c29889050449 0x2fec19e82f70782)) (q (w 0x2fee23e86f1061e 0x2ff619e89d105ed 0xc3c1a0847d0de2 0x11f43788bfb0536) (w 0xcf41e24341862a 0x280c18b830f05ee 0x11f437883410a4a 0x2fee45381d28683))) (q (q (w 0x29040a484f509b1 0xf0428f85310c22 0xd6418782f709ca 0x1bac23e86f10682) (w 0x2fe65fc84a88683 0x2ffe23e83c514f9 0x143c11081e10349 0x2b0c0de89d90c22)) (q (w 0x280c1798b5b09d2 0x29042528bff08fa 0xd0423e86f1062e 0x147c2988610894b) (w 0x17aa287c2f30782 0xfb42fe8405081a 0x192c47988c9159e 0x1a433a838f0a06)))))) (q (q (q (q (q (w 0x136453e8191076e 0x2b341b3835f0dee 0x3428782f70692 0x1ba452084b116b6) (w 0xbe437786e50de2 0x13ac37d83150dce 0xd042748ac3037a 0xc3c18b84a508fa)) (q (w 0x2e5c2678a3e8683 0xd0423e8ac3037a 0xd2419e86ea8693 0x14b437882f706b2) (w 0xc3c23e83410a5e 0x11f456e86e08693 0x10362a68260880b 0x11f45208521044a))) (q (q (w 0x12940d08b84894b 0x133c2638405172e 0xd2400c80171482 0xd061a0831508fa) (w 0xbda1a4c5690389 0x2762202c4f30992 0x101620284d905da 0x2b74252c1750349)) (q (w 0x148411084a489e7 0x12942988404894b 0x6f426f8b9709e6 0x11f4257818b0de2) (w 0x1baa0dec341105a 0x2b0c0d2829f085e 0x14c453e8245037a 0x13cc252823b0de2)))) (q (q (q (w 0x11f41a084af029e 0xd0423e84af02ea 0x2c9c1ed83c4880b 0x13342a482f7067a) (w 0x19242908a030a6a 0x6840de8ac30de2 0x12bc0c58405172e 0x6f61a0882d08fa)) (q (w 0x14921edc649095d 0x2e5c0d083db037a 0x11f4257818b080a 0x8920dec341105a) (w 0x10160a78173172a 0xf6e23e834107b5 0x66c135827516a1 0x73c0e9824b0046))) (q (q (w 0x141432a858b0bae 0x2d6c034867503e6 0x1b741ed82230dbe 0x14d42908219080a) (w 0x1364177832d0662 0x12c437786db0df6 0x20b4257818b02ae 0x53c37b84eb0682)) (q (w 0x13f40e381c30356 0x11f40de84e506b2 0x147c1e086ea87b7 0x20b426682f70a5a) (w 0x11f40de83590682 0x20b428683db0de2 0x11f40de84e50682 0xd0619f837a837b))))) (q (q (q (q (w 0xf6e1d2804f06f5 0x10163b4840f0d39 0x21a2252c32d09b1 0x102c3ec44f38812) (w 0x1eb2287c4f30d6a 0x143c3dd852f90a2 0x1a8c20587968a93 0x19261c088868c23)) (q (w 0x1b763e9840b0d5d 0x1a5a428c1bd0df1 0x62c0f048698126 0x3dc57d4a3f8322) (w 0x10ec2198bd89587 0x11842ad850695f7 0x2d4647986210c96 0x18025c2c55b08c1))) (q (q (w 0x2e5619b819b0b7a 0x18ac2c581d10052 0x141c27684ef170a 0x16f40a2819a970b) (w 0xcdc2fe86010bd6 0x2b9423080290882 0x194c2c5889f03a2 0xb8c17d8b850caa)) (q (w 0xe2c5a8837106e6 0x19d408e86ec828b 0x68c1d642fb90f2 0x194e1ad80da875b) (w 0x21e610682111629 0x1cf2572c0430e75 0x107c4c94aa5954a 0x264e2478a76883f)))) (q (q (q (w 0x14ba53bc2fb16ed 0x28c5e144f389e6 0x29f646b8a7c8a5f 0x2b8a579c40b15e5) (w 0x3c55c4ae3822a 0x2aae2448aaa96a3 0x195a396c4890e59 0x46c0424657890e)) (q (w 0x2cce02b8b32810b 0xbfc1c6803b06e5 0x280c29a852096ef 0x2f0e047869c970b) (w 0xcfc1ed4bff8e6a 0x300621d843287b7 0x1b12601c33f165d 0x552602c673071a))) (q (q (w 0x1282603c289050a 0x12445234c0985fe 0x303617f88d49817 0x1b02607c00f04c1) (w 0x2b6c26c4c11821e 0x15cc3764c138952 0x6960d284e4982b 0x25ba261cad70985)) (q (w 0x5c45b2496f80a6 0x1a1c1c7879a95af 0x21fe025887e982f 0x1a5a60cc0550af1) (w 0xd6427e4c1b8232 0x1fa40aa4c1d89ca 0x2c964898b24983f 0x1502610c1a31631)))))))) (q (q (q (q (q (q (q (w 0xabc0aa48339066 0x69c4884c238562 0x88c5cd4911829e 0x309e2078696984b) (w 0x301a614c4531351 0x12340aa4c07891a 0x30b610e81549857 0x30be348838f0f4d)) (q (w 0x14f2573cae70e79 0xb7458c4c318966 0x30d61e1851e9867 0x30de05880af0b01) (w 0x30b261cc0b90869 0x30ee15182a1056e 0x14e261ec04703c5 0x30b412f4c3f94ce))) (q (q (w 0x266a620c01502d6 0x266e1fd83ff064e 0x303a621c2ff07e5 0x6fc0ee4c0f8022) (w 0x30740e184e4988b 0x31260b9825c988f 0x30b2600c3b71801 0x312e12f826102da)) (q (w 0x2c5a626c4b3093d 0xbfc3734c4f8402 0x314e19f8a5698a3 0x6f437a4c558702) (w 0x68c62741bd8df2 0x103c049884c98af 0x2ea4615484d84ee 0xa346154ba9974e)))) (q (q (q (w 0x5c6254c59850e 0x5b425484af032a 0x312e355815482db 0xb2262dc7df02a9) (w 0x2e12425c1d11096 0x317614582891856 0x1cea62fc79f02a9 0x127a630c7a102be)) (q (w 0xec3d34c63902e 0x26c04786a498cb 0x254e0af895298cf 0x44e089810f0ce1) (w 0x1a7437080910ead 0x2a966338aa498d3 0x31ae0af808f0d59 0x31b607f81030d0d))) (q (q (w 0x552637c7cf02a9 0x9dc35747dd8fba 0x31ce0af890e98e3 0x229e0e888a706e1) (w 0x31d63a7815f0fdd 0x1ff2590c3c31641 0x1ff2197c329065e 0x2b5263bc3250656)) (q (w 0x10cc4c5832f0c1e 0x10c41f4c798786 0x10c1ba4c7b97d2 0x93a63fc2ff18fb) (w 0x26c4684c818136 0x26b412548d18c2e 0x2ebc0c38c6e935b 0xa8411c81df03c6))))) (q (q (q (q (w 0x203c1644c838546 0x127c29389c0901f 0x22a44c6853d1102 0x86444049c1904a) (w 0x193e3278b70990b 0x2842643c3c30f59 0x2432644cc250a8e 0x1f543b981f10202)) (q (w 0x1dca645c5690ada 0x290c08087d50ae2 0x322c3ec854911f6 0x1c943cd804305fe) (w 0x1bb4354886112aa 0x3c00a80170f5a 0x99404480a3013a 0x1f4c02d8c8908ee))) (q (q (w 0x290e3ad87d70f7a 0x3174645c1a110d5 0x2a4a646c2d3050a 0xf0c07d87ad0a92) (w 0x148c36586ed076e 0x2b405c80bb0d52 0x5ac149892f0482 0x32343b98a4304c6)) (q (w 0x1f4c58d87bd00b6 0x245a521c75b0fae 0x68414e82a3085e 0x290c2a38c590a46) (w 0x1d6c58d805b1912 0x245e3e987d70f7a 0x27c4521c8110c2d 0x2ec36586ed01f6)))) (q (q (q (w 0x1e6a58dc0ad0172 0xdea647c0431806 0x1a1c19f8049168e 0x31145d44c9183de) (w 0xbec0f28b72988b 0x14415281dd0dda 0xa840198011008e 0x290c1664b739906)) (q (w 0x1bb40f282ad01f6 0x2e405d8b190d96 0x21825b9cb73015a 0x320e1e18b511332) (w 0x2dce0d18b730f5a 0x10c04489ab0f35 0x176c2cf80e501c6 0x1bb415680fb0596))) (q (q (w 0x2b405c80bb0d96 0x136c0f285189927 0x15d40218101121a 0x1e6c35486ed14fa) (w 0x27c40283dd1546 0x10cc4d2833f0112 0x324c4c58b2118f2 0x1f3c1e18ad512c6)) (q (w 0x1d043b98b730e4a 0x17d4163824e9927 0x162c2d385d703a6 0x26c0218c7f0c16) (w 0x3c07642c782be 0xfc264ac0ef18ff 0x17542b48a4f0a1e 0x9bc5a9824f0faa)))))) (q (q (q (q (q (w 0x234a287c0890d52 0xdd4343860b03de 0x143c0798033008a 0xb1c3768c9501ea) (w 0xcd419f879b05fe 0x2dcc392815f0872 0x324c3d687410ee6 0x1ef43eb87d3122e)) (q (w 0x7c416642c78eb6 0x167c3ea85db11a7 0x3ec04d80e30ad2 0x1b2c376866b055a) (w 0x2b405c80bb1636 0x323a58dc7730e82 0x1e6a647c7cf0066 0x168464888c31886))) (q (q (w 0xedc0af80e7121e 0x2c6c647809b058e 0x2dcc3928c930f5a 0x1f5c48b87410ee6) (w 0xb1e3de87d30eb6 0xb1c64bc1010d51 0x22f2163c7730dda 0x3d43548c998126)) (q (w 0x143c0794c9b992a 0x1a1c3cd804505fe 0x3d464d81ef1922 0x1eb458d82c7192a) (w 0x2dcc392815f1926 0x1f5c3de875b0ee6 0xb1e48b87410fa6 0x1c943ff815f1359)))) (q (q (q (w 0xa8410c81990346 0xb5c49d8125053e 0x1ef43ad80bb192a 0x15b448b87410fa6) (w 0x143e16385710faa 0x14ec53e8629190d 0xd442aa89d10c62 0x1424282847708f6)) (q (w 0x20944c6864b093e 0x323c0e985c1105e 0x1f5c3de87cd0f12 0x15c43ea84b30fa6) (w 0x1bb4163856d0fb2 0x245c3a0815f0a1e 0xa6c59a87ac935b 0x18c4272853b0c52))) (q (q (w 0x11ec1a884eb0aaa 0x127c284850508ee 0x20bc412898d0c96 0x1d6c3e687890b82) (w 0x12cc3e987d70f7a 0x15b43ec85710faa 0x11dc275864886a3 0x13a4273837b05f2)) (q (w 0x10c3cd833f12aa 0x73c0e981990066 0x1f4c3de89ad06a2 0x1f642b887d50966) (w 0x143c37682c70ada 0xd4648b874102be 0x23c13b88c11585 0x2b405c86cb0d52))))) (q (q (q (q (w 0x11dc0e246498fb2 0x21240ea849f0332 0x25424549ad8b86 0x2c6e29e824f0496) (w 0x26c3d680891335 0x14740748433134a 0x66c15181c5004e 0x18f42c581d50332)) (q (w 0x18cc2dc847b093e 0x2c6c13585830af6 0x26b432f85a30ba6 0x7a40f68649191e) (w 0x1f343e7815f06a2 0x1f5c3de875b0e1a 0x12cc48b87410fa6 0x15b43ec85710faa))) (q (q (w 0xd4628786ed058e 0x68c14e82d51631 0x88440d8b188a1f 0xd4439281a30a1e) (w 0x1f5c3ad87cf058e 0x40416542c78fa6 0x144c623435184de 0xb6c607450f89ca)) (q (w 0x192604e8c9501e6 0x27412f888f04c5 0x1c9662082608e1b 0x1e6a1b3c36709f9) (w 0x10c48747cd8086 0x7bc01b890c911f 0x25ec400877c922f 0x25ee0c682149003)))) (q (q (q (w 0x1ac033818f0429 0x1ab408086f2935b 0xa7412981dc9637 0x321e111852296e7) (w 0x259613789651089 0x1aa4d7c14f135d 0x782035c1c70386 0xdc0724c8f82ce)) (q (w 0x1edc5f6876e9923 0x29a25f6c56f0ae6 0x88c3ab4c939736 0x13ac27187b49937) (w 0x29a264ec33508ee 0x11dc64d85210a8e 0x66427487b48a8f 0x2a7264dc33508ee))) (q (q (w 0x1eac64fc7971436 0x141c1c0838b0f6a 0x57c0e7882f0c96 0x327464d85470e7a) (w 0x7c42b587ad08ee 0x15b43b785690f6e 0xe041c58c9e8a8f 0xcfc3cb4c9d8f6e)) (q (w 0x13ac40184e3193f 0x32742848507092e 0x229432587b50f56 0x7c40e785c5105e) (w 0x15b43d687b70ede 0x57c23b856b0ad2 0xdac18044978e7a 0x23642ae884a8603))))))) (q (q (q (q (q (q (w 0xdb43d685730ede 0xc6c18087970716 0x192c25085050a12 0x73c2e0882f131a) (w 0x1eec259873d02be 0x14ac10c884e8603 0x160c114826b170a 0x12cc18081ed03d2)) (q (w 0x1cf40af87090f5e 0x175c44043018f76 0x1522425c2190cc6 0x212c29f484f8ade) (w 0x160c114852b170a 0x213c3dc847b0c66 0x1ebc39e88d902be 0x1dbc3dd84770e12))) (q (q (w 0x88c649484b8ae2 0x324e3dc8757109f 0x11dc0f581e71096 0x1c2425c5710ede) (w 0x30843ab40718a56 0x328e21e85f09943 0x1c82652c283157d 0x7944258ca79942)) (q (w 0x1d5a425c7b70f6a 0x32a6650850f0346 0x93a655c7b508ee 0x176c10d88b700f6) (w 0x2cfa656c2c917ca 0x198c05c85d7190a 0x1564156853d0d8e 0x1cf431985cd195a)))) (q (q (q (w 0x324c23d87ab0eae 0x5040ad84bb0502 0x15c43b787bb08ee 0x32ac390884b0f6e) (w 0x8641148b848283 0x2a0a140cbe5195a 0x173414084bb8552 0x1cf446c863302be)) (q (w 0x1ebc64987b908f6 0x15c43b784770e12 0x32ac390884b0f6e 0x13b42f441418282) (w 0x142428285290642 0x178441289130a7a 0xb22294c2c90bbe 0x2c62413c541104e))) (q (q (w 0xb22287c1a30a1e 0x2d464a484b927e 0x14a629488269507 0x1ebc3c28c9311b2) (w 0x12cc16087bb08ee 0x14f2413c7bb0282 0x15642ae88899112 0x1eec0a084b317cb)) (q (w 0x209e3dd893f104e 0x32160f281f1194d 0x209e0a087b5104e 0x17a24a3c391128d) (w 0x17a62a08411082a 0x192c01188f31701 0x6ac3cb85030336 0x139460e833f09d6))))) (q (q (q (q (w 0xc040cc8c9b09d2 0x16f465487211926 0x18c43198c9d0bde 0x1eb43dc847b0f56) (w 0x11dc413876f0ae6 0x50425984ff0f6a 0x28443dc41418f76 0x152441d43018a4e)) (q (w 0x1b1a2f7c5730f76 0x42408a86e91506 0x209e3ab82cf01ea 0x73c541c0230335) (w 0x141c24c81d309de 0x32743d544998a12 0x11ec31985bd0932 0x244c3ab850f0e42))) (q (q (w 0x11dc2ed85e1105e 0x15a43db856b0f5a 0x307224cc7b50282 0x9b40cc85830356) (w 0x16c39e849704ce 0x1ee42a3847b0c66 0x209c13287090f5e 0x12643ab850f0e42)) (q (w 0x15ac3d6856d0ede 0x11dc3da81410ad2 0x7c46548720892f 0x15b43b787b7092e) (w 0x50423b87b50ad2 0x110421e85f28283 0x6ac0cc8c1c887b 0x5b446c853c8357)))) (q (q (q (w 0x55c2548c130962 0x13940cc81a1039e 0x5043d984770f62 0x20bc2b7856b0f76) (w 0x5b62ef88250bb6 0x12a415584b10a51 0x92c0ac815700e2 0x148439e88d90432)) (q (w 0x1e1429387b90602 0x5043d987090f5e 0x1c842b587bb0582 0x11dc3da87570a1e) (w 0x20b224bc56f0f6e 0x14a625484998032 0x13ac28287b90962 0x22dc489849702da))) (q (q (w 0x5043d985db0bc2 0x1d5c28787210582 0x15bc3db84770f6a 0x15ac49f87ba82db) (w 0x73c54181d28a8f 0x22a424b853c927f 0x55c49f85c1104a 0x160c0bc84bf1826)) (q (w 0x151c16482a90556 0x1d5c287872102da 0x1ecc23b87090f5e 0x11e431985bd0f6a) (w 0x1eec2b787b70282 0x1054516416d8ad6 0x12fe2208ca2892f 0x14142a3c4b11481)))))) (q (q (q (q (w 0x16ba541c555145b 0x24fc0d0815717ee 0x11dc27584ef09ca 0x18cc2de87b50f66) (w 0x15a43db814108f2 0x141c1c984be9937 0x1edc5418c9b0ace 0x1ebc3c2856915ba)) (q (w 0x11e431887b308ee 0x19a42ed882f0282 0x1c842f089130bba 0x55c56d4a838f72) (w 0x23641e08cad05ee 0x14ac180851f0e7a 0x1ecc23b87b10a4e 0x1eec3dc82c10282))) (q (q (w 0x10540ac84c08603 0x236429f853d0502 0x2b34180884f0e7a 0x2a0c3dd857509fe) (w 0x32ac39087b90f56 0x17343da82c108ee 0x11e42d8863f0c66 0x1d5c0b687ad0282)) (q (w 0x1cf2140c5df104a 0x1eac0ac80b91602 0x1b1c2c1893f0f72 0xaa415682ab0e42) (w 0x20bc14082a51952 0x11dc38487af0bb6 0x11e431985bd0f6a 0x1a92140c7570282)))) (w 0xaa4155858304fe 0x1c243d78827059a 0x5b43d682811262 0x5b60a084790c66))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231652362),(18,1425454),(45,133603213639863),(53,8744693534779314937998),(56,36574323031870172085682210),(59,12215115830),(62,16926990841650492131713038),(66,4464548965583463874585),(102,29319698112943135964528654),(137,79171347030045),(152,932332544577454225),(160,117654657196118),(162,279803768576640410459081924622),(163,14905419600110310195234),(176,1324114368627277863),(177,1324114369164148775),(182,963824751854755888),(205,163830185680906),(210,8707921672960638042284),(212,1053944579131490446),(213,1080993118352154667),(222,15503441950),(226,8855495625550381531290),(269,168228769128466),(278,222109200965650),(282,1441187618107949085),(328,614076597093140548022477062304),(355,15033229408),(360,1445681871819456526),(372,73148867582310617599099087),(373,1121529913046376658),(381,1008893187613794337),(385,1468229559387750471),(386,8966104026902922125513),(407,1094502817254269129),(411,181424519471114),(413,1058459725644046478),(416,1058466322915647630),(420,9187537018877153460378),(424,11806208974138932191257),(428,129207784546474),(432,53199082463666751791022216),(435,131957301543053),(452,13208413754460270772294),(460,1026942225236975816),(461,1026937277300465809),(468,1085492869623087313),(469,1026944424327389329),(470,1103511113872875695),(476,125908511481958),(477,185823102918674),(483,133055739773139),(488,1441218405574549536),(493,8670983144970063831185),(495,133605831155925),(514,136351924822103),(518,1121524412602171542),(527,8412728729038447386839),(542,15052993577442286829634),(552,1026944424931295389),(555,123160135155868),(556,117269494144196338226946082),(566,986403780672577695),(572,23757373539),(573,2900067),(575,15705358563),(576,16242229475),(577,16242262243),(578,136355885326525),(581,526949196901974034),(587,12987052816778052313120),(588,1094503917638443175),(594,1117024664621293736),(602,13577348635934461657136),(605,15089887047995372142626),(606,102816485294234),(607,14942313113000029519938),(608,13282160193960348811304),(609,2434149150677748454006948261855266),(610,13282196226605859799080),(616,1058466323519676623),(617,1117024664621465768),(618,1080992019110232232),(619,9150634525731381903510),(620,1117024664621220008),(632,277331515718236839119298248748),(633,123159664599129),(634,1085496717980573866),(636,131957302051020),(637,131957302050988),(638,131957301805228),(647,129207784399023),(648,1085496716839960746),(660,1094503917638443234),(663,118209782366383),(665,136355885498548),(666,136355885252788),(668,1094477526137757862),(675,15503999081),(676,136354475982937),(680,131957033476281),(699,1751936541212688394),(700,114363102060686),(701,14315123789751604543522),(702,30225064181457168097361938),(703,1823994135250616330),(704,1842008533760098314),(705,15089887040847405711394),(706,4340945734233459909459250740641806),(707,3023169),(708,3514655),(709,3547439),(710,750248187656341085507639566350),(711,3481873),(712,986391685037899933),(713,3449113),(714,3514649),(715,3547417),(717,3350811),(718,15237519564973598654534),(719,3383583),(722,2810177),(723,3547423),(724,2271889873848535090615370251567138),(725,14647165183078376472610),(726,30226318708691662164000839),(727,963869287847886934),(728,3187043),(729,133606032556210),(730,3186983),(732,3186987),(734,3350827),(735,10551974489564368805902),(737,3481903),(739,34155991687194967395319822),(741,1008909133150576736),(742,3350835),(743,2892087),(744,2548015),(747,3547447),(748,3579064710499651502097),(754,3547457),(755,3252551),(756,7626485623898296246135487048728632),(757,14647165200672710262850),(758,3285347),(759,931005870839497795788002353238),(760,14942313105852063088706),(761,15052993570294320398402),(762,10551929453568162258958),(763,3318091),(764,2908499),(765,74962256293719262833090758),(767,3579060201952221806617),(769,1094498417932353582),(771,8670983144970466771151),(772,869297544366366874),(774,3187027),(775,1026942225639629000),(776,963883576465236046),(778,34156139337730741036646417),(779,10551929453568162258970),(781,133604757094517),(783,1544791853705740358),(787,36574286084320138514137113),(788,122408203798455938494070850),(790,3309667),(791,100617260548239),(794,1661885444017373222),(795,1026942225773822109),(796,10551893412126692425745),(800,1058466873409659034),(803,87971601760401),(804,106115154305178),(807,279805883864684250897179738129),(808,1040451374918820039),(809,66498484158208914712928410),(811,2454431560583041301546289728946210),(813,134704604553426),(814,1053945129088696474),(816,1080993118353596618),(818,532377691032703401500782886926),(819,34156139261156903793066016),(820,3416445),(821,9150593972441799458873),(822,6774572421017909044438524787998786),(823,1504311682318065678),(827,1085492868750647503),(844,1058470170803519662),(878,128657893564503),(894,118761685909711),(902,106115154460831),(908,114363102470286),(909,1094503916765896911),(911,1612483287136919622),(914,8412557571909225906326),(915,12618009843415447429145),(916,1117024664621359281),(917,12987052816778589241376),(918,299616854756740847033538379810),(919,113808983597127),(921,111611974123661),(998,8265069139324829949967),(1006,1035926881885814886),(1022,1094495120471548102),(1023,8264925050529462878257),(1024,8855301942176215605295),(1025,12322934001327489499206),(1026,125359158403281),(1027,113813011112078),(1028,911181903773496907051444265040),(1029,11142049619144025038865),(1030,3383655),(1031,257522661627068779292225044518),(1032,2629919),(1033,1445673074652561430),(1034,614091710584585833374241325254),(1035,2941231),(1036,9150621011627119288416),(1037,1026926829993599151),(1038,127558852665527),(1039,2941215),(1040,1292568830941724704),(1041,102266998014131),(1042,3449209),(1043,96721961212530328882053168),(1044,1697919189174255696),(1045,1117015867454554321),(1046,1094503917638443206),(1047,3383599),(1048,869297544366383261),(1049,36573843403009611417452576),(1050,36573843403007411857326112),(1051,36574286124865180886564896),(1052,12986944725439260139551),(1053,13872496542763753201752),(1054,2892063),(1055,1589788262728384526),(1056,100949475365906288218857546),(1057,36574175471427285001371728),(1058,96718234826095207838384153),(1059,36573843430029008950460454),(1060,3481959),(1061,96721961320616719938977840),(1062,4464580488031405129753),(1063,1117026313418793143),(1064,129208119705630),(1065,1058466873409683663),(1066,74962256293719262832951494),(1067,1094495670428688586),(1068,8375664079363223412878),(1069,1026940026280878283),(1070,8412692695292820635790),(1071,581900129045338900901715820592),(1072,1058448728514674830),(1073,1058459724436398255),(1074,11142297321521979711530),(1075,34156139261147557071765518),(1076,711616573571579927),(1077,1094478076094898346),(1078,11806425149669892284448),(1079,2482463),(1080,74961998039302230899302598),(1081,1058439931279818782),(1082,864744459064320017),(1083,1040440377856114857),(1084,7121262966551994310710),(1085,127558852591791),(1086,1013423728900579470),(1087,1013406134097330321),(1088,11437526296992653131814),(1089,1094498968695120022),(1090,136355885252793),(1091,34156139369264188121284678),(1092,36574286196933771651383344),(1093,36574175493949131160223792),(1094,1364608281359892494),(1095,23878056036510077672480790),(1096,1013416029701980302),(1097,111610899841052),(1098,8523422700980246069390),(1099,1044962122311065775),(1100,1445673074652528654),(1101,19647258394216945615552526),(1102,932341340871843994),(1103,3514721),(1104,2892097),(1105,3481935),(1106,3514703),(1107,24181431311148993462222862),(1108,3449143),(1109,1292586425543950368),(1110,2028448957264014187371642338213922),(1111,8412728729038447321295),(1112,1040449725382910154),(1113,1445681871819423758),(1114,1026944424327389391),(1115,3383607),(1116,36574286084320138514333728),(1117,2629943),(1118,19647073926779507122053142),(1119,2810167),(1120,1292563883072208918),(1121,3449175),(1122,2810143),(1123,26599578080260235488083990),(1124,3383639),(1125,3088727),(1126,2547999),(1127,1382641371768307722),(1128,26296165943667166837727258),(1129,11806425149670160719904),(1130,26599578134329822517215302),(1131,16309330130),(1132,9150548936445525671993),(1133,1040432131183337622),(1134,9150593984536427307062),(1135,2892119),(1136,14315123807345938333762),(1137,16309330098),(1138,29319845722916825407553568),(1139,986391133402873998),(1140,1058448728581857446),(1141,1062978718233223343),(1142,932341340804694166),(1143,1094504467595583658),(1144,12952993816),(1145,3383631),(1146,34155733468823776722681870),(1147,11437373169657520209951),(1148,2744607),(1149,26599578080260235488075790),(1150,1085494517078286505),(1151,2941271),(1152,103915862737067),(1153,1044962120432017583),(1154,100617327722526),(1155,123702105399360),(1156,118208171557006),(1157,128653329965117),(1158,19647110820264355939139598),(1159,14508844000472858901004302),(1160,8633945524040772264110),(1161,3481969),(1162,1540347076943732806),(1163,19647110815760756311769105),(1164,1080987070167130256),(1165,127007553347726),(1166,136351858475181),(1167,11806208971939372072977),(1168,120410080493651),(1169,8634058125027915120782),(1170,1053962723422486682),(1171,1035947773276839975),(1172,103366643761203),(1173,1544801199621603384),(1174,113812742193233),(1175,102816753819802),(1176,963823652343128097),(1177,1400645325454360590),(1178,247607957051759260403119570954),(1179,13872496542762679066649),(1180,1400686012351053880),(1181,1117015859333111863),(1182,19647258394225192691040270),(1183,11143175519600959127590),(1184,1008927826727501980),(1185,1441255788969918496),(1186,136343804387383),(1187,1657386792259428429),(1188,990912328639144095),(1189,1121523315976560841),(1190,1062978719844098255),(1191,13208332681418425950255),(1192,113810192195734),(1193,31435871654542306642878486),(1194,1058466322848465038),(1195,299601136617913825975664427040),(1196,931000429492393648415188647990),(1197,1508768004556062768),(1198,1058448728581857422),(1199,7084261359569871495198),(1200,1360181105307025455),(1201,1008906378532102201),(1202,279794095952431733781381193750),(1203,19647258430258388293386262),(1204,103915594293390),(1205,96218677321870),(1206,1094495670428672202),(1207,132505044328607),(1208,1080959577744744497),(1209,1008859098928046103),(1210,1058466323049865370),(1211,1693481561116835896),(1212,29319661219450040407744537),(1213,8855301948225745174700),(1214,113813011087519),(1215,1013423728900710542),(1216,9150449786876590481433),(1217,91819892490382),(1218,113810661957786),(1219,114363102445735),(1220,8080624275417260540046),(1221,1094495120404332698),(1222,3449191),(1223,1445681871819456550),(1224,1058469622188712090),(1225,1080992019110232231),(1226,1058469622188753101),(1227,118211594215574),(1228,14430126247),(1229,8412710711340798935190),(1230,936862535503962271),(1231,864778549226750016),(1232,118761685573782),(1233,118211594494102),(1234,120410617782426),(1235,8855301946026721869968),(1236,1026944424662982860),(1237,118211594543254),(1238,4868293345967603203088656224075916),(1239,136352328261805),(1240,63169953139549035506647062),(1241,1026944424931451080),(1242,1013431422864801942),(1243,13872496542762007986201),(1244,8855495625551522644155),(1245,136902083346496),(1246,1693488158186733624),(1247,932356186829086879),(1248,8539496118570289373311757392994342),(1249,1094477526070509718),(1250,1094477526070542490),(1251,869297544030929050),(1252,1035858154019414040),(1253,3023201),(1254,1094495120471548054),(1255,133605831188693),(1256,1094498968963555482),(1257,1058466322915647686),(1258,71032804631087402479902918),(1259,120410483581133),(1260,8966198612941531087050),(1261,12986944727638752886809),(1262,299615645461932312131952443417),(1263,6715398548333900587023),(1264,73450951463264434129682638),(1265,26599578134303431016529942),(1266,29319845718421472788291606),(1267,10551929440923711389721),(1268,1094498968359362743),(1269,127007620407462),(1270,8634067138824709456076),(1271,16926990841650492131688462),(1272,1441187618644819997),(1273,986391685037965471),(1274,1040450275608510671),(1275,123709488275666),(1276,34155733486843123370377230),(1277,1544788004408262688),(1278,29319698144468883111936022),(1279,1292586425275514912),(1280,29319698112917294823981070),(1281,133605831123122),(1282,299615645461932312132019552281),(1283,24181431311140196295327758),(1284,936845490254913676),(1285,1040449725517127830),(1286,133606435258599),(1287,936862535235395729),(1288,1099011914909311159),(1289,932347937874485393),(1290,986376289995956366),(1291,1589832797848731696),(1292,34155991763778151360233489),(1293,129206576603341),(1294,1589814654229102662),(1295,29319698112943136233275424),(1296,1292563883072307222),(1297,26599578134303431016497166),(1298,29319698112917294823981078),(1299,13577312604388730871887),(1300,26599578080272879938953242),(1301,1085494518957285542),(1302,13577844094016550699056),(1303,136355885252797),(1304,136901412257846),(1305,1657386792259280973),(1306,109412078534798),(1307,118211594469399),(1308,118211593429015),(1309,23879015370781403396653070),(1310,118761685901462),(1311,128104850071694),(1312,15571149026),(1313,11843201538727830872090),(1314,8634058125577939419334),(1315,8707921672962785788108),(1316,113813078065206),(1317,118761685852310),(1318,869282149324431502),(1319,3514711),(1320,30225064149931420949954570),(1321,3579064702804747878429),(1322,14497276114),(1323,13960339658),(1324,136901412388918),(1325,118211594543306),(1326,132506252337354),(1327,8670996659067816632520),(1328,109413756493990),(1329,13356171447),(1330,13577312604388260962352),(1331,101167352135847),(1332,12349530290),(1333,1058452027854921882),(1334,127558852821159),(1335,824256049930616982),(1336,29319845722928921511723030),(1337,869295345343209638),(1338,29319845686895725909377038),(1339,1008911880251637793),(1340,136904701657257),(1341,127008761307302),(1342,1117026313418997970),(1343,1058448728716075162),(1344,36573843362462369485094944),(1346,1094503917571096746),(1347,109412145684622),(1348,1914091971287842864),(1349,1117024664621220025),(1350,299615645461891771489036132384),(1351,34155069322960886986653713),(1352,103371275130779929384542230),(1353,26599578134303431016529945),(1354,127008023134358),(1355,1950162546862784544),(1356,96768768655505),(1357,8966176092744169758924),(1358,8855495625552529318092),(1359,118761685827607),(1360,869290946491195534),(1361,1121521666105204940),(1362,117659958239255),(1363,132503365484598),(1364,113811735707807),(1365,279807395206457740615961870370),(1366,87971601793047),(1367,120960977551387),(1368,120960976511003),(1369,120960976576587),(1370,34155991687204313848217632),(1371,66498742345067554189582476),(1372,118211594076303),(1373,931039717331005828323848421448),(1374,136354476007629),(1375,11806353092076122865689),(1376,74962366992199753001500882),(1377,10551785325185745502233),(1378,1085463728873414798),(1379,12619095211475735314502),(1380,127008090284182),(1381,8670987640872774353070),(1382,1085496717980950733),(1383,12323911273100780077126),(1384,127008023134391),(1385,1117015867454554311),(1386,133605361385687),(1387,101167352111263),(1388,1058449279075868826),(1389,127008761258150),(1390,1121529913046163637),(1391,133053592027315),(1392,12214255646),(1393,436897546729029661),(1394,7600878243190485016591),(1395,1117010367546597430),(1396,127008761258167),(1397,9150404751430072582169),(1398,8929070911221921120426),(1399,1089973926376063130),(1400,29319845686869884500394006),(1401,3579060207452397232153),(1402,12654903332112488210463),(1403,195614173317910347790000766993),(1404,136901411995702),(1405,1008921775722152029),(1406,130306826453197),(1407,8412701700842472407194),(1408,1094478076094898330),(1409,1026938926433222798),(1410,100957481297870273901068358),(1411,109413152407694),(1412,1085463728604979342),(1413,1013412731167154318),(1414,936862535235526815),(1415,1094478076094881962),(1416,8670987648019868508330),(1417,8670987648019868377263),(1418,819754099772031030),(1419,1040428282691272873),(1420,11812593834),(1421,1035914782559445025),(1422,1441255788969852960),(1423,118211460325521),(1424,8966144560948835467414),(1425,1085481323207401670),(1426,1914160141344309296),(1427,118761685827751),(1428,571996609764109550677930729494),(1429,864795044317855900),(1430,864795044317896860),(1431,8412701699742960402574),(1432,1094498968359354550),(1433,8634058125027579388063),(1434,1094498968963571890),(1435,1094498968963571893),(1436,2028404386888390116774549011972106),(1437,8966135553749580988598),(1438,1040432681274695830),(1439,963868187127627837),(1440,119853277519905),(1441,118208238706830),(1442,118211795869846),(1443,67707557569739948162424879),(1444,127007553347743),(1445,8929093429220057890970),(1446,1040455773166624934),(1447,8523422700980582056135),(1448,14430126223),(1449,279794095952418218034696757270),(1450,128107534688406),(1451,1445686270402904102),(1452,8855495625552529277082),(1453,15503999119),(1454,57124143269719434202447886),(1455,127008760971415),(1456,100615985512590),(1457,594282251587799614863716073646),(1458,101167352037535),(1459,8486511180284925698087),(1460,6899906536318566621334),(1461,56524034363536096271450254),(1462,927828394320977935),(1463,12322888959833724805134),(1464,13577312602188029493265),(1465,56826413437437686773571754),(1466,12617969311018801094687),(1467,100949106403997718168330257),(1468,842261101920100502),(1469,1585320401054203933),(1470,160949132097932079029763121166),(1471,26296202859679909463449614),(1472,12322934001327489499150),(1473,7600923311624432263215),(1474,1117026313418735794),(1475,7600923336362504347663),(1476,1089968428347293712),(1477,133052987965608),(1478,1089977224776786095),(1479,102266662387880),(1480,986391134678106271),(1481,102816149790893),(1482,342314806319341578),(1483,810742502202261534),(1484,864790096045736000),(1485,1117026313418776754),(1486,132504036835392),(1487,36574286124867380446691360),(1488,1094503917571063974),(1489,8486466149785069477952),(1490,1094503917638443174),(1491,102816753819818),(1492,8375664084311025746090),(1493,121510666354899),(1494,837765749569536142),(1495,842269349196808334),(1496,833262149740863630),(1497,1080977166776803345),(1498,1116978476005138460),(1499,136354072371289),(1500,36574175471427282584936465),(1501,833266548525547670),(1502,1860030631871332366),(1503,118209245339802),(1504,986406528444915871),(1505,102258272624663),(1506,100617059385486),(1507,986391685037899935),(1508,71032804631087402815512730),(1509,119857237205085),(1510,7600878270131204579382),(1511,8486321976872633163830),(1512,91819959640206),(1513,1058470170803527855),(1514,1892581),(1515,121510666248348),(1516,123159933321309),(1517,127005405601934),(1518,96768768680081),(1519,56523923687580201645121566),(1520,792729753094504593),(1521,96218677321873),(1522,4464621029774303100976),(1523,11812593815),(1524,12987016787981905813536),(1525,13577348635934797389872),(1526,911191878887144663699973390383),(1527,819741997962567710),(1528,711622071800832030),(1529,990912328639144093),(1530,711654509541335070),(1531,1121523315976249510),(1532,8523413676186255278230),(1533,1508732266602610702),(1534,601709891897330404602477609114),(1535,102266795450391),(1536,120406858768467),(1537,8670996655768945770638),(1538,7600761199081552486428),(1539,1022423230701822124),(1540,13208337187767973437478),(1541,8671001163217602461900),(1542,31133086873891927057096778),(1543,12349530255),(1544,7084252339176946802713),(1545,9150666051479267508390),(1546,106113476067358),(1547,8265069165717538734161),(1548,114363102257303),(1549,711622069653323793),(1550,1080993118353195178),(1551,1116991675178483832),(1552,129205167063215),(1553,1026926830597660840),(1554,9150679559526753444023),(1555,711635267551420446),(1556,8412728729038313152669),(1557,124806650757288),(1558,8412557571359201657000),(1559,1089984369185923153),(1560,13872496542763753201720),(1561,106114617524385),(1562,1099011914909573335),(1563,15089733908563597959195),(1564,990912328102273181),(1565,68915671624569631903293594),(1566,96218677297297),(1567,1094477526137757874),(1568,8412557571909225906343),(1569,12618036865013211848726),(1570,68613513974664914764382374),(1571,1080993118353236138),(1572,1040432681274720431),(1573,98967590600728),(1574,13208413754460270772262),(1575,1040437628540108969),(1576,7600770183740147687454),(1577,129207314809039),(1578,129207314800721),(1579,8671010152272834715817),(1580,1121521114201645228),(1581,128654941454504),(1582,73449364818067722708861100),(1583,927840490828922958),(1584,8486430115490425069607),(1585,1364647868610920486),(1586,1089984362675576847),(1587,117651435413527),(1588,117660227715095),(1589,8485749997727039873047),(1590,1008885483583037465),(1591,1008905284121591904),(1592,128650981089335),(1593,255032272593907155633241767950),(1594,9150620988537844391975),(1595,1094495120404390089),(1596,8966167083895043580058),(1597,279803768724178316658479456278),(1598,12322780866295170981919),(1599,87971601793167),(1600,11437373169657520111647),(1601,8966176086146227331247),(1602,8670933547091925409841),(1603,1099011913835569335),(1604,1094498966815842487),(1605,8966176069101918019757),(1606,73450914380600910689001650),(1607,96768768680078),(1608,10551749296938616569873),(1609,1117016966764617814),(1610,10738720922),(1611,1008859097451470879),(1612,26296534901072137126412313),(1614,594282251587799618704959520849),(1615,8670956120623251374158),(1616,1058463571988832342),(1618,11806461196059701379097),(1619,1058463571988103214),(1620,1058470171608735830),(1621,117659489034326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546919,get4 s2546919 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546919 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1edc28781f10e41 0xc0665387b48503 0x22e429e84150981 0x79c22c807104f6) (w 0x1c243d7830103d6 0x50423c85b10c7e 0x13fc2ef882503ca 0x1eb449885690f76)) (q (w 0x1ed40b682810ade 0x1c82180c75708ee 0xc0465082a908b2 0x16c43da87090f5e) (w 0x5b40f2814108f2 0xf4422c8ca68603 0x15a43d687bb1262 0xc043ab82810ade))) (q (q (w 0x1ed423b87090f5e 0x7940a084790b62 0x5d453d416d82da 0xc0642587ba8503) (w 0x142e2f483910a15 0x18fe2548a3f1825 0x17a2425caa50dd1 0x160a285c50b09da)) (q (w 0x12ba135c27504d6 0x10c374427594c2 0x3cc0e8879714c3 0x6645ad8017062a) (w 0x5245c28c1d0536 0x1ecc2578c130296 0x143c390856d0282 0x5b43b7857108ee)))) (q (q (q (w 0x50c03d821a9507 0x55c49f824b049e 0x1ee4427873d1506 0x16f42b6882f116e) (w 0x50423c86330b9a 0x1d5c3da850f0e42 0x50e0b6876f08ee 0x192c32c85470a15)) (q (w 0x11dc3d787850286 0x15cc3d681410f66 0x15b43dd85710f6e 0x73a0a1c16d0ede) (w 0x1cf40ab826b0356 0x20bc3dc884f1506 0x15b43dd87090f5e 0x50423c86330286))) (q (q (w 0x1d5c3da850f0e42 0x5b43b7857108ee 0x1414277826a8a17 0x12a413a84b10e7a) (w 0x1ecc23b87090f5e 0x1eec2b887b70282 0x24fa13ac2650ada 0x29b20d5c1cf0356)) (q (w 0x9ac27785050962 0x9d43dc884f0e7a 0x50c319850b0c96 0x1c243d7875708f2) (w 0x1edc0a087b308ee 0x1dbc2b687bb0ae2 0x2c143cb414382da 0x197c4898315128e))))) (q (q (q (q (w 0x12a417c84b10a7a 0x8641258157095e 0x160c0388229170a 0x17dc39e81ed03d2) (w 0x18c4319884f0e42 0x1ed423c87b90a1e 0x11dc38487af0eae 0x15cc3d681410f66)) (q (w 0x15b43dd85710f6e 0x22dc0a1816d0ede 0x7a4135407191e6 0x213c31987210e7a) (w 0x1ed423c87b90a1e 0x1c243d780710eae 0x15c43db814108ee 0x5b43b7856d0f76))) (q (q (w 0x251c2f440718286 0x11dc3d787850a8e 0x15cc3d681410f66 0x15b43dd85710f6e) (w 0x1964325816d0ede 0x9f4352407180e2 0x32ac39081e90b06 0x1c243d784790c66)) (q (w 0x1eec2b887b70282 0x5fc0b6876f0ada 0x1ed2038c14300e2 0x4c51f41419952) (w 0x225c0b984af1826 0x1ee4644805a8287 0x2e43d5416d8eae 0x2fa464f42758692)))) (q (q (q (w 0x1eac275855b09c6 0xd2664e850684fb 0x178c489889f04fa 0x1eac49882cd0bc2) (w 0x9f62b587ad09fe 0x57c2d78a790f65 0x6843dc81cf15ba 0x1c8441782750332)) (q (w 0xd243d542758e7a 0x13fc13a864b0aba 0x1b1c3ab856b0f5a 0x9d63da827d055a) (w 0x150428483210e59 0x1ecc52084b10a7a 0x6640e7815f02b2 0x1c243c284eb09ca))) (q (q (w 0x177c412873d0e42 0x1eca13ec5e11226 0x9f45f685050a8e 0x9f639085e11226) (w 0x1eca1a4c0b90c81 0x11e625884b31482 0x20bc13e82c917ca 0x14f42b0850484fb)) (q (w 0x196416484790a17 0x15d413e85db0c96 0x5b413a87bb11b2 0x5043b784ff0f6a) (w 0x6fc5d4805a82db 0x68c3dc886b1632 0x9d639087b50eae 0x11143d583490d8d)))))) (q (q (q (q (q (w 0x156c232427d8876 0x227c2f089130a0e 0x13c1a044798bc6 0xe2c1ca87970d06) (w 0x2e4363404f8702 0xa9415682a10ac3 0x1eac0278479059a 0x16f60d187ad1262)) (q (w 0x173629e85550a09 0x177c2f088251226 0x1ecc2598be50592 0x1eec46c87b908fa) (w 0x1dbc3ab85bd0ad6 0x5b4390827502da 0x1241a042758f6a 0xe2c1ca87970d06))) (q (q (w 0x158459f45bd8702 0x16f423c4561855a 0x14e22f4c7ab1262 0x15540ab853d04ca) (w 0x1eec2598bed093e 0x244c2f487ad0ad6 0x1c42ef85e1104a 0x1ee423e87b30eae)) (q (w 0x17de132805a8bd3 0x88c2b085e90592 0x20343dc87ab0eae 0x11e458e8bc68bd3) (w 0xe2c02189310dd2 0x25542b587970f5a 0xbe40cc80330f76 0x128c0e781d30966)))) (q (q (q (w 0x11f43d9815f093e 0x1cf43dc87ab0eae 0x5b43b780710bd2 0x1ed413a880d105e) (w 0x1e5c18e8ace84eb 0x1194220827d087a 0x1ed43d7878508ce 0x25841bd431d8c02)) (q (w 0x17dc16745e989ce 0x1906024891a8bef 0x5b4352c47d0f71 0x1594232472d8f6a) (w 0x16f43d548978a0e 0x1eb449882cd112e 0x188418088978ad6 0x9d4325876f0bb6))) (q (q (w 0xc04162850a8603 0x225c3dd84b30cb2 0x9d42ed86210c96 0x2362162c7b30ede) (w 0xc063b782cf0bee 0x1cb42408897058a 0x176c0b6876f0eae 0x1ed413a864b0c42)) (q (w 0x9d60f28ca082db 0x1ed43b78c8502d9 0x1ed4352814082db 0xa7411085ae858b) (w 0x77416a820103f6 0x192c406849f02ae 0x1eac0d1804f0a12 0x11fc24084b30eae))))) (q (q (q (q (w 0x1c40a082c50f66 0x15b43dd85730f5a 0x13e3da827502da 0x1b20a0c4111555) (w 0x215409288710662 0x10c17c86e9094e 0x1ec45c088030066 0x15cc3d6856d09fe)) (q (w 0x138c1af8a5684eb 0x742162c33f153a 0x6642c580f314c2 0x2e1460e86550536) (w 0x5245ad80170a12 0x304c25784b10296 0x1c842b684ff0952 0x1e5c1c5847d009e))) (q (q (w 0xb560b685730f5a 0xec3748a4d0d05 0x229c5ad80150086 0x138c27283350332) (w 0x1eb41c5804f0e42 0xc0a2fbc16d0ae6 0x16ec18c885f0bce 0x6ac0c584d90332)) (q (w 0x19542c58a41039e 0x55c2fb84eb0a0e 0x13c39084ff05aa 0x11f42b68757092a) (w 0x15cc3d687970716 0x10c2c241ab82da 0x3d437484f318ce 0x240414d82df01e6)))) (q (q (q (w 0x2d6c00b8b85183a 0x52c0a4819505f2 0x1eec2548c13095e 0xe2c2b6884f0e7a) (w 0xb142b987ad0f2e 0x1d5c23e87ab09fe 0x13c390816d0f72 0xc640a0853a85ab)) (q (w 0x16bc42a88250452 0x9d40b780190c0a 0x138c27283350342 0x1e1427585010aaa) (w 0x15cc3d687090f62 0xb143cb856d0f76 0x1eac3ab87b908fa 0x7cc34181ed09fe))) (q (q (w 0x23cc19a82748283 0x289c176864b13b2 0x1264258818b09b2 0x7cc34182d50282) (w 0x11f416287970356 0x15b427f87b90f56 0x1c840b685730f5a 0x10542d64141809e)) (q (w 0xcd45c042758822 0x105413585f285ab 0x1554421853d0822 0x142428181e90ab6) (w 0x20343258659128e 0x1cf464e815f093e 0x1ebc3c28c930f56 0x1eb427f80710e12))))))) (q (q (q (q (q (q (w 0x12cc02787210ae6 0x5b42b687bb0f66 0x9d4406849c84d7 0x16f428488430c96) (w 0x12cc03887af06d6 0x156c27687ab0f66 0x99429c873c84eb 0x127c29e815702be)) (q (w 0x192c326880d104a 0x9d43cb838b0a12 0x1ecc25980710aaa 0x14e213ac7570902) (w 0x57c39e8223191a 0x9d4282430382ae 0x17ba13ac7b30966 0x140a18cc56d0aaa))) (q (q (w 0x192c32c83190b7a 0x1d5c181849f101a 0x12cc13584810f56 0x1eb403881410f66) (w 0x5b42b687bb0ae6 0x6aa0a0c04f0e42 0x79427f847d058a 0x1eac3dc87b50282)) (q (w 0xc0c31a82748357 0x6ac3d9826b0966 0x5040f287b90eae 0x15cc3d680710f6a) (w 0x1c840b6856d0f76 0x144452b404f809e 0x10bc53f4141867e 0x139c11083ad0a46)))) (q (q (q (w 0x81428981ff0b5e 0x1edc3d58b190346 0x5b63ab81a3009e 0xe042f441ab8f72) (w 0x50419f846509ba 0x227c2ed882f04fa 0x24c42b483010bc6 0x15c42b787ad0ede)) (q (w 0x2d82135c04f0f6e 0x57c374873d0176 0x7440e780330086 0x160418e42758332) (w 0x128c03d802306da 0x220412781cf03a6 0x1e1439e88d902be 0x15a43dd80710e12))) (q (q (w 0x1dbc49881ab0e42 0x1edc2b787ad0ae2 0x10c0724071809e 0xa8c05680bb0dd2) (w 0x1e5c13a80710446 0x203444f87ab04d6 0x167c41788b711e6 0x24c418085db0bc6)) (q (w 0x15a423e87b30eae 0x15c43b7856f0f5a 0x6ac390804f0f6e 0x6640a087aa84d7) (w 0x57c03881cf0f2e 0x1cf40d587210f66 0x203447988b7105e 0x209c2f1889f0bb6))))) (q (q (q (q (w 0x9ac3ab884f11b2 0x1eb42b8876f0ad2 0x1c602787b70ade 0x55c0e680331235) (w 0x29020a0c19914f6 0xe040a084e50a1a 0x6ac390827d08ca 0x227c2ed882f1262)) (q (w 0x213c46c88270bc6 0x1dbc2b4826b0eae 0x1edc2b787ad0ae2 0x28d20a0c071009e) (w 0x55c37484af0176 0x7440e780330086 0x143429441cd8332 0x1e5c3d581cd09ca))) (q (q (w 0x176c41780710282 0x1d5c42788d9104e 0x15bc3d6856904d6 0x13c3db85710ede) (w 0x1c63dc81ab0e42 0x6a20a0c38114ad 0x1c43da41ab80aa 0x303c0b881e080e3)) (q (w 0x5b60b687b4839b 0x1a0c1d38c530f55 0x1c40b6872103de 0x13c3db85710ede) (w 0x160c295856684d7 0xe0c20885f309e2 0x1774334846508c6 0x9d62f1889f092e)))) (q (q (q (w 0x160c13d85491171 0x125c13a8557087a 0x9ac3cb85e3113e 0x5b439081eb03ce) (w 0x15a43dd893100e2 0x15bc3d685710ede 0x1edc3c287af0e12 0x23620b6c7b5009e)) (q (w 0x5b4165826500b6 0x1eb43ab89310ad2 0x1edc2b8876f0ade 0xe9c629416d809e) (w 0x1ecc23e8a2a84d7 0x130213ac15702be 0x14f41c184110cae 0x19642328463092e))) (q (q (w 0x22042ea88b7113e 0x16bc135879704ea 0x884150873d0342 0x158405c82190446) (w 0x19142ac855f0f56 0x7bc0f586830b06 0x1e143da8ca10e42 0x15a43dd87090f5e)) (q (w 0x1eb43ab893103ca 0xaac15482a50ade 0xab436380710586 0x1edc2b8876f02da) (w 0x3252027c7b9009e 0x2972038c0b50242 0x5a45fb416d867e 0x9d61e0843284d7)))))) (q (q (q (q (q (w 0x2dc213dc3811339 0x280c1e2427d83f2 0xe5c4eb42a98a4a 0xc060ab88808587) (w 0x1312181c38b1409 0xc6624f84a3063e 0xc6204ac0950aed 0x21bc0e8431988f6)) (q (w 0x6dc0e184e6863b 0xdb65f38b3c8387 0x8e611c823d04b9 0x86a1d6c2710d79) (w 0x158c29f4415919e 0x176c24cc6590596 0x13162fa87368983 0x1ea2276c83f08cd))) (q (q (w 0x118c2328409071a 0xa8c0dc82be89e3 0x16640594501853e 0x21bc0ea4005800a) (w 0x1540f0450d81ce 0x2cc2cd86128a23 0xfca059c0810776 0x92289c2e105ca)) (q (w 0x55c0e5852983c2 0x10520e5c1e50066 0x2f6a20ac13d00fe 0x288430b453b80aa) (w 0xdc44d45618136 0x13de27b84e68acf 0x1b4a2c2c2ad0d89 0xbfc4a7459988fa)))) (q (q (q (w 0x16b625786d08b37 0x13da2dec1a31879 0x1540f144f78342 0x159e0f785668bbb) (w 0x13c423184090d25 0x1b64602872a89e3 0x1a3a278c4f1088a 0x179e5d986810716)) (q (w 0x1a7a2f4c4cf0959 0x24c4b345ef8816 0x7f40ef45f784de 0x2b9436f4635833a) (w 0x2514575869a8cab 0x25144c0869e8caf 0x1a0e38580048cd3 0x1a3e1f38aa510d1))) (q (q (w 0x244352c04301cd 0x80c0b281e08e13 0x1cb60b78ada8e43 0x83e107821302a9) (w 0x752109c8d70fcd 0x9c433c473d8b1a 0x2a242d147ad8d26 0x1ec60f88a648f5f)) (q (w 0x1ece3d889cb17d1 0x209e1c58a1717d1 0x21b242fc2ad0da9 0x17ca434cbe91142) (w 0x2202437c443087e 0x2dba438c1d50ba2 0x27c244bc15f17f6 0x20c24548cf9022))))) (q (q (q (q (w 0x1eac04d873e8107 0x157c2ab88b891b3 0xb2c436885e9263 0x258622286d6928f) (w 0x75206bc02d01ad 0x24cc1284817902e 0x26062ab853e9267 0x15024e5c15f1811)) (q (w 0x128a4ebc2710812 0x88414f4a1785fe 0x29364508be89457 0x1ea21d6c3ad0db1) (w 0x307a52ec73b04e2 0x22b2530cb1504e2 0x22b63df870b0f0e 0x10da532c21904a1))) (q (q (w 0x3f43604437876e 0x6de0db815494db 0x29e63aa80430dc1 0x219e0cc84eb10cd) (w 0x29ee358811b0ef9 0x2a0e08481030d3d 0x312a544c10917e1 0x41c0818671041a)) (q (w 0x40c07e86949557 0xe2c4ff4acf97ea 0xbfc3f64ae58e12 0x10c57288fb15d7) (w 0x2c5620c8768960b 0x19ca344c68902a9 0x44e08986950232 0x1a7258ec977094d)))) (q (q (q (w 0x1c2434e4b15962a 0x2cfe31585a70dc2 0x306a5b0c4450db1 0x40c3384b71820e) (w 0x1a125b8cb710cea 0x74a5d4c7990076 0x1f1c3428ba903e6 0x2f6e1298c129753)) (q (w 0x554625810f0d9d 0x1e945dc87a097cb 0x2fb635187a90d02 0x35406d83e5010d) (w 0xe2c2b8876481ab 0x1d521f2c4670eaa 0xb7a1f2c3e5167e 0x1d8a5f8c12b041a))) (q (q (w 0xf961f2838118a6 0x279a5fac33f0d31 0x18ac2d380911522 0x2a4623386211192) (w 0x1b825fbc5710ded 0xf9621d83e51522 0xf94548c1030dc1 0x2fee384875487cb)) (q (w 0x169c5fd8b3f0dcd 0x2cfe1f284630c56 0xfc417c89550ec5 0xcc23186211192) (w 0x18ac2d3809101ce 0x1b8459f83e508c6 0x2b943fb43e59522 0x2a4620581030f4e)))))))) (q (q (q (q (q (q (q (w 0x2cfe3aa8ae50ec9 0xf9620583e50eb1 0x2c125fdc2ff11f5 0x213a582c40b0206) (w 0xac46454c0988fa 0x16c582828518be 0x1fc2582c5711812 0x40c58287a315ca)) (q (w 0x16a572c5710816 0x270a582c223191a 0x5dc48d8c1b801e 0xa7c0568a250702) (w 0x2e1423f8c2b0562 0x40c5728b051222 0x15b411180910816 0x2fea572c1c907ca))) (q (q (w 0x15c45484bfb8086 0x12346168a689523 0x4cc1c08640987b 0x2b405c82df144a) (w 0x30f41588a6b0386 0x2892099c33f08be 0x30ac53580ad0282 0xba42408133050a)) (q (w 0x2a442b887f3067e 0x24420583e70206 0x2b943e48ae507ca 0x40c2b88b3e8267) (w 0x5ac53943e58816 0x10e428e866094e7 0xe044e94ae5886a 0x2b42ff8a2505f2)))) (q (q (q (w 0x40c19f8a7315ca 0x1d8c2b880910816 0x1d9c3ac813307ca 0x4cc144805a87cb) (w 0x303c4aa43e587ca 0x1fcc1748481062a 0x1f2414483e70ae2 0x4ce09983e51522)) (q (w 0x2b0444182591669 0xf0c46b847d1826 0xf964cb826085d3 0xf7c53e45ff8146) (w 0x265e32d88849107 0x2db42f3866517d9 0x18dc1f080df0056 0xffc05e830d0852))) (q (q (w 0x30ac12a89cd1642 0x117c4cb851f0a46 0xae1e188d704ca 0x221417983e313d9) (w 0x13c1e185fe87c3 0xba401546658266 0xa2c14282db05a6 0x147c568847e8057)) (q (w 0x1d5c1e1802b07c2 0x40c332828b0ae2 0x4cc027402b8266 0xf0c14485fe85d3) (w 0x2b52015c02b05d2 0x2b4423f8a7d07be 0x13c1e1871b0ada 0xae3ac81330056))))) (q (q (q (q (w 0x1d9215dc2bb17e1 0x17ec1fe42e98716 0x17fe0088b0287c3 0x270a332c28518b9) (w 0x11fc38dc0a302ee 0x2444027856d170a 0x7240158223160a 0xe34348402b8266)) (q (w 0x10c47a48858f4e 0xc441dc83e091af 0xf86252837c8773 0xee2488c33f16c5) (w 0xac3b343b9892a 0x10c1c584ec932f 0x29ce3db879709db 0xc5c56485510955))) (q (q (w 0x982255c29f04a6 0x123c253455182ee 0x29ac24184aa9523 0x18ac2d380e5015a) (w 0x10c3fb838b08ce 0xa141698b8b0f4e 0x15c402780a30aa2 0x40c099802b132e)) (q (w 0x2c16051804e8957 0xf5c41589d30791 0xee450583fd0906 0x12ac582804f0622) (w 0xac099845f0ada 0x28c53943b98ae2 0x15c409981030112 0x29ac21789b88957)))) (q (q (q (w 0x10a41e482ed0fe6 0x2e2c00c83fd07ae 0x29a413083e5043a 0x26e2535c48108be) (w 0x235c19a87f309ee 0xa143d38b8b0fee 0x12ac027856d14d6 0x12044cb81330206)) (q (w 0x12ae2b883b90056 0x98227bc21d1715 0x13dc0a880a30bfe 0xcfc1e444f794d2) (w 0x6845a289ab09d2 0xa145c580a30fe6 0x1204255804f09ee 0x265c01581330772))) (q (q (w 0xacc09582de8773 0x13c05187248957 0xee40a4814d0512 0x2ef2099c9970266) (w 0xff21dcc621071a 0x15b43fd44f78622 0x4cc20c802b0bff 0xfec56983fe8057)) (q (w 0x1d945dc867a8267 0x2172392c7690ec2 0x4ac06c48d78622 0x4ae5ed8b9a81b3) (w 0x1be24cbc02b0dc1 0x26e6015899700b6 0x3092534c02b0379 0x1be4535cc8b08fe)))))) (q (q (q (q (q (w 0xa245cb82b114d2 0xac4dc82850516 0x265e34e802b932e 0x1aca478c02b11e1) (w 0x1aba4dcc99700b6 0x23c429b89971812 0x29a601586b30056 0x1aca4dcc02b1371)) (q (w 0x312c1588a6914d6 0x265c4dc82850512 0xae01588f10a6e 0x552446c88d03a1) (w 0x1e400248f18d9e 0xe5436a4997804e 0xdf42f349b98ce6 0x1b743da4a698702))) (q (q (w 0x1a7420587568dbb 0x27460780f094e7 0x1542569c02b0242 0xec0a245518142) (w 0x19ec3b2875503e6 0x11f40e487591222 0x117c2a8804f0a92 0x5162b6802b0ae2)) (q (w 0x1d841ca84451085 0x19ec35f87650ed2 0x514569856d0aa3 0x1d8c2b68b150ae2) (w 0x5dc5b241458ece 0x13e41af806a9223 0x274323406b89f6 0x51427dc12509f3)))) (q (q (q (w 0x11f409541458056 0x1c96392869c8257 0x27407680b70eb1 0x1542569c02b0242) (w 0x5122a8c45f0a92 0x4ac3b14b0585b6 0x15c40a282890516 0x2cfe1e18b508257)) (q (w 0x28407680f10182 0x2c1409585710aa2 0x514145802b15a6 0x3063b3802b09f6) (w 0xd9a095cc650d21 0x7244004145838e 0xa2e2478c78838f 0x2a0a1b3c2470d1d))) (q (q (w 0x121c26144fb9556 0x15463c386828987 0x245a2b3c1050acd 0x11f428f4683820a) (w 0x4860908a148d1f 0xaa400c11514a5 0x2ec3e446498c92 0x3252324c649122f)) (q (w 0x2aae3e48a538176 0x192601586490181 0xac32482230e19 0x2fac3e3402b8182) (w 0x192601587d68183 0x1922386c2f913a5 0x2e430446498ae6 0x2c1616387d095a7))))) (q (q (q (q (w 0x19243e9875b1812 0x314437946498056 0x1d8417f875496c7 0x19262b986489773) (w 0x19225dec2f912a9 0x111c1d446498ada 0x1bdc07b86d48753 0xac41578c1e97b7)) (q (w 0xac41578b8a97db 0x1646159859097e3 0x1e12604c38f16dd 0xac433245138a26) (w 0x1ed420786ae984b 0x312e0b288e8987b 0x1d6a628c1731825 0x30723abc7570812))) (q (q (w 0x1ac2158c2b10346 0x3dc3654bdb97b6 0x31965da86ca98bb 0x295263cc3bf14a9) (w 0x32161e189951352 0x1f2a646c0f70d69 0x102463740c18182 0x27f2649c5af183e)) (q (w 0x1d5c3b44c9b8716 0x19263248024993b 0xb6e16e82db0399 0xac40d18c4705bd) (w 0x192424082db0fe6 0x6740aa42b18ae2 0xb7661087f285b7 0xac632482b105b2)))) (q (q (q (w 0x16c1698a6b0cc9 0x206a158c2b10446 0x5cc12e836d043a 0x301c0ce8b728ccb) (w 0x123433282d905a6 0x19242b882b10286 0x2e3a169c7670563 0x199610081fb043e)) (q (w 0xb4c332817104b9 0x19240e686490562 0x784023872485a7 0xac432482d902e2) (w 0x1996169857104ca 0x12c456885491069 0x2dc42f389030a3a 0x14402a801304c6))) (q (q (w 0x9942b98be7008e 0x301c0cf848303c2 0x314416c817303ba 0xb4c14486490cca) (w 0x1d6c15887690ae2 0x2a32158c5730562 0x2a2437142d38506 0x46433e42d99506)) (q (w 0x1d4408d869c8907 0x19960cc8b5c8c93 0x139a392c2a3053e 0x263c1664835964a) (w 0xedc21d8a70931f 0x1a7a538c439086a 0xfec02744838906 0x1b8a541c4010812))))))) (q (q (q (q (q (q (w 0x42435b4a6d94da 0x1a52536ca6d022a 0xa0c3534b258236 0x8140b281dc96bb) (w 0x301e5d1876c96e7 0x1b021bbc67706ed 0x10ec2184c51888a 0x46c3384c9f876e)) (q (w 0x273c22a4ca1823a 0xcfc57f89d29947 0x32a618a8480994f 0xb6a655c1010d45) (w 0x32b60f081e3031a 0x26aa657c33d1595 0xb22658cb450792 0x179432586590a16))) (q (q (w 0x22ca659c63d101a 0x17ea459c86d03e2 0xce44d445fb9522 0x212e1b3884a9523) (w 0x273c53e83990cc1 0x32d608886708733 0x3b2323c09f0c8d 0x45c3394cb7813e)) (q (w 0x32d434a4cb9821a 0x2d3e5a787fc996b 0x3ca65dc1f90cf5 0x12442714cbd80a6) (w 0x32e465a4cbf891a 0x32e63348736996b 0x2e1c3bc8c730e6d 0x3c1fe4c738dc6)))) (q (q (q (w 0x3ec3394cc18026 0x9bc57b4cc3820a 0x1a7433d81f9011e 0x3d4097812d0ea2) (w 0x1aa463686ec825f 0x4243bd4af796e2 0x4243b84b718fa6 0x4343694c6d8dd6)) (q (w 0x3dc3714cc58d5e 0x1a5207bc6c10d3e 0x2d043b84cc78202 0x1dec08d86ae9683) (w 0x32ee08f8cba9993 0x116a594c2771651 0x278423e8363139e 0xd4404788129997))) (q (q (w 0x302e2468c0a86a3 0x333617682ef08a9 0x1a1a1dcc3b908c9 0x328665086a9022e) (w 0x278423e83631945 0xe34455863893c3 0x333e08086709947 0x33460a9848d1709)) (q (w 0x334e081808f18f5 0x1f1a663c0fb198d 0x1a0266ac7990716 0x335e3b686e7020a) (w 0x1dcc36580fb0dd9 0x325c3764a6d94da 0x336616c8c978ee6 0x292a66dc8c101c5))))) (q (q (q (q (w 0x7c41644a4b8146 0x3284241877299bb 0xc2c5938ada8907 0xe24379430b88fa) (w 0x338632b82ce99bf 0x1ada53dc38b14f5 0x32d2671c697021a 0x339604f80f1008a)) (q (w 0x3de07b8cc719c5 0x270a4fbc3d913ed 0x66444649a19342 0x338e08686a6998f) (w 0x2fac2aa8b5d0a79 0x177c2f088251226 0x180c0f88ce311a6 0x12cc1b1835711d6))) (q (q (w 0x27dc3e187c708b6 0xab43e28ccb0ade 0x1d643e586c90ee2 0x1a7222dc45717ae) (w 0x15cc22d460384ee 0x9bc3a5445b88ae 0x57c33c49f78d62 0x15ac22d4b5d8d16)) (q (w 0x88416d445788ae 0x2a6216dc2a1053e 0x19243ad445b82ea 0x2a6618b887a8c93) (w 0x17a25ebc2b71855 0x227c5f445e982d2 0x338e05a89089997 0x2c62673c0b5177d)))) (q (q (q (w 0x14745894ce983ca 0x33ae0d1829d14aa 0x714151851d14a9 0x302c4d48ceb01a6) (w 0x68c22b84530ade 0xd5c47540d38f8a 0xf7452a4c0b86c6 0x33b622a8ceb87b2)) (q (w 0x11424e0c2711381 0x1632525cc291496 0x21c60ea88710432 0x2682631c47718c5) (w 0x333467580a30852 0xf641f18c869343 0x1fb40af874a87b3 0x46c137886899df))) (q (q (w 0x33ce081869c99e3 0x1934164855d0181 0x7c425989c10bbe 0x1c8c3e387c302be) (w 0x1144069856f0616 0x1f043e284571852 0x1cfc3b882710eb2 0x10a466040c18f96)) (q (w 0x21c2069cceb19c6 0x34c3758c6d0086 0x139c391819902be 0x11541b183571816) (w 0x27843de87c319d6 0x1dc413880c1199a 0x1d643cc87c508ae 0x127a060c7cb0e7e)))))) (q (q (q (q (q (w 0x6640af8043102e 0xd5c60584e70e46 0x12cc23b845506c6 0xe6437587c319d6) (w 0x1c466689e10f8e 0x1f2c06085730ae2 0x1e643e087c508ae 0x15ac060c73f0eb2)) (q (w 0x1dc467886a681a7 0xd8e2b487c68617 0x10ec60587230616 0x34c3de8ced0eb2) (w 0x30439f87990f8a 0x34c2b680c081a7 0x34e3e08a4a8183 0x162c0ab85bb127d))) (q (q (w 0x18ac27785390b56 0x1ecc132827f04f2 0xd8c0f8886917d2 0x1dc44d086a71682) (w 0x1ef438587bf0876 0x115460587230f32 0x3041ec845701a6 0x1c8c01587c50eb2)) (q (w 0x34c3de84551816 0x1f143ac80c107b2 0x2304352402b88ae 0xe40fc890c8183) (w 0xe3c01d85c681a7 0x9fe3be867d038e 0x19d2185c0f519c9 0xb3a088c6b70222)))) (q (q (q (w 0x42437d436399d2 0x42436f43998fb2 0x204446943d98e82 0x44666181108853) (w 0x115612c800f03c5 0x9222bc00f1789 0x212c36f44ef83be 0x187c1f6470b954a)) (q (w 0x1c8e07f867c8c3f 0x39a3dfc8c507e5 0xdc07348178072 0x21c619c88b09097) (w 0x18aa40bc5a7102d 0x105c2f948b1952e 0x228423344138826 0x230640880e4882f))) (q (q (w 0x192c23283530a0d 0x28f21a9c3910c42 0x10c1b9493f8146 0x278647c8b809343) (w 0x39a525c0b91875 0x5f459c431d863a 0x74c0e88079004e 0x169c2c580e701ca)) (q (w 0x9c2c04a97845e 0x1a9407281d100f2 0x1e6021859f105e 0x130a59cc5690ff5) (w 0x2a5c16644c3830a 0x38a54bc5e5059e 0x1ce04580a900e6 0x3bc05a8a150eb1))))) (q (q (q (q (w 0x46434880f5008a 0x43c359408b8d66 0x1aca045c08b0dae 0x22e04586f90206) (w 0x1f5a030c06101bd 0x2d0604580df8ae6 0x1be43b380451615 0x1b5c08b86910202)) (q (w 0x2d043bf86b3021a 0x25aa045c08b0fae 0x2f160128b418346 0x39a20bc38b082d) (w 0xe2c0664c3b8b4e 0x31b615688d2819b 0x118a661c42b0cc1 0x22a46404ccd8832))) (q (q (w 0xc9c4e94ce38b42 0x7cc405432b8656 0xb2c0bd84ba9017 0x48c5bc417b859e) (w 0x339605d843496f3 0x103c20589bb0f01 0x321c1208cac9377 0x33ae048869e99d3)) (q (w 0x1e02491c92306fd 0x5c41304ced8ad2 0xee61c683b899eb 0xdba67bc8bf07e1) (w 0x2f9c0794cf98702 0x1a7c049873699f7 0x32e632b8cb899fb 0x182a67fc1010e11)))) (q (q (q (w 0x23e431c4817902e 0x32843b94d0186e2 0x10ec2324ca18226 0x23c08088bc9a07) (w 0xd4608083509a0b 0xd8a683c8bb1901 0x6442694d098346 0x297652e876c89a7)) (q (w 0x279a685c1f90a0d 0x34240124d0d8202 0x35a688c91f1a1f 0x208407240d788a6) (w 0x52c0a7821488a7 0x6740fd8b189043 0x21b402182d09a27 0x167c31c42d183e2))) (q (q (w 0xcc33784ac9a2b 0x5a458b81e30322 0x345e0f88d048cdf 0x119268cc70b1219) (w 0xe2c2334d1b872a 0x347e0ba85dc9a3b 0x16a2690c89f1a35 0x86418041838306)) (q (w 0xd2631b83488603 0x17222d4c1a70539 0x1ec10d847b0bda 0x57c125824f093e) (w 0x1dc405d8c028437 0x34022e4c7770ea2 0x25643a745ed8072 0x34061e1822692b3))))))))) (q (q (q (q (q (q (q (q (w 0x2d0a691c40b08cd 0x8c449a4b4380a2 0x1cc05481810366 0x3462055c0ab059e) (w 0xc9c30741819972 0xac20d9c37b06fa 0x270c3fb42318ada 0x204431c42b182e2)) (q (w 0x2ae05582ca864f 0x2a4a49ac00f0561 0x21843f84d19876e 0x95e1588257126a) (w 0x97249ac8130595 0xac422a817104ae 0xac600a853884af 0x95e12b81a30fe1))) (q (q (w 0x1dea22ac0ad1025 0x1d42692c6d301f6 0x17d2693c76904e2 0x34a63a686f90116) (w 0xeea695c1f1039d 0x34b61f883f30796 0xb322c3c5870f61 0x1ebc07247b19182)) (q (w 0x2523d7c037072a 0x15ac3fd403f807e 0x161e2c388d2812b 0x18aa460c33f100d) (w 0x10c0f88be9152e 0x2df61378b7c9a5f 0xb4a698c0571a51 0x9c44ab4d33881e)))) (q (q (q (w 0x34d644f846492af 0x34de137810100f9 0x331a69cc09312c9 0x34ee392829d015a) (w 0x2b4152842901c9 0x10a60f887251a76 0x254a392c83d01c5 0x18c0304d3b8966)) (q (w 0x34f623287bc80c3 0xb443008029066d 0x1e603c8c7d070a 0x93a168c037121d) (w 0x414425438584de 0x23cc03c89a08c03 0x1e60f882cf0bb6 0x14a60f281f10a51))) (q (q (w 0x1efe04d87bf0be9 0x212e21a89410871 0x1ab24a0c1ff02a9 0x268637987d10206) (w 0x1acc20584ed0f4d 0x24143f987f712aa 0x15b42b4804f05b2 0x95460780890446)) (q (w 0x172c04e80170146 0x9443087f28b97 0x303c12c82230b96 0x95611187c904aa) (w 0x95212cc35b0061 0x217c16642558ad6 0x2e0c3d245cb8efa 0x1a9447c8c7c90bf))))) (q (q (q (q (w 0x179c60b87d491f3 0x2e0e28485ca8bcf 0x1de437985670d15 0x13960d184e48acf) (w 0x1a1c3ff8af705a1 0xc8c26147ff81c2 0xb2c40986fa8647 0x270c1328c590112)) (q (w 0x226437d44c38a72 0x99462c80890596 0x552409c5391386 0xfc244cc189125e) (w 0x34fe2058c178126 0x297a619c1a31865 0xdf252fc8b50e32 0x261a6a0c37f06aa))) (q (q (w 0x95413049878032 0x27142708a709a87 0x12b423f87990172 0x6544e18089002e) (w 0x8c43b6811b02d6 0x2e43cc4d4580b6 0x213c6a28293125e 0xa0c40086c500b6)) (q (w 0x1e6c3cb84090d46 0x1ea4118876d0ade 0xf0c3cc4d458ad2 0x88c05182631332) (w 0xf42a84d459a8a 0x204c261895500e6 0x3c01285490df6 0x312c0518017013a)))) (q (q (q (w 0x3142cf85931386 0x176c2ef816b031a 0x8f455f8155057e 0x213c1118cd1054a) (w 0x16c4d7878104ca 0x100449f85488987 0x34442f1889f08ce 0x295c1c083a70d26)) (q (w 0x213c261886b09c2 0x1ad43c0805b04ca 0x246a261c84f08fe 0x270c256800f0a2a) (w 0x1a4a2a8c177062a 0x3d408e839909f2 0x29da08ec7810986 0xb621ccc0f51552))) (q (q (w 0x130e07a839909f2 0x1a4e00c80171385 0x44409c9550ee1 0x270c00788129553) (w 0x1a4c427847f1552 0x119c458886a9027 0xdfc1c084e11163 0x28c007854906fa)) (q (w 0x2aa6349805b04ca 0x13c27084091161 0x261c581837f0702 0x204c55482630022) (w 0x88c668811d0986 0x154423f805b04ca 0x2c143498569109e 0x8c42b78d450aa2)))))) (q (q (q (q (q (w 0x27ac2a684d8823b 0x3222261c877095a 0x204e02d855188fe 0x2fc15b8c590ae9) (w 0xaa4270886b0546 0xdfc261881312aa 0x28c04e800f06fa 0x1a4c02d8223002a)) (q (w 0x178c44f8d3c9163 0x25442e480f5128e 0x30ac15b80bf17b2 0x138443582a3174e) (w 0x940b5805b04ca 0x98c008895502e2 0xe0464486930446 0x5dc4c3837f1026))) (q (q (w 0x88c45882630022 0x2fa2e4c69300b6 0x98c4a8816b17ae 0x202437d48b18446) (w 0x244c34287c70c02 0xb242ed85e10b3e 0x159c3b88025038e 0x22404e8457004a)) (q (w 0xa8c5d382a51162 0x255423e84e110d6 0x16c13286930446 0x204c0bb84c288af) (w 0x21f41c0847308ae 0x1a4c111837d06fe 0x16c2e48c890ad6 0x130e0088c1a88af)))) (q (q (q (w 0x321c05683b713c5 0xa4c2078241125e 0x21dc256854d0f52 0x2241118c8908fe) (w 0x1db408087971386 0x1ea22b3c6a30462 0x21dc14687a11a66 0x2c0449781b918be)) (q (w 0x167c68680ad138a 0x2184012886d0bb6 0x1e5c37381010ace 0x270c051809d0d46) (w 0x16c13286930446 0x8c43b687a50986 0x28446318d2a8acf 0x17265d382410332))) (q (q (w 0x32241528477101d 0x12cc2e48c5f14d6 0x7c43d082650f52 0x1b122e4c2310eda) (w 0x18444008c8b056e 0x153c3cd8c5f164e 0x1a4c2e4856b050e 0x1db43d2805b04ca)) (q (w 0x5c4012816b02ae 0x130c22b856702ee 0x5dc2a8811d0462 0x16c26184570ace) (w 0x1b9a08ec11d0462 0x30ac2d944579956 0x88c4e281b91132 0x98c580823d0312))))) (q (q (q (q (w 0x2c622a8c22304be 0x102441d45678532 0x17261cd837c8b67 0x154189833906fd) (w 0x28c1de89aa8c03 0x20265ab886c877b 0x2a5a407c40908c5 0x350c12e48138086)) (q (w 0x226617f891490ef 0x22c60b5828d10ed 0x172618480490b91 0x2a4a48ac26f0d5d) (w 0x30f404e86f50202 0xedc38d88db009e 0x1abc5088c8708fe 0xa1c120877b0fea))) (q (q (w 0x16a40568c3f050a 0xa160a787f31602 0x1fcc142823d00b5 0x1ed461e83ee847b) (w 0x16a614c865c850b 0x167c07280430239 0x1fcc07d82cb0bb6 0x261c612877a930f)) (q (w 0x1b4c37a805b04ca 0x9415280b90176 0x1fcc2d489c5015a 0x16c3f945a98f8a) (w 0x76c0df8c5a930f 0x261c26181711762 0x16a411e87f30532 0x321c1db828483b7)))) (q (q (q (w 0x22e42ed85271192 0x1abc0808c3d0596 0x1bd4297877b0fea 0x2741328289051a) (w 0x2240ce82b118b6 0x16a40ed8551138a 0x76e11e87f3054a 0x130c0808d1919d1)) (q (w 0x2743da8c3d0dea 0x270c29787f50d5e 0xa240b2828d0ef6 0x1f7c0ce8c3f18b6) (w 0x2c04056886b047a 0x1b4a11ec7f303b6 0x1f142ed80b913e2 0x1dec68681010b3e))) (q (q (w 0x8c43578265015a 0x27437a80a30f6a 0x1f12144c7f31602 0x163407d86d30172) (w 0x1dec08e804303aa 0x9940cc8b010462 0x21ac14489c302ae 0x1fcc0ed823d004a)) (q (w 0xa2605d87c4847b 0x76c580823d0dea 0x76e3f9805b0fe6 0x1211ec0430e79) (w 0x8406387010ea6 0xb2c07380730152 0x18742f285a70b2e 0x24408089e307de))))))) (q (q (q (q (q (q (w 0x76e0ed8762818f 0x316a14ccab106e9 0x3f43e942b18402 0x294c05c86f50da6) (w 0x1d8c3e280f5053e 0x43c35740fd8ae6 0x3f415986d30fa6 0x285207ec7630ae6)) (q (w 0x80c22d458d98fe 0x15ac5c2865d08fe 0x1bd45b881050d1a 0xad415b8c5b0b1a) (w 0x1d8c07a87f30172 0x331407e877b0f8a 0x13d22d4c0fd0ef6 0x4b406b44f58342))) (q (q (w 0x1cf60808b7c81af 0x60a4c3c1071945 0xbbc2e44183890e 0x5ee09c817a8b93) (w 0x1eba4f1c1091a5d 0x1341bd47af83e6 0x414069404d874a 0x172617885c881a7)) (q (w 0x29ae3b185a9053d 0x1bd453580b91a49 0x3f42d487c513e6 0x7bc3d840fd8ec6) (w 0xc5c23f45a9806e 0x2241e18b3507fe 0x1fcc30b80e3009e 0xd4435747b181fa)))) (q (q (q (w 0x1dec3698749055a 0x1d8c05c80ad03b6 0x2a4e2b68a6b8f8a 0x20e1f780830a7d) (w 0x1abc1db861b136d 0x1fd41f387f3050a 0x2a4c3fa8c710136 0x1ec42d088251186)) (q (w 0x17d230dc7c5015a 0x167c549c0050042 0xb2c4b385db00fe 0x116c32e407f8136) (w 0x10c012445b8ec6 0x1d2430d865c9553 0x1d8a558c76303b6 0x7245584b578cba))) (q (q (w 0x9c42b487f49563 0x7e42ed87f10596 0x2df6073889b0b3e 0x10545d8c59f0c2d) (w 0x9c44f889670bb6 0x2b7415a87f50da6 0x1e3c04d87f30452 0x245403f4bd7854a)) (q (w 0x3f4152878f0e22 0x76c3a4861b053e 0x15a43f8407f8ec6 0xb3413881f90fea) (w 0x185c2cf85db0596 0x2f5c28080c500fe 0x1dec5be803508fe 0x1d8c30d829f054a))))) (q (q (q (q (w 0x3f40ed87490136 0xbdc31b8274806b 0x5a428084ad060e 0x2cbc19c814b147e) (w 0x5d44f5891a80ff 0x91429183c105ee 0xce401a807f18b6 0xcc01c87a3165e)) (q (w 0x1f1407e87f316fa 0x6e415287df0136 0x1d2430d82a3053e 0x2ac4012876303b6) (w 0x9b40b040358ef6 0x15fc4b382510b6e 0x185c01080af082a 0xb342ed859f116e))) (q (q (w 0x1b4c22d81e51136 0x26c07e8229056a 0xa7c152878f0e22 0x1d8c0ed87490c36) (w 0xd4346877b1562 0x80c22d407f892a 0x6e43ef807f02aa 0x1d2430d82a3053e)) (q (w 0x2ac4012876303b6 0x323a03fc0350d1a 0x233a0b0c0470406 0x2c43fa861704e2) (w 0xad45eb8add0da6 0x1fc23f816118b6 0x1fcc3bd80350d1a 0xa8c14f81b901fa)))) (q (q (q (w 0x1d8c0ed87490c36 0x2f7201acab1004a 0xe43df407f8562 0x154647416185fe) (w 0x58403f868c8453 0x14941db82290f46 0x3f43f9847f0fd6 0xabc15887df02aa)) (q (w 0x186c151829f0372 0x943b181db0e92 0x1fd203fc0351562 0x1f4c5bd84090ada) (w 0x39c2cf86210ae6 0x1fc0b481e10066 0xabc36981550562 0xa8c0dc80350c12))) (q (q (w 0x1f7c5588025053e 0x1d8c07e861b0136 0x78201ac1db0e92 0x2d4456a8a990e52) (w 0xf0c2b8856d02ea 0x1fcc3e28b3508fe 0x15cc3e9407f96ae 0x10042cf862116f6)) (q (w 0x2e43698ad50f62 0x1d8c07e807f015a 0xd402787c50e92 0x1f4a03fc7f303b6) (w 0x26a43fa8669173e 0xf8c5a784011546 0x29ac4d284330876 0x238c3a480fd00fe)))))) (q (q (q (q (q (w 0x148c2938b3508fe 0xd402787c50786 0x197201ac7f303b6 0xd437a80bb1782) (w 0x286203fc7630f8a 0x1b7445e89790936 0x1abc3bd868d0fd6 0x1b741378800848b)) (q (w 0x1f4c357877b0da6 0x15b42b58155056a 0x5c0dc847f0bd2 0x1d8c05d805101e6) (w 0x91213ac6f50f8a 0x79410187f114d2 0x2242b68be70ad2 0x2ec02880f3002e))) (q (q (w 0x1f4c37a87c50ec6 0x3cc00a8017095e 0x9d456e815500a2 0x1d2403f804f034e) (w 0x27cc0dc80fd03b6 0xd437a80bb0546 0x1fcc47187630f8a 0x4a45858500848b)) (q (w 0x3bc13a8add048a 0x1fcc47181a700a2 0xa8c4f981b90e92 0x1f1401a86f50176) (w 0x9160ed807f0ec6 0x24c16585a50509 0x19a4357877b0fea 0x2524242852284eb)))) (q (q (q (w 0x1bd43b189f30fe6 0xa1612287c5006a 0xd437a80bb0cb9 0x33ea183c7630f8a) (w 0x9d402882af0562 0x91414283b7060e 0xa940dc807f009e 0x1bd405d89f30546)) (q (w 0x1d8c3e28749006a 0x8b201ac0fd03b6 0x2e7a03fc0750be2 0x103c06340fd8812) (w 0x64402a83e0818f 0x6e618a887b0a76 0x1b7a116c9e101cd 0x2284407424592be))) (q (q (w 0xa1604d8c4284eb 0x23dc15380210829 0x175c16585f50c2e 0x3202158c5e50b4e) (w 0xdc44643078396 0xe6c58f43e183de 0x121613b8b9e88b7 0x2d6c18888d7164d)) (q (w 0xcd467c453b969a 0x76c11187628b4b 0x16de17f88f883b7 0x18264068bb90939) (w 0x1a9a30dc40b143d 0x1aa2334c4670816 0x1bea36ecacf18ba 0x291a3d8c6ed199a))))) (q (q (q (q (w 0x311c0ef48a189fa 0x1a9c047873e83bf 0x1a741418768919f 0x245631a802491f3) (w 0x325a16cc56d05b1 0x2c6216cc2d90ada 0x61c537419f833e 0x2786413876c92bf)) (q (w 0x2db4012819d03c5 0x10c48a4a198066 0x28660198a19147f 0x1cd2535c22b0829) (w 0x9c43fc4a6f9a4e 0x223254cc74b0efa 0x3482558cb6d038e 0xb3433385e30ab6))) (q (q (w 0x63429c4b4d83f2 0x30229cc1651896 0x331c2734b57811e 0x176c4a1829c96db) (w 0x1f363e686ec9287 0x2df637b80430f49 0x1afa181c2770605 0x8144a04bc1855a)) (q (w 0x2f5e17f83ec9283 0x13e260dc27112cd 0xf1c21c4c25823e 0x22bc4b643c7886a) (w 0x25b64e9833f116a 0x262261ec40919d9 0x262602b837b1832 0x1d4261fc9750ef5)))) (q (q (q (w 0x30fe61f8c438176 0x5400b89550351 0x5c4aa877a988f 0x2a72625c05711da) (w 0x22d41cb83c10902 0x18c09b877702da 0xc5400c81e10352 0x30fc217898906fe)) (q (w 0x312c02b80bb016e 0x3c405d8c46872f 0xe5e02b839701de 0x262612888bf07e5) (w 0x1ab261fc01910c1 0x2bac3d24c478126 0x1d1c04d86f295d7 0x279604989e49897))) (q (q (w 0x187e3b08bb90c3d 0x29ee2318a7b08c1 0x2f5c1f78c470e8d 0x316e661851e98b3) (w 0x46c2058a7b0ed9 0x1824310869d13b6 0x15ac1638c5b08ee 0x12c42b4843b0ada)) (q (w 0x1d8c19689d30ec2 0x1d9c197804f0652 0xb1e2a184cd0eb2 0x1db2194c92107e5) (w 0x1ff2304c77d0716 0x20b45dc804f0846 0x1d8c3ac876705f2 0x188432484649243)))))))) (q (q (q (q (q (q (w 0x1d941c5837311e6 0x28543704a7b8eb6 0x316e3ac80f50212 0x72c166855d0a0d) (w 0xcd433084770946 0x23cc40689131006 0x18ac31086250bca 0x1d441c58c5b17d2)) (q (w 0xcc3b1843b0eca 0x34fc46f89da8397 0x2d3c027869d0c92 0x117453d81cb0ec2) (w 0x1d9c2b6856b0eb6 0xbb43ac85690876 0xb1c49082f105de 0xba44f242f18eaa))) (q (q (w 0x108c34e875b009e 0x15a421d82f1084a 0xbc63aa82c71242 0x72e11885690395) (w 0x72c3b0847d15d1 0x1d9c3ad845d14f6 0xbb43b185690876 0x1d54163892105de)) (q (w 0x72e17887350462 0x1cd453b836715e1 0x295c60785c90702 0x25d405680b70dc2) (w 0x154c28d804f0ada 0xcac54e8305100e 0x1d6c22e81cb067e 0xbb417782c70ad6)))) (q (q (q (w 0x1d642b4843b0ece 0x2d9405e41cb8ec6 0x13544c9814b044a 0xf041f185530a46) (w 0x18dc23e82f71096 0xb1e19f8661091a 0xb1e163835d1435 0x1234163880514ad)) (q (w 0x15a43b3833f0cc2 0xb1e0e587630eb2 0x1a741378ad70e69 0x15b43a88c6d004a) (w 0x18ac2f286bf0eca 0x1d42178c76517d2 0xbc4182c9f10ada 0x2fa431585e50d7e))) (q (q (w 0x2bc2bf42f18eca 0xfc07240b18162 0x51c2bd80b115e2 0x73439a403f84ce) (w 0x7dc0fa8025007e 0xb344f182cb03ca 0x1b842b687511782 0x18ac2f285a705e2)) (q (w 0x1d941c5875d17d2 0x1d4c38087550eb6 0x43c34e403f8d7e 0x1d7c31b86bf007e) (w 0x15a421d875b058e 0x192201fc1cb0eb2 0x1ff402740b18ada 0x72e3ac82f91772))))) (q (q (q (q (w 0x2dbc1b9804f0846 0xe2c5f4862111e6 0x1d9c01980530eaa 0x28520e6c4950eca) (w 0x18ac2f282cf1976 0x486090875117d2 0x48609088c10ea9 0x188449083350b39)) (q (w 0x1d845f484cd13b2 0x48402981cd0eaa 0x10ec3b3844f0c6e 0x15a43b287630eb2) (w 0xfc132875b0ebe 0x18ac2f283048243 0x7d63aa8be9039b 0x11920fbc76500a6))) (q (q (w 0x10ec1a08381039a 0x9943ad87630eb2 0x1afc0fb81f5007e 0x15a43b2843b0242) (w 0x2c401f82650eb6 0x31a441f89da8163 0x2b543ac4121809e 0x10ec09084230ece)) (q (w 0x1d6c05886e119e6 0x1a743ac875f0c6e 0x1d9c2118ad48243 0x7d63ac875f0c6e) (w 0x165c4f380210155 0x276c31585e50b4e 0x7d40278c6914e6 0x1c043ae869d0242)))) (q (q (q (w 0x1b8467982650ea6 0x2c42b687510eb6 0xd02090c43b007e 0x2fa423287550702) (w 0x9942ed830483eb 0xfc05886e119e6 0x7de09086bf0eb6 0x2b40448b2118d1)) (q (w 0x1d643b380e501ce 0x2c43708cf30ebe 0x7de0fb859f0eb6 0x7dc01981cd03e9) (w 0x1b8467981210d7e 0x1d6c01f82650162 0x1d943b187590876 0x2e3a01fc56b0ad2))) (q (q (w 0x2c60a9814d02a2 0x4864208ab317ad 0x23240908a0d0ec1 0x1d5468e862111e6) (w 0x1d8c3ac803f0ece 0x15a43b2854b0802 0x15ac2b6875b0c92 0xcac2688426839b)) (q (w 0x1d8c3ac856b039a 0x40c5fd41cd87ce 0x215c19e8aa283eb 0xfc3b381cd009e) (w 0x73605887630eb2 0x186a0fbc5690ec9 0xe2c163c69d0c92 0x15b42b587650eb6)))))) (q (q (q (q (q (w 0x73456a804f0ad2 0xcfc3aa83350ece 0x11f40e587590ec6 0x1d8c19f81cd0ece) (w 0xcd416342f18eb2 0x1d643b1833f0eaa 0x133449042c78eb6 0x73456a804f1772)) (q (w 0xb1a182c7670eb2 0x15ac3b2875b0716 0x8c41828569058f 0xbc41758b3105ee) (w 0x73456a804f0162 0xcfc3aa833d0ece 0xb1a178c7590ec6 0x2b5402785690ada))) (q (q (w 0xbdc1828755039a 0xcf43b382f10782 0x1d643b1833f0162 0x7de1c581f6858f) (w 0x1afc1f6810f13f5 0x10d421880b7076e 0x102c3ac8af30dc2 0x7dc629875485e3)) (q (w 0x13c3ad82f10702 0x1d643b181cd15aa 0x1a741638767007e 0x5d425741f78ad6) (w 0x20b426389d91596 0x280437042f188fa 0xe6c019805315ee 0x72c4e9837f0702)))) (q (q (q (w 0x10c405683c105e2 0xbe416380b1086a 0x7dc2b5875b0816 0x1d8c0e68ad5009e) (w 0x1a743b3803f0eb2 0x7cc2758b6c807f 0x9437081070f5e 0x1d9433d805500a6)) (q (w 0xddc1cd80330eb6 0x1d644e9837f12da 0x19b20e5c7630162 0x7361b7834d05c6) (w 0xfb45ba8bcd1895 0x7de1f68b6307de 0x118c23383870879 0x1a5c14186fa858f))) (q (q (w 0x99412f80a105e3 0x102456a804e860b 0x80c5cb43678802 0xe1e5ef837783fa) (w 0x1bb466c82b3159d 0x3dc15a838687c7 0x1f221c3c3e30ae6 0xddc05c829d0442)) (q (w 0x1bd44398c2115b2 0x30521bbc3870392 0xdde1bb80f7159e 0xe1e259895b16dd) (w 0xf8e01d81f3112d 0x1df43bc84b50f01 0x109e0198a3e884b 0x2fea25ac2190069))))) (q (q (q (q (w 0xbfc1c444c7881e 0x1a12266c7c30f96 0x337a268c771020a 0x135637b86fb16c6) (w 0x141a28dc38f1a15 0x309c37d457f83e2 0x1af411886c08b3b 0x1db22e4c2770506)) (q (w 0x11e4167445788ae 0x186e4c5802a88f3 0xd22e4c5c90d29 0x127a336c7f30442) (w 0x304a0bec18502fa 0x45434f418597f2 0x1b2a08ac6950d52 0x64491410d821a))) (q (q (w 0x1ebe02b81e30ebf 0x2cfc603847d16b5 0x2ab41f9480786d6 0x10e44c583b70ede) (w 0x119407a8ca1016e 0x181447988c30c42 0x10ec019880706e6 0x201e3b9867d071a)) (q (w 0x201c19a88750771 0x1dcc21d80330cfa 0x26d21dcc99f008a 0xfa1dcc3b9001e) (w 0xe1c39b87810aa2 0x1df40e3838f07c6 0x30f43b943878cfa 0x18144618bd70ade)))) (q (q (q (w 0x1de45d1838706ea 0x440098045095e 0xedc0288025001e 0xee421a8433066a) (w 0xee64cf876f0066 0x18ec4528b771739 0x19f426187370b36 0x3c0228779070e)) (q (w 0xcc4cf8051004a 0xee423b847d0ea2 0x1dc46218b3f0ede 0x28040568ca6870f) (w 0x274c1c084010656 0x1cdc4e2803e8657 0x202c2fa84250332 0x18942c585a71226))) (q (q (w 0x11943be81c70c56 0x10d4653843b1646 0x274c1c0867d067e 0x1dcc19587fd0ede) (w 0x28021dcc77712da 0x1dbc1dc80ad0bde 0x941c0832b0ffa 0x15402489d30ee6)) (w 0x1b8c3bb803312da 0x440098ba1070e 0x32b8ee2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2435123355511966285834),(18,1425454),(21,1094496220117393614),(26,1917106),(31,2039994),(38,1013423729169129617),(39,1753174),(45,133603213639863),(48,66498631664601462463430801),(53,8855504637145870639246),(56,106115422740637),(57,708186330525489717430808944659),(59,12215115830),(60,18776947924152180361035603428751179807),(62,16926990841650492131713038),(63,289708195437664667597495754773),(65,62480652685583583982843168605641965590),(66,4464548965583463874585),(69,1982497),(74,16242188408),(85,239478555724302879372056982676053456799775627191435274),(88,1876154),(89,378348000310943754),(96,195611453197918226425913270294),(99,460550267830307604527801688089),(102,34155733468823776454246414),(105,34155069282441684479819793),(106,6936786507619185672332),(107,8301958157414907936913),(108,66498041368780108440174737),(111,16241926240),(123,105563720744993),(126,36574286124867380379582496),(134,8264843959344669401113),(136,711654512695713825),(137,85771571437601),(138,1008911880116510744),(142,133603213631566),(144,56831271689372583368178656864042147919),(149,1089984369185382415),(151,557129238669591922964911546399),(152,932332544577454225),(153,9150593985088197378198),(160,13893189713),(161,9150666051479267631279),(162,16108069005),(163,14905419600110310195234),(176,255041945254986797511415685137),(177,1324114369164148775),(182,1085496717913841871),(189,123624471422198707850108960),(190,1612345298024603689),(192,41210408780411560557331122427602919438),(193,277330306866150144393750085666),(194,74962256293718160435363990),(205,163830185680906),(207,129204428857517),(210,8707921672960638042284),(212,1053944579131490446),(213,1053956124741853350),(217,8412710712440176369806),(219,1026919682966642856),(220,1117024664487059631),(222,15503441950),(225,129206173704365),(226,8855495625550381531290),(227,1080969473349263407),(229,73450065893432162042462234),(230,826974172819597133426425659462),(237,16309371063),(239,8855495625549576224910),(250,255044967790932804961032200217),(251,846820507706706249576388157522),(263,1085492866602901649),(265,1876178),(269,886458763716739079472035561519),(276,113811266068649),(278,279803768244540444497489870862),(280,1581239),(282,1441187618107949085),(284,103916131229862),(286,31074314865996031844367802333183344671),(290,7084369466306188484638),(298,1121499123834839191),(299,1080966727188471920),(300,111611974221965),(309,1121523315976298665),(314,11843354684208932642848),(317,932356185285451857),(318,13577312602188029632529),(319,594269252609454745176567570470),(320,127008761307311),(322,103366957998188231465033759),(324,128655411110043),(325,1094502817254269082),(328,614076597093140548022477062304),(332,100953423491545722091954190),(340,1094498968896454834),(344,8782498779897683302339773729071133),(349,869295894763380881),(353,123709756661965),(354,1080993118353580239),(355,1010265461218782103974638534688),(360,14508844000472858901004305),(361,299615645461891771488432029721),(362,12323339334091253866510),(364,136904231338017),(365,73450656103665879947215002),(366,133053457760431),(372,1080966171660525647),(373,1121529913046376658),(376,1116979573369020446),(381,1008893187613794337),(384,11437787561850562945079),(385,299615645461932311582196629529),(386,74961333740315296645193758),(387,93694961005834405492809743),(389,968361341528580129),(396,891425040207164604959716343846),(398,14508844018487257410486286),(401,297137347494756763937762803746),(403,11843165497286361038865),(404,103371238160766872184209430),(405,73450914443654051431710752),(407,1094502817254269129),(411,181424519471114),(413,1058459725644046478),(416,1058466322915647630),(420,71032804604059206840443037),(424,2398346975798534291481),(425,15200626076826045120544),(428,129207784546474),(432,53199082463666751791022216),(433,11806704430571753766944),(435,1094495114095239257),(438,1040432681274704047),(443,6899870500373311791134),(450,11437274089914821189654),(451,8966176071299061899328),(452,13208413754460270772294),(459,8080606254972510920768),(460,8265073695710143184929),(461,1026937277300465809),(468,8892357587952935330001),(469,1026944424327389329),(470,9150404801458388541468),(477,185823102918674),(478,986406530190008503),(483,1089991520709853338),(488,1441218405574549536),(492,8264961087019841667105),(493,8670983144970063831185),(495,133605831155925),(496,19646778751849431403020305),(497,279805581928444819058503049233),(498,968389380955103382),(514,136351924822103),(518,1121524412602171542),(521,123314123386405014953541657),(522,297266166131548170),(523,11843318655411645177888),(527,8412728729038447386839),(531,6899861486022802268175),(532,463043376060961994285355622414),(539,990912328102002771),(542,15052993577442286829634),(552,1026944424931295389),(553,19647110820264355939172366),(554,1445740694684819478),(555,927847086958428193),(556,117269494144196338226946082),(557,1026938926769234065),(566,986403780672577695),(572,34155733432787281914495008),(573,2900067),(575,15705358563),(576,16242229475),(577,123158188392481),(578,299616551934913580619228512281),(581,526949196901974034),(587,12987052816778052313120),(588,1020159310901253465836785958944),(594,1117024664621293736),(597,7121285486749087408273),(602,1916979),(605,15089887047995372142626),(606,102816485294234),(607,14942313113000029519938),(608,124523823951255790925840416),(609,133603213631631),(610,708159737625585710627062800398),(611,299612622557006382263531986969),(614,886440030015632504590749589583),(616,981890281546981407),(617,1117024664621465777),(618,7261716728910819167369514036420638),(619,9150634525731381903510),(620,1117024664621220008),(626,1062978719843836079),(630,279803768576604364068803043350),(631,96768432914478),(632,871584748658485019619367772192),(633,123159664599129),(634,1085496717980688557),(635,1040450275608486038),(636,100616052662417),(637,6641625096034969722911),(638,131957301805228),(640,7084391996402779259034),(645,931042135182631542382517485616),(646,14206428078128464511811598),(647,129207784399023),(648,113811266068646),(649,188030850195478),(653,13577312604387052888081),(660,747675611052908593),(663,118209782366383),(665,136355885498548),(666,136355885252788),(668,8966176068551893704873),(669,8523422707028097401039),(675,15503999081),(676,136354475982937),(680,1094477526070411414),(688,26296202859679909463449626),(691,851283145722814619),(699,1751936541212688394),(700,114363102060686),(701,14315123789751604543522),(702,30225064181457168097361938),(703,13577312604387119996975),(704,1842008533760098314),(705,15089887040847405711394),(706,927827290380312637),(707,279807093454649707523289243680),(708,3514655),(709,3547439),(710,986376289995956378),(711,3481873),(712,986394433816969373),(713,3449113),(714,3514649),(715,3547417),(716,1094501718279028764),(717,108202661326189092844003375),(718,1116979574979878942),(719,3383583),(722,1504317188130594886),(723,3547423),(724,19647258389713345988214801),(725,14647165183078376472610),(726,8338820125312871612444),(727,963869287847886934),(728,3187043),(729,113643491678320666228826199),(730,3186983),(731,255041945144283810672975011862),(732,3186987),(734,1058448728514674833),(735,10551974489564368805902),(737,3481903),(739,34155991687194967395319822),(740,85770027606044),(741,96722920871102612439957536),(742,113652604392411076950949936),(743,2892087),(744,2548015),(747,3547447),(748,3579064710499651502097),(750,113811198918822),(754,3547457),(755,1080987069696835665),(756,1121523314097250473),(757,14647165200672710262850),(758,24181431311140196295327761),(759,864744460742484032),(760,14942313105852063088706),(761,15052993570294320398402),(762,10551929453568162258958),(763,26296534923593984359268377),(764,2908499),(765,9150666051479267909830),(767,16241926264),(768,986406529787338927),(769,102262702022711),(771,8670983144970466771151),(772,8855365002463449587776),(774,3187027),(775,1026942225639629000),(776,963883576465236046),(778,34156139337730741036646417),(779,10551929453568162258970),(781,8966113033551817031834),(783,569514684613642303519270297682),(787,36574286084320138514137113),(788,122408203798455938494070850),(790,3309667),(791,100617260548239),(794,842269349196734606),(795,1026942225773822109),(796,10551893412126692425745),(799,74962256293718159898493070),(800,127007553347729),(803,118208238706833),(804,123158188736545),(807,279805883864684250897179738129),(808,1040451374918820039),(809,66498484158208914712928410),(810,7600878300365559554063),(811,136351656190009),(813,134704604553426),(814,1053945129088696474),(816,1080993118353596618),(818,57128054056024804384047118),(819,34156139261156903793066016),(820,12987489665942444179488),(821,9150593972441799458873),(822,15705006261),(823,100953829121806994521063503),(827,1085492868750647503),(833,2398328957001978265617),(836,810742502202146832),(839,1099011915513651410),(841,133604018970807),(844,1058470170803519662),(850,10551893420373096783894),(878,1008893188418838559),(894,118761685909711),(900,86441406191725022686732313),(901,117659959279639),(902,1058466322915647559),(908,114363102470286),(909,1094501717473976503),(911,1612483287136919622),(912,824254950418817166),(913,7084198277837396107289),(914,1589788262728417302),(915,12618009843415447429145),(916,1117024664621359281),(917,12987052816778589241376),(918,127008761258153),(919,113808983597127),(921,111611974123661),(926,2398324453952106733582),(939,1008923976758403161),(943,1053962173465026702),(982,9150404794861318774800),(983,8634058125026035843231),(984,871584749322576784880501506073),(985,279807093454708262015361998880),(991,26297162157928485549760526),(998,8265069173412978876431),(1006,1035926881885814886),(1022,1094495120471548102),(1023,4543690597877144389958563132596246),(1024,436897546729095197),(1025,12322934001327489499206),(1026,125359158403281),(1028,279794095989347741577211330592),(1029,11142342353119804121105),(1030,3383655),(1031,12987052816778924843040),(1032,2629919),(1033,71946493708433412669367604883407241247),(1034,614091710584585833374241325254),(1035,12359674331350228451345),(1036,9150621011627119288416),(1037,1026926829993599151),(1038,127558852665527),(1039,2941215),(1040,1080969475833340078),(1041,102266998014131),(1042,3449209),(1043,34155991763780352463994912),(1044,1697919189174255696),(1045,1117015867454554321),(1046,1094503917638443206),(1047,3383599),(1048,869297544366383261),(1049,36573843403009611417452576),(1050,128457039213589584102948912),(1051,36574286124865180886564896),(1052,12986944725439260139551),(1053,13872496542763753201752),(1054,2892063),(1056,100949475365906288218857546),(1057,36574175471427285001371728),(1058,96718234826095207838384153),(1059,36573843430029008950460454),(1060,3481959),(1062,4464580488031405129753),(1063,1117026313418793143),(1064,129208119705630),(1065,1058466873409683663),(1066,74962256293719262832951494),(1067,1094495670428688586),(1068,8375664079363223412878),(1069,1026940026280878283),(1070,8412692695292820635790),(1071,8855365002462174257199),(1072,1058448728514674830),(1073,1058459724436398255),(1074,11142297321521979711530),(1075,71635164107590728847581198),(1076,279803768724178326555694850080),(1077,1094478076094898346),(1078,11806425149669892284448),(1079,123314123386407213708361757),(1080,8523382168583667310797),(1083,1121499123901980838),(1084,7121262966551994310710),(1085,127558852591791),(1086,1013423728900579470),(1087,1013406134097330321),(1088,11437526296992653131814),(1089,1117026313419038930),(1090,1089984369185792081),(1091,34156139369264188121284678),(1092,36574286196933771651383344),(1093,36574175493949131160223792),(1094,14508844018487257410519054),(1095,23878056036510077672480790),(1096,1013416029701980302),(1097,111610899841052),(1098,8523422700980246069390),(1099,255041945181199821217651351566),(1100,12618523262569463603279),(1101,19647258394216945615552526),(1102,932341340871843994),(1103,3514721),(1104,72544220164525770350887084),(1105,3481935),(1106,3514703),(1107,24181431311148993462222862),(1108,3449143),(1109,1292586425543950368),(1110,65889556564314830814937128),(1111,8412728729038447321295),(1112,136901748514985),(1113,34154552733070276633559054),(1114,1026944424327389391),(1115,3383607),(1116,36574286084320138514333728),(1117,2629943),(1118,19647073926779507122053142),(1119,2810167),(1120,1058466322848489614),(1121,3449175),(1122,2810143),(1123,26599578080260235488083990),(1124,3383639),(1125,3088727),(1126,2547999),(1127,119858981494807),(1128,26296165943667166837727258),(1129,11806425149670160719904),(1130,26599578134329822517215302),(1131,69823878775441777262977166),(1132,981902378725007383),(1133,1040432131183337622),(1134,9150593984536427307062),(1135,2892119),(1136,14315123807345938333762),(1137,16309330098),(1138,29319845722916825407553568),(1139,986391133402873998),(1140,1058448728581857446),(1141,1062978718233223343),(1142,932341340804694166),(1143,1094504467595583658),(1144,810742502202245148),(1145,3383631),(1146,34155733468823776722681870),(1147,11437373169657520209951),(1148,136351924625465),(1149,26599578080260235488075790),(1150,1085494517078286505),(1151,2941271),(1152,103915862737067),(1153,1044962120432017583),(1154,100617327722526),(1155,123702105399360),(1156,118208171557006),(1157,128653329965117),(1158,19647110820264355939139598),(1159,14508844000472858901004302),(1160,127005942538399),(1161,3481969),(1162,842268247806033966),(1163,133053457621147),(1164,1080987070167130256),(1165,127007553347726),(1166,136351858475181),(1167,11806208971939372072977),(1169,1053962173465280654),(1170,1053962723422486682),(1171,1035947773276839975),(1172,103366643761203),(1173,1544801199621603384),(1174,113812742193233),(1175,102816753819802),(1176,4464530948985931104288),(1177,16624574905800796888285198),(1178,19647258430245742634549270),(1179,13872496542762679066649),(1180,1400686012351053880),(1181,1117015859333111863),(1182,19647258394225192691040270),(1183,118761685901495),(1184,1085492866602901679),(1185,124526259304324568889884704),(1186,136343804387383),(1187,96722920708922994317451296),(1188,990912328639144095),(1189,1121523315976560841),(1190,1062978719844098255),(1191,13208332681418425950255),(1192,113810192195734),(1193,31435871654542306642878486),(1194,1058466322848465038),(1195,36572404367797585294180384),(1196,931005871429744064899861381174),(1198,1058448728581857422),(1199,100617193595030),(1200,133051376738397),(1201,1008906378532102201),(1202,279794095952431733781381193750),(1203,19647258430258388293386262),(1204,103915594293390),(1205,96218677321870),(1206,73450914538247790649794758),(1207,132505044328607),(1208,1080959577744744497),(1209,1008859098928046103),(1210,1058466323049865370),(1211,1693481561116835896),(1212,29319661219450040407744537),(1213,8855301948225745174700),(1214,113813011087519),(1215,1013423728900710542),(1216,1693419986586632248),(1217,91819892490382),(1218,113810661957786),(1219,3579082724898160984081),(1220,26297162157928486757777430),(1221,1094495120404332698),(1222,3449191),(1223,19647258394225192691089440),(1224,1058469622188712090),(1225,1080992019110232231),(1226,1058469622188753101),(1227,2435163891207214686231),(1228,14430126247),(1229,8412710711340798935190),(1230,936862535503962271),(1232,1035951070201561121),(1233,118211594494102),(1234,120410617782426),(1235,8855301946026721869968),(1236,1026944424662982860),(1237,118211594543254),(1238,4868293345967603203088656224075916),(1239,136352328261805),(1240,63169953139549035506647062),(1241,1026944424931451080),(1243,13872496542762007986201),(1244,8855139796093801996316),(1245,864740062561566745),(1246,1693488158186733624),(1247,932356186829086879),(1248,1042418959786412277015595376678),(1249,1094477526070509718),(1250,1094477526070542490),(1251,869297544030929050),(1252,1035858154019414040),(1253,108202698242195238399959087),(1254,1094495120471548054),(1255,133605831188693),(1256,1094498968963555482),(1257,1058466322915647686),(1258,71032804631087402479902918),(1259,113643491624268673533354039),(1260,8966198612941531087050),(1261,12986944727638752886809),(1262,299615645461932312131952443417),(1263,6715398548333900587023),(1264,4178651781483321457139046485983264),(1265,18777373921610477701906416211834716191),(1267,10551929440923711389721),(1268,1094498968359362743),(1269,127007620407462),(1270,8634067138824709456076),(1271,16926990841650492131688462),(1272,1441187618644819997),(1273,986391685037965471),(1274,1040450275608510671),(1275,1080963973643771961),(1276,34155733486843123370377230),(1277,1544788004408262688),(1278,29319698144468883111936022),(1279,1292586425275514912),(1281,133605831123122),(1282,299615645461932312132019552281),(1283,24181431311140196295327758),(1284,936845490254913676),(1285,1040449725517127830),(1286,133606435258599),(1287,936862535235395729),(1288,1099011914909311159),(1289,932347937874485393),(1291,13208332681419566997542),(1292,510087819850964791080725504015),(1294,1589814654229102662),(1295,29319698112943136233275424),(1296,1292563883072307222),(1297,26599578134303431016497166),(1298,29319698112917294823981078),(1299,13577312604388730871887),(1300,26599578080272879938953242),(1301,1094478076094881946),(1302,13577844094016550699056),(1303,136355885252797),(1304,136901412257846),(1305,1657386792259280973),(1306,109412078534798),(1307,118211594469399),(1308,118211593429015),(1309,23879015370781403396653070),(1310,118761685901462),(1312,15571149026),(1313,11843201538727830872090),(1314,8634058125577939419334),(1315,8707921672962785788108),(1316,113813078065206),(1317,68916852234211894783967389),(1318,11843318655411913613344),(1319,3514711),(1320,30225064149931420949954570),(1321,120409073909919),(1322,14497276114),(1323,13960339658),(1324,136901412388918),(1325,118211594543306),(1326,9150512907648506642489),(1327,8670996659067816632462),(1328,74960116241692341310070841),(1329,13356171447),(1330,1396214294466838550),(1331,101167352135847),(1332,8855328947281171587153),(1333,297268914910617610),(1334,1008911880251736097),(1335,1116998273187889209),(1336,542278793642921171429886263318),(1338,29319845686895725909377038),(1339,1008911880251637793),(1340,927843788423290895),(1342,1117026313418997970),(1343,1058448728716075162),(1344,36573843362462369485094944),(1345,945838393240854617),(1346,1094503917571096746),(1347,109412145684622),(1348,86867928686625),(1349,1117024664621220025),(1350,299615645461891771489036132384),(1351,34155069322960886986653713),(1352,68917073739274662092333259),(1353,47521665582370969321850612498355675154),(1354,127008023134358),(1355,71946493676246668789299004826024402958),(1356,9150666030035837517881),(1357,8966176092744169758924),(1358,8855495625552529318092),(1359,118761685827607),(1360,869290946491195534),(1361,1121521666105204940),(1362,117659958239255),(1363,132503365484598),(1364,95662813470735),(1365,133053457629343),(1367,120960977551387),(1368,39881018525342561399556333858569052186),(1370,34155991687204313848217632),(1371,66498742345067554189582476),(1372,118211594076303),(1373,931039717331005828323848421448),(1374,136354476007629),(1375,11806353092076122865689),(1376,74962366992199753001500882),(1377,10551785325185745502233),(1378,1085463728873414798),(1379,12619095211475735314502),(1380,127008090284182),(1382,1085496717980950733),(1383,86871888371745),(1384,127008023134391),(1385,986394433817034909),(1386,133605361385687),(1387,101167352111263),(1388,1058449279075868826),(1389,127008761258150),(1390,1121529913046163637),(1391,133053592027315),(1392,12214255646),(1393,436897546729029661),(1394,73451099037210425460940954),(1395,1117010367546597430),(1396,127008761258167),(1397,8855473096552094556231),(1398,8929070911221921120426),(1399,1089973926376063130),(1400,29319845686869884500394006),(1401,3579060207452397232153),(1402,12654903332112488210463),(1403,123155906691105),(1404,136901411995702),(1405,1008921775722152029),(1406,130306826453197),(1407,8412701700842472407194),(1408,1094478076094898330),(1409,1026938926433222798),(1410,15436873824),(1411,109413152407694),(1412,1085463728604979342),(1413,1013412731167154318),(1414,936862535235526815),(1415,1094478076094881962),(1416,8670987648019868508330),(1417,8670987648019868377263),(1418,136351924887641),(1419,1040428282691272873),(1420,11812593834),(1421,1035914782559445025),(1422,113647550457459571793002552),(1423,118211460325521),(1424,8966144560948835467414),(1426,702614872546091036),(1427,118761685827751),(1428,571996609764109550677863374870),(1429,864795044317855900),(1430,864795044317896860),(1431,8412701699742960402574),(1432,1094498968359354550),(1433,8634058125027579388063),(1434,1094498968963571890),(1435,1094498968963571893),(1436,16242319480),(1437,8966135553749580988598),(1438,1040432681274695830),(1439,133605361377423),(1440,1058448728514699406),(1441,118209245347999),(1442,118211795869846),(1443,67707557569739948162424879),(1444,127007553347743),(1445,8929093429220057890970),(1446,34155733432787282182799377),(1447,601708682971479263127449272524),(1448,14430126223),(1449,279794095952418218034696757270),(1450,128107534688406),(1451,195611453197918226425913270297),(1452,8855495625552529277082),(1453,15503999119),(1454,8486322008206566809616),(1455,127008760971415),(1456,1116978477548707933),(1457,8486430102296889712670),(1459,8486511180284925698087),(1460,6899906536318566621334),(1461,56524034363536096271450254),(1463,12322888959833724805134),(1464,1053965470992179231),(1465,1085468127255675049),(1466,12617969311018801094687),(1467,100949106403997718168330257),(1468,1013412731167154326),(1469,1585320401054203933),(1470,8855364983772758269967),(1471,26296202859679909463449614),(1472,12322934001327489499150),(1473,7464719088311590788609300706492448),(1474,1117026313418735794),(1475,7600923336362504347663),(1476,1089968428347293712),(1477,133052987965608),(1478,1089977224776786095),(1480,986391134678106271),(1481,102816149790893),(1482,342314806319341578),(1484,864790096045736000),(1485,1117026313418776754),(1487,36574286124867380446691360),(1488,1094503917571063974),(1490,1094503917638443174),(1491,102816753819818),(1492,91282754799957861403582502),(1493,121510666354899),(1494,837765749569536142),(1495,842269349196808334),(1496,15237402448290388369434),(1497,1080977166776803345),(1498,1116978476005138460),(1499,136354072371289),(1500,1035941176475836487),(1501,833266548525547670),(1502,1058466322848006215),(1503,118209245339802),(1504,102265050898493),(1505,102258272624663),(1506,1058448728111824942),(1507,986391685037899935),(1508,71032804631087402815512730),(1509,119857237205085),(1511,8486321976872633163830),(1512,91819959640206),(1513,1058470170803527855),(1514,1892581),(1515,12618036865563303231567),(1516,123159933321309),(1517,1080950782457413665),(1518,96768768680081),(1520,792729753094504593),(1521,96218677321873),(1522,6641602578040792817697),(1523,11812593815),(1524,12987016787981905813536),(1525,13577348635934797389872),(1526,9150454359204419666040),(1527,819741997962567710),(1528,1089977225380847784),(1529,990912328639144093),(1530,8670987648569691291822),(1531,106113476198430),(1533,255042247670909137507758366745),(1534,601709891897330404602477609114),(1535,102266795450391),(1536,120406858768467),(1537,8670996655768945770638),(1538,7600761199081552486428),(1539,8486466157489234174016),(1540,100949475365900790123339790),(1541,1058467422225785007),(1542,31133086873891927057096778),(1543,12349530255),(1544,7084252339176946802713),(1545,9150666051479267508390),(1547,12617969311017995788313),(1548,114363102257303),(1549,36572404390318332344270870),(1550,1080993118353195178),(1551,1116991675178483832),(1552,129205167063215),(1553,1026926830597660840),(1554,100615985537169),(1556,8412728729038313152669),(1557,124806650757288),(1558,8412557571359201657000),(1559,1089984369185923153),(1560,13872496542763753201720),(1561,1058452027854938273),(1562,1099011914909573335),(1563,15089733908563597959195),(1564,990912328102273181),(1565,1950076232918024206),(1567,1058455326389821582),(1568,8412557571909225906343),(1570,68613513974664914764382374),(1571,1035883995227152407),(1572,1040432681274720431),(1573,8486322015906839584791),(1574,13208413754460270772262),(1575,1040437628540108969),(1576,864776896872423488),(1577,129207314809039),(1578,129207314800721),(1579,8671010152272834715817),(1580,103371643899028217363316815),(1584,8486430115490425069607),(1586,1117015863359905820),(1587,117651435413527),(1588,117660227715095),(1589,8485749997727039873047),(1590,11806425149669288181789),(1591,1008905284121591904),(1593,38219483530618670629929661365341126678),(1594,9150620988537844391975),(1595,1094495120404390089),(1596,133605160050901),(1597,279803768724178316658479456278),(1598,12322780866295170981919),(1600,11437373169657520111647),(1601,8966176086146227331247),(1602,8966176091094701007063),(1604,1094498966815842487),(1606,1116958680500396061),(1607,96768768680078),(1608,10551749296938616569873),(1609,74961665921321318558793817),(1610,10738720922),(1612,26296534901072137126412313),(1613,279803768576640410460558196758),(1614,1117015867253014617),(1615,120410079993939),(1616,1008911880117420065),(1618,11806461196059701379097),(1620,133056142368967),(1622,68915671633582329186009230),(1623,8670987648569557074094),(1624,1089990971021189270),(1625,108505556931442743001415728),(1626,85771571175457),(1627,118208238706842),(1628,136352328237113),(1630,113810125045910),(1631,15772459210),(1632,14497276047),(1636,128655746146337),(1637,15827815375333176762400),(1639,648554082684100624),(1641,279803768724178321057532600345),(1642,1080983771161567313),(1643,7600923336367873310753),(1644,123158188507169),(1645,16926990787607296603275286),(1646,11806425149670160793647),(1648,11807033199941621514272),(1649,10588822942266880737311),(1650,990912328102273183),(1651,968376735967207581),(1653,864738961506164759),(1655,8855473083357954695207),(1656,279803768724178326555627741209),(1657,102261091213343),(1658,101167352111254),(1659,1400667868462891030),(1662,864791189852258327),(1663,86441406191734919298015257),(1664,8080642294215360282803),(1665,1585388571379499040),(1666,2398324453952576544793),(1667,11843201539279130247199),(1668,96722736381154319414001696),(1670,10551929459065653248025),(1671,96722736381093845670412320),(1673,106115422871725),(1674,15237366406848918536209),(1675,34154552728566677006180377),(1677,12987016787981905428497),(1678,12987016787981637378080),(1679,127007485976746),(1681,12986944724889504055321),(1684,10552627581337849225230),(1685,11142342363015744405542),(1686,12619095210924838141970),(1688,708174850121096000172169289742),(1690,1932097572630560800),(1691,2398324455051618361358),(1692,279800745413397015364444094489),(1693,299615645461810701747874029590),(1695,12618009843414642122777),(1696,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546919 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc2f788fb0d3d 0x301c3b783870dc6 0x4c5d08771167e 0x13121dcc32b0022) (w 0x182c3a885a70986 0xcc21c833506ea 0x1d42212cb3f0ede 0x13163df87371386)) (q (w 0x10c44e1844b0179 0x28ec51483350e6e 0x13141db8425015a 0x1b8c008800f0066) (w 0x17be3b98b3f0ede 0x238425885b10e3d 0xd2c19089b30666 0xcd45b784310702))) (q (q (w 0x168c51d898d1146 0x109407380ad0b42 0xcc1db83e90796 0x1c3b587750eee) (w 0x1dcc3bc876f0dc6 0x301c1dc85ef0802 0x1dc4195876d167e 0x440098ba1070e)) (q (w 0xcc1958c07098a 0x1dbc1c386e3001e 0x4c5d08771167e 0x112c07b43218022) (w 0x18c4314883a8657 0x28cc281847b0aaa 0x20944c6864b093a 0x1df45b7860511e6)))) (q (q (q (w 0x15bc48383810f02 0x1dac3ba84750ad6 0x228c14c80e88697 0xfc430e86190b4e) (w 0xcac1a5840119d6 0x1ddc4b6876d180e 0x2e843bc876f0dc6 0x2cfc1908cd901ea)) (q (w 0x4400983870ee2 0xe8c0e342998066 0xabc5154321874a 0xd2e1578b0e8657) (w 0xe1e271886709d1 0xee6253854b0bf5 0x163206dc24301b5 0x27465e4243816e))) (q (q (w 0xfa611887508797 0x10961b5811d0f91 0xfa41b5811d0efd 0x4743f943e98462) (w 0x218c3f9449d86d6 0x2a5a262c36b023a 0xf2a281c1ef006e 0xf8434843cb8176)) (q (w 0x9424084e90332 0x103454543e1815a 0x255428a800f181e 0x5dc18a881d13d6) (w 0xf82206c33f14ae 0xcfc1e380b90222 0x131424e840d0df2 0xf2c1b5811d07d2))))) (q (q (q (q (w 0x5c5b484e88223 0x25541e384810032 0xdac08e833f081a 0xdac08e87f30092) (w 0x99453141118222 0xf2e2a68876878f 0xfb2088c1110849 0x8c41cc43e18812)) (q (w 0x103626886ea8733 0x1bea212c1db0f91 0x138a24ec6b50202 0x2d320a2c733028a) (w 0x44401f44c5872a 0x13a607b82cc89a3 0x1fca2a6c00f0af1 0x4746078cb112aa))) (q (q (w 0xc4c051836b007e 0x134449f854f09a2 0x1d743a98a9689a3 0x18ac2c581d10276) (w 0x1da420486e108c6 0x15e659f8b028a9f 0xdac3f9811d0ec5 0x25541e382ca8b1b)) (q (w 0x2f0431580530bca 0x10ec2268465017a 0x1d6c3b383c110a6 0x2bfc1de811107d2) (w 0xe7c1cc8cbf0cee 0xcfc52b8381074e 0x4743ac416d82da 0x16341b5816d0f92)))) (q (q (q (w 0x76e0ed87f282db 0x26aa1ccc96b0049 0x27542ba439f8146 0x26ac5a2811d0792) (w 0xdac08880a30626 0x15e21dec4d10462 0x2abc0e543c78146 0x1d6c2a789190876)) (q (w 0x1b84012896d020a 0x154009867b12e2 0x1d9c019804900a6 0x72e3ac8c53067e) (w 0x13c0e58a5f0ae9 0x13443b383c707d2 0x5b41de87590462 0x181c2ba41cb83b6))) (q (q (w 0x1d9c3ac81cb0782 0x5b42688231077a 0xcfc3e0416d83b6 0x5b60ed816d197e) (w 0x189a0e5c2230551 0x7945c943bd89e6 0x251c1678bc1004a 0x88c36b43c78596)) (q (w 0xf2635f887714ce 0x1b121f4c11b0229 0x2cac56c44f386fa 0xf0c36b454f94fe) (w 0x2c7c36245798d92 0x1b541c0838b1372 0x16c65f380248b1b 0x17be0ba8ba10dad)))))) (q (q (q (q (q (w 0xe2c4dc86410d89 0xdfa303c6d50702 0x18c602486279126 0x190623c826f0d29) (w 0x1904365471f83f2 0x7c41e486bd0ad6 0x15b436085690daa 0x942f786d28eef)) (q (w 0x1b2c30383e90eee 0x15b436085690ad6 0x181e4bc86948bdf 0x15a436a838b05fe) (w 0xf2435e856d0d82 0x15e4363856b0d96 0x19cc4dc871e8eef 0x1b042b586cb1942))) (q (q (w 0x1b541e486bd0ada 0x1ddc36286310ad2 0xdea2f7c5ef0da2 0xe2c36286319126) (w 0x1b542b586cb0702 0x15ac36586070ad2 0x15e436383c90d7a 0x1b042f7801305f2)) (q (w 0x14c35b45798ada 0x1b445b785f50d8a 0x445a884ad0d8e 0x55c29445ef8066) (w 0x9bc04982cf049e 0x1b5420e86950d8e 0xfa41e486bd0ad2 0x15ac2b686cb0d82)))) (q (q (q (w 0x94605845c8c0f 0x92090c59b0242 0x320c044869512ca 0x1b44090804f07fe) (w 0x148c34784770432 0x1b2436b86d30a3e 0x17bc303885d0d8a 0x175c47988c9101a)) (q (w 0x18ac31085e50b4e 0x10042a5854508ce 0x1af42b486d50d9e 0x1b041f483c90d7e) (w 0x15e42b5856d0d96 0x302c55486b68243 0xcd4218846d08ba 0x15ac3658b6f1082))) (q (q (w 0x1b4c36485690daa 0x20b42a1868e88db 0x1b5c369846d0da2 0x17be30b86b688db) (w 0x181e57d8949015a 0x221a38fc43b1796 0x14a417f88270ab6 0x11dc25889930da2)) (q (w 0x14b417585530d1e 0x1b2c36083e905de 0x1b4c36b856b0ada 0x295436385690daa) (w 0x10ec303452d8af2 0x23cc2d3862108ca 0x1b24296846d0c16 0xfa435f83c90d7a))))) (q (q (q (q (w 0x15ac2b686cb0d82 0x15e40908a550d8e 0x188438f846488db 0x1b2c30588f30b4e) (w 0x189c362452d8ad6 0x1cf434a446d88da 0x12402a86b712e2 0x154e01986c100a6)) (q (w 0x1b445ad85990dad 0xcc2a986c516de 0x2954363852d08da 0xf2435e85690242) (w 0x1b2c36083e90d7e 0x4862bc856b0ada 0x6400985290c81 0x1af42b486d50242))) (q (q (w 0x1b2c36083e90792 0x18c2090c56b0ada 0xe2c4dc86c50092 0x15ac36581210702) (w 0x2bea090c5690daa 0x13ba1e4cbcb0786 0x1b2a236c1e503e2 0x15b4360856b07d2)) (q (w 0x119413d86c48a5b 0xf1c2f1889f17d2 0x15a436a856b0d96 0x484132856d0d82) (w 0x1b042b586cb07d2 0x144656427b8ada 0x48436788f10312 0x8dc0d180348aa7)))) (q (q (q (w 0x9ec2a98579974e 0x15e4090427b8242 0x1b1406986728af3 0x23c0c6822917ba) (w 0x15a436a86bd051e 0x484132856d0d82 0x29341e3428f8d2a 0xa3426888f10d8a)) (q (w 0x15a436a856b0d96 0x484132856d0d82 0x15ac5368579051e 0x9ee13d86b70ada) (w 0x21a4362814108f1 0x9942b586cb07d2 0x15b436081f10242 0x15a436a827b004a))) (q (q (w 0x339435f41418d7e 0x10ec2b586cb1796 0x109c072427b8282 0x1b141e385db0b3e) (w 0xa1c14684d102aa 0x15b436085690d9e 0x14b4056812104ca 0x10d413d80bd0d6e)) (q (w 0x10ec2b586cb1796 0x2ec4363428f8282 0x1b5c16588570bb6 0x1adc14786bd0abe) (w 0x9942b686c104f6 0x2f2c21a80ad0242 0x50421d856b0d96 0x7e423c41418a5a))))))) (q (q (q (q (q (q (w 0x14b40a086731372 0x15a436a856b0d96 0x484132856d0d82 0x23c213dc8930283) (w 0x15e431a8cad0312 0x19cc0198043004a 0x1b3c13d8a8f140e 0xcd409085690daa)) (q (w 0x224a13dc1410d6e 0x1b2c13d828f8716 0x5042b486d50ad6 0xcc5c0889284f7) (w 0x93435e4427866a 0x109c079808904aa 0x1b2405d85010432 0x1b2c2ed88b711e6))) (q (q (w 0x15b42b486d50ad6 0x9560a0812104ca 0x251c1e385530049 0x15b4360856904aa) (w 0x95613d812104ca 0x95449780bb0d91 0x2eba12ac12104f6 0x2b4497855300a2)) (q (w 0x9ee090852d04aa 0x940f8828f08f1 0x1b542b586cb04f6 0x9942b686c10ad2) (w 0x9ee29681410242 0x1b144798a191701 0x23c41e384d10bb6 0x15ac365828d04a6)))) (q (q (q (w 0x99436085690daa 0x24bc2808141066a 0x4842968255015a 0x50613d86b70ada) (w 0x89c2c683c908c9 0x22dc44f88f7009e 0x1b2c2b485db0bc6 0x140410c82650ad6)) (q (w 0x14b412a80ad125e 0x9ec35b856d0242 0x1b4a0a0c1410d7a 0x251c0f280251842) (w 0x15a42968141059e 0x484132856d0d82 0x52c4d341218d7e 0x94e59286ca8283))) (q (q (w 0x1efa12aca55009d 0x12a213dc2f90066 0x5d45ad81e10a2e 0x3d40768a6c851f) (w 0x10f21e3c45f01fa 0xfb4440831b02f6 0x2bec14f83b70432 0x1b2c20486c30d9a)) (q (w 0x17ba0bdc1210db2 0x23240bd80ad0176 0xa942f285a70bae 0x22e441b86630cb2) (w 0x1af41d680fd0a7e 0x15c436083e9109e 0x1b642b786cb0812 0x22e20bdc6c90242))))) (q (q (q (q (w 0xfa40bd8bc10b92 0x1b2c20485710d82 0x5ee09086d90ade 0xc6e09085c90db1) (w 0x55c24d82f90b59 0x209444083ed13ae 0x176c2ef88b71192 0x1b2c20485710d82)) (q (w 0xf2609086d90ade 0x275c24d831f0305 0x2324412888107da 0x18ac31086230bae) (w 0xb3c155856308c6 0x1af41d683c90596 0x8641db86bf109e 0x149c29585210a3e))) (q (q (w 0x1b6435c840902f6 0x1b2c1f484ff0242 0x5ee2b785710d82 0x31920c1c88314a9) (w 0xf0c364431f8242 0x484213c1830793 0x1f120bdc17b009e 0x54257443d90c2)) (q (w 0x2d7a268cac9062e 0x103c34a4501802a 0x100426886c70a5b 0x2c72268c1210db2) (w 0x154e09086d90032 0x13442a989770951 0x48436c85df104a 0x7c40ba86ba89a3)))) (q (q (q (w 0x2d6c26882c90a52 0x134618d817b0daa 0x19cc03281bb06c1 0x3d40f281f908da) (w 0x1af20ddc2cb0592 0x177c4e086bf109e 0x55c008800b0376 0x5ec36a84b30636)) (q (w 0x48436c84d10da2 0x158e0f288e88aa7 0x1af410d8beb0d76 0x1b4c427852b0aaa) (w 0x209448986bf1862 0x177c2f088b7101a 0x5ec36a84b30bb6 0x1aea10dc1210db2))) (q (q (w 0x7e40f88673008e 0x154c10d82c90a52 0x5ec36a84d10da2 0x7e455a421b8636) (w 0x4844278bc08637 0x5d431f44d18436 0x2184369452b96b6 0x2fac0f28c208aa7)) (q (w 0x1b64326855d0da6 0x1ada2bcc6d50242 0x14410c86c711ee 0x10042a985211982) (w 0x30c42a081570a4e 0x15e441288a91382 0x2f0429586d10966 0x1b6426886bd075a)))))) (q (q (q (q (q (w 0x86c0bd86d50242 0x19342ae8bea89a3 0x213c35e815f1382 0x940f8821b1782) (w 0x5ec36a84b309a2 0x61210dc1210db2 0x213434a418582ee 0x2b2425885798d8e)) (q (w 0x55c00c85fb094e 0x14040c286bd0db2 0x4840bd821b0da2 0x3d41b08672894f) (w 0x1794489886d04fa 0x150213ec6630cbe 0x1b14363827d0a5a 0xc5c25881490322))) (q (q (w 0x12a4609800d062a 0x6141d684a7095e 0x86c3688b5b0a02 0x48436c84d1004a) (w 0x2b920c2c17b0daa 0x1b24112829b17fa 0x52c0a48b85183a 0x1b3c00c830f1826)) (q (w 0x4840c286c10462 0x55c2bc421b82f6 0x86c42a84af16aa 0x1b6436784b10da6) (w 0x1af4090817b0a02 0x29040c286c10462 0x57c43086ba8437 0x212425086d30d7e)))) (q (q (q (w 0x34fc34a427d8c32 0x15cc36582310d7a 0xd86213804e861f 0x8c435e827d061e) (w 0x1b4425981850d82 0x1b640bd86d50436 0x4c00c82f90242 0x1a545678a04861f)) (q (w 0x48436c858d0b92 0xe2c27944278daa 0x9f41f844a18702 0x1b244aa86c505fe) (w 0x1b6425986d30812 0x27c213427d8242 0x6c044827d009e 0x2cfc364427d8daa))) (q (q (w 0x86c368830f04fa 0x8c435e85730d96 0x109e0bd81850d82 0x155c2ad88290b65) (w 0x1b5436884b31086 0x129e09086d90812 0xe2c4dc80490d89 0x9f421386c7094e)) (q (w 0x8c435e817b0daa 0x61436085730d96 0x109e187821b0da2 0xd842b984a70d95) (w 0xc3c21380110942 0x5ec36a81210436 0x61436085730d96 0x12bc25383608437))))) (q (q (q (q (w 0x34003800b0942 0x1b042b986cb0436 0x4840bd86d5030a 0x241e483fe82f7) (w 0xcc40cb84d8830b 0x6160068184832f 0x78443e818f042d 0x1aec3628553175a)) (q (w 0x127c1c4815f05fe 0x1af41d685291966 0x12cc2b986c1000e 0x2c0cb84ad0da2) (w 0x1b642b786d5001a 0x270c35f421b8242 0x5ec23b821b061f 0x2400581850d8e))) (q (q (w 0x65c25684a68437 0x1c00684ff0942 0xcc609086c70016 0x48413282610759) (w 0x2c004830e86c3 0x128643086be884f 0x227c32c8981101d 0x1b142cd863b101a)) (q (w 0x128435d86c912aa 0x125423f84270d7a 0x1b1c2048007001a 0xd841f481210db2) (w 0xcc436a85710d82 0x11dc0c2821b0d96 0x616005800902f6 0x5ec0c285990da1)))) (q (q (q (w 0xb3c18385f4830b 0x86e2f285a70bae 0x129c02783c314b5 0x224c3648a570702) (w 0x5ec36286d308fa 0xbe4423430789fe 0x100413e815f0b92 0x2b5459f89990d76)) (q (w 0x1af40c286d91906 0x48422f85750462 0xf0c0bd847d0da2 0x1b4425986bf0d92) (w 0x129c02781210db2 0xc1c1c5817b08fa 0x26a213ec6d309fe 0x13c1e187fd132a))) (q (q (w 0xbe44b686c505fe 0x5ec23e86d10d9e 0x1aec0f88cb2860f 0x1b042618047075a) (w 0xc1c1c484b30ae6 0x1b6423e86d108ee 0x1b2c35f86d30d92 0xcc6090817b04fa)) (q (w 0x1b6461885590375 0x16c1d641bb8242 0xcc4339436184ca 0xd8465981bb03f2) (w 0x18f440685e50cb2 0x1b4425983070712 0x1afc36986c908fa 0x9f436585730d82)))))))) (q (q (q (q (q (q (q (w 0x5ec23b81210db2 0x88c35f41bb830a 0x6642cf894284fb 0x1adc021823d01ca) (w 0x154405686c90176 0x97c13286bf023a 0x55c0b886bb04fa 0x15bc36583e9061e)) (q (w 0x6ec36a85710d82 0x1b440fa86ba847b 0x474369847d10c2 0x1a5463286b70d7e) (w 0x54007809d0d8e 0x5ec090823d0146 0x6ec36a856f0d96 0x1b042b78252847b))) (q (q (w 0x94e0dd86d50ae2 0x1b645cf855f1171 0x8f41d6856f0d96 0x1b542b886c10242) (w 0x9f629185270376 0x9f4200840904a9 0x4842b786cb0db2 0x2dd212ac1bb0daa)) (q (w 0x1b1c10d83078c3a 0x1b2405d83c30d6e 0x48411e83ad0d7a 0x6ec36a85710d82) (w 0xf24027430f876e 0x95435f830f0812 0x1b542b786cb0db2 0x95612981210376)))) (q (q (q (w 0x6ec36a856f063d 0x227c2ab8462863f 0xa9416588b90bc6 0x15bc36586d9053e) (w 0x1b04090823d075a 0x1afc0dd86d50ae2 0x95612a8253063e 0x18ac2f285590595)) (q (w 0x2bec1e38463063f 0x15c4360823d075a 0x95428e8a8304a6 0x1b542b786cb02f6) (w 0xcc609086d90376 0xc7e231831f173d 0xc7c5ec80bb0d7d 0xcc405685610d6e))) (q (q (w 0x1b0411e83ad0d7a 0x2a0c10c82530ae2 0x1b2c0bd82550a3a 0x1b640dd86d50ade) (w 0x83c03643318242 0x2ec1c08c05026a 0x1b1435f8a1f0442 0x10c419a8b511356)) (q (w 0x1b3c21d8bd915f6 0x2a0c1298571030a 0x6ec36a856f0d96 0xffc17c81210db2) (w 0x95428e8331009e 0x1474541831f02f6 0x5ec36c825304aa 0x8f41d6856f0d96))))) (q (q (q (q (w 0x1b542b886c10242 0x130418f417b8376 0x86412683e9116e 0x1af42b786cb0db2) (w 0x1b04090823d075a 0x2240dd86d50ae2 0x179424c418582f6 0x9f212ac61d1192)) (q (w 0xa945e0829f061e 0x6ec36a85710d82 0xfbc363427d830a 0x15bc5ec82550786) (w 0x148c1db817b0112 0x1b6413e88b90a4e 0x1b04090823d075a 0x6140dd86d50ae2))) (q (q (w 0xb2c2f1889f08c6 0xeb42b786cb04fa 0x15c43608121047a 0x94c5da81bb0daa) (w 0x6ec36a856f0d96 0x3ca090c6d70242 0x5ee028817116d6 0x2c0a0c2c41710d9)) (q (w 0x107463c41bb802a 0x123402988d6847b 0x77c1a5848084a7 0x68c4ae82091036) (w 0x1aa442687d883bf 0x12743c0427d8e82 0x9dc10c807c861f 0xcc62b787f6863f)))) (q (q (q (w 0x1e9c34883270599 0x5d42de80fb055a 0x2e437c86d71a3e 0x2b424087c9178e) (w 0x20d2156c1a30542 0x18e42f685a3066a 0x347c07c87a7185e 0x2f1c05c86f90dae)) (q (w 0x68c15080ad0f92 0x30840f282071712 0x1fdc1608c5717e2 0x1aca193c50f0902) (w 0x2740bd43619a0a 0xf1e0948c94875b 0xf1c21d8d1b0fad 0x171419a889f086a))) (q (q (w 0x4ac0f981d1114e 0x15c43fb8691185e 0x1f2404580bb0e62 0x6645a543c78f4e) (w 0x8c43e480bb078e 0x300a1e3caab024a 0x1f2405d83c700a6 0x3b21e3c7e70fe6)) (q (w 0x9dc2ff43c9824a 0x105e2b487f687d3 0x1fcc3e48c030f4d 0xc742768033083b) (w 0x1fdc3fd81990832 0x15b40458aef0fae 0xb7c0f285730ae2 0x8c43a6808f0fce)))))) (q (q (q (q (q (w 0xcc021841c884f 0x8c43a687e700fa 0x1cc421383e901ea 0xf1c37c82190e9a) (w 0x8c4113823715be 0xfa62048b7a844f 0x2882113c2270d65 0x1acc0478ac304ee)) (q (w 0x8643a6856d0ff6 0x2b411883c70df2 0x89c3e480b90dae 0xe4c1c8807e844f) (w 0x118c23380a907aa 0x37c13b8419126e 0x15b43fd827700fa 0x167c41285930c42))) (q (q (w 0x1e4c04780e70b42 0x1acc118874d0fca 0x7a403a848a80ff 0x175c0e880a9049a) (w 0x18ac5cf858b0b2e 0x6640bc8b7b088a 0x27cc36b82a317e2 0x10643e488310176)) (q (w 0x1fec13b85730fae 0x1acc11382310e9a 0x15b4398807f0df2 0x245c07640758fee) (w 0x18542aa883681bf 0x49434881f3072a 0x1fec13b841901be 0x2242b987d70ada)))) (q (q (q (w 0x1d3403f86f900ea 0x1cc43fb86b30462 0x49409540758116 0x1f2405d80ef1806) (w 0x1cc401987e70fe6 0x32a454e407f80ea 0x1f243f9833b12aa 0x1e9c01b86910066)) (q (w 0x1d403f86f90086 0x1d63b385710e62 0x2e7c03fc5590109 0xa0c20c80df9262) (w 0x1d43bf86b30236 0x89e04786a482f3 0x5b43d3855d0f65 0x1cc442288d30e9a))) (q (q (w 0x105c03a877f0236 0x314c3d343918bca 0xe042b487f717d2 0x1fcc1c8862b08ca) (w 0x1d43bf86b30236 0x2ce21c8c1790ff6 0x156c2c3439382f2 0x1dfc08d855f078f)) (q (w 0x5b43d3873100ea 0x2b456143d5882e 0x30e421a86f90dae 0xe2c23c441799ca) (w 0x1d43bf81f10236 0xcfc20b441d8e62 0x176c2cf841d0f4e 0x9bc1c987f7108a))))) (q (q (q (q (w 0x1fcc01f83d50e9a 0x5e43fd83910876 0x1dfc359811b0e62 0x1f5a0bcc7c900ea) (w 0xe4e0bc83918ade 0x1dfc04ac2830129 0x105e05d876687ab 0x74437c80331806)) (q (w 0x13ac27381991016 0x20bc489833f0afe 0x247c2ed85e10f92 0x1f9c1c987f707aa) (w 0x1cc40f781790fae 0x1dfc3598691022e 0x6c45ca43d580ea 0xdc402f8029069e))) (q (q (w 0x20bc479858f03a2 0x7bc48f85db0bc2 0x25439880750efe 0x1f5c1ea87a70256) (w 0x1a4408b873102f2 0x17e03a877f0d66 0x17c1c08c530f91 0x2546178330812b)) (q (w 0x17e0bc87d700be 0xbe40568bc9153d 0x1a9403c80e50f72 0x1e4c38a804319fe) (w 0x176c2cf87c90fce 0x1cc41c987f710da 0x1acc0bc87d70116 0x3ba03cc0750efe)))) (q (q (q (w 0x1be40938045082e 0x1f5c3e4805f00f2 0x1cf437c407982f2 0xd043a6804d0066) (w 0x1e9c1d2816d067e 0x1fdc0f887c900f2 0x5e43eb87310726 0x17c03a877f0d66)) (q (w 0x5e42b587d6809b 0x1acc02682830ff6 0x1363f980750efe 0xfc202fc01712a9) (w 0x29d203ac2ff0812 0x10e421983350876 0x1884681843080f3 0x394503859f066a))) (q (q (w 0x24f204ac079015a 0x157c44d85a9132e 0x140c3158465088a 0x141a095c03703de) (w 0x1dfa0bcc64b0aca 0x82c3fb41b1859a 0x5400788608663 0xe4e02687f3069f)) (q (w 0x6c21eac277049d 0x305a0d8c1e50412 0x6c40264417881e 0xfae1f583728363) (w 0x1884166817908c9 0x8405941798bb6 0x7f41018b8a8167 0x8dc46d441d809a))))))) (q (q (q (q (q (q (w 0x1346848766884f 0x34c2245c2710116 0x1d9a24cc04d0066 0x127602687f31842) (w 0xcc216ec2dd0099 0xdac02688850716 0x178c2ad8d348663 0x2e243fb82cd0cce)) (q (w 0x22c02680590416 0x166152849d03ca 0x6fc0a582af042d 0x23cc16a88ea855f) (w 0xcc333817909d6 0x2e2c1008b410efe 0x22c02684ff055e 0x6fc15281e50fe6))) (q (q (w 0x16624e833100b2 0x227c15a896108c9 0x6c410285e31716 0x13419880590fee) (w 0x12740df82a50116 0x2f4c68f848080b3 0x1f2402c87a7067e 0x16602687f30346)) (q (w 0x2ecc3d38d1502f1 0x1a4408887f70efe 0x10744a08aed171a 0x12740f2808b0fce) (w 0x2f1c37c8ad9015a 0x1343f981a300b2 0x11144c341798f92 0x177434887a70363)))) (q (q (q (w 0x22a412881570b7a 0x1d3404d86170b42 0x22c1f38179043a 0x1be414e8219015a) (w 0x2e436b81a3178e 0x1343f9805915b2 0x2b40d841798f92 0x1b5c0d18bc70df2)) (q (w 0x1fcc02c8ad90172 0xd820d8c7c9009a 0x1a445c485bd02ae 0xabe0f287f3009a) (w 0xcfc189805506fd 0x874157874c85ab 0x1e9c0d88691083a 0x1be40bc87b905aa))) (q (q (w 0x68c02c829d178e 0x12743e487f3009a 0x152c39440598ece 0xfc4397846682f3) (w 0x16842cf88c30c42 0x87602c83908363 0x61e0c881870959 0xabe02683270fe5)) (q (w 0xcc602681750b79 0xcc4617866f042d 0x6fc16685db11e6 0x143c0d182ad054a) (w 0x22c02687a70fe6 0xabc3bf87f703ca 0x12b2045c21d0ece 0x13dc0ec84210e52))))) (q (q (q (q (w 0xe4c0458311112a 0x1643eb87e70ece 0xb7410e87b9009a 0x15544db408b8ece) (w 0x21fc34886b30a36 0xcc24c8d290f4e 0xe4c02c87d7009a 0x1be210ec74d04e2)) (q (w 0x55c10b8c8110fe 0x25744308b4112d2 0x22dc4128913043a 0x176c2ef85e10b3e) (w 0x15ac3fd848b04e2 0x22c02c87d70e9a 0xc9c3bf83930fee 0x2cf2045c767009a))) (q (q (w 0xe4c0458173188a 0x1343b3850f0346 0x30840f282ac8117 0xc9c287877f0116) (w 0x1f5c2b7804d0ece 0x1d9a02cc7f300b2 0x120402687f30a1e 0x87c4a0404d80b2)) (q (w 0x38a02ccc4906da 0x3214353408b9526 0x87635786ab0d66 0x191a0bdc0a102f5) (w 0x22a453242ad824e 0xb765d0804c855f 0x191a193ca1d08c1 0x90c353433181ea)))) (q (q (q (w 0x2a24160811501ea 0x2cd402641158d52 0xdb654d8ad486c3 0x8c407a84fb0521) (w 0x8ec569869c8523 0x14d41e1865a8477 0x1a7c2b6823b0a66 0x88434e423b822a)) (q (w 0x8ec35983c30a46 0xe4e5f988228723 0xe4c4028b3f00d9 0x1aac1e1852314aa) (w 0x84416f81930d66 0x8c41c8856d0522 0x1a7c07a86470d2e 0x8ee11d86a9022a))) (q (q (w 0x1a7c11d82b30d39 0x90c57b423b822a 0x44a11dc0f50476 0x8ec56782918c8e) (w 0x1cea11dc6a901ea 0x9f21c8c6790072 0x2d9c3e887d50966 0x24c3a5427d8fb2)) (q (w 0x25cc3a043938d62 0x32040bf81d2883b 0x170c2d088a902b2 0x23c10e417f8b46) (w 0x3ca240c70b08c3 0xe8c1bd448b9572 0x11dc292804c86f7 0xcbc4d94499876e)))))) (q (q (q (q (q (w 0x1184633432f8056 0x127601c8c0888c3 0xd21f1c38f07c5 0x1772250c1a30536) (w 0x1543f484a10376 0x323436c41bb8ed2 0x168415780348943 0x1bec250809b0c2e)) (q (w 0x2b449180bb0172 0xabc4aa87ca855f 0x1eec0ab81110e9e 0x177400c80550376) (w 0x6ee02a896a8223 0xa8460f805512d1 0x44608881bb097a 0x206c5f6816703b9))) (q (q (w 0x4044b341bb8fd2 0x23c0dd87811972 0x1d3c37d82a50d6a 0x8644e282a1097a) (w 0x1444b441bb8546 0xabc4b58c1e855f 0x12f415081bb00a2 0xa5401a41bb8ff6)) (q (w 0x1e8c17f87ea855f 0x129e08a869e8943 0x7060e081bf156d 0x1a5a254cccf0ce9) (w 0x45e2548117020a 0x4ec09e81391265 0x12a626687aa827b 0x13063b283890ec1)))) (q (q (q (w 0x133656085310d1d 0x132268c8ef0099 0x87c02643c38786 0x886110804c843f) (w 0x13226cc5210099 0x148c02644e78a3e 0x11f623e804c89e7 0x13227dc51d0099)) (q (w 0xf0402643bf877e 0x88e111804c8783 0x132281c98b0099 0x2744026451b93d2) (w 0x147e53e804c8a3b 0x132290c9c30099 0x20b402645239582 0x14a64e7804c8a4b))) (q (q (w 0x132296ca030099 0x16c02645318ffa 0x14ce40a804c80b7 0x1321efc3df0099) (w 0x2cdc02645359676 0x15564ec804c8aa7 0x1322adcadd0099 0x2e6c02645659536)) (q (w 0x15fe5c2804c8af3 0x1322c3ca0d0099 0x30d4026458d95aa 0x1666508804c8b1f) (w 0x1322d4c86b0099 0x320c02645ad9662 0x17264e6804c8b67 0x132145c28b0099))))) (q (q (q (q (w 0x2c8402645ed98ee 0x17ee644804c8bdf 0x132154c2a90099 0x1a3c02645ff950a) (w 0x1856642804c8c0f 0x132313cae50099 0x1c6c026402b8056 0x18d642b804c8c63)) (q (w 0x13216dc2db0099 0x27140264639969e 0x19065d2804c8c7f 0x132323cb010099) (w 0x1544026411d823a 0x130e261804c8aa3 0x13232dc8e30099 0xbac026465f8d26))) (q (q (w 0x186e30d804c85d7 0x1321b3c3670099 0xcac02645398a72 0xd2e1a5804c8657) (w 0x13214cc2990099 0x8f402641838306 0x72e0e5804c847b 0x132337cb3f0099)) (q (w 0xdb4026405980b2 0xcbe197804c86db 0x19f2026c4cd0099 0x14421e44cd8f5a) (w 0xa72339cbbf0176 0xa94589867589f6 0x2c143b888e50f8a 0x7940eb8063161a)))) (q (q (q (w 0xa6c26c41d781ea 0x75c4ae8b1908fe 0x26642008545026e 0x19cc0ba8019164e) (w 0x2ec673856b17b2 0x14404f80f1177e 0x44427d8b1283af 0xd8c1528271053a)) (q (w 0x18ac2f281a311ca 0x25740f2877108c6 0x75c07a8b050f8a 0x10040ba817b00ee) (w 0x14404f80f108e2 0x2c9c5df80bb1332 0x2c9c2388bd90032 0x2efc05d8ce70032))) (q (q (w 0x10f4028809f01e2 0x5ee0288bbf0176 0x5ec6198289177d 0x5ee028809f01e2) (w 0x14120ebc3c31249 0x287a144c5070646 0x15cc39b43238716 0x4a60948cb8887b)) (q (w 0x23722a2c10315c1 0x15543a388430b1a 0x117c1c0874b0e92 0xd743a288050876) (w 0x17bc38546738e9e 0x394347c089015a 0x1b7c3a280430d4a 0x10ec232862b0b4e))))))))) (q (q (q (q (q (q (q (q (w 0xe9c33946918702 0x1a46348873b1492 0x277c648868f01cd 0x7243a286910cf2) (w 0x119431585a70dbe 0x2a9a347c3810876 0x23744fc46918212 0x19cc1d983350bda)) (q (w 0x10c34786910e96 0x10ec36f845f06d6 0x1a4434743b386ba 0xecc39d8a490ce6) (w 0x1af21d9c73f0dbe 0xe9c226874b18da 0x18ac33c85e50736 0x1cdc1ec84650256))) (q (q (w 0x22bc3a083b30ada 0x1d1439c86ff0e86 0x1cfc21d86df0702 0x1d0c4f18a588257) (w 0x10ec36f87390dfe 0x2be41d9812b0e76 0x1c2c35243b38766 0x1d1c604860b0b4e)) (q (w 0x3e42f68525009e 0x1d2c3a486bd0cf2 0x112c1d7832d064a 0xecc3a089b30752) (w 0x1cfc095873b0caa 0x27fa07cc6df0e8a 0x10f2095c7090816 0x1a6c03b86df0202)))) (q (q (q (w 0xc942a28740864b 0x32e405543258d36 0x112c01543a98e6e 0xece225873e875f) (w 0xf665248c390e7d 0xf0c1b8870b102d 0x1cfc61c8bf3066a 0x1cd41928181075e)) (q (w 0x15cc39b81f90ad6 0x1dc36f803906d6 0x6062b7874b071e 0x143a1b8c33d1871) (w 0xf6439d43af88fa 0x60639a83b30302 0x32e462c88cb12b1 0xeac23a84010aca))) (q (q (w 0xf0c1e0873b009e 0x2fcc19e8a49076e 0xecc3a4873f1872 0x1d2c0c08679025a) (w 0x1cd42b9856f0ad6 0x56c2e341818e8a 0x10da0adc1ed096e 0x46c25341ed815a)) (q (w 0x1b7456786ec8767 0x10de2b88cd887b3 0x1dca086c11b0219 0x436253810d1822) (w 0x1dea21ec10b0d95 0x137426c44a78532 0x12cc42644b78536 0x1cdc3bc869f09bb))))) (q (q (q (q (w 0x1a22a2c77d0f02 0xe343a58679041e 0x147a2e3c7450716 0x19ce1ef83c30842) (w 0x2b436f872516f5 0x2fcc21989490d7a 0xf0c1ff8089064a 0x14c433987410802)) (q (w 0x2a8c2c6468f8a6a 0x1a463a283c3134a 0x19c03488790269 0xffc4d5800d0722) (w 0x38c07280890066 0x2ec2cf86df064a 0x163420084630c42 0x2e422e835d06ca))) (q (q (w 0xc9428f8691015a 0x117c29a85530786 0x19cc3a085290876 0x171c50f41358b1a) (w 0xbdc39d874106b6 0x10041ef867310b6 0x16341868313001a 0x1a3c19a82f90cde)) (q (w 0xc942a981350c6a 0xcf43a441358e8a 0x26c448d43658c6a 0x10cc056847d13da) (w 0x167c3108b7a8a53 0xd3c39d87170d4a 0x224294847f067e 0x19bc31a8135064a)))) (q (q (q (w 0x1b7c5f986bd0802 0x26a43a083c31292 0x14a62c6874506ca 0x218438b86551475) (w 0x26ac17c873b13da 0x1b7c1b2852907fe 0x18d419a83251292 0x26643378433015a)) (q (w 0x11fa1b2c7350786 0xc5c1c887170b7a 0xc9417c80cd0caa 0x2bc451b86df0e76) (w 0x1cd405d86df1332 0xf0c307861b015a 0x1d041c5843b026a 0x1cec3a28365083e))) (q (q (w 0x1d1a066c3250802 0x10ec3a485651086 0x1cec20f87410716 0x1d141b282ed0802) (w 0x1d2c06684230e9e 0x842b883a8819b 0x22434d80e301ce 0x10b41ab85ef1546)) (q (w 0x179439c86ff0e86 0x118c31585970b4e 0xc943a2841f0e82 0x1b7c1b2843b0802) (w 0x1c5a09ac0cd00ee 0x266433c86551612 0x2b44c380e50cde 0x1dc36f81350c36)))))) (q (q (q (q (q (w 0x169c1e1873b019a 0x107c3a084630c56 0x10ec20083250e8a 0x19bc0d940cd86ca) (w 0x3341b28745100a 0x4d655280cd8b1a 0x203a0d9c6431575 0x5d40f142ed8b9e)) (q (w 0x18443cd435780a2 0xea613882ca86cb 0xec4344427584ea 0x54c0f281ef0a32) (w 0x12442478151029a 0x29821d8c1f10fc6 0x5440a681530ad6 0x14a62258bf2885b))) (q (q (w 0x1f742598cb31395 0x1f8c54e879f0b0e 0x1fa401283b10ade 0x1d14216856b09ca) (w 0x163c2cc87df0b5e 0x124c24687c10162 0x2e64248848f05ea 0xec60a88153029a)) (q (w 0x2624378808911cd 0x57c17f80330086 0xe2c3ee81f1112e 0x8641db8745004a) (w 0x13943cf85870b5e 0x163c32d82130b32 0x124c24680b1153a 0x2e64248848f05ea)))) (q (q (q (w 0x1f3c0a88153029a 0x253217ac7e30762 0x1f02216c491091a 0xfb217ac7df05ea) (w 0x1fa46498881117e 0x1e7c2b4815f05fe 0x139421685af004a 0x1f043ef87450b1e)) (q (w 0x8641db80b10b32 0x2f543ee865b0426 0x1244249848d05ea 0x5440a9814d1732) (w 0x30343ee40b18762 0x1e7c5ea83350716 0x10b427185af1926 0x1f043ef83b71a02))) (q (q (w 0x12342b6865b0426 0x117c05882310922 0x1f8c0a98151029a 0x1f3a0a6c0b10ae2) (w 0x2c6058814d0ae6 0xfba0a6c08910fd 0x15ac17841519256 0x45c391821c82a7)) (q (w 0xf0417b421394ee 0x3c2a68d4113d6 0x2f043a842f58162 0x7ce0f982d08763) (w 0x292168caf507dd 0xefc22d40a582da 0x7ca216c0b1014a 0x1a143e38927020e))))) (q (q (q (q (w 0x2d9c3ff41078dd6 0x22437581070faa 0x5416e842d004a 0x1bf41df83f70cee) (w 0x2c405283f502da 0x41c1a78758820f 0x7ce67986e0820f 0xfdc083800f12a9)) (q (w 0xf0c0524107814a 0x22d2083c1070f8a 0xfdc007837d077e 0x2960588107014a) (w 0x8942bf4107813e 0x248c0a084e10346 0x5c28881e3137e 0x15ac0528057002a))) (q (q (w 0xf041d183a50ae6 0x1d621fac0b1116a 0xfde05888b50782 0x1512216c3c10f89) (w 0x1a14493810b117a 0x2c2c29981210d4e 0x15ac2168053002e 0xf0402783f700ee)) (q (w 0xe941ce8089077e 0x22d42b983210746 0x2c41fa8025014a 0x1cca190c16d0a9a) (w 0x2eaa098c2590262 0xcfc3e942598856 0xfd619087bd0642 0x15341f7838113f5)))) (q (q (q (w 0xedc044804f0a92 0xfd42b483f78642 0x2d4a216c0a5013e 0x57c45e445b82be) (w 0x1dec1378478891b 0x71c3f887490d5e 0x2c41c083c10736 0x21c15780dc8737)) (q (w 0x5040988919026e 0x22742888baf00c6 0xe6c01281ab03c6 0x9641fa832106fa) (w 0x5c0528053002a 0x41c1a2842f085a 0xce41e2406382da 0x1c9c353413185e6))) (q (q (w 0x19a403b86211192 0x18c19f837d0702 0x13c02980170262 0x2941db83f5020e) (w 0x9dc0a8406382da 0x1f543ec8819020f 0xfdc2a487410d52 0xc841db80890ada)) (q (w 0xb742b8816d009e 0x4c600b801500c6 0x1d0449d84b50499 0xfbc30e85d707ee) (w 0xc841db80890a92 0x4c42b6816d009e 0x18e052809f00c6 0x5c031897d0149))))))) (q (q (q (q (q (q (w 0x12bc23e834480c7 0x35041bf801505ea 0x4c60528053002e 0x1f1c3e584b3020d) (w 0xe9c2b685490f86 0x46421e41078d4e 0x41c3ac8685016a 0x41e07a80ef0d4e)) (q (w 0x120c0868a130c91 0xedc044810702a3 0x14c03183250642 0x29404f816d009e) (w 0x41c21780ee820f 0x5c2a6837f0262 0x18c07a80a500a6 0x2c45518a5480c7))) (q (q (w 0x41e3368762814b 0x22d2098c0b105ed 0x2c44d441ab8162 0xbd6058885c855f) (w 0x55217bc0b10a45 0x2c455141558162 0xd1605888048643 0x14ca1cdc0b10c6d)) (q (w 0x2c458143f58162 0x10b60588afe87ef 0x206a21ec0b1165d 0x2c42b244798162) (w 0xeae05883aa891f 0x30b2248c0b10c1d 0x2c462044938162 0x13960588c22895f)))) (q (q (q (w 0x17ba291c0b11335 0x2c446b45338162 0x159605886148a8b 0xb6a2c7c0b11521) (w 0x2c410742db8162 0x16660588638841f 0x30a22d7c0b11365 0x2c422845c78162)) (q (w 0x173e0588a4a88a3 0x6da1a4c0b10691 0x2c429d41b78162 0x17be05889408a77) (w 0x77a307c0b11805 0x2c419741df8162 0xdb6058836c865f 0x162026c0b10099))) (q (q (w 0x2c420f40598162 0xf5604983d48163 0x1bea20fc52709cd 0x12ec16544e78ad2) (w 0xbee1bb82fa8c23 0x53c14384af10ed 0x1e1404d851286ef 0x185620586a0895f)) (q (w 0x13de4fa806309ed 0x2b341b6461b8642 0x18de3c3836d88fa 0x136231ccadb0261) (w 0x12c429386410602 0x175c32c89d70a7e 0x10241f6861d1192 0x1dac3ca878904e2))))) (q (q (q (q (w 0xb842b885690ade 0x1e143c7847d05ca 0x1a82180c78f0c6e 0x1e242b487950832) (w 0xe3433f46378ade 0x12f428c8327041e 0x147c27084db0f06 0xa2c28189750bda)) (q (w 0x2e421d839b089a 0xf0c17182e117e6 0x200436187870ea6 0x15c43b585690c6e) (w 0x60a145c56f0f12 0x11fc3c383278786 0x1c721c6c5690516 0x57c3a982c90ac6))) (q (q (w 0xb84251855902ae 0x196429f878f05ce 0x186446485e51092 0x1e1420483ed0c3a) (w 0x1e543c48271071a 0x15c42b4856f0ed6 0xc043c682e505c2 0xcc43087528603)) (q (w 0xb9417087bf071b 0x128c0ab838c889b 0x1864451884906ea 0xe3617382e305c2) (w 0x26f226dc03f0f29 0xb844a745638962 0x24a4440463785ce 0x4242b587888c87)))) (q (q (q (w 0x1e0a324c76b0dca 0xb8463e84af09ee 0x1e3446488f305c6 0x183a32dc80d0c6e) (w 0x200c3c187870176 0x74c019856b0f12 0x18f431d858b114a 0xb8c170815f0c6e)) (q (w 0x19a618087910e3a 0x2ec5ad850101e5 0x19a43c6847d0f0e 0x10c1c588a68cd3) (w 0x71430781990f06 0x176a336c79105c6 0x2b8c63684010cb6 0x1e2433680b90d86))) (q (q (w 0xc043c881f10ad6 0x1dac3248b5b08fa 0x1c743c7847d0dca 0x7c43c786690f0e) (w 0xc043c8871d0ed6 0x9b40d78a508cb7 0x192416782cd04ce 0x18f42f2858b10ca)) (q (w 0x19a432d878d0c6e 0x7c400187050f16 0x1e3c18087910ed6 0x664321465b8e3a) (w 0x175c66e8865054a 0xe2431e85e50b16 0x7c417382e102be 0x19a613883010f22)))))) (q (q (q (q (q (w 0x15ec25882331111 0x1e2c0ab81590c82 0x56618087910e0a 0x190c2e989131459) (w 0x11f4180879103e2 0x19a43c684d109d6 0x13ac2dc81590e3a 0x6640d784d10336)) (q (w 0xc043c881f10006 0x1e3c334878d04e2 0x1a82001c2a50e3a 0x149c29f80a7814e) (w 0x93c125821909b2 0x566454882508fa 0x55c32084b10a15 0x20bc412864b02b2))) (q (q (w 0x8ce18087910b82 0x136410c80a70499 0x22a429e85410a4e 0x19fa053c47d104a) (w 0x14241c0805d00da 0x65c0c880a70c9a 0xcc3208c130962 0x8cc0e781d102ae)) (q (w 0xc043c881f10006 0x19a43c6847d04e2 0x3d43c7871d0f2a 0x190425880a68007) (w 0xb242ef815902ae 0xc043c881f10006 0x1e54334878d04e2 0x1e42001c78f0e3a)))) (q (q (q (w 0x151c3ca83010b9a 0x177c2f088251226 0x1e3423e8003059e 0x196c3ca82710cd2) (w 0xc043c8876b03e2 0x296a001c71d0f1e 0x29e19f805d8786 0xb120acc78f0f0e)) (q (w 0x1e3c3c6819188fa 0x1e1c30c88490c6e 0xb94170840907da 0x15cc3c441978602) (w 0x15b43ca81970467 0x1e520acc1590f0a 0x56438e41978ada 0x10240cb41598006))) (q (q (w 0xb8c170838b11aa 0x105c350419785ca 0x1e140cb82328593 0xc043c881590f06) (w 0x11f40c141978006 0x263431b878f0f1a 0x15cc3c488030c0a 0xb843c3856d0786)) (q (w 0x65c180879105c6 0x1c7400181590f06 0xb8416440038ea6 0xb841f041598f0a) (w 0xf7c29d419785ca 0x28f2119c47d09ee 0xb260018753069e 0x3304189858d1245))))) (q (q (q (q (w 0xc4c17a42c98592 0xc23f83df00aa 0x1541fb42c98592 0x1d4c001834f05eb) (w 0x183c3c742c98592 0xf7e3c3800300ae 0x1e541c488ff02b1 0x1e4417382e1007e)) (q (w 0x1e1c1ef80bb0602 0x1e3a0acc2c90f1a 0xc2b68649089a 0x128c3ca81570dca) (w 0x12bc30c88490712 0xb243c281590dca 0x1e443c682e705c2 0x53437241598602))) (q (q (w 0x53600184af0a26 0x14a42f280f71a11 0xe243c3863d0786 0x15ac3b5879504e2) (w 0x1e4417382e10ae6 0xb26001817b0602 0x11fc3e286730b19 0x3422164c78d0592)) (q (w 0x1dac324822d0492 0xc430856d0066 0x200c30585e50dca 0xb84180879105c6) (w 0x128c3ca878f02ae 0x200c302898d0712 0xb840bd82c90f12 0x1e3400182e705c6)))) (q (q (q (w 0x5643c183010f22 0x53433f42498ea6 0x200c1b78789071e 0xb8c17088a5149e) (w 0x5643c183010f22 0x144372414d8492 0xdd430288c3095e 0xc17188610066)) (q (w 0x9243a981590f06 0x53431d84a302ae 0x1e3c3c682e105ce 0xc1d78752829b) (w 0x14d2001c14d0f1e 0x1d4a0a6c47d075e 0xc39c847d0a36 0x197c657813082b3))) (q (q (w 0x11f40bb82dd15b6 0x5641e080030e72 0x15bc3c841598f1e 0x50c23e878e8493) (w 0x1ce40ac856f0ad6 0x15ac3ca41598006 0xa940f284e88593 0x16a458c85cf1722)) (q (w 0x1d4c0d182230a72 0x1e541c4863d0bca 0x15bc3c8878f0ad6 0x8c43b582e705c2) (w 0x5643c680030e72 0xdbe09384f88603 0xe3c63e867f0dca 0x192c0b685090f06)))))))) (q (q (q (q (q (w 0x12cc31d880d114a 0xb9c17182e10712 0x8c43b581f10f1a 0xb2438e80030e72) (w 0x56612481590602 0xb841c5861511a9 0x4743c282e505c6 0x5643c480030e72)) (q (w 0x235420484da8493 0xb9417182e10716 0xb240b687828593 0x1e2400187390492) (w 0x9263c8878502b2 0xc8a164c3c315a1 0x163420086a10236 0x8c43b582e305c2))) (q (q (w 0x5643c480030e72 0x1e0a172c7910492 0x9241e182e5073e 0xa2a124c0030e72) (w 0xc843ca86a10506 0x1dac124858d067a 0x18d400187390462 0x19fc10780688517)) (q (w 0x1764006835506b6 0xffc3c183430aa6 0x28c1cf847f0802 0x1ce43378ad10b1a) (w 0x1b940ac87890006 0x10cc05686350492 0x2f2107c28b0786 0x14cc2908523089e)))) (q (q (q (w 0xc39c89990146 0x2002107c20f0786 0x100453186c304ca 0x14cc2e483ff016e) (w 0x1dac1e1820f0142 0x1e2400187390462 0x2ec2a8420f82b2 0xc39c809d0ea6)) (q (w 0x65c46f880e8517 0xb9e2b4824885cb 0x1ce411882550ed5 0x65c17284090006) (w 0xb96629878284ab 0x1643c7878d071a 0x424124825504ca 0x232431088390702))) (q (q (w 0x83c3c28409032e 0x5643c4828b0dca 0xc39c82310ed6 0x1e3c63e82e480b3) (w 0x20e41c080590e3a 0x186446488a30c42 0xb8c1708409032e 0xa2c372820f0f0a)) (q (w 0xc39c82310ed6 0x1e52001c1590f12 0x782001c00305ce 0xc3c34059840a) (w 0xddc45881548007 0x65e1e282f682b3 0xee41fa8b2705de 0xb7423e856f0ad6))))) (q (q (q (q (w 0x52400c8c12841f 0x15bc124c47d09fa 0x11f4107835909a2 0x194417b42558ad6) (w 0x291a145c20f0ad6 0x11f414582f3062a 0x15bc2aa420f841e 0x95410784df05e6)) (q (w 0x5a402c420f8516 0x28240df821480b3 0xa6439e86ea82d3 0x79439484ad08fe) (w 0x15fc261806f0302 0xcc00880070026 0x26b405a80b9052e 0x5a40a58149057a))) (q (q (w 0x874210802d0392 0x28220a5c56f025a 0x15bc0a58ab71042 0xb417981c9025a) (w 0x152405183fc8297 0x10040d0865f02b2 0x95646386ea82d3 0x904527889909e5)) (q (w 0x5ac25181550c76 0x954044826302ae 0x11f43e1804f05fe 0x16c11181cb08ee) (w 0x8c466c84250342 0x7944464255823a 0x15d437585190086 0x135c4158241096e)))) (q (w 0xffc0b583d702aa 0x28c318826307fa 0x336408e816904aa 0x16c0cc8223015a) (w 0x940d081590cbe 0x5a611884250346 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,2435123355511966285834),(18,1425454),(21,121510666363086),(26,1917106),(31,2039994),(38,1117021915708014773),(39,1753174),(44,1085494515534733454),(45,12550865079),(46,120410953343178),(47,1058466322848080014),(48,66498631664601462463430801),(49,14161666199),(53,8855504637145870639246),(56,106115422740637),(57,708186330525489717430808944659),(58,103367622153040725921095702),(59,12215115830),(60,542281211494560396289652293646),(62,16926990841650492131713038),(63,4464639040326602334233),(65,62480652685583583982843168605641965590),(66,4464548965583463874585),(69,47521665582370969321850612498355634194),(74,542281209391555010140188172302),(82,136903627784396),(83,129207314866383),(85,239478555724302879372056982676053456799775627191435274),(88,1013431426891849943),(89,378348000310943759),(96,195611453197918226425913270294),(99,460550267830307604527801688089),(102,120410953138230),(105,34155069282441684479819793),(106,6936786507619185672332),(107,8301958157414907936913),(108,66498041368780108440174737),(109,66497598520821549844570252),(111,36573585108045337282740249),(123,105563720744993),(124,8154402232967904018479),(126,36574286124867380379582496),(131,1917109),(134,123158188490785),(136,9150517408498885935224),(137,85771571437601),(138,123149664657432),(139,86871082803233),(142,12550856782),(144,1277980),(148,9150598470542459920441),(149,240186664709775253519741476889),(151,557129238669591922964911546399),(152,14228750536),(153,9150593985088197378198),(154,986388377576398871),(158,247723820377620494),(160,1080969475833340048),(161,9150666051479267631279),(162,8855495625549374685325),(163,14905419600110310195234),(165,306290688400543963384553846705897774129199),(166,8671010166568364982447),(168,1008920128870670369),(169,1013396781939499038),(170,12081004712),(172,136901748514988),(173,4169428075403597389838),(176,255041945254986797511415685137),(177,1324114369164148775),(180,67707889521109118257184923),(182,1695927),(188,131957033476273),(189,118210050777247),(190,1612345298024603689),(191,86743637538542289527496718),(192,123707273224246),(193,136354610208978),(194,279803768576604373966018437152),(195,127006882013353),(200,1080993118689124559),(203,9150643533480594161876),(205,163830185680906),(207,129204428857517),(210,8707921672960638042284),(212,1053944579131490446),(213,123709286916303),(216,710640149700285549333606301718),(217,1000369195234265582234898202696),(219,98967926169768),(220,1117024664487059631),(221,9150427329908933083256),(222,15503441950),(224,66498742309037108775616669),(225,129206173704365),(226,8855495625550381531290),(227,1080969473349263407),(229,1017933376915988663),(230,826974172819597133426425659462),(235,1053962723758031002),(237,1917111),(239,8671005648673207345294),(246,990912328101421083),(249,102265185378337),(250,255044967790932804961032200217),(251,846820507706706249576388157522),(263,129208120254682),(265,7932964729694644871199),(269,130869429999517199419834399),(270,15101255704),(271,12282405043),(272,12550840499),(273,12550856883),(275,86441110935733452277014553),(276,113811266068649),(278,279803768244540444497489870862),(280,1581239),(281,129208120172751),(282,1441187618107949085),(284,103916131229862),(285,1008926727482908696),(286,16711868629),(289,120407261962397),(290,7084369466306188484638),(292,74962256320744709223448775),(297,69823841881953629843873951),(299,1080966727188471920),(300,121510397894859),(309,1121523315976298665),(314,299610809352780439751368302624),(317,60149335686491133622616095),(318,614090803521236674385374011439),(319,594269252609454745176567570470),(320,127008761307311),(322,103366957998188231465033759),(324,61146921975065661993044060364001869858),(327,132506655146159),(328,7932820615057130659873),(332,129205502337088),(340,124259445424306),(342,123709487833233),(343,123709622509772),(344,8782498779897683302339773729071133),(349,869295894763380881),(353,123709756661965),(354,1080993118353580239),(355,1010265461218782103974638534688),(356,127008291610807),(360,240186967199498103152007438358),(361,299615645461891771488432029721),(362,1058466323385409711),(364,136904231338017),(365,846779546028277914),(366,129208120033446),(372,1080966171660525647),(373,136904366006482),(374,11474419802734741610528),(376,1116979573369020446),(378,118211392954518),(379,1117021915708031186),(381,67706745768919601726627870),(385,299615645461932311582196629529),(386,74961333740315296645193758),(387,15938383244286520385567),(389,968361341528580129),(391,1116998271308333089),(396,891425040207164604959716343846),(397,34155991687204313848086545),(398,14508844018487257410486286),(399,54103894787536067051593742),(400,136903762043084),(401,34155733468823776722993184),(402,12214255649),(403,136354610241751),(404,103371238160766872184209430),(405,106115422920858),(407,1049462423068270798),(408,118208171483169),(411,181424519471114),(413,1058459725644046478),(416,1058466322915647630),(418,14832836817),(420,8670956116774760177821),(421,106115422920874),(423,129205167054999),(424,2398346975798534291481),(425,15200626076826045120544),(427,127005338452127),(428,129207784546474),(432,124259512541362),(433,11806704430571753766944),(434,1008923978100318286),(435,120404644208729),(438,1085496718316495063),(439,123707340349585),(440,8670960626971792859293),(445,1085491219147604110),(450,11437274089914821189654),(451,581900130225930512271197724686),(456,7600878292668978028559),(457,1080963973643952151),(459,8080606254972510920768),(460,93469830922286),(461,121510733349021),(463,118211594543287),(468,11806461178467179749408),(469,123709286916241),(470,102816619552927),(471,129208119943343),(472,105565599793213),(473,1008911876157349921),(477,185823102918674),(478,554661819595834264948295598105),(479,14430150867),(480,14698586323),(481,14698602707),(483,279803768761071814703382388768),(484,869282149592907921),(485,1121524412870746278),(488,1441218405574549536),(490,11437526309087280939033),(492,123155906789409),(493,8670983144970063831185),(497,34155954825249060334985233),(498,968389380955103382),(500,12987052816778588848157),(501,100948589850123809736286222),(506,9150666053678626570438),(507,118211392749710),(514,136351924822103),(518,981890282487414817),(521,123314123386405014953541657),(522,297266166131548170),(523,12618117929805699014681),(526,1008906378532282391),(527,15168323701),(530,15705260215),(531,8523229028602338467990),(532,463043376060961994285355622414),(534,986403230916870298),(539,132506184826913),(542,986402131404865678),(552,123709890822301),(553,19647110820264355939172366),(554,1445740694684819478),(555,927847086958428193),(556,117269494144196338226946082),(557,279805581116675472230868787222),(560,123698749366295),(566,765690009562390577),(572,106114953126063),(573,2900067),(574,15772475619),(575,15705358563),(576,8301854575166589493271),(577,123158188392481),(578,299616551934913580619228512281),(581,968389379277144214),(582,255035295166715121084143968278),(583,129208120189132),(584,121510599155912),(585,842273747646120104),(587,12987052816778052313120),(588,11946188883),(590,100949475365900790123454481),(592,1053968770467029063),(594,1117024664621293736),(595,12886073408),(596,886440030015632560117093515343),(597,7121285486749087408273),(602,1916979),(605,15089887047995372142626),(606,102816485294234),(607,14942313113000029519938),(608,108207716328594868718551110),(609,12550856847),(610,4169401045560368300049),(611,299612622557006382263531986969),(614,9150449851753615007760),(616,129758144553130),(617,1117024664621465777),(618,7261716728910819167369514036420638),(620,16376414386),(622,36574175471421784959795225),(626,106115557187752),(627,132501755330590),(630,279803768576604364068803043350),(631,96768432914478),(632,871584748658485019619367772192),(633,16376283314),(634,1085496717980688557),(635,127008090284239),(636,100616052662417),(637,15235440819),(638,131957301805228),(640,15503999127),(641,120410953302170),(646,14206428078128464511811598),(647,129207784399023),(648,113811266068646),(654,124259512524954),(655,136354610184402),(656,102816619479190),(658,129208187412678),(660,1013430326775996573),(661,1117024664487215279),(662,15168348338),(663,118209782366383),(664,120411020517574),(665,120410952908950),(666,1017933926738903222),(669,1040455773166665935),(674,8523373161384681005198),(676,136354475982937),(678,13960339607),(679,71031476294353117611524250),(680,102816619380886),(685,136904365793461),(688,26296202859679909463449626),(689,1693488165703065656),(690,129207717552343),(691,851283145722814619),(699,1751936541212688394),(700,136354609963186),(702,30225064181457168097361938),(703,136354609922226),(704,1842008533760098314),(705,15089887040847405711394),(706,927827290380312637),(707,15772483815),(708,3514655),(709,3547439),(710,14698610903),(711,8302021240799134081227),(712,986394433816969373),(713,3449113),(714,3514649),(715,3547417),(716,8523382169133892927692),(717,108202661326189092844003375),(718,1116979574979878942),(719,3383583),(722,1504317188130594886),(723,3547423),(724,103366643867818),(725,14647165183078376472610),(726,124258908324022),(727,123709890977992),(728,11812397102),(729,1058466323385245871),(730,3186983),(731,255041945144283810672975011862),(734,1058448728514674833),(735,10551974489564368805902),(737,3481903),(739,1013431426757615773),(740,120411020517526),(741,96722920871102612439957536),(743,8080516178031825715357),(744,2548015),(747,3547447),(750,113811198918822),(754,3547457),(755,1080987069696835665),(756,1121523314097250473),(757,14647165200672710262850),(758,120410953359561),(759,132503232192687),(760,14942313105852063088706),(761,15052993570294320398402),(762,10551929453568162258958),(763,26296534923593984359268377),(764,2908499),(765,124257364811959),(767,129208120066218),(768,986406529787338927),(769,102262702022711),(771,134156191064274),(772,8855365002463449587776),(774,3187027),(775,1058466322848104590),(776,1012731669890651814708159725600),(779,10551929453568162258970),(781,1121523315238363340),(783,569514684613642303519270297682),(787,8855495621703097540762),(788,122408203798455938494070850),(790,3309667),(791,100617260548239),(794,120960977658058),(796,1040455772965273766),(799,102816619511962),(800,129208187412646),(803,103366643867802),(807,279805883864684250897179738129),(809,66498484158208914712928410),(810,7600878300365559554063),(811,136351656190009),(814,1053945129088696474),(815,13356196023),(816,1080993118353596618),(818,57128054056024804384047118),(819,34156139261156903793066016),(821,9150593972441799458873),(823,14698602639),(825,1017937225542475991),(826,1022433126507831466),(833,2398328957001978265617),(844,1058470170803519662),(850,10551893420373096783894),(894,118761685909711),(900,86441406191725022686732313),(901,117659959279639),(902,1058466322915647559),(908,114363102470286),(912,824254950418817166),(915,12618009843415447429145),(917,12987052816778589241376),(918,127008761258153),(926,2398324453952106733582),(939,1008923976758403161),(943,1053962173465026702),(983,8634058125026035843231),(984,871584749322576784880501506073),(991,26297162157928485549760526),(998,8265069173412978876431),(1024,436897546729095197),(1025,12322934001327489499206),(1028,279794095989347741577211330592),(1030,3383655),(1031,12987052816778924843040),(1032,2629919),(1033,71946493708433412669367604883407241247),(1035,12359674331350228451345),(1036,9150621011627119288416),(1039,2941215),(1040,1080969475833340078),(1042,3449209),(1047,3383599),(1049,36573843403009611417452576),(1054,2892063),(1058,96718234826095207838384153),(1060,3481959),(1062,4464580488031405129753),(1064,129208119705630),(1065,1058466873409683663),(1068,8375664079363223412878),(1071,8855365002462174257199),(1072,1058448728514674830),(1074,11142297321521979711530),(1078,11806425149669892284448),(1079,123314123386407213708361757),(1080,8523382168583667310797),(1083,1121499123901980838),(1085,127558852591791),(1086,1013423728900579470),(1087,1013406134097330321),(1093,36574175493949131160223792),(1095,23878056036510077672480790),(1096,1013416029701980302),(1099,255041945181199821217651351566),(1101,19647258394216945615552526),(1103,3514721),(1104,72544220164525770350887084),(1105,3481935),(1106,3514703),(1108,3449143),(1109,1292586425543950368),(1110,65889556564314830814937128),(1113,34154552733070276633559054),(1115,3383607),(1116,36574286084320138514333728),(1117,2629943),(1118,19647073926779507122053142),(1119,2810167),(1120,1058466322848489614),(1121,3449175),(1122,2810143),(1123,26599578080260235488083990),(1124,3383639),(1126,2547999),(1127,119858981494807),(1128,26296165943667166837727258),(1129,11806425149670160719904),(1132,981902378725007383),(1134,9150593984536427307062),(1136,14315123807345938333762),(1139,986391133402873998),(1141,1062978718233223343),(1142,932341340804694166),(1145,3383631),(1146,34155733468823776722681870),(1147,11437373169657520209951),(1148,136351924625465),(1149,26599578080260235488075790),(1150,1085494517078286505),(1152,103915862737067),(1153,1044962120432017583),(1154,100617327722526),(1155,123702105399360),(1156,118208171557006),(1157,128653329965117),(1158,19647110820264355939139598),(1159,14508844000472858901004302),(1160,127005942538399),(1161,3481969),(1162,842268247806033966),(1165,127007553347726),(1166,136351858475181),(1170,1053962723422486682),(1171,1035947773276839975),(1173,1544801199621603384),(1174,113812742193233),(1176,4464530948985931104288),(1178,19647258430245742634549270),(1179,13872496542762679066649),(1180,1400686012351053880),(1186,136343804387383),(1187,96722920708922994317451296),(1188,990912328639144095),(1189,1121523315976560841),(1191,13208332681418425950255),(1192,113810192195734),(1193,31435871654542306642878486),(1194,1058466322848465038),(1195,36572404367797585294180384),(1199,100617193595030),(1201,1008906378532102201),(1202,279794095952431733781381193750),(1204,103915594293390),(1207,132505044328607),(1210,1058466323049865370),(1213,8855301948225745174700),(1215,1013423728900710542),(1217,91819892490382),(1218,113810661957786),(1222,3449191),(1223,19647258394225192691089440),(1224,1058469622188712090),(1226,1058469622188753101),(1228,14430126247),(1230,936862535503962271),(1232,1035951070201561121),(1233,118211594494102),(1234,120410617782426),(1237,118211594543254),(1239,136352328261805),(1245,864740062561566745),(1251,869297544030929050),(1252,1035858154019414040),(1257,1058466322915647686),(1261,12986944727638752886809),(1262,299615645461932312131952443417),(1264,4178651781483321457139046485983264),(1267,10551929440923711389721),(1271,16926990841650492131688462),(1272,1441187618644819997),(1273,986391685037965471),(1275,1080963973643771961),(1278,29319698144468883111936022),(1282,299615645461932312132019552281),(1284,936845490254913676),(1285,1040449725517127830),(1287,936862535235395729),(1291,13208332681419566997542),(1295,29319698112943136233275424),(1297,26599578134303431016497166),(1298,29319698112917294823981078),(1299,13577312604388730871887),(1303,136355885252797),(1304,136901412257846),(1305,1657386792259280973),(1306,109412078534798),(1308,118211593429015),(1309,23879015370781403396653070),(1312,15571149026),(1313,11843201538727830872090),(1314,8634058125577939419334),(1319,3514711),(1321,120409073909919),(1322,14497276114),(1326,9150512907648506642489),(1332,8855328947281171587153),(1333,297268914910617610),(1334,1008911880251736097),(1335,1116998273187889209),(1336,542278793642921171429886263318),(1339,1008911880251637793),(1340,927843788423290895),(1343,1058448728716075162),(1344,36573843362462369485094944),(1345,945838393240854617),(1347,109412145684622),(1350,299615645461891771489036132384),(1351,34155069322960886986653713),(1354,127008023134358),(1355,71946493676246668789299004826024402958),(1356,9150666030035837517881),(1358,8855495625552529318092),(1360,869290946491195534),(1362,117659958239255),(1368,39881018525342561399556333858569052186),(1372,118211594076303),(1374,136354476007629),(1375,11806353092076122865689),(1377,10551785325185745502233),(1378,1085463728873414798),(1379,12619095211475735314502),(1380,127008090284182),(1382,1085496717980950733),(1383,86871888371745),(1385,986394433817034909),(1387,101167352111263),(1388,1058449279075868826),(1389,127008761258150),(1395,1117010367546597430),(1396,127008761258167),(1397,8855473096552094556231),(1400,29319845686869884500394006),(1401,3579060207452397232153),(1403,123155906691105),(1406,130306826453197),(1410,15436873824),(1411,109413152407694),(1414,936862535235526815),(1416,8670987648019868508330),(1417,8670987648019868377263),(1418,136351924887641),(1419,1040428282691272873),(1420,11812593834),(1421,1035914782559445025),(1423,118211460325521),(1427,118761685827751),(1428,571996609764109550677863374870),(1430,864795044317896860),(1433,8634058125027579388063),(1438,1040432681274695830),(1440,1058448728514699406),(1441,118209245347999),(1443,67707557569739948162424879),(1444,127007553347743),(1448,14430126223),(1451,195611453197918226425913270297),(1452,8855495625552529277082),(1453,15503999119),(1454,8486322008206566809616),(1456,1116978477548707933),(1457,8486430102296889712670),(1459,8486511180284925698087),(1464,1053965470992179231),(1465,1085468127255675049),(1467,100949106403997718168330257),(1468,1013412731167154326),(1469,1585320401054203933),(1470,8855364983772758269967),(1471,26296202859679909463449614),(1472,12322934001327489499150),(1473,7464719088311590788609300706492448),(1475,7600923336362504347663),(1480,986391134678106271),(1481,102816149790893),(1487,36574286124867380446691360),(1491,102816753819818),(1492,91282754799957861403582502),(1494,837765749569536142),(1495,842269349196808334),(1497,1080977166776803345),(1499,136354072371289),(1500,1035941176475836487),(1501,833266548525547670),(1502,1058466322848006215),(1503,118209245339802),(1505,102258272624663),(1506,1058448728111824942),(1507,986391685037899935),(1511,8486321976872633163830),(1512,91819959640206),(1515,12618036865563303231567),(1516,123159933321309),(1517,1080950782457413665),(1518,96768768680081),(1520,792729753094504593),(1521,96218677321873),(1522,6641602578040792817697),(1524,12987016787981905813536),(1527,819741997962567710),(1529,990912328639144093),(1530,8670987648569691291822),(1531,106113476198430),(1533,255042247670909137507758366745),(1535,102266795450391),(1536,120406858768467),(1539,8486466157489234174016),(1543,12349530255),(1545,9150666051479267508390),(1548,114363102257303),(1549,36572404390318332344270870),(1552,129205167063215),(1554,100615985537169),(1557,124806650757288),(1563,15089733908563597959195),(1564,990912328102273181),(1565,1950076232918024206),(1567,1058455326389821582),(1571,1035883995227152407),(1573,8486322015906839584791),(1574,13208413754460270772262),(1575,1040437628540108969),(1576,864776896872423488),(1577,129207314809039),(1578,129207314800721),(1580,103371643899028217363316815),(1584,8486430115490425069607),(1588,117660227715095),(1589,8485749997727039873047),(1590,11806425149669288181789),(1591,1008905284121591904),(1593,38219483530618670629929661365341126678),(1594,9150620988537844391975),(1597,279803768724178316658479456278),(1600,11437373169657520111647),(1607,96768768680078),(1610,10738720922),(1612,26296534901072137126412313),(1613,279803768576640410460558196758),(1614,1117015867253014617),(1615,120410079993939),(1618,11806461196059701379097),(1623,8670987648569557074094),(1625,108505556931442743001415728),(1626,85771571175457),(1627,118208238706842),(1628,136352328237113),(1630,113810125045910),(1632,14497276047),(1636,128655746146337),(1637,15827815375333176762400),(1641,279803768724178321057532600345),(1642,1080983771161567313),(1643,7600923336367873310753),(1644,123158188507169),(1645,16926990787607296603275286),(1646,11806425149670160793647),(1648,11807033199941621514272),(1649,10588822942266880737311),(1655,8855473083357954695207),(1656,279803768724178326555627741209),(1658,101167352111254),(1659,1400667868462891030),(1662,864791189852258327),(1666,2398324453952576544793),(1667,11843201539279130247199),(1668,96722736381154319414001696),(1670,10551929459065653248025),(1671,96722736381093845670412320),(1673,106115422871725),(1675,34154552728566677006180377),(1678,12987016787981637378080),(1679,127007485976746),(1681,12986944724889504055321),(1685,11142342363015744405542),(1686,12619095210924838141970),(1691,2398324455051618361358),(1692,279800745413397015364444094489),(1693,299615645461810701747874029590),(1695,12618009843414642122777),(1696,113813212414094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546919 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac03682131561 0x25ec005847108de 0x28c2b7826307fa 0x130c0cc822302da) (w 0x940d0865f00b6 0x1b611884250346 0x12a4048881f01d1 0x1bac3e386a70086)) (q (w 0x83c2b7811d009e 0x1b40e58477084a 0x6840ac80ad02d2 0x1b621281a3004a) (w 0x1a1404486830ee1 0x1941328521004a 0x5ac5a0818d0326 0x1bac0aa84c300b6))) (q (q (w 0x33c06882b5056e 0x2e4212806d0b52 0x1e5a032c231016a 0x2f82036c6a31a1a) (w 0x95c3b240cf83fa 0x3a6225847481a3 0x160a0b4c38308c9 0xeac23a416b83d6)) (q (w 0x72e05d89088327 0x1a72109c04501e5 0x2f421a42558606 0x2ebc25e815484af) (w 0x140a145c1a31682 0xe9c58f42e1867e 0xfec1ee813285c7 0x32040108a6a8267)))) (q (q (q (w 0x175c30b85f504a2 0x1b8a172c0030b4e 0x45c34f867d01fe 0x45e10787c481ff) (w 0x11f4320856309b1 0x93c10c8157006a 0xb9e4548825049a 0xbbe3e283c31529)) (q (w 0x6840aa855b1579 0xd6416e816f0eb2 0x83c23e8ac9091e 0xc0618b83ff0786) (w 0x4e409f8a170e1d 0xcc056828a86b3 0x38a1adc5f50c2e 0xb721bbc24d119a))) (q (q (w 0xe261808015062e 0x1f5413b8103173d 0x100421180b10ff2 0x112c3ea438d8876) (w 0xe3e37b8bdb0206 0x9ee307827b13a5 0x17d21dcc15f07a9 0x18a21e2c3a91022)) (q (w 0xc2c043d78006 0xf8600185ea87bf 0x23821fdc0030be1 0xc2f944238006) (w 0x113e0018576889b 0x12fa237c003186d 0xc43744718006 0x1600180048947))))) (q (q (q (q (w 0x2a5a20ac0030829 0xc20944a98006 0x2ae00180aa8827 0x204a158c0030561) (w 0xc16344af8006 0xe001808a858f 0x2dea045c0650c7d 0x19ca25bc58d0802)) (q (w 0x1f5425fc56508fe 0x2b0c2cf8621096e 0x1d2c1ff83170d62 0x12de2c683c30462) (w 0x18842b98b7b0fa9 0x12dc04480e30b3e 0x2fc2c68bdb0802 0x12de07080ad0daa))) (q (q (w 0x12de25b80b90f8d 0x12dc37b80bb0f8d 0x175c10c824c896f 0x118c293862b09e6) (w 0x1fe41c78277071a 0x29435886f70faa 0x27c21d84910162 0x10cc4d284010112)) (q (w 0xf0c2c684390a66 0x8c43a584b70f8e 0x16fc01080e2871b 0x17942d385970156) (w 0x1ac423189450c56 0x28c21d80a50e96 0x14cc21989a50112 0x10041e187130fc2)))) (q (q (q (w 0x118a052c1090b1a 0x164c31080a90196 0xd4456185a10b3e 0x2a6084826f011e) (w 0x32e11180a304c5 0x2e436a80a90d61 0xe343be80a5015a 0x1d2c2c684010faa)) (q (w 0x2961e189990196 0x19bc05281cb0ded 0x10cc058858c814b 0x32e1e180a50153) (w 0x1fe44a282e708fd 0x19cc210874b0aca 0x38c2c680a30b42 0x1df407d80cb015a))) (q (q (w 0x29429486d5071a 0x1bda065c0890786 0x11fa065c0cb013e 0xffc33983170aca) (w 0xf0c05280cb0b92 0x38424040a58f8e 0x3ee0a781c08197 0x7d2084c1030255)) (q (w 0xfc2ba412b8816 0x17d41c088aa829f 0xf0c21941c184f6 0x6a60d480248397) (w 0x19f20fac50f0049 0x1de43be86e3093a 0xc5e261875884f7 0x19ec0688c6901a5)))))) (q (q (q (q (q (w 0x98c48282650eaa 0x19bc14c856f181e 0x11c00781710462 0x130c18b805500a2) (w 0x9840c6815481a3 0x5c45d68bbb03c2 0x5c4068886104c2 0xbc15e80d4862f)) (q (w 0x35044bf80c30282 0x1272017c95510fa 0x24143b0867b102e 0x1c8407f87550eca) (w 0x2eb411881550afe 0x15bc2b5804f02e2 0x87c2bc825c81ab 0x3562b5817101aa))) (q (q (w 0x1a7430f8d0d120d 0x18742d386e10ec2 0x2b423a840107de 0x112c1db843500c2) (w 0x90411f875909e6 0x50410f812d04ba 0x112c21840618462 0x63412e84fb0eb2)) (q (w 0x182096c17103c2 0x138409681550472 0x8c401780d508ee 0x2245d681e103c6) (w 0x344430804f013a 0x5c400b82dd0ade 0x16ba017c3170146 0x95c23584690666)))) (q (q (q (w 0x218406a84e10eb2 0x28c004808903c6 0x3440f0856f09a6 0x5c400b82dd0ad6) (w 0x5b418b809d005e 0xfbc60084628013 0x176c2f188c9113e 0x1860398004805f)) (q (w 0x252068c47d0b59 0x102c47d40958716 0x2bac20b40d585fe 0x23c1bb412d8d62) (w 0x8fe2d380e28473 0x2cf211cc2770471 0x121434e4257884e 0x9212ec769162a))) (q (q (w 0x13840c142bd9206 0x2e415083c30c4e 0x1b8437586f515a6 0x60e0818acf0ae2) (w 0x2b3c0c182b30dc1 0x90c14841838206 0x1c4364429181ea 0x60c08782910eb2)) (q (w 0x247415d41838ada 0x8ec35342918462 0x13ca0c1c45f0306 0x9211dc241046e) (w 0x87435441b98372 0x60c05a875a8483 0x1a1a15dc0f5196e 0xaec365810b0662))))) (q (q (q (q (w 0x42e2b981830482 0x1f4c1038c210eb5 0x42c0c1857315ee 0x1d6c56987bc840f) (w 0x60c1488c6f046e 0xa4463782b905be 0x8de0c180f50ada 0x1d6a15cc1830fa5)) (q (w 0x2c1215dc1830956 0xaec0ca81890c82 0x15cc0c182370572 0x6562e8824e8313) (w 0xe243e88b6710ca 0x9dc1a58199034e 0x794118856d0fb2 0x15cc63786ed011e))) (q (q (w 0x8341088241004a 0x81c0c485730eb6 0x8c419281830216 0x60c2b983d88307) (w 0x159437541838216 0x2bda0d3c6f50313 0x42e08581830ae6 0x129a0c1c30105dd)) (q (w 0x3c407680b50616 0x81e04f810b01ea 0x1d62106c09f0305 0x12fc2e44207840e) (w 0x8341988483040e 0x6a2103c10b013e 0xabc2b280ff0296 0x72c4cc866f0b1a)))) (q (q (q (w 0x81c08580f717e6 0x81c0858cd90786 0x6a42e38cd88353 0x81c08580f70b1a) (w 0xb406d80d68353 0xccc37e832e81b7 0x11d4228830d003e 0x42c07a8cd901fe)) (q (w 0x81c08580f7040e 0x52c04380d6803f 0x1bc02380251042 0xb42e3841b00ce) (w 0x7c157856f01fe 0x42c07b80f519b2 0x1ac1b44067840e 0x36c0618861068e))) (q (q (w 0x282407d821502aa 0x19c00e800b000e 0x171c016856f163e 0x3dc07f841b055e) (w 0x3d40d4801f19b2 0x2952003c2070216 0x3fc1d5841b077e 0x1e00382070216)) (q (w 0x7840f1818d036d 0x81c0038cd88017 0x82c01240078216 0x1bd403886d2803b) (w 0x1d8c3578103021e 0x2240c1401f9992 0x19e2eb824c805b 0x842ca858900c1))))))) (q (q (q (q (q (q (w 0x8e4126807d0baa 0x23c3b18ad30432 0x9dc00f87110dea 0x1fd420c82310e92) (w 0x1f1436986af0ada 0x184038876280c3 0x2ec2d640618da6 0x60c29983c308fe)) (q (w 0x23c3da86f50f8a 0x8c43a480890126 0x227c5bd406b8d5e 0xd410c824d0baa) (w 0x184035841904ee 0x1d24357856d0fea 0x92030c01f0462 0x344c012406b83fe))) (q (q (w 0x30e0ce802480df 0x9206bcbaf0049 0x86424c40db8bd2 0x3ee0af859b04a2) (w 0x92085c6a50049 0x324059414b8a56 0xf342d389e701ce 0x14fc1de8b9f0cc6)) (q (w 0x31c1db86070a4e 0x3f2048c0910506 0xa0c49880850ab2 0x32617386228167) (w 0x92033c0670c39 0xd8c01240fd86b6 0x3424408835a831b 0xa2c012419d804a)))) (q (q (q (w 0x42e1ad810a8353 0xbaa0dbc3af0049 0x9bc12641e18782 0x2b1c3068422840f) (w 0x7ee0fd819e8417 0x7b651281ed05a1 0x7520ffc1ff1725 0x2cf209dc13b0272)) (q (w 0x188c40742118016 0x67e0fe819e842b 0x17d209ac09b0269 0xf7c31941fd99c6) (w 0x95c108423788f6 0x11f4147421182e6 0x26c180804e84af 0x13dc64e428b8112))) (q (q (w 0x844012428f8802 0xabe23e81428423 0xae624384890a09 0x119215dc4170d3d) (w 0xb1a168c3830882 0x9e42c182df8826 0x11c40d9427985a2 0x198c24b880f0aae)) (q (w 0x9c0ea41b38c56 0x25c2da844f02c6 0x1a9407281eb08b2 0x162c2d384af07a2) (w 0x9453c81b30bca 0x1254070824704ae 0x13fc3b487010eba 0x24c41738214804f))))) (q (q (q (q (w 0x9c39a8a6f026a 0x1d641b6804f193a 0x2e02013c75b0ed2 0xe1c25483350c16) (w 0x1d740708a7903e2 0x1caa04bc38b0e02 0x29bc027828b0192 0x94157814d0e6a)) (q (w 0x9c3b2838b012e 0x11f43ac87690eb6 0x25e12b8024804f 0x13c20480910d45) (w 0x9c3cd87a90712 0x11f41408bf4804f 0x9e3a88759004e 0x96417b40918ade))) (q (q (w 0x53623e84470cc2 0x304c12481490349 0x1a6419e817705ba 0x2440a4c2af08fa) (w 0xf0406840918eb2 0x58e17385de81a3 0x100418341778752 0xec409784750436)) (q (w 0x34c33d83ab02ee 0x1da43b2873514de 0xbdc1db814d0eaa 0x13c09a80d10ade) (w 0x1d64048847d0a6a 0xe8c1fa4091804e 0x244629839d062a 0x9e3a88759004e)))) (q (q (q (w 0x19ea048c0e119b2 0x32ba069c027020a 0xeac23a848f0a56 0x3d40a480d101a6) (w 0x24407b844b0ade 0x11f43ac80e1004e 0x122451340278ea2 0x10441634091890e)) (q (w 0x34e1688497089a 0x2b451283810a99 0x41604484f70802 0x111c22480b10b31) (w 0x4d60138762825f 0x13dc097858f0c69 0xfec2518168825f 0x51e15381470b06))) (q (q (w 0x14ca0a6c0ad0c1d 0x87c00541698146 0x28c0b8852f04c2 0x5c40054177804a) (w 0x87c13141a599ea 0x920d2c171034a 0xf0c1cf41b385ea 0x18d419a8a3a83ab)) (q (w 0x268c1ff839b05f2 0x3840b480a3017a 0x327c5eb40bd8786 0x163210ac367101e) (w 0x87e68e821b8802 0x92124cc550e55 0x29e40bb4047808e 0x8520bbc03303aa)))))) (q (q (q (q (q (w 0x228c3108375066a 0x16842d1859f1186 0x856059869c83ab 0x13c3b4875b193a) (w 0x18b212bc0ad02d2 0xfc42608a3307ae 0x168c461898d1226 0x1d84259875d0b42)) (q (w 0x986004876284b3 0x168419a88c30651 0x98401286a50b6e 0x13c5dc87550ec2) (w 0x31a40b680ad02d2 0x384056816904ae 0x3840bb80bc82d3 0x1d640b4816d0eaa))) (q (q (w 0x75407240bd826a 0x29e40d2802482ef 0x231c04481770066 0x1da4070875b193a) (w 0x13c5dc87550ec2 0x9643b2417782da 0x2ee43aa80e30ade 0x13c0bb8c6902da)) (q (w 0x4d43b48169017a 0x97205ec0e10eb2 0x1da43ad869d00fe 0x130203fc43b0e6a) (w 0xbe42ed880d0ade 0x2c41d885310752 0x72c23b807f0896 0x1da43ac81350a6a)))) (q (q (q (w 0x1fe05680bd0e6a 0x24c45cf855904e9 0x1da43ad8c9d0163 0x31c34e4169809e) (w 0x31e2258433076e 0x2ee4696846f0c25 0xac4019861d0c1e 0xec435f83c5015e)) (q (w 0x26c0b48763018e 0x1d64056807f009e 0x1cd409a87690e02 0x14fa03fc0bd14de) (w 0x16842ac88250436 0x29bc3b480e3126a 0x2f0c3ac80bd00fe 0x20a057c0bd0e6a))) (q (q (w 0x57441288c3080a 0x24d466d85a10556 0x13c04d86170ac2 0x1cd4537807f015e) (w 0x4d405e87690ec2 0x38c0568a7080ff 0x1fe03f8750815f 0xedc07485a50861)) (q (w 0x112c1f883f30802 0x1fc080869c817b 0xba43aa407f8ea2 0x3a601f807e818f) (w 0x17f41b982fd07c1 0x8b42d183371146 0x86c512413581ce 0x5a630182e682bb))))) (q (q (q (q (w 0x22404d8183009d 0x1d8c23e852a82ef 0x5a43b441838ae2 0x60c01286a50b42) (w 0x5a62b6875502ee 0x1cd20bbc44515e1 0x2ba0b4c23102d2 0x8c439a4183907a)) (q (w 0xd40838224834b 0x26c11880af067e 0x1884124876283ab 0x1da402781d50b3e) (w 0x6940b4845f051e 0x30ea0eac5730eb6 0x118c2a2862b0066 0x4140e5843b07ba))) (q (q (w 0x282c04484f70802 0x4bc3ad81058786 0x15b43ac816903aa 0x924204818282d3) (w 0x7cc3ad4183867e 0x7e00f87d283ab 0x11f40688acd0261 0x5a407081d48437)) (q (w 0x1843e941698ae6 0x756583837e80c3 0x1d843b282550ed1 0x4fe09f8236844b) (w 0x7061db843b0381 0x105211bc23117fd 0x57c128824f0456 0xb5402740218042)))) (q (q (q (w 0x1d6c11b87590306 0x1d52115c03f0ed2 0x1da43b2822b04aa 0x1d6c0b48761007e) (w 0x8ae3b182310e6a 0xb8431e80ad047d 0x60c23b804f093e 0x84073423f97ea)) (q (w 0x862d385d701c6 0x1da43ad823f0eb1 0x1d84012815f007e 0xd340148134847f) (w 0x13b4286822d07a6 0x1d540638a7918f6 0x1d740708237047e 0x1da43b284b30eb6))) (q (q (w 0x8ac012815f007e 0x5a43b082310e6a 0x3843ad81f30ec6 0x1f1a014c5730ae2) (w 0x31e3e187cb189a 0x17a09ac92d1a45 0x1d643b1895100a6 0x18d202fc0290dc2)) (q (w 0x5a6438833906ba 0x2fa417f80910399 0x24620384030716 0x1a5a0e6c04b1541) (w 0x6f437986e70606 0x1bea0f9c0290dee 0x17c37681f3007e 0xee20f9c5710052)))))))) (q (q (q (q (q (q (q (w 0x1d52115c61d0bae 0x15b43ad805f044a 0x14045ad80f080bf 0x7cc02f822588fa) (w 0x8c439a87630ae2 0x2a741af899c80bf 0x7ce19f8bf509c6 0x1b8211bc2690b05)) (q (w 0x277434e423f8052 0x19ea124c7610ed2 0x4943b28249072a 0x322124c05f047e) (w 0x2ecc02784670126 0x7cc29a841904ee 0x1d643b4869d0cf6 0x924428847d024a))) (q (q (w 0x15b4014805f0462 0x1a8a014c7630eb6 0xa202fc72718b2 0x12cc35840298ae2) (w 0x59401240c98772 0x68e0d1802482cb 0x920b8c1710049 0x5d4012405580aa)) (q (w 0x59e0b3802482eb 0x920f9c87b0049 0x774012405180a2 0x816102802483bb) (w 0x92104c2090049 0x5cc01241e383c6 0x806100802482e7 0x92025c04b0049)))) (q (q (q (w 0x15c01241d983b2 0x80e101802480af 0x2402124c9690049 0x23f401242558392) (w 0x966475802484af 0x1a6212ec8590049 0x2ccc01242618392 0x9d623c802484c7)) (q (w 0x92140cb170049 0x2c64012428b97c6 0xa9e5898024851f 0x92157c8610049) (w 0x2b5c01242b191da 0xb565628024858f 0x92170cb0d0049 0x21fc01242e99832))) (q (q (w 0xbbe647802485d7 0x9217ac5b30049 0xf6c01241438286 0xc062ee802485fb) (w 0x2fd2183c5bd0049 0x2dcc012430b8392 0xb6e16d8024861b 0x1972135c26b0049)) (q (w 0x2b6401241c98392 0xca653f8024862f 0x92197cc210049 0x159c01243319a3e) (w 0xcde30080248667 0x92114c2290049 0x17bc0124347872e 0xd6e5ee802486a3))))) (q (q (q (q (w 0x921aecc3f0049 0x77c012435f8f5e 0xd8e2a7802483bf 0x921b3c3ad0049) (w 0xd3c01243698a22 0xdb65df8024869f 0x920ddc1bb0049 0x7fc01241118222)) (q (w 0xd5e1ab802483ff 0x920bdc17b0049 0x16401242fb85f6 0x33e067802480b3) (w 0x92005c00b0049 0x240124373989e 0x7ee0fd80248013 0x921bbcb430049))) (q (q (w 0x75401241cd839a 0x960cf802483ab 0x2f420cfc007009d 0x1a720e6c1cd0096) (w 0x1da43b2837f89ba 0x1a7408c867a8707 0x57c1c141198eb6 0xa40cf80f5039a)) (q (w 0x1d840148119047e 0x325208cc56d0ae2 0x8943b141cd81ea 0xa411f811901ea) (w 0x1b82014c573034a 0x45208cc02900fe 0x22fc09641158236 0x15d2064c7ed0192)))) (q (q (q (w 0xa43a8412d8052 0x15c05b860e834b 0x13c3ab80b0847f 0x1d6413880a70707) (w 0x200435f4387834a 0xdb407580b71506 0x3ae3ac83770786 0x253a1b6c2710705)) (q (w 0x22dc406824f1472 0xaac0b5437782be 0xea416783d101a6 0x3ac1bb85db0c42) (w 0xdb429a83c308ee 0x9c408c82470e02 0xe1c3aa875d034a 0x82a069c7590ec2))) (q (q (w 0x34c3ad40eb9192 0xf3c2fc83ba81a7 0xfb429f847b0132 0x293c32c859b07e2) (w 0x174c2ea88b71092 0x34c08a81a48133 0x1bda069c7690eb6 0x301c15d41158ade)) (q (w 0x105c207892a82d7 0x12cc0fc864e8417 0x1d843b287550cf6 0x1d9409f8c4c83f3) (w 0x74c127802300f6 0x20bc0af886512ae 0xb3c2ed880d116e 0xe0418d407b84e2)))))) (q (q (q (q (q (w 0x15c17e83410cf6 0x82a15dc1a50eb2 0x1594027420b85fe 0x1a7415d87550416) (w 0x9c43ac87650966 0x1ea15dc56f034a 0x15bc0d2876503e2 0x46406987610576)) (q (w 0x8fc17e8cb480f7 0x8fc1058754847f 0x1d9413884b30d3a 0x34c3b08759034a) (w 0x15bc08c807b033e 0x57c1bf423f81a6 0x1ec0cf87610eca 0x1da4069856f047e))) (q (q (w 0xcc0e0407b807e 0xcfc3078975086a 0xa645de894e81a7 0x2b406941c18ef2) (w 0xcec098423f8c2e 0xbf61d38a0e8577 0x52a18dcb110bfd 0x1d5204bc47d012e)) (q (w 0x13c2048765030a 0x1d6219dc2710eb6 0x11f40d2833b0616 0x1da403d80970712) (w 0x86c2648a408617 0x1ec185875908fa 0x260c56d421b848e 0x10bc19e8b5b0262)))) (q (q (q (w 0x83c06882f704c2 0x9c42880970436 0x91c03d847d0052 0x55c25886408437) (w 0x86c1d9875a8617 0x325219dc029034a 0x34417b8261085e 0x3d404b833b041e)) (q (w 0x9c428847d0436 0xfc03d82470052 0x1ee2758288804f 0xcdc031832107f1) (w 0x120a068c1b30626 0x9c3b1421b8096 0xc446a0861a804f 0xbcc129853a848f))) (q (q (w 0xbf2129c61b09ee 0x5b403b428985f2 0x9c0b686de85ef 0x9c17b802900fe) (w 0x9c39a403f807e 0x14c04f83f680ff 0x53e014814e82db 0x842074c0e90dc1)) (q (w 0x23e40fc421180a2 0x3a20fcc03f0ed2 0x15ac0a740e98052 0x48e091824285ef) (w 0x53c0d2836f03f1 0x53c2b5807f01d2 0x53c0a4820e83f3 0xbdc03f876303f2))))) (q (q (q (q (w 0x53e0148cd90293 0x4640fcc0f509f1 0x90e0138149064a 0x52465a81230eb1) (w 0x46409681a50486 0x4642b5814e8233 0x53e0fc8482825b 0x15ac01383250052)) (q (w 0x4660a48119025a 0xb4416f412d8ade 0xa409684828293 0x3a40138325184a) (w 0x4b60508532804f 0x6943b482150eb5 0x2dc0968549009e 0x1d6a096c0e900fe))) (q (q (w 0x1a41c08755143e 0x257c31a8031066a 0x4dc0998abd135e 0xbe400680f10526) (w 0xf941ff8ab90476 0x2842e483c30802 0xfc074807f0052 0x12e4075400d825a)) (q (w 0x2a042ed8443087e 0x1a741418ca5010a 0x1afc3ad87610812 0x6945dc875d0ed2) (w 0xa4006804f0762 0x15bc3ac812d007e 0x2ba4098400d8232 0x1d8c23e8acd0a3a)))) (q (q (q (w 0x3403f8119016e 0x274108403181d2 0x10bc20f403f81d2 0x2d6c13280f31172) (w 0x10244888261013a 0x1d6c3b1876908fa 0xc41d8803f034a 0x3401482c9009e)) (q (w 0x15bc3ac80e900fe 0x434013800d8232 0x4642b7800d0052 0x772006c1190ad2) (w 0x30ac100802782ce 0x68c037834b0053 0x2782018c00d03ea 0x7945368c5112aa))) (q (q (w 0x78c27780b90032 0x1de414c84b30352 0xc43be87810ee6 0x75201fc00d0346) (w 0x340d1833f00aa 0x2a640ce87b680d3 0xb043a580a50dee 0xb042ba407f801a)) (q (w 0x26c578403f807e 0xbd45368c51009e 0x6a41c580ad0172 0x1cdc3be86e30ee6) (w 0x3403482990eda 0xa942628680810b 0x340d48317008e 0xb34521804e816f))))))) (q (q (q (q (q (q (w 0x2e40f2858505ea 0x1e6c05b80ad051e 0x68c39d87a50dce 0x1a401f856d010a) (w 0x1e458240b7801a 0xcc02384fb0bce 0x3403481a90652 0xae40da814680f3)) (q (w 0xb340be83590a0e 0x2634310864b1a1e 0x23cc20184070bca 0x200c191860b0c0a) (w 0x3a600682ff0716 0x199c57e82a50ce9 0x9640e184eb09fa 0x340f281f50346))) (q (q (w 0x1bcc625817681d7 0xe2c075833501d2 0x340f281f508ee 0x1bdc52185ca81d3) (w 0x13c58280e90e96 0x2e40f2812105ea 0x2dc03c80ad051e 0x15b404281f50346)) (q (w 0x6a203cc00d007e 0x3dc53b80b9008e 0x3401f856d00f2 0xccc0df815880f3) (w 0xfc03c85a90c7e 0x3201fc00d0346 0x88400640798b22 0x2de15a800c810b)))) (q (q (q (w 0x32074c1a10019 0x2e400640eb8346 0x2ee05d800c8173 0x3208cc29b0019) (w 0x2d4006412d852e 0x51e159800c816b 0x320bbc29d0019 0xa7c006417d8542)) (q (w 0x68e151800c8343 0x320d2c2230019 0xa5400640c38186 0x75615b800c836b) (w 0x320fcc5210019 0x964006405b80b6 0x85612e800c8423 0x320e2c1c50019))) (q (q (w 0x2f1c00642218ab6 0x8ee4e3800c8447 0x32121c2a70019 0x35c0064259855e) (w 0x9765d3800c81af 0x32130c4930019 0x139400642838b52 0xa5617a800c8527)) (q (w 0x3214bc5fb0019 0x2454006429b860e 0xa7e16d800c853b 0x32038c0710019) (w 0x30e400641c98392 0xa8e31f800c8543 0x32153c3170019 0x252400642af8652))))) (q (q (q (q (w 0xad62e7800c8567 0x3215bca530019 0xcbc00642b98692 0xb26323800c8583) (w 0x32168cbc50019 0x1bc00642db9a1e 0x47608e800c80df 0x3216fc3330019)) (q (w 0x154400642f590ee 0xc1e27a800c85ef 0x3218bc9f30019 0x130c00643238852) (w 0xcbe32f800c8653 0x32199c35d0019 0xd2c006432b8656 0x7d60fa800c866f))) (q (q (w 0x320efc1df0019 0xd8c006433b95a6 0xd261e5800c8683 0x321a5c3670019) (w 0x6ec006434f869e 0xd6625e800c8377 0x32088c1110019 0x7fc006435d9722)) (q (w 0xd8e294800c83ff 0x320bdc17b0019 0x2de4006436786e2 0xbee17d800c86db) (w 0x320dbc1b70019 0x194006415982b2 0x22e045800c80cb 0x321b7c8e70019)))) (q (q (q (w 0x3f400641a98352 0x296052800c81fb 0x32085c10b0019 0xe640aa400d833a) (w 0xd6406bc0d7033b 0x17d4056803306e3 0x804114437f8c2e 0x806061832b02aa)) (q (w 0xfc01a81190aea 0xfcc24d87ea8707 0x4e428480030102 0x169c17288c91226) (w 0x31431586210c4a 0x10ec22e846515e2 0x6c53480630866 0x10f419c81310612))) (q (q (w 0x1bd401a809b0232 0x80c3a487f10fa6 0x59c02781e5031e 0x55402a80d10452) (w 0x11fc1c1822103c2 0x75a001c0c3007e 0xd6a00dc3610232 0x2bcc35740c58406)) (q (w 0x1e8c37a84a10716 0x34602787f10fa6 0xfc23f80030036 0x1abc20581b08007) (w 0x17b4027837f0136 0x35041be829d076a 0xc0402a8019033a 0x41c3a487d30dea)))))) (q (q (q (q (q (w 0x572001c003007e 0x1e8c37a808f0716 0x75c05686af0fa6 0xc01f80a5019a) (w 0xe01f800301a2 0x76c001803f003d 0x59417a4003807e 0x814114401f851a)) (q (w 0x1fbc14287a8807f 0x7dc46e84090df6 0x3ac01a40d1809e 0x1d242fa86f482bb) (w 0x1a1a0b2c61d0b4e 0x1bb43e8879b02c2 0x13c0b280d10e82 0x249400d8033076e))) (q (q (w 0xd44062803f05de 0x4640da8085053e 0xc075847f02ba 0x1cdc30b86e28037) (w 0xfe2f285a7059a 0x1bb4335800d0ee5 0xfc31584f10e82 0x82400e8295009e)) (q (w 0x2b405c82df03ca 0x760bb81a3054a 0x740428351051d 0x7600d800300d2) (w 0x2141a8802702a9 0x7fc00d801d006a 0x6e00184370006 0x6e00d85690005)))) (q (q (q (w 0x9741a7817104b5 0x1ac1308177057e 0x3ac18682b5051e 0x6c00181db0462) (w 0x1543af83688007 0x7603f877c8037 0x9e1ac805501ad 0x1d7a01fc1190069)) (q (w 0x77a035c30100aa 0x1c2a03fc7c500aa 0x1fc2ba40d18366 0x4b401a407f8006) (w 0xcdc0fd802881af 0xc2ba824301d6 0xa600187c500fe 0x1fe37581030d4d))) (q (q (w 0xd4c16682ab1159 0x6c423684070806 0x9b413385db00aa 0x1dc430b800d0b3e) (w 0x2b4075873f11b2 0x1f1c37581b3009e 0xc0758027069e 0xc3e280290ada)) (q (w 0x330419983fc825b 0x289404786a682bb 0xd3c0ae41618802 0x13ec5a8416182c2) (w 0x5960fa81a9055e 0x33540b280ad02c1 0x586001812d0e7e 0x1f0c3cc80911a39))))) (q (q (q (q (w 0x244c45186210f8e 0x13c07e85a30b3e 0x4b4001873f02c2 0x2b401981a88123) (w 0x1f12071c0e301ce 0x24600186eb0122 0x39e17d856d0dc5 0x1ef401482d90121)) (q (w 0x24c423140298006 0x38c044815d0802 0x178c027859f113e 0x9c416d800d0bb6) (w 0x1bac39f87cb0ee2 0x1ef400180290ae2 0x3601480030ad2 0x3453b804705a9))) (q (q (w 0x1f1401480eb0ae2 0x22c05f400d8006 0x3400180eb0546 0xe0068003084a) (w 0x98a006c0c302b1 0x6a2014c057150e 0xbc3e9409180a2 0x16c40f2854919c2)) (q (w 0xac41008089068e 0x2440bd804f004e 0x1522096c0030176 0x224033415982f6) (w 0x1441b78cb900be 0x5ec0278925076e 0x15c410c80bb0122 0x23243108d1d0fe2)))) (q (q (q (w 0x1d2425083b707da 0xd40ac87a30a3e 0x11fc0bd804f0a3a 0x4b400180bb0122) (w 0xc05d80910fa6 0x56602880ee825b 0x2ec096815d81ea 0x17940c6412d8006)) (q (w 0x203c3b8862b04e2 0x77c3de80eb0f96 0x24405a805117b2 0xc0bd804f00ee) (w 0x4641544161825a 0x4b40b087c482cb 0x576001815d02c3 0x1f12014c34f0051))) (q (q (w 0x44c02580f1069e 0x3d4096815d016a 0x3c20aec00302c2 0x1ef2014c0570052) (w 0xa096c12d02ba 0x1aba096c12d0696 0x15b410c8347040e 0x2ec1588089006a)) (q (w 0xe04232862b0bae 0x18c219843b05d2 0x4b403482b100ee 0x2420aec0030176) (w 0x326a048c0030176 0x1e8c35787f10816 0xdbc2b480890942 0x4b40ae809100a2))))))))) (q (q (q (q (q (q (q (q (w 0x576001817b009e 0x2460ae80910fa5 0xac40d4801704c5 0x3264353415d80ae) (w 0x1440f2825902ae 0x3ac2b6828f0ee2 0x13c09687c50e7e 0x246048800302f6)) (q (w 0xc0acc0bb02b1 0x86a0b0c09101ea 0x24407a80ef0ada 0x2f920b3c12d0006) (w 0x4641458015019e 0xd3c23f82210552 0x5ec089804b01e2 0x4b4048816101ea))) (q (q (w 0x1ef40018167016a 0x6fc147404b82c2 0x34143828302aa 0x4b4025801f058e) (w 0x1c6409840038006 0xf04219400d8356 0x154006401f888e 0x36001801f0586)) (q (w 0x12e00183c30151 0xd040fa84fb06c5 0x440ee8275037e 0x6a415782a706b2) (w 0x9ea048c00301d6 0x28bc26c40a99146 0x11fc00f81a1019f 0x1a32089c0030122)))) (q (q (q (w 0x12843a487bf0072 0x55406286f50f46 0x24941db8113010a 0x12c02780910186) (w 0x103c47d4039801a 0x26c60d877a818b 0xa942b986f50e92 0x6ec0d1817d0432)) (q (w 0x12c02780910072 0x15cc00140398006 0x60411a86bc8097 0x6d4067409b8e6e) (w 0x3ac01c87c4819f 0x6a400881dc8227 0x2a452e412d8226 0x3f45bf83c50b46))) (q (q (w 0x80c5a8804f0dd6 0x2cb40aa83010302 0x15cc09681bf03b2 0x6a401981f509f6) (w 0xd640dd80390006 0x5f415281a30432 0x15bc01c87c50226 0x34407140398006)) (q (w 0x55c18040a9869e 0x1f0c3e384b3093e 0x1a405485a1131a 0x7d423b80eb0222) (w 0xc2b780690dd6 0x1a401f803880d3 0x1bd446887488153 0x5dc10c830102ae))))) (q (q (q (q (w 0x2b4193804f01ae 0x1a4054847f0072 0x1cda034c0690f8a 0x1c2c65c893519b6) (w 0xafc0a0829b02ae 0x552054c2a5037e 0x1332012c0250406 0x114c068ca5d151e)) (q (w 0x8440198299066a 0x2140aa84fd05a2 0x39430b839081fb 0x26c06885608223) (w 0xcd4088859f0bb6 0x265401280fd0386 0x5dc10c808509f6 0x7d40f280eb0152))) (q (q (w 0x26e14a804f003a 0x91437184b31965 0x26c37986fb09aa 0x11dc14a801d009e) (w 0xa3c0f281f50062 0xe405680030172 0xa6200ec06901d6 0x55c2ed825919c2)) (q (w 0x11840718cdb0b3e 0x2fc0c086eb1972 0xc2b982c103ca 0x15bc00e8039015a) (w 0xe401f801d8006 0x1d2411c86ae8063 0x35c0bb82190fea 0xe400e8031015a)))) (q (q (q (w 0x9d200ec01d0dea 0x2e414780f7066e 0xc6075801d0122 0xc0400c887d01fd) (w 0x74001857300aa 0x80c07f401981d6 0x2dc0ea8c2b0073 0x214012840c80ab)) (q (w 0x3dc147805502ee 0xc400c82430ae6 0x6600e800301d6 0x21400d803902a9) (w 0x3406185730552 0x6423f8007004e 0x1aa00dc003003a 0x3dc05c82a90232))) (q (q (w 0x74003801b0096 0xd0a00dc01908fe 0xdd2012c0cf0ca6 0x7dc30c88a30942) (w 0xd5466b84750802 0xdc41a18033008e 0xa841db8335004a 0xc00f844b06c6)) (q (w 0x3dc23f819f01ea 0x7400c801b0096 0x1f1200dc0190f8a 0x6c02580f70172) (w 0xc2b5801d0032 0x224028836e8033 0x86403384168037 0xd43fa84a10d5e)))))) (q (q (q (q (q (w 0x1dc0ac81290036 0xc05d800d0122 0x3600c817b009e 0x15c199847305c1) (w 0x11fc0b2835e8037 0xc014815d0036 0x6e006801902f6 0x92c2e98849018d)) (q (w 0x85c12481770432 0x9640ab82d101d6 0xbac4488cb90ade 0x11dc1478051069e) (w 0xc07580770486 0x6600d800d0032 0x3600c800d0f89 0xd200cc16b0f01))) (q (q (w 0x15ac006401b855e 0x24001400d8006 0x76c0064003801a 0x24943e240038006) (w 0xc0dc814b09f6 0xa02004c01b01d6 0x1f4357400d8072 0x86465c86f50e92)) (q (w 0x8ec019801b036e 0x76004800306e2 0x5541408013030d 0xdc400d8085003a) (w 0xa4a00ec0030012 0x340aa402586e6 0x7401280f703aa 0x6c004808502fa)))) (q (q (q (w 0x341c16540098006 0x1640098256801b 0xc0da829f0037 0x7600480eb006a) (w 0xd641a8817503b9 0xfc0018009003a 0xcc4001400981d6 0x9628b81f2803b)) (q (w 0xa3c0ba81e30026 0xcdc0378154804f 0x1d22014c00306e6 0x32e438586f513de) (w 0x33040bb82190066 0x12b46158179037e 0x11c0098141030e 0x5d40a5828f03c6))) (q (q (w 0xc0db80090052 0x78c02380fe8063 0xa4001803102ea 0x9c00140298012) (w 0x76a004c0090052 0xc004814308fa 0xcbc01285b0804f 0x240b9802703f2)) (q (w 0x13ec01a40098006 0x36c18a87c5124a 0x24061815504d6 0x30aa012c003036e) (w 0x2d6c0ee80db037e 0x5f41b881750026 0x960018009004a 0x9400181b7007d))))) (q (q (q (q (w 0x2e0a00ec01d004f 0x168c2cf89130bb6 0xa408886f48053 0x330402787c50172) (w 0x7cc2f384b10a96 0x78c0f28013008e 0x9c00e8175051e 0x15b42b58025015a)) (q (w 0x7600181b70012 0x15ac00e8b7101cd 0xc0db80090ada 0x15a400181b7020e) (w 0xd2415e401d8012 0xbd4143800b0026 0xc00e81730012 0x85400b81868013))) (q (q (w 0x554028814b01e6 0xd5c00480030186 0x41a005c0090006 0x2e001800b036e) (w 0x4e0db803f06ad 0x2e00480030016 0x55406d80511469 0x30c00480030016)) (q (w 0xd5c00181b7020e 0x2400980090006 0x6c0aa400b8006 0xd5c00580030186) (w 0x25c08380030012 0xe001800b0ad2 0x261be83a70d09 0x104a005c0fb07e5)))) (q (q (q (w 0x334c276822d069a 0x1824084869e8027 0x103c13b89388037 0xc544aa401d87aa) (w 0x2d8462a8464804b 0xbe400440278306 0x10ec15086bc8013 0x2e045f48445066a)) (q (w 0x1842014c62b0c16 0x5240f381eb04f2 0xe62ed86210063 0xfe35288c500e9) (w 0x33f4304840b13f9 0xf9c3b98c070d3e 0x2d9c6658c60808f 0x19940d0404b8bc6))) (q (q (w 0x12c4c7405186ba 0x1a52025c1f111a6 0x251c13786b118da 0x15e05a810c80ab) (w 0x74415281990445 0x1662f2858b11a6 0x15e07a80571929 0x19e63083850d45)) (q (w 0x2a034c39b026d 0x114077400b85fe 0x57c0604045824e 0x1cdc3b68779011e) (w 0x318468b406b8dc6 0x1ac34f406f844e 0x1954021806680d7 0x7c42ed890d116e))))))) (q (q (q (q (q (q (w 0x2b417b407590da 0xc35280e50112 0x4740018043023a 0x2e1c062876e80fb) (w 0x1b8c34f8c070f02 0x1edc26387ec8123 0x10c19187f90d62 0x25e001811d034a)) (q (w 0x6e3b9801b0ed9 0x1b403988010009 0x164c38386a306ca 0xf402187cd0b3e) (w 0x21b448685db0bbe 0xe2002c70b03e2 0x1d2c2fa890d0b3e 0x1e9435887e10e26))) (q (q (w 0x13c0028b7d0faa 0x1ec26840058e16 0x6640d7822f1226 0xc7444d85a30272) (w 0x125402186a5111e 0x1cea036c00303e2 0x27da039c6a304de 0x6c002807300da)) (q (w 0x1c2c02788510006 0x14dc2b48cd90712 0x13c002801a80db 0xb9c2d0400599b2) (w 0x1cdc3b687810216 0x132c2c3401b90a2 0xc1c026807b82aa 0x2ac351404d88fa)))) (q (q (q (w 0x169c2cb879d0e0e 0x187401e80430bca 0x1341db83ef1446 0x32e42a480050036) (w 0x21440018cd900da 0x161c4870b009e 0x7c43fc82e70e95 0x10c352890d0b42)) (q (w 0x58c436404d8006 0x1343d2873b0f52 0x6e42880030036 0xd9c28e848f0325) (w 0x3dc07f80b90896 0x136107847d01ea 0x32e4026856f0035 0x13c38580050ad6))) (q (q (w 0xa45b340058712 0x10c4598c6b124e 0x1cea00dc86d0bca 0x167c00d86a300de) (w 0x6e03a886d0bb6 0x1b9c376821f0dd5 0x21b42f1889f0036 0x3364001800500d6)) (q (w 0x2e40e5401b814a 0x334c21d8c510ee2 0x1dcc39b876d0d3e 0xa605280030dc6) (w 0x249c5b38621043d 0xc352888f0b3e 0xf0c04a896280db 0x10c0f8806d119e))))) (q (q (q (q (w 0x2fbc03980a50006 0x3364002801b0052 0x6b42c181488037 0x167c639850d0c42) (w 0x9cc134808f02be 0x2e1c3bc806b0b7e 0x1dcc39b876d0d3e 0x336437187030eea)) (q (w 0x1ab43ed80308053 0x24340608b6702be 0x167c31085db0086 0xc434d406f8d4a) (w 0x4ec03787430e82 0x167c2e185db0c42 0x10c48686a50b46 0x2e440086948063))) (q (q (w 0x1a9c2e485330802 0x1be044808f0d52 0xc403780cd119d 0x24dc18c406f8006) (w 0x12ec2ac86330c8a 0x18f433185db0596 0x341401088b703d6 0x31843d0808f049e)) (q (w 0x1c1c3cd86a30e76 0x13fc001806f0f3a 0x93c45b803880df 0x11dc1b0409b917a) (w 0x92c1e1821906ee 0x1b6c01c88b70dd6 0x2a6001815f0dde 0x74c0a4804107bd)))) (q (q (q (w 0x176c2f1882f113e 0x26c04680a9059e 0x1bb436f86f302be 0x1b6c37786970dce) (w 0x195a020c00300de 0x336400d80410ad2 0x6e00180050052 0x34315855f13b5)) (q (w 0x1cec63087a10042 0xc018879b0d46 0x1bcc0af809a801b 0x1a5c37386ed0dbe) (w 0xc00686db0dde 0x9bc00586ac801b 0x263446188a90006 0x1a6c09587468017))) (q (q (w 0x1a942d0800b0e82 0x340398bef0006 0xa400d804f0e16 0x36002800319b2) (w 0x16ec2be80010335 0x6b445485ab04a2 0x57c63985a10a1a 0x9cc0658269044e)) (q (w 0x1a7c5c3877900d6 0x1c0c3ba87370eda 0x1af2000c0030dc6 0x33ba00dc18113e2) (w 0x176c00d80c10ade 0x6e35280750b3e 0x2a94014c0cd0e7d 0x6e001801b0196)))))) (q (q (q (q (q (w 0x3184682856f10bd 0xc00d86a30e76 0x6e002800d0002 0xc45e81f10229) (w 0xc40c4870a8063 0x1a5c36f86f302be 0x3400080030036 0x15ac32b401b800a)) (q (w 0x3400280010036 0x1de411580188003 0x15bc06440198d3e 0x2c6c17f89531a76) (w 0x15ac65c830f0032 0x67c19284570e16 0x140068001000e 0xa5c02d40018006))) (q (q (w 0xcbc1ff400588fa 0x1dc4006c3c30146 0x1de408e80d50ede 0x1b8c3b9869f170e) (w 0x336400080050006 0x1a5436680388037 0xa9416480650d96 0x176c4f882cb059e)) (q (w 0x168c2e1813b0b3e 0xc08e804300fa 0x1baa01cc05b04ca 0x139c37b400d801a) (w 0x47420581850166 0x3437440418006 0x3637686970082 0xe4006826500b5)))) (q (q (q (w 0x360008cd90036 0x1dc42b2856b0121 0x40028003001a 0x2942b580968037) (w 0x176c02d826510da 0xe6001807d0b3e 0x15ac37d859d1519 0x1bcc00181a70dd2)) (q (w 0x54c2b786f7000a 0x15bc002801b0072 0x33a00dc001001a 0xb2400f843509c2) (w 0x22c3b880650896 0x3407b856b0002 0x22405e40398036 0x1a9c46188a505ee))) (q (q (w 0x7442e085c500ca 0x10c08086b103e2 0x67c07a8003023a 0x3372020c08b0332) (w 0x222c331855d0bca 0x16740f884b30a82 0xbfc02086f705e2 0x15ac18780391636)) (q (w 0x15bc00d819f01ee 0x408e8005001a 0x163bd80018006 0x34da006c4b512c9) (w 0x1d2401a86af0432 0x400187a30086 0x437a4005800a 0x600081db000a))))) (q (q (q (q (w 0x1605d809f0a65 0x260a00dc0010ee2 0x1dc416e80bb0532 0x33f402389fd05f2) (w 0x1a7c00d804f0816 0x1dcc00085690c12 0x2d414c80ee8073 0x401c80f5021a)) (q (w 0xc2c2a040398ef6 0x23242eb8659049e 0x2ca417c8d3f0c3a 0x1dec020c40b08fa) (w 0xe465c87810032 0x1dcc00d804f19fa 0x6e39b869f0006 0xab413f40398ad6))) (q (q (w 0x83c3bc815f0966 0x11e3be8003000a 0x11f414c850106dd 0x11c0278019041e) (w 0x1cdc3b680010006 0x15bc01c87810036 0xbda00cc77b0036 0x1dc400dc0bb013a)) (q (w 0x1cfa00cc0190002 0xe649386a7117a 0x11e0f880070112 0x6840d180330cc9) (w 0x1cfa02dc00301e6 0x2f6435387bd19e2 0x51406e4065816a 0x84c0748255026e)))) (q (q (q (w 0x13ec0428087038a 0x1c076848b00b6 0x6405281f1047a 0x4002802b0006) (w 0x64001804700ca 0x40028389014a 0xae00080050f32 0x3a4098872d02a9)) (q (w 0x714110851d067a 0x12a023c47d16b2 0x641d98003078e 0xc5c152835d0332) (w 0x654695404b8002 0x1aa43a08b6704de 0xc1ae81990096 0x27f2025c0190002))) (q (q (w 0xe2c2058965179e 0x2c2ef805480d7 0x57c3388809023e 0x1ac34d86ad07c6) (w 0x1d02005c04f0006 0x3bc00586a912ca 0x12c10c81cd001e 0x405d80030032)) (q (w 0x9bc04d400f8112 0x1c4c67781cd0097 0x1d2c3ea86b10fc2 0x640018089001e) (w 0x3472007c0010176 0x13c1c5800b07d6 0x7c402c862b0c16 0x1d02005c00301ea)))))))) (q (q (q (q (q (q (w 0x86400586a91a72 0x13c00181f100b6 0x3b407a836f0066 0x33bc025400b8176) (w 0x1ac43f087130726 0x3d4005874b0faa 0x64001800f01da 0x2e00080bb009e)) (q (w 0x24c08d802f1089 0x1a8c39d83650f4a 0x2ec023800b0f36 0xac02780190006) (w 0x133c2c3400b8002 0x11f411080e902aa 0xe2007c47d0636 0x641d9800303e2))) (q (q (w 0x225c62340398f7a 0xcc20e838b0e7e 0x7c401c808901e6 0x1f1c00c80010006) (w 0xe403287c68073 0x13c005800f0f32 0xc00c80010056 0x2ec0eb400b8aea)) (q (w 0x3e00580010f8a 0x102c0c2826f0e91 0x1fc43e987a30d5e 0x64005800100ae) (w 0x2e007804f0006 0x1aa43a0802d0019 0x2a007c003000e 0x2edc06f402b8ad2)))) (q (q (q (w 0x1400386a70f96 0x6400080050f7a 0x161a016c02b1972 0x147456681310992) (w 0x93201cc47d0176 0x21403d404799ee 0x11f418380390552 0x12e05886b48073)) (q (w 0x17541db8a4f00bd 0x86428e824d0a3e 0xa94111831709c2 0x24c0178a71157e) (w 0x262017c0bb0096 0x1f643e883b905fe 0x12e00186a90f36 0x6402583b3005d))) (q (q (w 0xe42a4804f1972 0x4005802b005a 0x1d04059874e805f 0x6401783250d36) (w 0xac0168549009e 0xfc417f8798805f 0x24c12785d5149e 0xc49387c30d4e)) (q (w 0xe42a4804f1972 0x4005802b005a 0x2e0008077005e 0x1f4c3fa80b30d5d) (w 0xac00c804f0a92 0x4016800b00ae 0x2d7401d80508017 0x934033824f0432))))) (q (q (q (q (w 0x19c2015c0bb0006 0x24c35186ad07c6 0x7c464c402d8726 0xbe3e389270d4e) (w 0xdba01cc56b0015 0x11f456d80150022 0x2ec00f89910262 0x338445d802a8023)) (q (w 0x32e400c81c7005a 0x2ec02280030002 0xe40088005009e 0x2c2b780010016) (w 0x8c09f80c68023 0x22f40e788b3011a 0x176c417880d124e 0x83c05281f110da))) (q (q (w 0x6410e856f0006 0x4401c8cb90016 0x15bc0178002802b 0x441078015009e) (w 0xada008c00b0032 0x12cc105401581ea 0x1f1c3e187990f96 0x7e65c86a7033e)) (q (w 0x83c00f856f0015 0x2c0008011002a 0x4600080770072 0x12d4357890b0bed) (w 0x48c02781cd0032 0x2c00080110176 0x3200fc0110e92 0x33405285330112)))) (q (q (q (w 0x2c00c801f043a 0x2ec0018011039a 0x2e005856f0002 0x2e00580110f89) (w 0x46005801b0001 0x227c3e38be90f79 0x9945ec89470bc6 0xc17b825f016a)) (q (w 0x2c008811d034a 0x404e80010032 0x2c000814f0016 0x7e40087bc8023) (w 0xcbc0908b270802 0xc140fc82f7016a 0x6c0d280e10142 0x99400f81208047))) (q (q (w 0x27417b825f016a 0x15a400d80230a92 0x4400c8001034a 0x20bc5d440118016) (w 0x3c44a381270bb6 0x97c317815704ca 0x6c04e81f906da 0x640008003034a)) (q (w 0x4200cc0110016 0xca407840118ade 0x4400c80f5013a 0x8fa000c0010016) (w 0x102c3b882990362 0x1b8c34f87370ee6 0xdac08e870b009e 0x57c26e400b8002)))))) (q (q (q (q (q (w 0x1cdc3be87790f02 0x4143e240118d3e 0xdf200cc6e30ee6 0x119c1c08a450cde) (w 0x21b400785e3113e 0xc0528abd0032 0x32e427b84010622 0x3e000836b023a)) (q (w 0x1a1a00cc0190001 0xc341810505c6 0x6e1e18a0b0112 0x186c0b4873d0d4d) (w 0x47439f82470066 0x1bac30d816906d6 0x2940b4877103e2 0x7e00080030c36))) (q (q (w 0xc011c00d0fe1 0x1d240c8802b8d5e 0x1dec0c8836b023a 0xdac08e801f0e16) (w 0xaea016c0010322 0x1cf410c80330a5a 0x1f1c34281f112ca 0x1a9c001826f0d06)) (q (w 0x83c4a5800b0e7e 0xb4385885108fa 0x41b5811d003e 0x2e2b4802d0f8a) (w 0x1de40e080210c79 0x47400186e30e6e 0x115402a401f86d6 0x314c00182b9085a)))) (q (q (q (w 0x1cf44e4402d867e 0xe8401981c7121e 0x314c001802d1182 0x3e40f6402d8002) (w 0x28c41c080030816 0x13c629802d0d36 0xcfc02e870b003e 0xb1423b836b023a)) (q (w 0x1bca01cc0010016 0x1a5c36f86f708b6 0x174385801f0072 0x47419f82c508ee) (w 0x2c001800106d6 0xde41a28634803f 0xc84189866f0672 0x1d2201cc3c314aa))) (q (q (w 0xe4385877b0056 0x41b5811d003e 0xe63b8801f8ad2 0x1a9c0f889271a09) (w 0x474022c73f0006 0x294000801f06d6 0x7c375800b0072 0x1b7c24686f280a3)) (q (w 0x1f1c0f880450d2e 0x14402ac0030e16 0x41b5811d0072 0x2e2b4801f0016) (w 0x8cc00c812f022d 0xa640a640198002 0x16843b8877b0c2e 0xdac08e873705ce))))) (w 0x1e0465c8019009e 0x47439b808f0016 0x1b8c34f800106d6 0x33)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1687744),(1,46),(2,14698602655),(3,1761313),(4,8892312542055754162192),(5,136902083854368),(6,579390092938286535329393614870),(7,5030631863655155099813257348890656),(8,614090803521092559196693987375),(9,4549505844747412921712925267519395789426311182),(10,14698143777),(12,1040437077642575904),(13,40047679164302368428601616163974414367),(14,4464634531226933575705),(16,130870020250286612505944086),(17,594281943415754441160717967382),(18,1058472920723611790),(19,479158783459459226111507997575860130668566),(20,14429896758),(21,8855491033431208624150),(22,39881606809322948173405155332339261462),(23,4868347823187644352362819604570144),(24,4563933369521113907295211841855510),(26,1917106),(31,2454426607009606124568040807063574),(32,4766938221729877498851397233483798),(34,8486484158688302473247),(35,26599578080273431238426646),(37,5030607101831131929436922613006391),(38,8671010169865356165153),(39,1753174),(42,594280740135354659652908884000),(48,15705309377),(49,14161666199),(52,67708000345698095848497296),(54,38219848670936776506985372420768260118),(56,12953313437),(59,12215115830),(60,120409476645021),(63,119857371422753),(65,62480652685583583982843168605641965590),(66,1482931),(74,542281209981927381692559122446),(82,16107888752),(83,129207314866383),(87,5801311425435917693062990772035606),(92,14698127515),(93,14698143899),(96,195611453197918226425913270294),(101,1013409975407730711),(102,120410953138230),(105,4766908537162942745316768503562271),(106,255044967754003262176997089294),(108,66498041368780108440174737),(127,105563720646689),(139,15503991002),(142,1499214),(144,1277980),(149,31133418915283602346598425),(151,1040455223679312079),(153,9150593988386933588118),(154,871572356873622988256996229145),(158,247723820377620494),(159,6643925002),(163,12953559197),(168,1008920128870670369),(170,12081004712),(173,4169428075403597389838),(182,14430101663),(191,86743637538542289527496718),(193,4766908537161725260207902129643542),(200,1080993118689124559),(203,9150643533480594161876),(207,704545),(222,15503441950),(228,128654807089199),(254,26296202859673312393682958),(262,15503909023),(263,129208120254682),(273,120409141100703),(274,129208119722143),(277,103669853607938883508887577),(280,1581239),(281,129208120172751),(283,1012665177384107977171185975321),(288,14429192216),(297,1121523315238363295),(318,614090803521236674385374011439),(324,1085481320321261639),(328,1116998822071083153),(332,129205502337088),(340,124259445424306),(345,120960977617055),(361,299615645461891771488432029721),(366,129208120033446),(369,132505581248657),(371,15533198908101577072662),(374,11474419802734741610528),(382,1085481322938622097),(385,299615645461932311582196629529),(387,132506923581613),(391,1116998271308333089),(399,54103894787536067051593742),(402,12214255649),(403,136354610241751),(405,12953493658),(413,120409476710557),(439,120407194779790),(445,1085491219147604110),(452,15772475607),(476,93696215596118192817561625),(481,14698602707),(484,869282149592907921),(492,123155906789409),(500,12987052816778588848157),(506,9150666053678626570438),(523,12618117929805699014681),(574,15772475619),(575,15705358563),(594,1117024664621293736),(620,16376414386),(630,279803768576604364068803043350),(640,15503999127),(654,124259512524954),(655,136354610184402),(658,129208187412678),(676,136354475982937),(703,136354609922226),(719,3383583),(762,10551929453568162258958),(775,1058466322848104590),(787,8855495621703097540762),(796,1040455772965273766),(800,129208187412646),(810,7600878300365559554063),(833,2398328957001978265617),(900,86441406191725022686732313),(901,117659959279639),(902,1058466322915647559),(915,12618009843415447429145),(917,12987052816778589241376),(984,871584749322576784880501506073),(998,8265069173412978876431),(1031,12987052816778924843040),(1036,9150621011627119288416),(1042,3449209),(1049,36573843403009611417452576),(1062,4464580488031405129753),(1064,129208119705630),(1065,1058466873409683663),(1103,3514721),(1104,72544220164525770350887084),(1118,19647073926779507122053142),(1119,2810167),(1121,3449175),(1123,26599578080260235488083990),(1124,3383639),(1127,119858981494807),(1145,3383631),(1146,34155733468823776722681870),(1147,11437373169657520209951),(1149,26599578080260235488075790),(1158,19647110820264355939139598),(1165,127007553347726),(1171,1035947773276839975),(1176,4464530948985931104288),(1179,13872496542762679066649),(1191,13208332681418425950255),(1194,1058466322848465038),(1202,279794095952431733781381193750),(1207,132505044328607),(1218,113810661957786),(1232,1035951070201561121),(1237,118211594543254),(1245,864740062561566745),(1252,1035858154019414040),(1282,299615645461932312132019552281),(1319,3514711),(1336,542278793642921171429886263318),(1395,1117010367546597430),(1403,123155906691105),(1410,15436873824),(1421,1035914782559445025),(1428,571996609764109550677863374870),(1443,67707557569739948162424879),(1444,127007553347743),(1451,195611453197918226425913270297),(1453,15503999119),(1457,8486430102296889712670),(1459,8486511180284925698087),(1467,100949106403997718168330257),(1471,26296202859679909463449614),(1516,123159933321309),(1531,106113476198430),(1533,255042247670909137507758366745),(1577,129207314809039),(1584,8486430115490425069607),(1594,9150620988537844391975),(1610,10738720922),(1628,136352328237113),(1630,113810125045910),(1644,123158188507169),(1645,16926990787607296603275286),(1648,11807033199941621514272),(1662,864791189852258327),(1691,2398324455051618361358),(1695,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546919 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dc400fc2990c1d 0x57c3bd8cdb015a 0x1cdc04780190ef2 0x32e400186e30d3e) (w 0x41b5811d0016 0x4bc00d800e8033 0x4740058cb90466 0x3e00c800106d6)) (q (w 0x6e23e8b5b0049 0x15bc1c0872b168d 0x34dc67080331236 0xb9c10c85df0c46) (w 0xac3fa86af006a 0x1d241b5811d0006 0x3c027870b0036 0xdac08e800b1972))) (q (q (w 0x1f12007c0190002 0x83c2ba401b8466 0x2140c58154804b 0xc54154852505ba) (w 0x423e8025060e 0x2c007801b0f8a 0x2007c1bd0002 0xb8c342401b814e)) (q (w 0x11405280030d06 0x3c00c8cb90036 0x41b5811d0016 0x32c09988528037) (w 0xdac08e80cd0786 0x2c00d88cf0112 0x6e000836b023a 0x9623f83270f89)))) (q (q (q (w 0x6e005800f0036 0x2094461840f0105 0x16840bf8c7503ce 0x17d45bf81fd121a) (w 0xbe42a488c68073 0x183c4aa837b015a 0x2722022c33f009e 0x11401981fd0072)) (q (w 0x13c65c8003005a 0xb6000836b023a 0x1243a0837b0e95 0x2b9c33c818305a6) (w 0xb434d87470e9e 0x32e4341804f067e 0xc000836b023a 0x253c040813e805b))) (q (q (w 0x18f41be82f907e6 0xe9c019803d0c3a 0x1a1401c802119b6 0x47435387c3124e) (w 0x1cfc001868306d6 0x13c007802d00aa 0x2c65c801b0e16 0x64000836b023a)) (q (w 0x1f4c44f8134805b 0x11c2b785d505f2 0x103c10c803311ee 0x1fd435780350072) (w 0xdac08e80030056 0x13c385802d0e92 0x3c00c8cb90036 0x41b5811d0016))))) (q (q (q (q (w 0x227c49887b08037 0x93c37685d50832 0x26aa015c6fb0062 0x22438586eb0786) (w 0x1b7c379815f0056 0x64007801b0d2e 0x474001800b1972 0x1dea005c00106d6)) (q (w 0x3e0058cd9009a 0xc007856f0021 0x41b5811d033e 0x3e0058cd90ad6) (w 0x4043538c530d5d 0x2c66c80ff074a 0x1baa008c00f0002 0x293c20b86f50e1a))) (q (q (w 0x6f458d83b90baa 0xe9400780110d2e 0xc9407f856b061e 0xc005819f19b2) (w 0x2e000836b023a 0x3e3b881910ef5 0x55c26c85430c81 0x7c44b288bd0432)) (q (w 0x1a9c049847d0006 0x13c2b481910f8e 0xc04980228023 0x15a400780110d5e) (w 0x2c03b8253009e 0x3e000836b023a 0x26ec67e83151651 0x1dc23e8233009e)))) (q (q (q (w 0x41b5811d0016 0x3c3bd87810d3e 0x14540c584a48023 0x2d2418a852505ba) (w 0x1fc428a84ac8033 0x345a48315130a 0x1f1435780bb0126 0x44106804f0006)) (q (w 0x2c00780770032 0x36000836b023a 0x3e3b880bb003d 0x4605d80530c1d) (w 0xc017816d009d 0xdac08e8077001a 0x66000800b0022 0x2c0008569001e))) (q (q (w 0x1fc200fc77b0037 0x8e3a486af12ca 0x72465e82190112 0xc1b5811d0176) (w 0x2c00d801f0ad2 0x6e00d87c50002 0x4005800f0ef5 0x2a00cc019001f)) (q (w 0x105a00fc00102da 0x7bc52786850512 0x24c1dc88bd0baa 0x1f0c35389270f96) (w 0xc00f804f0022 0x474006801b0016 0x64007800106d6 0xdac08e800b00ee)))))) (q (q (q (q (q (w 0x15bc03440198002 0x8c15982fd12de 0x24c0778063002e 0x8640278053197a) (w 0x1abc01a80bb064e 0x6c00580030f8a 0x3c000836b023a 0x1d24006801908fe)) (q (w 0x41b5811d0032 0x54400a8116801b 0x3e000800b001a 0x2c006856b02a1) (w 0x12cc3e340178002 0x1a9c493856f109a 0xc00887cb0f86 0xdac08e8325033e))) (q (q (w 0x4005800d02a2 0x1f12000c017001e 0x340058001002a 0x2e02180948003) (w 0xc37987a10fa2 0x1fe427687d8801b 0x13b4358400f8f52 0x23ea00bc6a30d52)) (q (w 0x9dc17c80410f9a 0x11f442880031652 0x1d2c27687408033 0x3c00b80190e76) (w 0x15cc027870b0a92 0x15b442885710712 0x3e00082310006 0x2e120800b0d45)))) (q (q (q (w 0x8da00bc56d0001 0x4c09e815b03d2 0xe2c021806d16ae 0x20643d4808f0006) (w 0x18f424f84870966 0xc0af808f0042 0x3419384770016 0xc00782310786)) (q (w 0x5c0008571014a 0x1f2c13b80c08017 0xc04789270f32 0x3c00b800b0d4e) (w 0x1bb2005c0010462 0x1b9c37986fb0606 0x294007800b0d2e 0xa400b80010ae2))) (q (q (w 0x1d02005c0010462 0x1cec34d874701aa 0x155c49b400d8caa 0x1fbc4128621101e) (w 0x2fec2d0859f0fa2 0x18ac40740138e12 0x1e6c00e80210aae 0x4c63087a10f52)) (q (w 0xfc35440138006 0x4c35186b50d5a 0x4e00082310006 0x1bec376822b1a7d) (w 0x4c34b8b630de6 0x3436f40138006 0x1c2c00b85490026 0x8c4001800b009e))))) (q (q (q (q (w 0x42b9800f0002 0x362b980008017 0x1fd401a831f0d5d 0x2c3a480030086) (w 0x1e8c0008231002e 0x2e00586f50016 0x14941fa832d06f9 0x15c423e831516b6)) (q (w 0x15cc030800f8ada 0x198a009c00b0002 0x106404785410042 0x1f2c35384b304ee) (w 0xc58280a70f86 0x15c40528013002e 0x4c01280010016 0x60c5b34019802e))) (q (q (w 0x1884013401b98ea 0x34c05780b90b3e 0xcc0fe401d867e 0x9f43ec8277008a) (w 0xc00d801d0d52 0x1c2c02780130016 0x5c2a480010462 0xdc00487c68037)) (q (w 0x7f425983f10066 0x8413b884d0c3a 0x1f0c3e586a7124e 0x4c00580030036) (w 0x4118870b009e 0x18400b80190a92 0x2600085730002 0x314c1c08a0517ed)))) (q (q (q (w 0x1bac13b85730dda 0x1a5c37986fb0dea 0x4c00580010012 0x60c3a04009802e) (w 0x3342b9804f0e16 0x1b7c00587490e7e 0x8c400480170e9e 0x24c02040098002)) (q (w 0x1f2c35387bd04ee 0x2d6c280804f06de 0x20ca005c47d0712 0x1ef425982770832) (w 0x1f0c3e586a717b2 0x1c400285710f8e 0x2400b800b0002 0x3bc092868a800b))) (q (q (w 0x1fb447a80330076 0x22fc39340138f42 0x147c10c83b704a2 0x66049851d0afe) (w 0x138411182d71929 0x57c05d832b0032 0xcd400080030026 0x2405d809314e2)) (q (w 0x4027800b0ae2 0x2400b80050a92 0x19c404483c88027 0x23cc4648b7707e2) (w 0x1a5417f83e90c42 0x4c35186b50d5a 0x13c00580710006 0x5c00285490002))))))) (q (q (q (q (w 0x12a009c0090176 0x4c35487d904ee 0x152402780090016 0x240088017000a) (w 0x1ef417683b88023 0x1f0c3e586a717b2 0x2c002804f0022 0x400480710006)) (q (w 0x15cc0008061002e 0x8c400480770002 0x5bc31c40058002 0x189c0aa851d067a) (w 0x419d80b9010a 0xbcc0cb400988fa 0x1c23e80091142 0x10ac06c4007800a))) (q (q (w 0x138428e80870a3e 0x1e405c80850c4e 0x260a385710676 0x1bac353812b0f31) (w 0x1c4d0827d0012 0x15c4118819f0006 0xf6457b856d0522 0x1aba003c001000a)) (q (w 0x2e37a87d30206 0x9f2003c005000e 0xc007800900fe 0x2bdc2b88231033e) (w 0x14000856d07b2 0x15cc002800b000e 0x3d411240078002 0x1a9a004c007000a)))) (q (q (w 0x15c4090827d021e 0x1c40cf80030ada 0x8c40028007002a 0x600680090002) (w 0x1f1400380150009 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h62 h67 h69 h76 h95 h97 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have good : Claims4 f s2546919 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1213,Z2223,Z3670⟩,⟨(R u1 Z424 1),Z1412,(R (R Z2538 u81 81) u97 97),Z3906⟩,⟨Z783,(R Z1768 u3 3),Z2872,(R Z3985 u29 29)⟩,⟨(R u18 Z982 18),Z2011,Z3327,Z4077⟩⟩,⟨⟨(R u1 Z205 1),Z1268,Z2255,Z3758⟩,⟨Z557,(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),(R Z3926 u76 76)⟩,⟨Z806,(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4023⟩,⟨Z1058,Z2044,Z3463,Z4108⟩⟩,⟨⟨Z316,(R u82 Z1329 82),(R u62 Z2343 62),Z3794⟩,⟨(R (R Z669 u69 69) u73 73),Z1606,Z2670,Z3946⟩,⟨(R u18 Z891 18),(R (R Z1900 u69 69) u97 97),(R (R Z3096 u59 59) u64 64),Z4041⟩,⟨(R u82 Z1114 82),Z2096,Z3539,(R Z4126 u45 45)⟩⟩,⟨⟨Z395,(R (R Z1392 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),Z2745,(R Z3965 u29 29)⟩,⟨(R Z940 u3 3),(R u98 Z1944 98),(R u62 Z3195 62),(R Z4059 u29 29)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3617,Z4145⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1217,Z2229,Z3686⟩,⟨Z512,Z1425,(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨Z787,(R u67 Z1779 67),(R (R Z2884 u55 55) u64 64),Z3995⟩,⟨(R u82 Z998 82),Z2017,Z3337,Z4085⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R Z2275 u76 76),Z3763⟩,⟨Z588,(R u62 Z1513 62),(R (R Z2642 u119 119) u123 123),(R Z3931 u76 76)⟩,⟨Z813,(R u98 Z1828 98),(R u62 Z2977 62),Z4027⟩,⟨(R (R Z1074 u69 69) u81 81),Z2051,Z3488,Z4112⟩⟩,⟨⟨(R u67 Z333 67),Z1349,Z2357,Z3823⟩,⟨Z681,(R (R Z1628 u31 31) u64 64),Z2679,(R Z3951 u45 45)⟩,⟨(R u82 Z906 82),Z1905,Z3111,(R Z4045 u53 53)⟩,⟨Z1129,(R (R Z2115 u73 73) u97 97),Z3559,(R (R Z4130 u45 45) u57 57)⟩⟩,⟨⟨Z402,Z1397,(R u128 Z2473 128),Z3874⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1723 34),(R (R Z2752 u119 119) u125 125),Z3970⟩,⟨Z950,Z1955,(R u128 (R u127 Z3295 127) 128),(R Z4063 u29 29)⟩,⟨Z1186,Z2174,Z3632,Z4150⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1225,Z2235,Z3704⟩,⟨Z519,(R Z1444 u76 76),(R u98 (R u82 Z2586 82) 98),(R Z3915 u57 57)⟩,⟨Z791,Z1789,(R u128 Z2899 128),(R Z4007 u53 53)⟩,⟨(R u82 Z1009 82),Z2025,Z3412,Z4095⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1305 18),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z620,Z1528,Z2647,(R Z3936 u76 76)⟩,⟨Z823,(R u98 Z1841 98),Z3001,(R Z4031 u57 57)⟩,⟨(R u18 Z1082 18),Z2057,Z3495,Z4117⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1367 u31 31) u59 59),Z2368,Z3830⟩,⟨Z705,(R Z1632 u64 64),Z2690,Z3955⟩,⟨(R u82 Z912 82),(R u34 Z1917 34),Z3117,(R Z4050 u29 29)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 Z2126 34),Z3575,Z4135⟩⟩,⟨⟨(R u1 Z408 1),Z1401,(R u128 Z2480 128),(R Z3895 u76 76)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1737 98),(R Z2776 u53 53),Z3974⟩,⟨(R u67 Z960 67),(R (R Z1982 u47 47) u55 55),(R u128 (R u127 Z3299 127) 128),(R Z4069 u45 45)⟩,⟨Z1191,(R (R Z2195 u47 47) u59 59),Z3639,(R Z4158 u53 53)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1235,Z2242,Z3721⟩,⟨Z528,Z1481,Z2598,(R Z3922 u76 76)⟩,⟨Z795,Z1799,(R Z2908 u119 119),(R Z4018 u29 29)⟩,⟨Z1023,Z2040,Z3445,(R Z4104 u45 45)⟩⟩,⟨⟨Z309,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z654,Z1538,Z2655,Z3941⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,Z3086,Z4036⟩,⟨(R u82 Z1107 82),Z2068,Z3517,(R Z4121 u57 57)⟩⟩,⟨⟨Z353,Z1381,(R Z2379 u126 126),Z3858⟩,⟨Z720,(R u128 Z1650 128),Z2699,Z3959⟩,⟨Z922,(R u98 Z1937 98),(R u62 (R u61 Z3184 61) 62),(R (R Z4055 u29 29) u45 45)⟩,⟨Z1161,(R u98 Z2148 98),Z3613,Z4139⟩⟩,⟨⟨(R u1 Z417 1),Z1406,(R Z2511 u53 53),Z3901⟩,⟨Z779,Z1746,(R Z2800 u126 126),(R Z3978 u57 57)⟩,⟨Z970,(R Z2006 u111 111),Z3318,Z4073⟩,⟨Z1202,(R (R Z2217 u111 111) u123 123),Z3649,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1214,Z2224,Z3680⟩,⟨(R u1 Z426 1),Z1413,(R (R Z2539 u81 81) u97 97),Z3907⟩,⟨Z784,(R Z1770 u3 3),(R (R Z2880 u55 55) u64 64),Z3987⟩,⟨(R u18 Z983 18),Z2013,Z3328,Z4079⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2257,Z3760⟩,⟨(R u67 Z558 67),(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),(R Z3928 u76 76)⟩,⟨Z807,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),(R Z4024 u45 45)⟩,⟨Z1064,Z2045,Z3464,(R Z4109 u53 53)⟩⟩,⟨⟨Z320,(R u82 Z1331 82),Z2344,Z3799⟩,⟨(R (R Z670 u69 69) u73 73),Z1617,Z2671,Z3947⟩,⟨(R u18 Z894 18),(R (R Z1901 u69 69) u97 97),(R u128 Z3108 128),Z4042⟩,⟨(R u82 Z1115 82),Z2102,Z3540,(R Z4127 u45 45)⟩⟩,⟨⟨Z399,(R (R Z1393 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z3966⟩,⟨(R Z941 u3 3),(R u98 Z1948 98),(R u62 Z3196 62),(R (R Z4060 u29 29) u53 53)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3618,Z4146⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1218,Z2230,Z3688⟩,⟨Z513,Z1427,(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z788,Z1780,(R Z2885 u64 64),(R Z3997 u45 45)⟩,⟨(R u82 Z1000 82),Z2019,Z3339,Z4087⟩⟩,⟨⟨Z287,(R u18 Z1290 18),Z2307,Z3764⟩,⟨Z590,(R u62 Z1515 62),(R Z2644 u123 123),(R Z3933 u76 76)⟩,⟨Z817,(R u98 Z1836 98),(R u62 Z2978 62),Z4028⟩,⟨Z1076,Z2052,Z3489,(R Z4114 u45 45)⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),Z2359,Z3826⟩,⟨Z690,(R (R Z1629 u31 31) u64 64),Z2680,Z3952⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R u128 Z3114 128),Z4046⟩,⟨Z1135,(R u34 Z2119 34),Z3560,(R Z4131 u45 45)⟩⟩,⟨⟨Z403,Z1398,(R u128 Z2475 128),Z3875⟩,⟨Z751,(R u34 (R Z1729 u2 2) 34),Z2753,(R Z3971 u45 45)⟩,⟨(R u67 Z951 67),Z1958,(R u128 (R u127 Z3296 127) 128),Z4065⟩,⟨Z1187,Z2179,Z3633,(R Z4153 u53 53)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1227,Z2236,Z3706⟩,⟨Z522,(R Z1446 u76 76),(R u98 (R u82 Z2587 82) 98),Z3916⟩,⟨Z792,(R u67 Z1790 67),(R u128 Z2900 128),Z4009⟩,⟨(R u82 Z1010 82),Z2028,Z3434,(R Z4097 u57 57)⟩⟩,⟨⟨Z300,(R u18 Z1306 18),(R (R Z2325 u111 111) u125 125),Z3774⟩,⟨(R (R Z643 u29 29) u45 45),Z1529,Z2652,(R (R Z3937 u57 57) u76 76)⟩,⟨(R Z825 u76 76),Z1850,(R Z3013 u126 126),Z4032⟩,⟨(R u18 Z1087 18),Z2058,Z3496,Z4118⟩⟩,⟨⟨(R u67 Z344 67),Z1369,Z2370,Z3831⟩,⟨Z707,(R u128 Z1645 128),Z2695,(R Z3956 u53 53)⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R Z3121 u123 123),(R Z4051 u29 29)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2128 34),Z3577,(R Z4136 u53 53)⟩⟩,⟨⟨(R u1 Z411 1),Z1402,(R u128 Z2481 128),Z3896⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1739 98),Z2782,Z3975⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),(R u128 (R u127 Z3300 127) 128),Z4070⟩,⟨Z1192,(R (R Z2196 u47 47) u59 59),Z3641,(R (R Z4159 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z1260 u29 29) u57 57),Z2250,Z3722⟩,⟨Z531,Z1490,Z2604,(R Z3923 u76 76)⟩,⟨Z796,(R u34 Z1800 34),Z2946,Z4019⟩,⟨(R (R Z1048 u29 29) u53 53),Z2041,Z3449,Z4105⟩⟩,⟨⟨Z310,(R u82 Z1323 82),Z2329,Z3791⟩,⟨Z660,Z1540,Z2656,Z3943⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,(R (R Z3092 u59 59) u64 64),Z4038⟩,⟨(R u82 Z1108 82),(R (R Z2089 u45 45) u57 57),Z3521,Z4122⟩⟩,⟨⟨Z361,(R Z1388 u95 95),(R Z2380 u126 126),Z3860⟩,⟨Z721,(R u128 Z1651 128),Z2732,Z3961⟩,⟨Z924,(R u98 Z1938 98),(R u62 (R u61 Z3185 61) 62),(R Z4056 u29 29)⟩,⟨(R Z1176 u95 95),(R u98 Z2151 98),Z3614,Z4141⟩⟩,⟨⟨(R u1 Z420 1),Z1407,(R (R Z2513 u53 53) u57 57),(R Z3902 u29 29)⟩,⟨Z780,Z1751,(R Z2801 u126 126),Z3979⟩,⟨(R u18 Z971 18),(R (R Z2008 u111 111) u119 119),Z3321,(R Z4074 u53 53)⟩,⟨Z1210,(R (R Z2219 u111 111) u123 123),Z3661,(R Z4165 u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1215,Z2226,Z3683⟩,⟨(R Z484 u2 2),Z1421,(R u34 (R u18 Z2551 18) 34),(R Z3908 u45 45)⟩,⟨Z785,Z1777,(R (R Z2881 u55 55) u64 64),Z3989⟩,⟨(R u18 Z985 18),Z2014,Z3333,Z4081⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1282 u73 73) u81 81),Z2266,Z3761⟩,⟨(R (R Z561 u73 73) u76 76),Z1500,Z2630,(R Z3929 u76 76)⟩,⟨Z811,(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z4025⟩,⟨(R (R Z1070 u69 69) u81 81),Z2046,Z3465,Z4110⟩⟩,⟨⟨(R u67 Z331 67),(R u82 Z1332 82),(R u62 Z2345 62),Z3800⟩,⟨Z671,Z1618,Z2673,Z3949⟩,⟨(R u18 Z896 18),(R (R Z1903 u69 69) u97 97),(R u128 Z3109 128),Z4043⟩,⟨(R u82 Z1120 82),(R (R Z2112 u73 73) u97 97),Z3542,(R (R Z4128 u45 45) u53 53)⟩⟩,⟨⟨Z400,Z1394,(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z3967⟩,⟨Z948,(R u98 Z1949 98),(R u62 Z3197 62),(R Z4061 u29 29)⟩,⟨Z1182,(R u98 Z2161 98),Z3619,(R Z4147 u57 57)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1222,Z2231,Z3697⟩,⟨Z515,Z1429,(R u98 (R u82 Z2577 82) 98),(R Z3913 u53 53)⟩,⟨Z789,(R u67 Z1781 67),(R u128 Z2896 128),Z3999⟩,⟨(R u82 Z1007 82),Z2020,Z3341,Z4091⟩⟩,⟨⟨Z288,(R u18 Z1297 18),Z2311,Z3765⟩,⟨Z618,(R u62 Z1516 62),(R (R Z2645 u119 119) u123 123),(R Z3934 u76 76)⟩,⟨Z818,(R u98 Z1837 98),Z2994,(R Z4029 u53 53)⟩,⟨(R u18 Z1077 18),Z2054,Z3491,Z4115⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),Z2362,Z3828⟩,⟨Z694,(R (R Z1630 u31 31) u64 64),Z2681,Z3953⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R u128 Z3115 128),(R Z4047 u57 57)⟩,⟨(R Z1150 u31 31),(R u34 Z2122 34),Z3561,Z4133⟩⟩,⟨⟨Z404,Z1399,(R u128 Z2477 128),Z3878⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1735 98),(R u62 Z2767 62),Z3972⟩,⟨Z952,Z1965,(R u128 (R u127 Z3297 127) 128),Z4067⟩,⟨Z1189,(R (R Z2191 u47 47) u59 59),Z3635,Z4154⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1230,Z2240,Z3716⟩,⟨Z524,Z1478,Z2594,(R Z3918 u76 76)⟩,⟨Z793,(R u67 Z1791 67),(R u128 Z2902 128),(R Z4011 u57 57)⟩,⟨(R u82 Z1011 82),Z2031,Z3437,Z4099⟩⟩,⟨⟨Z302,(R u18 Z1308 18),(R (R Z2326 u111 111) u125 125),Z3784⟩,⟨Z647,Z1532,Z2653,(R Z3938 u76 76)⟩,⟨(R Z826 u76 76),Z1852,(R Z3017 u126 126),(R Z4034 u29 29)⟩,⟨(R u18 Z1094 18),Z2063,Z3498,(R Z4119 u53 53)⟩⟩,⟨⟨(R u67 Z345 67),Z1370,(R Z2376 u126 126),Z3832⟩,⟨Z718,(R u128 Z1647 128),Z2696,Z3957⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1932 98),(R u62 (R u61 Z3182 61) 62),(R Z4053 u29 29)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2134 34),Z3578,Z4137⟩⟩,⟨⟨(R u1 Z414 1),Z1403,(R Z2483 u111 111),Z3897⟩,⟨Z777,(R u98 Z1740 98),Z2783,(R Z3976 u53 53)⟩,⟨(R u67 Z962 67),(R (R Z1984 u47 47) u55 55),(R u128 (R Z3316 u126 126) 128),Z4071⟩,⟨Z1197,Z2200,Z3644,(R Z4160 u53 53)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1262,Z2252,Z3724⟩,⟨(R u67 Z555 67),(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),(R (R Z3924 u29 29) u76 76)⟩,⟨Z797,(R u34 Z1801 34),Z2958,Z4020⟩,⟨Z1051,Z2042,Z3458,Z4106⟩⟩,⟨⟨Z314,(R u82 Z1325 82),(R u62 Z2341 62),Z3792⟩,⟨(R (R Z665 u69 69) u73 73),(R Z1548 u126 126),Z2664,Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,(R (R Z3093 u59 59) u64 64),Z4039⟩,⟨(R u82 Z1109 82),Z2091,Z3525,(R Z4124 u45 45)⟩⟩,⟨⟨Z362,(R (R Z1389 u95 95) u123 123),(R Z2381 u126 126),Z3861⟩,⟨Z722,(R u128 Z1652 128),Z2733,Z3963⟩,⟨Z926,(R u98 Z1942 98),(R u62 (R u61 Z3186 61) 62),(R Z4057 u29 29)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3615,Z4142⟩⟩,⟨⟨(R u1 Z421 1),Z1410,Z2525,Z3903⟩,⟨Z781,Z1752,(R Z2805 u126 126),Z3981⟩,⟨(R u18 Z972 18),(R (R Z2009 u111 111) u119 119),Z3324,Z4075⟩,⟨Z1211,(R (R Z2221 u111 111) u123 123),Z3665,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1216,Z2228,Z3684⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1424,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨Z786,Z1778,(R (R Z2883 u55 55) u64 64),Z3993⟩,⟨(R u82 Z997 82),Z2016,Z3335,(R Z4083 u45 45)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1285 u73 73) u81 81),(R Z2271 u76 76),Z3762⟩,⟨Z572,Z1512,(R (R Z2641 u119 119) u123 123),(R (R Z3930 u45 45) u76 76)⟩,⟨Z812,(R u98 Z1827 98),Z2965,Z4026⟩,⟨(R (R Z1072 u69 69) u81 81),Z2047,Z3467,(R Z4111 u57 57)⟩⟩,⟨⟨(R u67 Z332 67),Z1341,Z2356,Z3816⟩,⟨Z677,Z1623,Z2678,Z3950⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1904 u69 69) u97 97),(R u128 Z3110 128),Z4044⟩,⟨(R u82 Z1121 82),(R (R Z2114 u73 73) u97 97),Z3543,(R Z4129 u45 45)⟩⟩,⟨⟨Z401,Z1395,(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z3969⟩,⟨(R u67 Z949 67),(R u98 Z1950 98),(R (R u62 Z3203 62) u64 64),(R (R Z4062 u29 29) u57 57)⟩,⟨Z1184,Z2170,Z3620,(R Z4148 u57 57)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1224,Z2233,Z3703⟩,⟨Z518,(R Z1441 u76 76),(R u98 (R u82 Z2583 82) 98),Z3914⟩,⟨Z790,(R u67 Z1782 67),Z2898,Z4005⟩,⟨(R u82 Z1008 82),Z2021,Z3395,(R Z4093 u53 53)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1299 18),Z2320,Z3771⟩,⟨Z619,Z1527,(R (R Z2646 u119 119) u123 123),(R (R Z3935 u53 53) u76 76)⟩,⟨Z819,(R u98 Z1839 98),Z2995,Z4030⟩,⟨(R u18 Z1081 18),Z2055,Z3493,Z4116⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),Z2364,Z3829⟩,⟨Z700,(R (R Z1631 u31 31) u64 64),Z2682,Z3954⟩,⟨(R u82 Z910 82),(R u34 Z1912 34),(R u128 Z3116 128),Z4048⟩,⟨(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3572,Z4134⟩⟩,⟨⟨Z405,Z1400,(R u128 Z2478 128),Z3881⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1736 98),(R u62 Z2768 62),Z3973⟩,⟨(R u67 Z953 67),(R (R Z1979 u47 47) u55 55),(R u128 (R u127 Z3298 127) 128),Z4068⟩,⟨Z1190,(R (R Z2193 u47 47) u59 59),Z3637,Z4156⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1234,Z2241,Z3719⟩,⟨Z525,Z1479,Z2597,(R Z3919 u76 76)⟩,⟨Z794,(R u67 Z1792 67),(R u128 Z2903 128),Z4017⟩,⟨(R u82 Z1012 82),Z2039,Z3439,Z4103⟩⟩,⟨⟨Z308,(R u82 Z1316 82),(R Z2327 u125 125),Z3787⟩,⟨Z648,Z1534,Z2654,Z3940⟩,⟨(R Z829 u76 76),(R (R Z1877 u45 45) u53 53),Z3071,Z4035⟩,⟨(R u82 Z1103 82),Z2064,Z3505,Z4120⟩⟩,⟨⟨Z346,Z1375,(R Z2378 u126 126),Z3854⟩,⟨Z719,(R u128 Z1648 128),Z2697,(R Z3958 u57 57)⟩,⟨Z917,(R u98 Z1936 98),(R u62 (R u61 Z3183 61) 62),(R Z4054 u29 29)⟩,⟨Z1156,(R u98 Z2145 98),Z3579,(R Z4138 u57 57)⟩⟩,⟨⟨(R u1 Z415 1),Z1404,Z2488,Z3900⟩,⟨Z778,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2789,Z3977⟩,⟨(R u67 Z963 67),(R (R Z2005 u111 111) u119 119),Z3317,Z4072⟩,⟨Z1200,Z2211,Z3645,(R Z4162 u57 57)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z1265,Z2254,Z3756⟩,⟨(R u67 Z556 67),(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3925 u76 76)⟩,⟨Z805,(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4022⟩,⟨Z1053,Z2043,Z3460,Z4107⟩⟩,⟨⟨Z315,(R u82 Z1328 82),Z2342,Z3793⟩,⟨(R (R Z666 u69 69) u73 73),(R Z1552 u126 126),Z2665,(R Z3945 u29 29)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,(R (R Z3094 u59 59) u64 64),(R Z4040 u45 45)⟩,⟨(R u82 Z1113 82),Z2093,Z3536,(R Z4125 u45 45)⟩⟩,⟨⟨Z377,(R (R Z1390 u95 95) u123 123),Z2435,Z3862⟩,⟨Z723,(R Z1653 u95 95),Z2736,Z3964⟩,⟨Z935,(R u98 Z1943 98),(R u62 (R u61 Z3187 61) 62),(R Z4058 u29 29)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3616,(R Z4144 u53 53)⟩⟩,⟨⟨(R u1 Z423 1),Z1411,(R (R Z2537 u81 81) u97 97),Z3904⟩,⟨Z782,Z1763,Z2859,Z3983⟩,⟨(R u18 Z981 18),(R (R Z2010 u111 111) u119 119),Z3325,(R Z4076 u57 57)⟩,⟨Z1212,(R (R Z2222 u111 111) u123 123),Z3668,Z1212⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
