import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677319198) (lf 90119) (lf 90119)) (lf 100617059377319) (lf 58829174317131) (lf 136905641320661)) (node (node (lf 95118293082253) (lf 15369420854) (lf 95118293082253) (lf 95118293082253)) (lf 25841409253391) (lf 5973385237) (lf 3547567)) (node (node (lf 30238650343447) (lf 16107044960) (lf 30238650343447) (lf 30238650343447)) (lf 7852171285) (lf 12839492372788570325020) (lf 3293509)) (node (lf 18144022454295) (lf 16980123829) (lf 7181459531) (lf 3539321))) (node (node (node (lf 2617368583) (lf 11677319203) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 15906480331) (lf 1892567)) (node (node (lf 96216999387275) (lf 131953878499386) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 1540279456911474758) (lf 3359007)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 1859683) (lf 3293523)) (node (lf 53328528793617) (lf 12953526449) (lf 139104127639757) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 15704342563) (lf 84122371432583) (lf 84122371432583)) (lf 25841543503883) (lf 53331750412305) (lf 16712016057)) (node (node (lf 7674638256168252850316) (lf 639043) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 66526963769431) (lf 3309867)) (node (lf 1269787) (lf 106115288719529) (lf 1612345848116297798) (lf 3539297)) (node (lf 319523) (lf 47834058006599) (lf 132506990739664) (lf 100065759117336))) (node (node (node (lf 2885902347) (lf 11677728814) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 63227757748243) (lf 139104664527069)) (node (node (lf 10403111059) (lf 16241279054) (lf 10403111059) (lf 10403111059)) (lf 63225610002451) (lf 1117012018962530504) (lf 3506487)) (node (lf 51129237069845) (lf 1414162721943142426) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 1482921) (lf 5973352521) (lf 134706483716307) (lf 100066027552796)))) (node (node (node (node (lf 1138823) (lf 548894) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 13758980235) (lf 139104933028021)) (node (node (lf 1171471) (lf 133053121708086) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 14564368595) (lf 3457297)) (node (node (lf 30238650327059) (lf 15435874405) (lf 30238650327059) (lf 30238650327059)) (lf 12416622741) (lf 14832738461) (lf 3162443)) (node (lf 1288047087694594062) (lf 16980025501) (lf 129207851638955) (lf 3244411))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 12416524455) (lf 15906611405) (lf 2039929)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 14564384979) (lf 3490079)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 1089997568963535010) (lf 3473751)) (node (lf 35736342732817) (lf 581699) (lf 132507057627309) (lf 9664315408))) (node (node (node (lf 110511187370119) (lf 16241279011) (lf 110511187370119) (lf 110511187370119)) (lf 90068884532266470469812234) (lf 62128917192777) (lf 1024115)) (node (node (lf 1812111379) (lf 15704342595) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 66526963769429) (lf 3440943)) (node (lf 32437673615379) (lf 106115288703129) (lf 15638257891) (lf 3309923)) (node (lf 1368227) (lf 56630151012359) (lf 1085497268139327664) (lf 10201186328))) (node (node (node (lf 11476770955) (lf 128654538260526) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 118211795902611) (lf 139104597410012)) (node (node (lf 14161240211) (lf 14362124374) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 14161633435) (lf 3350935)) (node (lf 10478164982626875817996) (lf 102816351084699) (lf 136904835915977) (lf 3457393)) (node (lf 1876149) (lf 5973286921) (lf 16309182643) (lf 10469621788)))) (node (node (node (node (lf 1335435) (lf 827422) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 5436448843) (lf 9298276040562678857908)) (node (node (lf 43432789811215) (lf 12482797626) (lf 43432789811215) (lf 43432789811215)) (lf 96768768655502) (lf 14832836821) (lf 3293463)) (node (node (lf 47830836371463) (lf 16107044965) (lf 47830836371463) (lf 47830836371463)) (lf 31339772796951) (lf 1135028616360984732) (lf 3359055)) (node (lf 18144022470681) (lf 1135012671294636188) (lf 129207784521898) (lf 3391869))) (node (node (node (lf 10134610055) (lf 1335363) (lf 10134610055) (lf 10134610055)) (lf 11879653513) (lf 1504246261309030414) (lf 66527500640313)) (node (node (lf 82209907429036952849072136) (lf 12885729344) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783085) (lf 118211661586583) (lf 3260709)) (node (node (lf 119307280490633) (lf 138554169589866) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136297) (lf 893029) (lf 3244381)) (node (lf 53330676293657) (lf 696397) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 110512261177481) (lf 16912449571) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649227) (lf 132505178546321) (lf 942139)) (node (node (lf 5570224147) (lf 16912449603) (lf 5570224147) (lf 5570224147)) (lf 7084346957107568115856) (lf 66526963769369) (lf 3162419)) (node (lf 10537361555) (lf 136902151184553) (lf 1044962122311188646) (lf 3457383)) (node (lf 434217) (lf 127007083520135) (lf 7852679219) (lf 128653061865496))) (node (node (node (lf 13624270987) (lf 138550143057966) (lf 13624270987) (lf 13624270987)) (lf 1450157) (lf 14430134419) (lf 3227907)) (node (node (lf 86321931657363) (lf 131955757547606) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 120960373571738) (lf 3473729)) (node (lf 10537361549) (lf 12953542813) (lf 136904835670185) (lf 3277173)) (node (lf 56628003282983) (lf 13490512009) (lf 68727597867123) (lf 126454307012636)))) (node (node (node (node (lf 1006706695) (lf 16107044894) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 5436448781) (lf 2039991)) (node (node (lf 43433863536651) (lf 12483076154) (lf 43433863536651) (lf 43433863536651)) (lf 26941189365777) (lf 16443416725) (lf 3244315)) (node (node (lf 100615582834835) (lf 16643981413) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 1585320401323098144) (lf 3490127)) (node (lf 18144022437905) (lf 175926222979120) (lf 110016824868412175078228012) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 62127843434573) (lf 1693419987324829752)) (node (node (lf 97317584773257) (lf 131954281152576) (lf 97317584773257) (lf 97317584773257)) (lf 97318524493969) (lf 1777753) (lf 3211559)) (node (node (lf 7969822190145161576596) (lf 136355683172466) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023593) (lf 1941733) (lf 3440993)) (node (lf 106113677893777) (lf 1745101) (lf 1657386792259289136) (lf 138548129792016))) (node (node (node (lf 1006739467) (lf 105564793733166) (lf 1006739467) (lf 1006739467)) (lf 6862972516324592599178) (lf 131955422724240) (lf 8389566573)) (node (node (lf 82814444134824463330082835) (lf 1876046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 32439284441139) (lf 136903762043081) (lf 3359031)) (node (lf 12550627475) (lf 1531963) (lf 66527500754985) (lf 3211625)) (node (lf 1384611) (lf 5436416071) (lf 7718199347) (lf 138548666662936))) (node (node (node (lf 24740957888523) (lf 12214452278) (lf 24740957888523) (lf 24740957888523)) (lf 1941677) (lf 5973385299) (lf 3350935)) (node (node (lf 954862087519248530) (lf 827488) (lf 954862087519248530) (lf 954862087519248530)) (lf 3825639475) (lf 53332555767837) (lf 3178821)) (node (lf 10537312397) (lf 12550774941) (lf 9150634525732254580904) (lf 3375481)) (node (lf 56628003266567) (lf 14564270217) (lf 68727597867061) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 12214255646) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 58829174300683) (lf 139104664576213)) (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 7852499029) (lf 3383707)) (node (node (lf 47830836387863) (lf 16241279072) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 16980353237) (lf 3342661)) (node (lf 18144022454287) (lf 12953428125) (lf 7181262891) (lf 3162491))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 14832771277) (lf 1892535)) (node (node (lf 96216999387271) (lf 133053390143546) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446959) (lf 1540279456911474710) (lf 3408159)) (node (node (lf 118209782145171) (lf 131956831289446) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558581) (lf 106994141370980030466244642) (lf 3342675)) (node (lf 53330676293663) (lf 12953526433) (lf 139104127639725) (lf 102264245534736))) (node (node (node (lf 92918464454791) (lf 15704809578) (lf 92918464454791) (lf 92918464454791)) (lf 58827026571307) (lf 62127843434513) (lf 16711884985)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 53332287348761) (lf 3326251)) (node (lf 17044376608787) (lf 106115288719513) (lf 1612345848116297766) (lf 3162467)) (node (lf 352291) (lf 56630151028807) (lf 132506990739632) (lf 102264782405656))) (node (node (node (lf 5033385995) (lf 11677769774) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 12470512451469814947906) (lf 16980549869)) (node (node (lf 12013723795) (lf 16643981390) (lf 12013723795) (lf 12013723795)) (lf 92487031319405306755432466) (lf 14832787659) (lf 3522871)) (node (lf 51129237069837) (lf 12550824107) (lf 136905372803303) (lf 3285391)) (node (lf 1876137) (lf 7047094345) (lf 134706483585203) (lf 102265050841116)))) (node (node (node (node (lf 1204359) (lf 639006) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15772246155) (lf 139104664330421)) (node (node (lf 17043571204107) (lf 136351656640566) (lf 17043571204107) (lf 17043571204107)) (lf 792729753094504590) (lf 14832804051) (lf 3490065)) (node (node (lf 47830836371475) (lf 15436914790) (lf 47830836371475) (lf 47830836371475)) (lf 1482901) (lf 16980353181) (lf 3244363)) (node (lf 1288047087694561294) (lf 16979959965) (lf 129758144512202) (lf 3277179))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (lf 11342766217) (lf 15906480269) (lf 66528306077785)) (node (node (lf 26939175854093) (lf 12885540928) (lf 26939175854093) (lf 26939175854093)) (lf 35737416572945) (lf 14564384967) (lf 3522847)) (node (node (lf 84628054252200188107210772) (lf 131957099724906) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 1089999767986790562) (lf 3490135)) (node (lf 53328528777233) (lf 614467) (lf 8855504637150434525356) (lf 117657408552976))) (node (node (node (lf 110512261111943) (lf 16241680498) (lf 110512261111943) (lf 110512261111943)) (lf 102816082665643) (lf 53331750363153) (lf 1024107)) (node (node (lf 3422724115) (lf 16107044931) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 53332287332377) (lf 3457327)) (node (lf 32437673615371) (lf 136902151184565) (lf 128108608643239) (lf 3342691)) (node (lf 1400995) (lf 98531217785703672605851654) (lf 1990771) (lf 117657945423896))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 16309199059) (lf 3162371)) (node (node (lf 14161436819) (lf 15369683030) (lf 14161436819) (lf 14161436819)) (lf 102816619585683) (lf 14765670602) (lf 3375425)) (node (lf 10805813403) (lf 102816283967642) (lf 136905372803273) (lf 3482023)) (node (lf 1026919682631073954) (lf 7047028745) (lf 133605898215603) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 1875998) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 6241755211) (lf 2040051)) (node (node (lf 43433863553039) (lf 12482887738) (lf 43433863553039) (lf 43433863553039)) (lf 96218677297294) (lf 16443449557) (lf 3424537)) (node (node (lf 47832447049751) (lf 16108003440) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501828646) (lf 53332555800609) (lf 3408207)) (node (lf 18144022470673) (lf 1581121) (lf 1941613) (lf 3416479))) (node (node (node (lf 11208351879) (lf 639011) (lf 11208351879) (lf 11208351879)) (lf 15637815465) (lf 1504245711217672206) (lf 1693419988130267224)) (node (node (lf 114908697059469) (lf 15369502784) (lf 114908697059469) (lf 114908697059469)) (lf 97318524526737) (lf 14430134423) (lf 3309861)) (node (node (lf 119309428007061) (lf 133057014022256) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136281) (lf 958565) (lf 3318163)) (node (lf 53330676293649) (lf 11953940565911115726914) (lf 1657386792527921232) (lf 131951059927056))) (node (node (node (lf 110512261243017) (lf 16912769148) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 131955422757064) (lf 876603)) (node (node (lf 3422773267) (lf 14362001486) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497320616) (lf 103972048106303450790821912) (lf 3277107)) (node (lf 102814874558603) (lf 136902151184537) (lf 1908841) (lf 3506535)) (node (lf 434221) (lf 126457260597382) (lf 64329148424243) (lf 131951596797976))) (node (node (node (lf 11476885643) (lf 102266795671606) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 16309182611) (lf 3285391)) (node (node (lf 117108257235091) (lf 133055269191766) (lf 117108257235091) (lf 117108257235091)) (lf 8929043885775664726162) (lf 14094516378) (lf 3506497)) (node (lf 10805813397) (lf 16980123835) (lf 9150666052579048063176) (lf 3309941)) (node (lf 56628540153895) (lf 14564335817) (lf 66528306159701) (lf 128653330300956)))) (node (node (node (node (lf 2617319431) (lf 16241279006) (lf 2617319431) (lf 2617319431)) (lf 2751782921) (lf 7315628109) (lf 1990887)) (node (node (lf 25840603750407) (lf 15369453626) (lf 25840603750407) (lf 25840603750407)) (lf 62125695688749) (lf 9003002018649834406036) (lf 3326235)) (node (node (lf 118207768879251) (lf 16644874360) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 1585320401323032608) (lf 3539279)) (node (lf 35736342749209) (lf 175926222979104) (lf 139104396091627) (lf 9663922192))) (node (node (node (lf 13356032135) (lf 786467) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123400) (lf 53331750412361) (lf 16712114409)) (node (node (lf 6493974569610265067656) (lf 133053792796736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 53332287348821) (lf 3309863)) (node (node (lf 7969822186296669536392) (lf 138554706460786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023577) (lf 2007269) (lf 3473761)) (node (lf 106113677861009) (lf 1876181) (lf 132507057856721) (lf 85772107743256))) (node (node (node (lf 1812062219) (lf 11677491246) (lf 1812062219) (lf 1812062219)) (lf 8633913991695816810658) (lf 1728595) (lf 8389566557)) (node (node (lf 10134659219) (lf 15435874382) (lf 10134659219) (lf 10134659219)) (lf 63225610018867) (lf 119311441666201) (lf 3408183)) (node (lf 12550627467) (lf 3959840811) (lf 66528037642281) (lf 3309929)) (node (lf 1417379) (lf 5973286983) (lf 63228563054643) (lf 10469228572))) (node (node (node (lf 24740957921293) (lf 117659958689846) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 6241820755) (lf 3449251)) (node (node (lf 1237015) (lf 1876064) (lf 1237015) (lf 1237015)) (lf 7852171315) (lf 68725987057741) (lf 3195205)) (node (lf 14832345237) (lf 16980074669) (lf 1925227) (lf 3424633)) (node (lf 56628540137479) (lf 15638012041) (lf 112434528969722038816768052) (lf 138548935098396))))) (node (node (node (node (node (lf 155659) (lf 12482723870) (lf 155659) (lf 155659)) (lf 127005338443943) (lf 12175328511995280900106) (lf 139104664576181)) (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 6241820693) (lf 3178761)) (node (node (lf 30238247673863) (lf 16643981408) (lf 30238247673863) (lf 30238247673863)) (lf 12148170901) (lf 14832803997) (lf 3162439)) (node (lf 17044242358287) (lf 16980123821) (lf 130307900334283) (lf 3187075))) (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 7046766601) (lf 15906513101) (lf 1761463)) (node (node (lf 79174434898054) (lf 136351925076026) (lf 79174434898054) (lf 79174434898054)) (lf 62125695688721) (lf 1540279456911376406) (lf 3440927)) (node (node (lf 118209782145159) (lf 133056342933606) (lf 118209782145159) (lf 118209782145159)) (lf 31339772813337) (lf 133606435250403) (lf 3359063)) (node (lf 35736342732825) (lf 12953460897) (lf 139104396091597) (lf 105562780467216))) (node (node (node (lf 110510650499207) (lf 16107044899) (lf 110510650499207) (lf 110510650499207)) (lf 32438747488267) (lf 62128917192781) (lf 136905641238745)) (node (node (lf 7674638256168252833928) (lf 786499) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 66526426882121) (lf 3359023)) (node (lf 17044376608779) (lf 101717107875993) (lf 1612345848116068390) (lf 3228003)) (node (lf 417827) (lf 56630687948871) (lf 132506990543024) (lf 105563317338136))) (node (node (node (lf 5033517067) (lf 15369355310) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 12470512450370236071954) (lf 16980549853)) (node (node (lf 14161207443) (lf 16912449614) (lf 14161207443) (lf 14161207443)) (lf 102816619602099) (lf 14832787611) (lf 3391803)) (node (lf 10477894764999764770828) (lf 12550824091) (lf 132506789404873) (lf 3375473)) (node (lf 1482925) (lf 5436416009) (lf 16309313747) (lf 105563585773596)))) (node (node (node (node (lf 1335431) (lf 14362001438) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 128656552321162) (lf 9150688575524852891828)) (node (node (lf 17043571204103) (lf 138550679928886) (lf 17043571204103) (lf 17043571204103)) (lf 96768768688294) (lf 16443416787) (lf 3391763)) (node (node (lf 47832446984211) (lf 15704342629) (lf 47832446984211) (lf 47832446984211)) (lf 2007221) (lf 139103053717661) (lf 3293515)) (node (lf 1288046537603203086) (lf 864793395117523100) (lf 129758144512170) (lf 3309947))) (node (node (node (lf 11208302727) (lf 12885426211) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 1504246261309063238) (lf 66528306077753)) (node (node (lf 44531361898509) (lf 117660629778496) (lf 44531361898509) (lf 44531361898509)) (lf 62126769446953) (lf 14564384919) (lf 3178789)) (node (node (lf 84628054252200188107210760) (lf 133056611369066) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023607) (lf 827491) (lf 3539287)) (node (lf 53330676293661) (lf 680003) (lf 9298226494919463764140) (lf 9664462864))) (node (node (node (lf 92919001391241) (lf 16643981347) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 62128917192721) (lf 1024059)) (node (node (lf 1812127763) (lf 16241279043) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 66526963769417) (lf 3506479)) (node (lf 10404224881745549475850) (lf 136901614280857) (lf 15504007335) (lf 3359079)) (node (lf 1466531) (lf 98531217821732469624815622) (lf 7852679267) (lf 10201333784))) (node (node (node (lf 10403045515) (lf 133052584837166) (lf 10403045515) (lf 10403045515)) (lf 1417387) (lf 14295916691) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213631667) (lf 14765670554) (lf 3408193)) (node (lf 86322065875085) (lf 12953542837) (lf 136905372803241) (lf 3506545)) (node (lf 1368103) (lf 14027399367) (lf 1099011914909499570) (lf 10469769244)))) (node (node (node (node (lf 89070240874630) (lf 15435874334) (lf 89070240874630) (lf 89070240874630)) (lf 8486322024707295297670) (lf 7315497035) (lf 2040039)) (node (node (lf 25840603750411) (lf 117660227125306) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 16443482325) (lf 3490073)) (node (node (lf 47832446984199) (lf 16241279077) (lf 47832446984199) (lf 47832446984199)) (lf 1396146674501828630) (lf 53332287299617) (lf 3440975)) (node (lf 35736342749213) (lf 35737953509409) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1335374) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 1712209) (lf 1693419988130267192)) (node (node (lf 114909770817679) (lf 126456722931776) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849709) (lf 14430036119) (lf 3326245)) (node (node (lf 6789122479188201341064) (lf 136355548954736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953542169) (lf 1876195) (lf 3375457)) (node (lf 88521223381137) (lf 1679561) (lf 1657386792527921200) (lf 133050571571216))) (node (node (node (lf 900812294115631238) (lf 100067235512366) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 114912656949392) (lf 1702428836518248506)) (node (node (lf 5570256915) (lf 786510) (lf 5570256915) (lf 5570256915)) (lf 8855301943827363070096) (lf 136903762043093) (lf 3309875)) (node (lf 10537361547) (lf 136901614182553) (lf 66528037642343) (lf 3539303)) (node (lf 827437) (lf 126458200121478) (lf 7718330451) (lf 133051108442136))) (node (node (node (lf 13624369291) (lf 105565330604086) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 1089988771796639890) (lf 3293443)) (node (node (lf 99516339658901) (lf 136353804124246) (lf 99516339658901) (lf 99516339658901)) (lf 8929061900174174208146) (lf 1810525) (lf 3522881)) (node (lf 10805813389) (lf 12550840477) (lf 9150666052579048063144) (lf 3342709)) (node (lf 30239724199943) (lf 15638077641) (lf 66528306159669) (lf 131951865233436)))) (node (node (node (node (lf 4764803079) (lf 16643981342) (lf 4764803079) (lf 4764803079)) (lf 7046766631) (lf 14027432139) (lf 1990871)) (node (node (lf 43432789794823) (lf 126456320278586) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622121) (lf 1761367) (lf 3391773)) (node (node (lf 100615582834823) (lf 16912449637) (lf 100615582834823) (lf 100615582834823)) (lf 12282388631) (lf 1585320401054597152) (lf 3162451)) (node (lf 53328528793625) (lf 175926222913568) (lf 132507057873101) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 1335392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400875) (lf 62127843434569) (lf 16712114393)) (node (node (lf 7674566190327676371080) (lf 136352327729216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 66526426882133) (lf 3326247)) (node (node (lf 7969822190145161576584) (lf 138555109113976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719541) (lf 1892455) (lf 3490145)) (node (lf 105563922071704) (lf 125358554317000) (lf 132507057856689) (lf 10200793112))) (node (node (node (lf 2885804043) (lf 11677581358) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 63227757764691) (lf 8389501021)) (node (node (lf 12013707411) (lf 15704342606) (lf 12013707411) (lf 12013707411)) (lf 32439284424723) (lf 136903762026649) (lf 3424567)) (node (lf 837755303000948874) (lf 3959840795) (lf 108807456308923179341512744) (lf 3342697)) (node (lf 1482915) (lf 7047028807) (lf 16443662563) (lf 10940022812))) (node (node (node (lf 42333143965709) (lf 12214599734) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 7852433491) (lf 3482023)) (node (node (lf 17044108140563) (lf 15435874400) (lf 17044108140563) (lf 17044108140563)) (lf 3825639445) (lf 53332555702301) (lf 3227973)) (node (lf 14832345229) (lf 16980074653) (lf 7315742819) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 112434676543674628493180980) (lf 286750))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12885426206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 15772262603) (lf 139104933028053)) (node (node (lf 918828892453707914) (lf 131953610063926) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 7852433429) (lf 3326217)) (node (node (lf 47832447000599) (lf 16912449632) (lf 47832447000599) (lf 47832447000599)) (lf 1515701) (lf 16980353229) (lf 3342663)) (node (lf 1288047087694594070) (lf 16980123805) (lf 130307900137643) (lf 3219847))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 14027432077) (lf 1117025763931635894)) (node (node (lf 95667109314694) (lf 138550948364346) (lf 95667109314694) (lf 95667109314694)) (lf 35737416605713) (lf 1540278906820018198) (lf 3473695)) (node (node (lf 963870385950048390) (lf 136354877866086) (lf 963870385950048390) (lf 963870385950048390)) (lf 66524279136309) (lf 1053968771944571042) (lf 3424599)) (node (lf 53328528777241) (lf 106115221553312) (lf 139104396091565) (lf 9664225296))) (node (node (node (lf 92919001325703) (lf 16107462768) (lf 92919001325703) (lf 92919001325703)) (lf 58827026554891) (lf 53331750395921) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 66526426882073) (lf 3408175)) (node (lf 32437673631771) (lf 136901614297257) (lf 1612345298024710182) (lf 3260771)) (node (lf 811043) (lf 47834057990151) (lf 132506722107568) (lf 10201096216))) (node (node (node (lf 9597722763) (lf 126455514972206) (lf 9597722763) (lf 9597722763)) (lf 3288702989) (lf 14430150867) (lf 16980484317)) (node (node (lf 12013756563) (lf 14362083414) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 14832722075) (lf 3522875)) (node (lf 10478164982626875818004) (lf 12550758555) (lf 132506789404841) (lf 3441009)) (node (lf 1876141) (lf 7047159881) (lf 16309313715) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 786462) (lf 1204363) (lf 1204363)) (lf 8486322024707362447522) (lf 1679437) (lf 9298262528114529304756)) (node (node (lf 25840603766799) (lf 105565599039546) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688270) (lf 14295916693) (lf 3326229)) (node (node (lf 30238650327047) (lf 15705350250) (lf 30238650327047) (lf 30238650327047)) (lf 1499191) (lf 139103053652125) (lf 3342667)) (node (lf 1318945) (lf 1135009372759752860) (lf 129758144315562) (lf 3342715))) (node (node (node (lf 13355786375) (lf 12886237248) (lf 13355786375) (lf 13355786375)) (lf 12416589993) (lf 1504246261309063182) (lf 66528305946681)) (node (node (lf 82209907429036952849072140) (lf 12885688384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 14430134471) (lf 3195173)) (node (node (lf 101715094462613) (lf 136355146301546) (lf 101715094462613) (lf 101715094462613)) (lf 31339772715033) (lf 860261) (lf 3211609)) (node (lf 53328528744465) (lf 811075) (lf 9298240007367613317292) (lf 15369109520))) (node (node (node (lf 110511187435657) (lf 16644333688) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 132505178579089) (lf 942187)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 53332287234073) (lf 3522863)) (node (lf 102814874558611) (lf 106115288604825) (lf 15503777959) (lf 3424615)) (node (lf 1859747) (lf 118210990497927) (lf 7852679251) (lf 126454038577176))) (node (node (node (lf 11476787339) (lf 136351119769646) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 16309215443) (lf 3195139)) (node (node (lf 10182981059645284720658) (lf 128657222615126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213598867) (lf 14765605018) (lf 3440961)) (node (lf 10537361557) (lf 12953542829) (lf 132506789159081) (lf 3539313)) (node (lf 30239724216359) (lf 15638012103) (lf 2007157) (lf 15369207836)))) (node (node (node (node (lf 1105927) (lf 15704342558) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 6241787981) (lf 2040023)) (node (node (lf 43432789794827) (lf 12483035194) (lf 43432789794827) (lf 43432789794827)) (lf 35737416622125) (lf 14832803989) (lf 3522841)) (node (node (lf 84023517438318590189256710) (lf 16242221170) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146674501730326) (lf 1585320401323098192) (lf 3457359)) (node (lf 53328528793629) (lf 1441187618644951072) (lf 68727060930605) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 53331750412365) (lf 1693419988130136120)) (node (node (lf 114910844559503) (lf 128655746220096) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783081) (lf 972895731106496662) (lf 3162407)) (node (node (lf 7969714099905612644488) (lf 138554572243056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023605) (lf 1908965) (lf 3408225)) (node (lf 106113677893785) (lf 1745097) (lf 1657386792527724592) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 102266258800686) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 131955422757008) (lf 2072701)) (node (node (lf 5570453523) (lf 827470) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 119311441764505) (lf 3326259)) (node (lf 12550643867) (lf 9150449853405433594024) (lf 66527500755017) (lf 3178857)) (node (lf 10773348927599370633250) (lf 1646665) (lf 7718330419) (lf 136349643374616))) (node (node (node (lf 13624500363) (lf 12214362166) (lf 13624500363) (lf 13624500363)) (lf 1417357) (lf 1744981) (lf 3326211)) (node (node (lf 117108525703317) (lf 138552827412566) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 68725987057749) (lf 3547567)) (node (lf 14832378013) (lf 16980074677) (lf 8855486620552901755048) (lf 3252619)) (node (lf 56628540203047) (lf 15638143177) (lf 68727597867093) (lf 133051376877596)))) (node (node (node (node (lf 1543626759) (lf 16912449566) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 14832738507) (lf 1990839)) (node (node (lf 43433863667727) (lf 128655343566906) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688745) (lf 48934106587159) (lf 3522845)) (node (node (lf 118207768879239) (lf 16913309820) (lf 118207768879239) (lf 118207768879239)) (lf 828762948696850582) (lf 12986944727638820388896) (lf 3277139)) (node (lf 35736342749201) (lf 1441187618644951072) (lf 132507057873069) (lf 95667175669776))) (node (node (node (lf 9740205152083657170950) (lf 15436374118) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 32438747504683) (lf 62128917192783) (lf 16712114361)) (node (node (lf 7674638247921714299016) (lf 138551351017536) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 53332287348809) (lf 3162411)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 57731273252903) (lf 3514795)) (node (lf 105563922071696) (lf 1630279) (lf 132506789224625) (lf 95667712540696))) (node (node (node (lf 5033287691) (lf 117659421818926) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 47834460741651) (lf 1711436585663037532)) (node (node (lf 14161191059) (lf 16107044942) (lf 14161191059) (lf 14161191059)) (lf 63225878470707) (lf 136903761928345) (lf 3473719)) (node (lf 1286173) (lf 3959775259) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 1417385) (lf 4899528713) (lf 16443662547) (lf 95667980976156))) (node (node (node (lf 86321394720907) (lf 12214640694) (lf 86321394720907) (lf 86321394720907)) (lf 26941189316623) (lf 6241853525) (lf 3514795)) (node (node (lf 30238247673875) (lf 15704342624) (lf 30238247673875) (lf 30238247673875)) (lf 7852204085) (lf 68725987057693) (lf 3260741)) (node (lf 8117288054694580748428) (lf 12953493661) (lf 7315742795) (lf 3506553)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 139104933028083) (lf 1335326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10b249fc5310b31 0xebc2a04941887e 0x71c2a149438752 0xfcc1de49458382) (w 0x25260478284928f 0x1a824a5c7950e99 0x253637586a18f2a 0x1df4364494f830e)) (q (w 0x24124a9c74f12a3 0x1f3a4aac8fd0aaa 0x1e54375495789a2 0x1bd634086f492b3) (w 0x1df4352495b873e 0x255c47e495d8e9e 0x19fc3794957924e 0x1dea4afc6a9073e))) (q (q (w 0x258e37789618efa 0x1d9a4b2c39f0c6a 0x25a63bd89678efa 0x1b124b5c4db0779) (w 0x1df439c496d8f2a 0x14744b8c77b12df 0x14724bac63712e7 0x155431949778346)) (q (w 0x25ee350873492f3 0x1e543bc497d8316 0x26063ca873492ff 0x15044c1c94b0ef1) (w 0x1e6a4c2c55512f2 0x1bba4c3c819089a 0x19f43a849898efa 0x25664ac86c49317)))) (q (q (q (w 0x251a4c6c97f0db1 0x1e543b2498f883a 0x1aae34086aa9323 0x166437e87770ebd) (w 0x1cfc34545998766 0xa4a3afc76d0d17 0x7dc141499384a6 0x265e2f0858a932b)) (q (w 0xe7a4ccc96d0ec9 0x1dac353499b8546 0x67c3d6499d8d96 0x18c42dc499f8346) (w 0x1cd43b2839f0a3a 0xbbc00a49a18dd6 0x1e1436849a3839a 0x269619683128da3))) (q (q (w 0x16d23a6c9910e99 0xf4a4b4c63912d2 0x1c42c749a787da 0x26740c449a9851e) (w 0x26b6375839a9357 0x62a341c6c50d06 0x1702362c19d0202 0x166c2c549af8b36)) (q (w 0xe744a6818a9363 0x22fc1b888a69367 0x26de1a481ea936b 0x26d41c3837d111d) (w 0x26e641c8014936b 0x207a4ddc3450269 0x1cf24dec807070e 0x270637989bf8e7e))))) (q (q (q (q (w 0x1dac38b49c38a36 0x271e16583a6938b 0x1b3438cc73f0e31 0x272e33d86dc9393) (w 0x524e6c97b0a35 0x1b924e7c15102aa 0x20ac4e746e58f26 0x270c1ce49cf82ae)) (q (w 0x274642980149387 0x52417c82f0029 0x20ac00a483d907a 0xecc33c87029057) (w 0xd3c4db49d38d6a 0x25ae26b896a936f 0x1b2a4eac9c10739 0x1bc414386cb8cfa))) (q (q (w 0x27663ca86d893af 0x1baa4edc9630c6d 0x277e18b89dd93b2 0xc5c4f0c67f0dc1) (w 0x14ec33449e38d52 0x1df439349e58a72 0x12944f4c6a513cf 0x27b63ca872493d7)) (q (w 0x272c35249ef8ef2 0x16e4340876e93e3 0x1aa44f0831893e7 0x209e413801493eb) (w 0xa1c4fbc6810d9d 0x27ee4f3871493f3 0x22b443d832d11e9 0x27fe28383bc93fb)))) (q (q (q (w 0x21f443d84c11115 0x280e4f687349403 0x1aa23c8c7930f21 0xcb4482467f8cfe) (w 0x7aa354c87d115e 0x20e442f836d056e 0x2816138889511d6 0x214c43882b103d5)) (q (w 0x19cc3694a07923e 0x21c2339c6b105c6 0x7aa503ca07056e 0xeca41cc8eb1072) (w 0x214c0f54a098df2 0x19e435a4853923e 0xbf4381867983ae 0x39427642fd8766))) (q (q (w 0xa1c4b687348d6b 0x282e129828c923f 0x1632506c2530b1d 0x275c1ce45258a4a) (w 0x28463ca8710941f 0x1d3c2a24a138e6a 0x285e4e286a6942b 0x19ec50a4a198862)) (q (w 0x23c42b188ec8cf7 0x28564c587288ac7 0x3e24a8c9510db9 0x286e185849702f6) (w 0x200442e8a190315 0x28764f5818a9433 0x151250fc77d0e29 0x257c0c54a218aaa)))))) (q (q (q (q (q (w 0x289641180149447 0x3e241ac8350029 0x9441474305860a 0xa1c4ce818a944f) (w 0x269e4d385c69453 0x15e2108c1c90421 0x28ae2e285c307ea 0x28b610082b70521)) (q (w 0x227440a81470fe1 0xfcc1fb85c6945f 0x28ce33e87689463 0x28d642f84c110dd) (w 0x28de13682790b1d 0x2ea51cc2a1073d 0x83a51dc06900de 0x25ac25b4a3d8452))) (q (q (w 0x290623383bc947f 0xff228fc9710a3d 0x14e42d64a43846e 0x188430e89248b5b) (w 0x23b430d88f2948b 0x25441444a45948a 0x29263c2866a948f 0x292e0eb80070d5a)) (q (w 0x18d2121c243048e 0x17cc31b42478aa6 0x293e2688636949b 0x152528c5f11039) (w 0x185c4764a5387f2 0xcb445b4a558c2a 0x294440f4a57925e 0x184c30b88f294a3)))) (q (q (q (w 0x296e30e88f494b3 0x23ca52eca591272 0x222252fc87b0c3e 0x297e52f86250c3a) (w 0x298614289590739 0x19ae336866b000d 0x19b618b898d0c71 0x1442531c26b04bd)) (q (w 0xcb43eb4a658916 0x7241074a678656 0x29a61968858841f 0xefc25b4a6b90aa) (w 0x1a0634086e694db 0x238a373c3330c6d 0x293a537c8d30c2e 0x134428f8a4f8666))) (q (q (w 0x29c60fb85468a3f 0x29ce0e785350a51 0x164253ac67d0dbd 0x163253bc07300ea) (w 0x29ee11e8a798b26 0x170c2e283f508a9 0x1bc038859094fb 0x2a062cd858c94ff)) (q (w 0x1bc24c8c9910e21 0x17bc334467d8cfa 0x2a16129828e9507 0x19a233ec67d0ed1) (w 0xcb440347698b36 0x186430b887a950f 0x185430985289513 0x187c31185289517))))) (q (q (q (q (w 0x27fe28189fe951b 0x11c42794a8f89d6 0x277418a4a9182b2 0x12da54ac39b1527) (w 0x2a0a54bc96b0236 0x9b412e4a838b26 0x2a6e0ac84ec9533 0xa3a54ec30d0cd1)) (q (w 0x1d4254fc26d04e2 0xc34306475194ea 0x13d45414a758cd2 0x140c23584ea9543) (w 0x2a9624684749547 0x1542553c2c90175 0xae41484551840a 0x2aae2b285c09553))) (q (q (w 0xe6a4ccc9990509 0x1c7236ec6dd1312 0x262637c871d8f0a 0x1c22556c5530a81) (w 0x17c447247098f0a 0x21ac15087b2955f 0x22f2558c27d0546 0x11bc2794ab38666)) (q (w 0x2ade3be874e956b 0xb524bfc97f0e21 0x8cc2bc4ab983ca 0x103255dc5c10b8a) (w 0x1d42064abd8842 0x2b062638636957f 0x2b0e2a28751062d 0x16da562c40b09e5)))) (q (q (q (w 0x27cc36749999332 0x27ce18383a68d9f 0xecc0038a490df1 0xb6416e8a4a9493) (w 0x19941868610958f 0x7660ec80149593 0xdaa565c3f50779 0x274c0eb4acd85da)) (q (w 0x2b3e13883a693a7 0x149a568c4930cd1 0x1441de45278a6a 0x275428c4ad383c6) (w 0x2b5e226851c95ab 0x13ba56cc73f0ed9 0x21a256dc507080e 0x1462562c64f158a))) (q (q (w 0x19cc0eb4add8986 0x2b7e17d85d10ce7 0x2b860c389e90945 0x13b2571c97b0a31) (w 0x61a20fc4f3083e 0x18842944ae58206 0x2afc27545298c3a 0x27c40c54abf89da)) (q (w 0x276c1cd4ae7862a 0x2ba616585c293b7 0x10fc2178a130a2d 0x2bb6501851c95d7) (w 0x1dc2064aef894a 0x2bce4bd851c95e3 0x2442208af58312 0x2be60a3818695ef))))))) (q (q (q (q (q (q (w 0x155426889730c71 0x40c26189ea92e7 0x16842c54afb95ca 0x1cf656c873c95fb) (w 0x10b256cc40b0b21 0x1caa57fc51d1426 0x27c418a49e193c2 0x1c9c4b785189603)) (q (w 0x128c4f4818a92df 0x2c1657981869607 0x61a583c43f0b65 0x2c2608989eb93d6) (w 0x2b32585c1131001 0x10ec28e4b0d84ae 0x2c4616483a6961f 0x1f7a589c2270421))) (q (q (w 0x8740fe4b15832e 0x1cfc3a985470a82 0x1c8c23284a10e56 0x19dc39986e90d76) (w 0x44408580070cea 0x1f7a10ec82110b6 0x1c0c1d94b1786fa 0x55c58a81868e07)) (q (w 0x2c5428c4b198282 0x164258ac4f50a0a 0x4843df4b1b8a42 0x1b664c086d8963b) (w 0x260608381b115dd 0x2c7e2d9874d0a81 0x1caa590c555087e 0x26dc1d34b238e7e)))) (q (q (q (w 0x1b8e37b86e2936f 0x2182592c64d10ad 0x8dc1d34b27946a 0x2c62594c2cb0b8e) (w 0x20040898b1512f6 0x218451a864d10ae 0x13cc2758aa310e2 0x187442f861f10aa)) (q (w 0x26442d94b2b8c26 0x2184596c43f1282 0x21bc2c9886b0aaa 0x217c42e83c50c26) (w 0x2c642764b2f8c3a 0x1df439a86a5162a 0x129439287270f2a 0x2c9442a88010226))) (q (q (w 0x21c4430885f146a 0x21741e28b2f0b36 0x184c42f8b2b07fe 0x186c433861f0c3a) (w 0x2cae21f85b6964b 0x65c42b81570fbd 0x5040898b050c9a 0x10a421084ea965f)) (q (w 0x2c964328b25077a 0x1be2598c113030d 0x148c1d987430f0a 0x25e42a0843d0bee) (w 0x1d943bc87530b66 0x1c9439587950e7e 0x1be61e285550942 0x17f438087330ee5))))) (q (q (q (q (w 0x11ac1de47258766 0x2cce2aa85408e57 0x10e439389670b65 0x15541e286f90942) (w 0x1efc16789b68df3 0x6840ce88590f3e 0x2194411818f0346 0x1ce44f384a28e4f)) (q (w 0x26de2ce872a92cf 0xeca59ac3ff0b21 0x2c9c37c46fd8dfa 0x216c2d0887110ba) (w 0x164c2bd88631042 0x21ac437885f10ce 0x116c2e588650e56 0x184c30e861b164a))) (q (q (w 0x1be64328b25136e 0x20024dbc5ff0cd1 0x280c28b4b25832e 0x1c041d94b27894a) (w 0x2cde2038a8e8e03 0x18ca59cc2690b31 0x65c28c4b3b92e2 0x2cfe0d18800967b)) (q (w 0x10bc5a0ca130a35 0x6225a2c0911687 0x1c5e38b876b0d4e 0x262623289890765) (w 0x1e7a5a3c39d10b1 0x68c0d08859059e 0x2d2e0ad84f29693 0x25e25a6c1130629)))) (q (q (q (w 0x26124bfc94112fe 0x155421f8b1f0cb2 0x19a24c2c86710d6 0x2ccc4354b4f8a06) (w 0xcec58e4b5190ce 0xe6a58ec85914d6 0x2d5631c8b5392c6 0x25043a7ca1f0e9d)) (q (w 0x21c250fc86b16a2 0x17c2184b578cd2 0x65c10e871115fe 0x1cd43ef81130f2a) (w 0x13d458a8505164e 0x162a10ec3c508ee 0x77c515471187fe 0x1e5643287271692))) (q (q (w 0x2c56136836304b1 0x16342c585ed00ee 0x21c41ff8aa29693 0x28d44378985143e) (w 0x187442f83c50c26 0x14845a44a1f90ce 0x1be442e8823143e 0x2cbc276482390c2)) (q (w 0x172c2908801043a 0x187442f8613146a 0x200210ec61f10aa 0x162c1ff8aff0f2a) (w 0xf143098a35043a 0x2174433861d10be 0x2aec21a8b4f10e2 0x1be443288611046)))))) (q (q (q (q (q (w 0xf144c2421d8c26 0x162c438852110ba 0x219c4328407166e 0x108c275482390be) (w 0x28d44118abb083a 0x219410e83bd10c2 0x184c437861d0df2 0x208e1e28940843b)) (q (w 0x1dec3be871510ba 0x1dee1ff85ef12f2 0x21c42768b2f1001 0x10741de8603092a) (w 0x1dec4358abb086a 0x17742c58861146a 0x219c37c8865043a 0x21bc42f861f10aa))) (q (q (w 0x87630d861d0c26 0xdaa37cc9ef0941 0x2440c4477b8282 0x287e195839e930b) (w 0x149a182c0dd0609 0x73417a4527839e 0x8560e4821485eb 0x183a306c53b0c19)) (q (w 0x73c295460f8a76 0xbce0e682f28a57 0x96a12cc1cb04b1 0x72c12f425b8396) (w 0x9760e5825c84bf 0xbc2109c1c90425 0x14ec30842f1839a 0x16ae29c85aa8c23)))) (q (q (q (w 0x15ca2bac5370ae9 0x14dc2bb45738a6e 0x16be29c85ae8aef 0x28f22bcc5370af1) (w 0x73c5454a3d8392 0x298e0e58a629517 0x2b22546c1cf1519 0x73c2944aa3892a)) (q (w 0x2b260e68b148a53 0x17f22aec52f0ab9 0xea41e645fd8a66 0x10161d58404879b) (w 0x157a124c1c30491 0x14bc2b0455f8a5e 0x17ee29985fa8ac3 0x7f2171c1c505c5))) (q (q (w 0xeb423241fd8382 0x118e1d6846288cb 0xf2a0ffc1c103fd 0x71c29143cb8752) (w 0x2b7e2998ade8a47 0x2a62121c1c30485 0x130c4c04a998396 0x19d633a80069303)) (q (w 0x1a33bc677000d 0x19c4003466f8cde 0x36634680d8800f 0x75a338c6ad03ad) (w 0x1ac40eb468d8d5e 0x75e35981d68d5b 0xeca357c6fb0765 0x1e2432a43b38dfe))))) (q (q (q (q (w 0x1ace3c586548d63 0x195237dc78d0ca9 0x1e0c32a46ff8f1e 0x1a763c9869c8cab) (w 0x1a4a06cc79301b1 0x1dac34446938efa 0x1a5639f86948d13 0x1a7a34bc6f70d2d)) (q (w 0x1e143a1469f8dee 0x1c163c287048def 0x1afa35bc7850d6d 0x1e1432a46bf8f0a) (w 0x19be3c3866e8cab 0x1aba346c7870d19 0x1ddc3a246af8f0e 0x1e3bb80068e7f))) (q (q (w 0x1d1a37ec7770df9 0x1d8c35647438ec6 0xece3b183b28d5b 0x1c32348c7330d21) (w 0x1ccc390470d8e66 0x19d639986748e43 0x1a1a380c7330e01 0x1ba434746878dd2)) (q (w 0x1a6e374869a8d1f 0x1b0a35ec6e90d79 0x1ba436b46c38dd2 0x19de37486768daf) (w 0x520e4c1c90029 0x73c00a41dd83ba 0x72e0e58014839f 0x520e6c1cd0029)))) (q (q (q (w 0x20c400a41db83b6 0x1cce3ff80148dd3 0x523a2c83f0029 0x211c00a47479096) (w 0x1dae3ee80148ec7 0x523bbc84f0029 0x1e7400a477d9086 0x3600681ea802b)) (q (w 0x7aa008c01103d5 0xebc29140138026 0x14d429541eb8a5a 0x14ae29d8aa28a47) (w 0x2bda3c1c1c515bd 0x67457d47858342 0x1be637c89788f0f 0x1e26008800d0399))) (q (q (w 0x155e2ab855913a5 0x3c0748a9906d5 0x1e3633e85b68f17 0x19d436a478f873a) (w 0x18dc4f784a28f27 0x1f762d28aba8f3b 0x16aa3ffc7170865 0x28cc2db483184f2)) (q (w 0x210e33b874a907f 0x18e2423c06f04b9 0x154c425c39f12c6 0x213e2e285c1052a) (w 0x44009800d1449 0x1c5e38b842e92c7 0x13b24f7c0910886 0x40c5704aa388b6)))))))) (q (q (q (q (q (q (q (w 0x1e76083879c95bf 0x21941a5835112c5 0x16cc4c8842c95ef 0x2c562c9858a95f7) (w 0x128a597c26f0b5d 0x164c2d94b37820e 0x1ca44388a330cd2 0xf1437c84a10be2)) (q (w 0xcc0e44b498aaa 0x1e76199879c96b3 0xe6a5adc7010eb5 0x2d7e3968b5d8dea) (w 0x1a3634687590ab9 0x28923acc10110a9 0x16e254bca97023e 0xc8431683a7052a))) (q (q (w 0x18cc3b287790c72 0x20c4334462d8ef2 0x13b25b0c6071063 0x5042774b638282) (w 0x19a25b3c3ff16cb 0xffc2754b698c0e 0xd9c12c4b6b88b6 0x2dbe2cf85c296db)) (q (w 0x2d5e2f785f116ad 0x2dc6334830d0c19 0x2b524b1c86512c5 0x9c44b14b73835a) (w 0x2dde01183cc96eb 0x15725bcc09d1491 0x2ba44b14b7b8446 0x143428783bc96fb)))) (q (q (q (w 0xe9c1a789628a1b 0x21641c2850f8702 0x146c2dc8b3f052a 0x1c6a59fc43f0aaa) (w 0x2b425bfc39b0dea 0x2e065b88ad18922 0x18d25c1c1b10735 0x156e2ad85b9043e)) (q (w 0x20025c2c6211575 0xe1c3ef4b878e4e 0x2e260d881a710b2 0x2e2e1a7834912c5) (w 0x2e361f783ed0b81 0x2e3e2e283f50b85 0x10b25c8c7210e91 0x171a5bbc42f16ee))) (q (q (w 0x7c2194b93859e 0x17f25cac3c7094a 0x2e5e319863905fe 0x2e6620b84130859) (w 0x10b402f801f0ced 0x3442324b9b8862 0x143a5cec4a1094a 0x6ac42c879f059e)) (q (w 0x2e243df818f035a 0x11945cd87228a1f 0x34625084a501a2 0x21941de846b0439) (w 0x18cc5bd8636843b 0xe04164896296f7 0x21643cf8385074e 0x2e260c781ad0356))))) (q (q (q (q (w 0x140637e87310a01 0x1cc62ce84070b15 0x10125cfc2cf074d 0x2e86218842d00be) (w 0x2e2442c8b8b0f7d 0x21b25c4c1ad034e 0x106c59c4b8b8c3a 0x2ce62aa85b30b72)) (q (w 0x9b42058b6d09d9 0x2dc42c5858d091a 0x2ce4435859b0ed2 0x21bc42d88630af6) (w 0x14f4539887109ea 0x21641c08b7c96db 0x2df614a827115aa 0x2e8e2858b250fbd))) (q (q (w 0x27fa3aec6790eb9 0x2e963b489af0aca 0x2e9e1cd89c10a31 0x13b41b3826d04b1) (w 0x2a5e54b84b69753 0x21945d489ff171a 0x119c2718b709757 0x1634203840b1756)) (q (w 0x166c3108a730b16 0x2eb62728b709757 0x2ad25d7cb890fbd 0x25c33b4bb182aa) (w 0xf0435587030312 0x2c1457f87410216 0x13f40cb80170a3a 0x1f7c4008a2509f2)))) (q (q (q (w 0x102c0a0815702b2 0x13d427584ed07fe 0x2ece410885b10c6 0x194442b815b1589) (w 0x56c20584ee958b 0x2ede2e78978976b 0x1ce44f689610942 0x182c5b84bb98e6a)) (q (w 0x159c16389ff12c6 0xdcc42c4bbb8aca 0x2eec2e24bbd92ee 0x1e7c2cd8ba5135e) (w 0x10d421f844110d6 0x143c4ed4ba590ca 0xdcc3ef885914d6 0x2d5e5ab837b06fa))) (q (q (w 0x11443cf81ab16f9 0x15945c787df135e 0x2d5c27a89ff0a16 0x20022b2c8650b36) (w 0x2c644004b57977a 0x2c2c251845b09da 0x1d0439a86ab13da 0x1aec0ff4b0b96ae)) (q (w 0xf1c33a855b0632 0x5140a185cf0bb2 0x65c59884a3094a 0x2004410885b0226) (w 0x1b8c4f68a3312c2 0x1cd439d87390d56 0x142c28b87df0e82 0x15944358b0b09ea)))))) (q (q (q (q (q (w 0x14f43118855174a 0x21c451a885f10de 0x21a432888570c92 0x258a2adc86d0c9e) (w 0x171416682c706ee 0x1104435879f0b36 0x2ea22b2c435087e 0x1da42c68b71091a)) (q (w 0x17bc37c4b0b8b36 0x145c5d9845b1692 0x2ed4585886b1772 0xf145398a3510de) (w 0x156c2b2885f10ce 0x194442b864f10d2 0x2d26436864910e2 0x21ac216859b0e21))) (q (q (w 0x145c39a8bb91422 0xf142b28b4909ea 0x21a42ad886714e6 0x1944327887110ae) (w 0x217c437886d0c92 0xdec12e455b946a 0x19a42f1856586d6 0x178e20684e90842)) (q (w 0x20040cb8ae31661 0x259c28c47118282 0x2b8e30d855a92cf 0x1da45d485dd0b19) (w 0x2d26275840b0b36 0x15544bf8a8315f5 0xffc5a4886b087e 0x2dd24bfc86709d6)))) (q (q (q (w 0x26bc5c786050ade 0x10fc435859b0ed2 0x25fc4344b49886a 0x215c326865310e2) (w 0x21524bfc867078a 0x20040cb861f1612 0x13b40a081570fbe 0x2b8c4bf8867078a)) (q (w 0x21bc42f8a350ab6 0x128423e897892ff 0x28444f6896101a2 0x10fc28b87350e72) (w 0x167c3934b57878a 0x279c39c85190f2a 0xf144008113094a 0x2d5c435861f10aa))) (q (q (w 0x172c571886709ea 0x2084437885f146a 0x156c325886910b6 0x258a393c87112fe) (w 0xb1416587958702 0x2e3c14a8b7310b2 0x2dd632988690b36 0x10d44a58aad135d)) (q (w 0x2c9428c8aff0e6a 0x15ec358873f03d6 0x20845ab886b078a 0x170a5d2c65710b6) (w 0x258c287856f16fa 0xdac174866706f6 0xffc5d2840d00ee 0x2dd442b871109e6))))) (q (q (q (q (w 0x27fc283850b0fbe 0x219430f88550e4e 0x25fc27a8b5710d6 0x156c2e58ae310ce) (w 0x2084437885f146a 0x13fc59e471190b6 0x1c9e0ab87df1002 0xe640c782950185)) (q (w 0x1bd442c8a6b0736 0x6e4043497f8e5a 0x2e3c06180bf0b3e 0x1e7c022897f059e) (w 0x21ac04484350882 0x208c219842d043a 0x13bc30f83ff080e 0x11cc4378bb5144a))) (q (q (w 0x21a439489c50ab6 0x193442b87270c96 0x12844f3873910e2 0x219c1e2871108b6) (w 0x1c9e51a885f15c6 0xffc10e8b490859 0x8761e284ef15b6 0x25fe2cd89970ed1)) (q (w 0x2e643a4870d1741 0x2d4421f8b5703d6 0x874274897f10d6 0x172c410885b10d2) (w 0x1284394898b138a 0x87643383c508b6 0x2164535850f0735 0xdec1be83730fbe)))) (q (q (q (w 0x21ac2f18077159a 0x1bd427783ff1046 0x178e39489c50e5a 0x10ec4bfc0971491) (w 0x14740c48b9909f2 0x2c640cb810b0a32 0x28943ef8801002e 0x178c0a0815b02ae)) (q (w 0x8742bd865310ae 0x11cc410885b10c6 0x1ca44e2872d0d56 0x116c25089e70e72) (w 0x170210ec867078a 0x1c9a2f1cabb0ade 0x1c442ad886f043a 0x87642f8ae3146a))) (q (q (w 0x192c4348a37170d 0x1ce427a851910e2 0x14644358ba313ce 0x87427a84e316ae) (w 0x116c25089e70e72 0x2b8c43383c50e22 0x208442d855b0b96 0x87651a885f10de)) (q (w 0x156e43285291615 0x25ac31287590f7d 0x2c141df80fb096e 0x1f7c400819715fe) (w 0x5040ab83ff080e 0x1c4643284ed09d6 0x26fc1be8baf0a39 0x164c2d185b30eda))))))) (q (q (q (q (q (q (w 0x219c2aa843f16e2 0x119c310886f10d6 0x156c435843f0e22 0x21a43288857176a) (w 0x21b432488710c9e 0x2db428d4711843a 0x2714508873b0eca 0x47c25b83bf085a)) (q (w 0x1f7c4008a25032e 0x55c0ac83ff10ce 0x10fc27684eb0c42 0x21c45da855b10d6) (w 0x1d6618182f28e4f 0x13bc2c3899786d6 0x25c27e8a48946b 0x146a289c5130312))) (q (q (w 0x1f7c0848513032e 0x28d40a081571632 0x26fc31288551002 0x16cc3b7876d0d56) (w 0x208442d88630b26 0x2ed45128017087e 0x193c434865110ae 0x219c2aa8b7110da)) (q (w 0x1c9c23884670c42 0x133426484d10f7e 0x156c43587110972 0x21c442b8869176a) (w 0x21b432486510c9e 0x87430e821d10de 0x156e4e681868a27 0x213a388c6511715)))) (q (q (q (w 0x12dc42c8b1d0a1e 0x1e7c1fb82cf058e 0x2e3c21a8441135e 0x26ba393c59b171a) (w 0xc5251ac3f307ee 0x147c1998a6b8ba2 0x189442a84b701f6 0x29cc2c6824f0a1e)) (q (w 0x145c3a086e30c42 0x28d42cd8b8d0e4e 0x1924438864f10d2 0x1884539450f90da) (w 0x13d428784e30b16 0x1f7c437871110ae 0x2eac3df859b0a16 0x219428989ff146a))) (q (q (w 0x193c434864910e2 0x1efc268821d10da 0x8744378a351756 0x21c44ff864f10d2) (w 0x2194289886d0c92 0xdcc53481fc8a1f 0x87c1e486710d6e 0x18e45a8854304d2)) (q (w 0x17342fa85b90b66 0x188443389790aaa 0x1924438882110c6 0x28cc4b0886b087e) (w 0x1cd439d87391296 0x1ade435843f0a2e 0x2cfa393c865152d 0x1cec3b2851b031e))))) (q (q (q (q (w 0xffc4a089c51422 0xf3c512815909e6 0x18844338727077e 0x1adc25c84d10f7e) (w 0x10fc3248871158a 0x2c542d946b790d6 0x219c53985550e4f 0x146c39d8a330c42)) (q (w 0x1adc27184f5164a 0x1f7c287886b087e 0x21a44ff85070a16 0x21b4324864f10e2) (w 0x1c4442b84f510ca 0x1874437821d0a26 0x3a423a421d843a 0x116c250450f89de))) (q (q (w 0x1ade075878a8a27 0x13ba388c3ff09dd 0x3c074878b881a 0x3e2512cabf08ea) (w 0x29a609e813f01b6 0xe6a10ec21d10c1 0x14141de4a978642 0x10a459745098a12)) (q (w 0x2d1a55dc58b0b22 0x15ac5c78ae9052a 0x101c13683bd12c6 0x162c2c686070c12) (w 0x2b16432859b0ed2 0x2b8e5d087091411 0x9b45c48b1704b1 0x166c2c5858d0816)))) (q (q (q (w 0x2c5e2b589ae9617 0x2c7621a843f10d6 0x129a592c5a50cd1 0xef2230c4610216) (w 0x10dc4bf4b2f8ad6 0x10b4219845d0876 0xf145ca84610942 0x136426a83bc92ff)) (q (w 0x2cf630a821c89ab 0x2cfe27b84bb0a2d 0x137c26ec4dd0779 0x116c5b18b30968f) (w 0xd4e1a983a69693 0x2de25a8c61710bd 0x25fc21984bb012e 0x10dc21d83c508c2))) (q (q (w 0x2d5e387840492ff 0x251e2488423128d 0x2b12287c50f09d5 0x5442764ac59616) (w 0x1c644bf842c9617 0x2bf24bfc3c51646 0xffc4bf4afd880e 0x166c562858b0de6)) (q (w 0x874410885b10c6 0x1efc4c0885490c7 0x2bdc1aa834710b2 0xdf404380be868f) (w 0x21662b8823308a6 0x279c58c8aa3094d 0x208c38d87150d56 0x191c303850f07fe)))))) (q (q (q (q (q (w 0x1e7c3df804d10b2 0x2bbc04480910986 0x2bf442a81131432 0x10fc1a38619176a) (w 0x21b4539886310d6 0x217c59e8867078a 0x21a41bd837712c6 0x1f7a3cfc21d10c2)) (q (w 0x1e7c0cb81a3136a 0x185c438885710c2 0x1924328864f043a 0x16cc435479f90da) (w 0x258a42bc5530ad6 0x168c3238347060e 0x105442b858b0cc2 0x27433b870f1742))) (q (q (w 0x10c423083ff012e 0x208442d83c5085a 0x27b45088b3d10ce 0x146c39d8a330e6a) (w 0x2c7428587df032e 0x874434886513fe 0x29cc3cf8b5109ea 0x193c4008861167a)) (q (w 0x874436864910e2 0x6740818aee868f 0x137c57e84dc88c3 0x21ac21f84610f7e) (w 0x219c53983c510c6 0x21b4432885f167a 0x87430b84b9043a 0xf1430a886689bb)))) (q (q (q (w 0x13643df885f08c2 0x13744ff8b1d09be 0x21c443483470972 0x218440086490c9e) (w 0xd1e436821d10ca 0x2c5226cc6770e1d 0x137e2d984dd87fe 0x4f2307c30d0c1d)) (q (w 0x10d42e3479f809a 0x1f7e08081868f7f 0x2d92410c4230779 0x1364202485789ea) (w 0x17c00f83b108be 0x250421880d10942 0x2c9c39a8a1113da 0xd1a26cc43f0a2e))) (q (q (w 0x19c210ec21d0c26 0x21660f583478dee 0xef2430c4c3166d 0x2da41de486396c2) (w 0x1cf42db486593fe 0x21a628484ee90cf 0x166c51a8ad109c1 0x3ce07980ec92c7)) (q (w 0x1e524b8c9710a31 0xab433c4795870a 0x7cc2a1497f8552 0x174c18a45598ab2) (w 0x2866089818a8ba7 0x17ea551c435135d 0x13b22fdc7010ee6 0x10842e04ac581ce))))) (q (q (q (q (w 0x28d456883bc95ef 0xfdc2704a358b36 0x2c662b38ae8962b 0x13b258ec2ef06d5) (w 0x180c23585ed06ca 0x2cf63808772966f 0x2d462d9873d0a39 0x2c2a5b0c4c10a39)) (q (w 0x2cec28e4b0b88e6 0xee42d28b709677 0x22e045866a96c7 0x2b5c5b4c73d0b71) (w 0x15542dc4b6d889a 0x87610e885c96eb 0x2afa5bcc10115cd 0x28925bec3bd0912))) (q (q (w 0x19142e04b878c2e 0x2b5a322c5a50cd2 0x1472433c44d10ce 0x3940e44b8996d2) (w 0x1afc1244b8b806e 0x15f40f54b958ce2 0x120417e4ba38b9a 0x59c10f82670832)) (q (w 0x68c401416782d2 0xbf619d888a84cf 0x21ca20cc25306d5 0x27c43c44818c9a) (w 0x134419d8ba6974b 0x2eae4ac82849753 0x2ebe0a4814b0ced 0x19c25d9c3370735)))) (q (q (q (w 0x75a5dcc297053a 0xdaa0ebc297053a 0x444134bbb8606 0x2ef600688810026) (w 0x13aa5dfc0a30521 0x2872074c4ef01d2 0x12242764a1d8206 0x189a5e1c4911783)) (q (w 0x10ba5e2c5270bda 0x2cf45cb4bc79426 0x2ef64408bbc967b 0x2f26401819d10f9) (w 0x2f2e164834f074d 0x2f361c1837f1779 0x212e15185551095 0x15122a7c54f0425))) (q (q (w 0x84a4c1c6391306 0x25844bc4bcf845a 0x2f4e21f887897a3 0x2125eac2050519) (w 0x2ef2042c17f04ee 0x183213bc349069e 0x17f25ebc5df091a 0x1b543b982e30c9a)) (q (w 0x10542d94bd985f6 0x1d4c38c8439085a 0x1f6a5edc94b0eca 0x27fc2764bdd8356) (w 0x1d363a6854297bf 0x2f860ef82b51455 0x1152367c6cf050d 0xc0c1c84be3883a))))))))) (q (q (q (q (q (q (q (q (w 0xe7a5f3c27117cb 0x38c0e649df93be 0x13bc245882097d3 0x9444cb482189e6) (w 0x72c0e4829297d7 0x277e19589de97db 0x30a0d4c1a90739 0x7c45254bef859a)) (q (w 0xa943d14a4b83f2 0x2fce35f867097e3 0xa0a50fc2a3143d 0x2764189495992b2) (w 0x19943074bf58dd6 0x2fde13c85ae8c1f 0x2d2c23a848b09dd 0x2fee245847497f3))) (q (q (w 0x2f7a5fec1f711f9 0xa0a5ffc3bd08d6 0xc0c17a4c0183da 0x300e2b585c085eb) (w 0x30162c684210b21 0x301e049809f0f35 0x301c405808f0f51 0x30261e28430980f)) (q (w 0x21f25a8c43f16a1 0x2f1c28e4bfd97fa 0x28a2605c43f178f 0x44c2514c0d8226) (w 0x201c0d087a4981f 0x27c4064c11915e 0x202c0a387e89827 0x51c3fa4c159126)))) (q (q (q (w 0x146260bc8a11032 0x167c2c64c1989fe 0x3144cf8c109837 0x44c5734c1d831e) (w 0x201c5bf8822983f 0x203440c88151016 0x308621f842e96ff 0x237c49183c50865)) (q (w 0x309615188aa9847 0x2fde6028bf70b19 0x201a33dc67b0e29 0x1502613c8ab013e) (w 0x252c25085d58baa 0x1b02614c3c513da 0xaf445d4c2b8cea 0x343a34c2d8f6a))) (q (q (w 0x32617c9170022 0x1e22618c2b70562 0x20aa619c2b70562 0x30d644d8011001a) (w 0x340e581c90519 0x204c0084c378022 0x30ee409800c9873 0x30e661d8c390e65)) (q (w 0xa3c146806d16b1 0x30d60098c3496b3 0x2d6261bc013186d 0x4c61c4c3b82b2) (w 0x5641b54c399026 0x30fe009882e987b 0x22cc1258251001a 0x340088c3e9883))))) (q (q (q (q (w 0x10942d64c3f9166 0x18da621c5c30b8e 0x1304456497192e2 0x22d41e288ac988b) (w 0x312630d861d188f 0x312e11782290519 0x19a2626ca130a39 0x169c5f04c4f84f2)) (q (w 0x314e2d1858c98a3 0x113446f4c55849a 0x28442174c578882 0x316e2cd85c298b3) (w 0x3176279841f0819 0x238262fca110865 0xbcc1b54aaf955e 0x318e1e2887898c3))) (q (q (w 0x2ec0618427010d 0x319e129859098cb 0x30da5e2c61b1789 0x31a61b7836d1896) (w 0xe9a635c4c3164d 0x80c5df4c6d86a2 0x80c051828a977f 0xa42638c2b918df)) (q (w 0x30e2639c031006e 0x306a63ac2bb056a 0x5542774c77849a 0x6c01f4c798816) (w 0xee422a4c7b87d2 0xed422c4c7d876e 0x10fc28d445788ae 0xa44037825e88b3)))) (q (q (q (w 0x8bc11481df1896 0x32062aa85b498ff 0xb3461c4c838546 0x13c09b4c85858e) (w 0x12844fd842c990f 0xfa400e803e9913 0x1104058851d0862 0x323618687689917)) (q (w 0x184c647c64f1035 0x8bc3234c91902e 0x15b42e085c70cc2 0x325632788169927) (w 0x204c4a38c97935e 0x301c4fc4c998ada 0x6cc0fb851b0e82 0xb2c3cd8801100e))) (q (q (w 0x200c14a8c8518ea 0x316c64a4801886a 0x205464c8c931002 0x186430986151036) (w 0x20062b684f5101e 0x27e62b68c5b1921 0x1ef2648cc971035 0x6fc53483c51302)) (q (w 0x324421a837d1016 0x201c3238607101e 0x3214165822f0462 0x200c309856d13f2) (w 0x205430b880d0c32 0x1da464a49f98c2a 0x184c40d89f90c7a 0x20061bb8c391002)))))) (q (q (q (q (q (w 0x184c4fcc6511035 0x19a2400c801100a 0x11441de45bb8b76 0x324e0ab84ec9923) (w 0x1e7264ac9c9050d 0x193440f479d898e 0x131c3e14c97900a 0x18943e54c99914a)) (q (w 0x131c3e64c9b8f82 0x130c4824c9d8982 0x1f2a64fcc9d0fae 0x1ef2650c8e709a2) (w 0xd041d34ca389a2 0x328447a4ca5856e 0x18944dc4c9f993e 0x23fc26187d0994f))) (q (q (w 0x1f5426189029953 0x32b6037828c9957 0x18643128c451179 0x2074260880c988b) (w 0x30e2657c6190c4a 0x26a2658c38306fe 0x32b414849a984aa 0xb2c1628c38995b)) (q (w 0x32d630d881a9967 0x32de119822d0521 0x13b23efc1910fbd 0x19742db4cb989ea) (w 0x284439a87650a2e 0x32f632e85169977 0x101412486c30e1d 0x27dc142864d00ca)))) (q (q (q (w 0x16542cb8cbd0e82 0x75412445958b6e 0x1c2c38786fd0d86 0x145c03284fb080a) (w 0x26fc142864d167e 0x16543b7876d13ee 0x10bc21883ab0782 0x203a0eac43f1976)) (q (w 0x16564cf879b0366 0x1674361c4070b1d 0x267e5e988868b3b 0x2ef259fc06b010d) (w 0x21f2161c2c30592 0x3d409f4cbb8342 0x32fe21f851c997b 0x270a65dccbb1005))) (q (q (w 0xd3465e49c3835a 0x14d45454cbd968e 0x2a3629a8a8c9517 0x183a294c5350a51) (w 0xd0c13b460f892a 0x16562ca8c1084ef 0x153a5e5c1bb1795 0x3274650454f8076)) (q (w 0x86e10d8c7a9823 0x1e225a7c603169d 0x17445ec47898026 0x31460f38c5097b3) (w 0x17ea5c2c6171709 0x130c23045fb8a66 0x31ee0f48cbc88c3 0x292a59bc503166d))))) (q (q (q (q (w 0x14bc2ab4a4b8382 0x2f860f38be08aaf 0x2ea25f5c00f17d5 0x24c2184ba98362) (w 0x184264ec3c50882 0x1fea650c37306da 0x30d265ec907032e 0x2c0ae4c359136)) (q (w 0x100c3354cc18012 0x239422087b89987 0x1e6422087e8998b 0x1dc137825e998f) (w 0xed42d64cc98b0e 0x332e1e285448b5b 0x224666c1ed0521 0x33463a581ea999f))) (q (q (w 0x334e29b85390b85 0x335647283c51251 0x335e0f086230421 0x336610582011455) (w 0x336e65680a50521 0xc418f861f05e9 0x15e217accdb0016 0xf1440545ad8b5a)) (q (w 0x33760398b5899b7 0x24f266fc43f1015 0x30e2670c9290aaa 0x1dc12c4ce38702) (w 0x157a672c58d0b16 0x110c46a455f8eba 0x30142d7475d8f5a 0x155449c45af8b1a)))) (q (q (q (w 0x4c5f64c05924a 0xadc618801119cf 0x4c3bb4ce98562 0x33ae48d800d0022) (w 0x33b647985f111ed 0xa3257bc41d15ed 0x10ac0434cef849a 0xdbc1b68c368857)) (q (w 0x33ce1e2889299e3 0x203a67ac94709d9 0x1d7c0584cf78982 0x4400981ce8ebf) (w 0x1e2267cc535001a 0x4c0e44cfb85ca 0x33fe048887899fb 0x19da680c5550c69))) (q (q (w 0x13ba681c1450286 0xb2461c4d0582ae 0x341e1d3836f06da 0x1e6a684c15b06d5) (w 0x201c0c781ab1a0e 0x102c5a54d07835a 0x34361bc8cfa9a17 0xdaa687c2c1051d)) (q (w 0x28c1494d0d9a1a 0x344e070836a9a23 0x13ba68ac97f0e05 0x1c42774d178842) (w 0x346e10482929a33 0x264a68ec4130e01 0x16b46214d1f94fe 0x32e622d8cb88b5b))))))) (q (q (q (q (q (q (w 0x206a690c5550a85 0x207c691c61f0c92 0x2f52693c3731a4b 0xd3c3de4d29856e) (w 0xdc43ed81a71a0e 0x341e1b7836d1872 0x34ae260861d1019 0x202c068c3c501a1)) (q (w 0x20742fb8d2b1a5b 0x205430e880d0c26 0x197c324881b0c36 0x1ff440485c30b26) (w 0xdbc1b68c390596 0x1e4439a89ed1422 0x341c21a851b0e6e 0xdcc40f880f09fe))) (q (q (w 0x34b2695c3710fb6 0x203426086330bee 0x2054324881b0c3a 0x154c2b68567103a) (w 0x28444f689611a56 0x10d428d87350e72 0xdb461c87fd1012 0xdcc40f84ff06de)) (q (w 0x203c68383710fb6 0x202c22080d09a57 0xccc3de81bb0f36 0x258432f86390bee) (w 0x1ce450889ed0f22 0x130428c87350e6e 0x1ff4404861d101a 0x2074324881b102a)))) (q (q (q (w 0x15b42b38593074e 0x171c2e28553046e 0x13fc69388031a56 0xdc43ed8373103e) (w 0xdbc1b68c390596 0x2072683c80f1a0e 0xf1426c84c10c26 0x192c40d861d101a)) (q (w 0x202c3fe88090c92 0xdcc40f880f09fe 0x341c40c83710fb6 0x192465a44d9902a) (w 0x13661b9881f09b2 0x19b2683c2531a51 0x19b619984c7020e 0xe6216fc2df0629))) (q (q (w 0x343be439993ae 0x349e48780130022 0x34ae009800d0395 0x4c008800d1069) (w 0x80c1464d2d91b2 0x236c0fb88789a5f 0x254e4a982869a63 0x34ce32785191205)) (q (w 0xdcc1c286511869 0x23c6064d358702 0x34d46174d379002 0xe141c086131a6b) (w 0x7dc0d58d369a73 0xafc3d7879511f6 0x242c3f78295059e 0x2ef469c801319a6))))) (q (q (q (q (w 0x185c30c86151072 0x6ae1c08387070a 0x199c3238a3116f9 0x78c2e186630b4a) (w 0x6ac165856d18b6 0x15865ad85608357 0x34d23cac44f0779 0xd2c29c85a70026)) (q (w 0xd2e30981ab06a2 0x19041a583a10b85 0x334c61b41ab8356 0x19060758c5c8697) (w 0x2d6e328864f113d 0x2df608981010f95 0x20f2561c1f71585 0x34d60088013001a))) (q (q (w 0x1f0c40281031129 0x1f04081887a9a6f 0x6743d64b7d96fa 0x4400a41998332) (w 0x34d647d8d349a73 0x1d1269dc9cb0e29 0x242c0088013001a 0x30be0098c2e9217)) (q (w 0x10ba69ec1f71451 0x249a69fc2851392 0x21ca6a0c88b03ee 0x187430f88950226) (w 0x116404f897c9a87 0x351604f843292fb 0x44c18b4d47878a 0x352e08989f49a93)))) (q (q (q (w 0x150a6a6c195101d 0x353e31a85cd8b9a 0x150a629c24f18a5 0x27c46a47518ea2) (w 0xa8c1ce4d51901e 0xcac0cd839a9aa7 0x33416e83189aab 0x46c08f81ca9aaf)) (q (w 0x356e04f8a289ab3 0x3576150808f1445 0xb4a36bc6d70ee9 0x2a4c50f42d3845e) (w 0xb3c2e247758656 0x80c1484a1f8b36 0x357e047880c9527 0x20326b0c43f11a5))) (q (q (w 0x358e45688e70346 0x1c0242cc5f910b1 0xcec5c14d6589ee 0x35a659c851a9acf) (w 0x20e26b5c05d0491 0x1c0a6b6c2b30572 0xa1a27bc4fb09ee 0x2c3a6b5c2831ad6)) (q (w 0x13ec6b24b0f899a 0x35be22c88d29acb 0x19e26b8c4f51a09 0x234a6b9c331064e) (w 0x35d61438c139826 0x35d26bbc09f11a5 0x11cc54d4d7583ee 0x166620d85989af3)))))) (q (q (q (q (q (w 0x289a6bdc255051d 0x6844064a278142 0x35fe1ff8c209afb 0x360615d82b51071) (w 0x22526c1c61313f9 0x68c4734d858c9a 0x36262908a789b0f 0x20e26c5c1ed0631)) (q (w 0xe9c1c18d8d869e 0x20e26c7c1b706fe 0x363c1bf82b70562 0x65c0ce87eb0f96) (w 0x36461f685c69b1f 0x20e26c9c10f0cd5 0xe6a6cac3890716 0x316a6cbc8ad1b06))) (q (q (w 0x106c2804d998ace 0x2b5c2db847f099a 0x26fc22688f50a36 0x1bcc47886131466) (w 0x36541ce82bb0de2 0x57c47b88e91186 0x22b46c28d9b852a 0x27f42f782469b3b)) (q (w 0x26dc33485c311ea 0x368632988ee9b3f 0x22546cf8da38b36 0x14026cfcd8511ee) (w 0x146c20d83e708fe 0x113456b85b70b72 0x26fc6cf88f1055e 0x1bc437989611466)))) (q (q (q (w 0x230c0bb8d970dde 0x22b40af8d8511d2 0x369e4c288d29b4b 0x239c3d58d9d1b49) (w 0x15545224d9d836a 0x239a6d4c6351b4b 0x25dc4734dab889a 0x36a46d585b90c56)) (q (w 0x1bcc4b08a33137e 0x27f46cb86ef0de2 0x23c430987ab11ea 0x22b46ca82bb0572) (w 0x23dc14a85cb101a 0x31cc052462b9b0a 0xef4270844f027a 0x32dc11c8603195a))) (q (q (w 0x19a44db8237045a 0x23ac2e285c3171e 0x361447b88951b46 0x14343338b8e8473) (w 0x23dc6ca88eb0472 0x25846d442399b0a 0x23d44fe839b0dde 0x23dc33489b70bde)) (q (w 0x365e45685cb1b0a 0x28cc6b08da50b65 0x23d44fe839b0de2 0x239c6d1c8ad0b96) (w 0x23c46cb85930c26 0x142c6ce862b0472 0x49a11ccd8511ee 0x172c522462b81e2))))) (q (q (q (q (w 0x34562228d149b3b 0x25da6d2c2c1037d 0x4ec6d4c4b91ac2 0x1a844df8af901f6) (w 0xe7447386eb0de6 0x369447882d50172 0xe340f083070616 0x20343f588ad04e2)) (q (w 0x2e611c8295112a 0x4e409a802d14a5 0x270a529c3070616 0x1bb434e8169015a) (w 0x2453140ad873a 0xfe402a8293191a 0x4e409a8a5309ea 0x62407d8089015a))) (q (q (w 0xe7437586a115f2 0xa5444a814711ce 0x1eac0f0830b060e 0x4e202ac80d0582) (w 0x239c57c80fb1b52 0x1bcc4df86eb0d42 0xc2c02a88f1073a 0xa54138838d060e)) (q (w 0x203411c87eb0172 0x22546c288f7115a 0x2b65c789fe80ab 0x184c6d140b98cce) (w 0x23dc3348a538b26 0x23b2531c8f11b0a 0x26fc2928d611ad2 0x1bc437988ef1466)))) (q (q (q (w 0x9b432984cd0992 0x27f41c689db0736 0x17fc302866311ea 0x23dc47488c30bde) (w 0x239c45688951b0a 0x35a66b089c28a4b 0x19ac0c4805902d1 0x42408786ab0d3e)) (q (w 0x358428d855b0e82 0x35a415682a90ce2 0x51c41b88e91186 0x2f3a02cc87b05ee) (w 0x2b46464bcf8066 0x2a7c477838d0b36 0x1a840c480890ca6 0x23ac6c1839b0dd6))) (q (q (w 0x1fac0a38d8511ee 0x84a6b4c8ad112a 0x2a7c14680330c36 0x1641c681df04da) (w 0x23c42928a6309ea 0x1fac45688e71ad2 0x1544068239112a 0xae46cd87aa80ab)) (q (w 0x16647388f71b2a 0xe5c37586a10fbd 0xa5402c87eb028e 0x16643d832b101a) (w 0x367c4788a531b2d 0xe6c37789610a16 0x22b44738d8511ee 0x21ec45687cb0656)))))))) (q (q (q (q (q (q (q (w 0x22b402a87cb00b2 0x355202cc8951b0a 0x1f7c11cc6a10dd6 0x1f2c02c87eb028e) (w 0x22b443d889500aa 0x19444794055901a 0xd542b6864680b3 0x149602c8894872f)) (q (w 0x184c02c405580aa 0x20346c3805494a7 0x17bc3b44055915a 0xadc1c0883894c7) (w 0x1546c288f70562 0x8dc62d8c7e9ad3 0x36141c388f69b0f 0x1da46d04d9580aa))) (q (q (w 0x2d453e4d97912a 0x13ac65b8d9b883a 0x198c5eb8ae90b8a 0x20e46c383a71b2e) (w 0x22c3d54ae9870a 0x13e42668bcb1412 0x4245be810f09fa 0x61c0c4851b0a3a)) (q (w 0x1dbc3b686ab137e 0x21ec41b88e91186 0x27bc3d5408b91ce 0x327c1ff88d31796) (w 0x17bc5eb8b3b09d6 0x22c2d985930cd2 0x19445228d610aaa 0x51c1c083851072)))) (q (q (q (w 0x23c447a88e71b1e 0x36543f5838115d2 0x361447b80551ad2 0x2b2574c80d112a) (w 0x2ac3d540ad91d6 0x1a7c5e5818902d2 0x16e43a08b7d0d56 0x1554045851b0ab6)) (q (w 0x51c3288a451ac2 0x23c447a88e71b1e 0x199c41c87eb015a 0x22541c08385070e) (w 0x13d46b48d8511ee 0x156406805515d2 0x225402a865114b1 0x22e1c2883880ab))) (q (q (w 0x2ae44a864d11ed 0x171451884290779 0x91e4b08246815b 0x150a214c1f71489) (w 0x1d2c33881eb0442 0x25404d86770cd6 0x1a7e0fb82830512 0xa0a518c1091b25)) (q (w 0xb741ad869f052e 0x27644a589a505b2 0x194c32886eb12da 0x20340fb81a30736) (w 0x23a446188f513fa 0x21ec45688e7106e 0x15442f889514a6 0x22543288a448d3f))))) (q (q (q (q (w 0x264469469f8d3e 0x35a60c2880c95d3 0x2032045c3810115 0x2d3c3ca4d859462) (w 0x1eac2cd85c5171e 0x23ac14d829911e2 0x166c5154d8f852a 0x2b1c10b829f11e2)) (q (w 0x7c14a8d8f15d2 0x23a446182890506 0x7dc29e883711d6 0x23c41658c5a9b27) (w 0x210a6cac5530aaa 0x150c2a281eb004e 0x22e6ca808a9087 0x13243a187710bf9))) (q (q (w 0x150c31a863903d6 0x36564b08ab70ee3 0x364e0fb8d93062d 0x27644c587790ee1) (w 0x36543648d930dbe 0x23cc47788f50cae 0x203216cc2d903ee 0x2ba46c78ac70136)) (q (w 0x23a446182890506 0x364e47a8331106e 0x20321e4c3c911a5 0xf2433a8ae9031a) (w 0x150c2a281eb0e92 0x1b243668ab70cfe 0x7dc41b88c31b26 0xb64188835d05ba)))) (q (q (q (w 0x23bc479808b06b6 0x239c34f86530ca2 0x225402a885f0156 0x203216cc87b11ea) (w 0xd841448023175e 0x2032011c8371186 0x20dc46188430212 0x15442f887b03ee)) (q (w 0xf2406c867495d3 0x8c122835f15d2 0x1d243a5872108c6 0x1dc40f584c90602) (w 0x150c2a286350c72 0x1b2c4c586e50ef2 0xc4c36f86db13b2 0x239c32b88371186))) (q (q (w 0x15442f887b03ee 0x194c47786510116 0x2ac34f88f5112a 0x35a41b0402385b2) (w 0x1d5437186810632 0x35cc3a581eb0a86 0x23a414482831b1e 0x7dc47988ef106e)) (q (w 0x52c348811681b3 0x9c0f588430e92 0xc642a185451aae 0x1b944e58ab706c2) (w 0x230c06c86c70d92 0x9e19981f7106e 0x1d543718d850631 0x19c43a581eb0a86)))))) (q (q (q (q (q (w 0x9c122823f1ae6 0xb6401183270662 0x23a446181f70116 0x15442f887b106e) (w 0x23bc47a869f0156 0x291444a86510ca6 0x19d2011c8950ca2 0x8a013c09b012a)) (q (w 0x1712011c89514a6 0x2df440640558b36 0x2ae24880ac8117 0x134a056c99d0509) (w 0x2cba06cc6af0e5e 0x45e2e285c70b52 0x20e211fc44f1921 0x361a122c2cd058e))) (q (q (w 0x336414642d98576 0x32b412f828c8603 0x194452f425f8402 0xd86011830f112a) (w 0x21921e4c2950f7d 0x4644dc44638e62 0x16a62288aaa89a7 0x171a340cd5f0f55)) (q (w 0xcb43f0469188a2 0x1abe3c982e28d3f 0x238a363c44111c5 0x55c68646db8122) (w 0x146c26086c68dcb 0x1a640a646c78a32 0x1cbe0698699800e 0x62c3b8c99d0511)))) (q (q (q (w 0x1efe04f88e48f27 0xa54421c435017d 0x53434d8722933b 0x129a06ac0d508ca) (w 0x1aba0a6c3a9075a 0x237234dc1c501a6 0x144c27846af8122 0x2bfc39a83ff13da)) (q (w 0x2c045984a538a3a 0x16c3974ae98226 0x2cbe19181d68e5f 0x24b2648c04f017d) (w 0x29c266cc64b0c92 0xae45494d0d878a 0x25c04e86989aaf 0x94c5f2836a9ad3))) (q (q (w 0x34461298d1097cb 0x2bba6c2c1ed1325 0xf061e084bf0876 0x361e35289cb1b15) (w 0x1b1c28c84c10f6d 0x1fe46638b608d8f 0x24f46628b60998f 0x1b1e3638cc709fe)) (q (w 0x315c3d4843f0f65 0x1dee129877a98af 0x722663c6490e8d 0x192c47f4d8b84a2) (w 0x1b6636c83149b1f 0x2a526c9c64b1119 0xa3a6cac32b020e 0xef26cbc24b0566))))) (q (q (q (q (w 0x2e944014d9f8106 0x299c17e87c0974b 0x299c55987c485fb 0x2df408387bc94cf) (w 0x93c60d4ab3893a 0x368e04f818a9b43 0x8041484da58206 0x446954da98572)) (q (w 0x36ae23d85009a57 0x1346d6c3550275 0xb1c16687889b5f 0x36ce17d869a9b63) (w 0x36d646e864f11c1 0x245c6174db7887e 0xa840498a60985f 0x1edc19687a09b73))) (q (q (w 0x20fe41f86a69b77 0x1dc55ec5871579 0x36fe32789329b7b 0x163a595c2a31655) (w 0xb346cc4dc18816 0x3716327890e9b87 0x1cf622c873d160d 0x11626e3c2a3184d)) (q (w 0x266a5b4c43f16d2 0x23ca6e4c4591382 0x15fc2024dcb8c92 0x2cac61084590836) (w 0x13f427c87029b9b 0xa244a889a49b9f 0x37464a9854492a3 0x32560fb8c951811)))) (q (q (q (w 0x32726e9c94d0735 0x30ac1244dd59422 0x14cc29786329857 0x375e11e82888a67) (w 0xe7c4eec9dd1a91 0x196c4ed4dd98346 0x377602680ba9bb7 0x20d26efc3770021)) (q (w 0x1a626f0c15b02b2 0x334c4894de380c2 0x340098d389bcb 0x379e27f87f69a73) (w 0x24dc6f4c64d1141 0x37b632888e09bd7 0x37be28280f702fd 0x236a6f8c0890175))) (q (q (w 0xd143cf4df38c36 0x2cbe597839a8f3f 0x4d2523ca470631 0x27b40684df5809a) (w 0x7dc6654df79422 0x24dc325892a9997 0x124424b81369bf3 0x37f64a3817e9bf7)) (q (w 0x1fe26ffc3751071 0xcb4471469f8d3e 0xcb46754e0190f2 0x3dc09f4e03977a) (w 0x34009876a9c0b 0xe2461a4e078022 0x4c3b14e098716 0x1fa2705c011001a))))))) (q (q (q (q (q (q (w 0x9e46214e0d835a 0x26433a4c438b86 0x384661382889c1f 0x1f92709c25715b1) (w 0x19444474e15832e 0x3866326888e9c2f 0x1f8a70dc26b1a55 0x302440a4e1d832e)) (q (w 0x194c6934e1f9016 0x194c4964e21986a 0x23ba711cb5b1146 0x2372712c8f30c9e) (w 0x193c4984e27813e 0x224c32988dc9c53 0xe141c08cf89c57 0xe141c08e209c5b))) (q (q (w 0x2294329892e9c5f 0x205c32988049c63 0x65c0d087989c67 0x62470f880c8f33) (w 0x1d0439a86ab1422 0x38d6326889e9c3f 0x38de329864b114d 0x221271cccbd103d)) (q (w 0x207a71dc8730ca6 0x2e7a71ec8170c96 0x2f743cd4e3f8376 0x27c4024bdd8f32) (w 0x27c40f4e419126 0x2fc65f888a09c87 0x322a722c19715f1 0x3392723cdcf0d0e)))) (q (q (q (w 0x19344294e498a72 0x193449d4e4b986a 0x19244514e4d8ca2 0x30aa453ce4d114e) (w 0x30ae03280cd021e 0x266611e85931331 0x762727c1930fd9 0x6743e24e518816)) (q (w 0x6c43de4e538346 0xe2461f4e558346 0x6740cb87ba9caf 0x1ef40d387da9cb3) (w 0x166c58c4e599cb2 0x382e4898e0a9cb7 0x369472ec43f15e5 0x2cf42aa8df29cbf))) (q (q (w 0x1cd44708add09f2 0x1124222865112c2 0x391458286a50d42 0x23043f488e3182a) (w 0x40c72f889311ae 0x10fc0a38af49be7 0x1f4c3e487c3013e 0x19444994e618f76)) (q (w 0x39846f98e639142 0x39861e289229be7 0x27c21f8e1f0a39 0x1f2426888e29ccb) (w 0x323e64788169ccf 0x34e2734c4d11149 0x155445a47af8f5e 0x1f64268893c9a73))))) (q (q (q (q (w 0x39a673487c29cd7 0x39b63ec8da5103d 0x19344028da50f85 0x39be3a086ab1cda) (w 0x39c63f484ff11c9 0x23da001c00308c9 0xe9a739c7d90986 0x39b44724e758372)) (q (w 0x6bc3de4e6d91ee 0x6743cb41af8342 0x271a0d7c1af0f36 0x192461743418682) (w 0x39e632688929cef 0x1f8a73dc64d0f45 0x2e7c6f44e7d8c9a 0x10fc73d8e7d0372))) (q (q (w 0x147427f8e790882 0x39f41c18e4a973f 0xcf627f8b9f067a 0x2e7e0948e6f1cf1) (w 0xdfc617433d867a 0x38d671b8e349bd3 0xcf472c819d1961 0x2e7c28c433d8252)) (q (w 0x1934402433d867a 0x335219ec33d033a 0x239404f8a1d0c46 0xcf440f8b9f833a) (w 0x238472f8932867b 0xcf2658c4c3033a 0x397c450433d8986 0x228272fc6511126)))) (q (q (q (w 0x2872737c92b0ca6 0x166c6724e79878a 0x188c1c28a7319cb 0x39ec1c38df29cf7) (w 0x674094827d1c46 0x195c30f86190986 0x27c73c433d867a 0x192447089251be7)) (q (w 0x130c0ce8b9f0c46 0x3364714893a973f 0x2e7e30f8b9e9c53 0xcf619e8e7986e6) (w 0x13bc27985eb1575 0x38dc71a89308bd7 0x227432989209c6b 0x339472f8cb09c6f))) (q (q (w 0x130c0ce827d1c46 0x77c5cf861f151a 0x8ea19ece79067a 0x39dc4294b9f8ada) (w 0x238422087b49963 0x39de0738c5c9cbf 0x39e649b86491265 0x23d273ec09f1815)) (q (w 0x134473fc6250c32 0x3a0e32488f69d03 0xc3c3128e8594be 0x110462c4e87867a) (w 0x95c2c84c598e6a 0x440068cfc9d13 0xdcc6728e2299fb 0x9f430f8a8d070a)))))) (q (q (q (q (q (w 0x13745a84e879d0e 0x234c71285551cfa 0x189473f88ed11e2 0x674740862314e6) (w 0xcf630f8e87067a 0x27e266fccdf1031 0xcf4740c8050c3e 0xcf619e8d249d0f)) (q (w 0x10fc28e8c290e69 0x3a1c1b9833c9853 0x1f0c32687d8867b 0x3a1e30f88a69a4b) (w 0x1f0c30f86510fa9 0xe1c7434e8b867a 0x3a3e1648e069d1b 0xe9c56787ef0702))) (q (q (w 0x1e660c781970f32 0x27c567c43f1811 0x3a46499892511c2 0x22744498e41159d) (w 0x3a4674886511142 0x3a4e45286511271 0x399274ac61f0c32 0x23cc47081470982)) (q (w 0x399632889330fee 0x10fc2608c4d1d21 0x39944508893112a 0x3a1c13e8e7b0c4a) (w 0x187c3118e951d1a 0x3a1c3cc861f1c46 0x1e6674583431d1a 0x3a024fcc9f91009)))) (q (q (q (w 0x192449c47998f32 0x187c30c8e65927a 0x3a1e32487d49cf7 0xcf619e87d90c3e) (w 0x38a45da8bfb1a15 0x3a360dd8b109d17 0xa12748c64910a5 0xdb465849ab9356)) (q (w 0x3a563cc836f0c3e 0x2382703c7ef1c0d 0x146439a8a11193a 0x1fdc49287b509fe) (w 0x375439a4c9d8c92 0x24a43dc86c711ca 0x3a1431484c1193a 0x1e641b88e7b061e))) (q (q (w 0x2f2c31286230c3e 0x143a64ec33d1d2a 0x37561dc84071576 0x1e6464e837117b9) (w 0xdb41b78e8e9cf7 0x65c1b887ef074e 0xd0c64e818f1cf6 0x1a6219ec799067a)) (q (w 0x1e6264ec061019a 0x1f5219ec33d06e6 0xcf46914e7b8c9e 0x1e641b9833d103e) (w 0x1f4c26188f0867b 0x32a665488ee8f33 0x348e3e184c31129 0x2aca13dc27b0855))))) (q (q (q (q (w 0xdf4704442b861e 0x38261b98e2e9567 0x28aa717c00f1d15 0x14bc2af4a2b99a6) (w 0x166629885988abf 0x2b1a6aec19f1ab9 0x79c08b4ac7838a 0x2cf62998b3c822f)) (q (w 0x2aa717ce2f114d 0x1cc46ea40ab99a6 0x1d1c32489d09bab 0x3a2e220842e9d0b) (w 0x2fe2747c4411811 0x2abc4bc4e9580e2 0x1e2a74bc8df11b6 0x317423a848b0772))) (q (q (w 0x9be1378d2a9d33 0x3a5274dc55516d9 0x26446044e9d801e 0x19244814e9f8b72) (w 0x3a8630f833d120e 0x227266dccdb1029 0xdcc7504cf399e6 0x3a8e32888969d43)) (q (w 0xcf619e89031d42 0x1ed4750c6510f45 0x22745db84a29d4b 0x194464c88a51142) (w 0x326632887c2976f 0x187c19e4ea78faa 0x1f4432987c2867b 0x3aae1e288e29d53)))) (q (q (q (w 0xc7a756c9c51811 0x241a66bc30319ae 0x6443fd4eaf8c92 0xdb46754eb1903e) (w 0xdb46174eb386de 0x3a8c4814eb586de 0x3ae62218c089d6f 0x119275dc14d1185)) (q (w 0x131c3e847218e42 0xadc10e4ebd91de 0x3b061008a0a9d7f 0x225a761c11d063d) (w 0x16ba44ac8950982 0x38a4453836f04a6 0xcf410e862314e6 0x33c47608e289d8b))) (q (q (w 0x3b1419e821d19a6 0x16b45154ec1874a 0x80417a8a2c8b5b 0x3b0676088a685eb) (w 0x203a5e8c4c117a1 0x393e5ee87ad1c9e 0x87415f89f30695 0x9b418043418682)) (q (w 0x79c162821d04f2 0xcf47608ec50682 0x241c26088f684f3 0x9e630f82788603) (w 0x24f21a5c649126d 0x6443f64ec18c92 0x39ae73589068323 0x872762c46f09d5)))))))))) (q (q (q (q (w 0xdcc13c433d867a 0x228474d889c9d8f 0x30145b64ec9914a 0x3b2676486511266) (w 0x34d212fc2b704bd 0x3b2e41c8ceb0982 0x25844f38bb711c1 0x62c50e86a5078a)) (q (w 0x3a9c0818a2d0112 0x30d43288c2e976f 0x3b3e328889c9d9b 0x14945db8ed1924a) (w 0xe0464f89f91d9a 0x3b1c19e8385031e 0xbd47664bb784f2 0xe1476482950702))) (q (q (w 0x194445042f59d4a 0xcf417a8eb69d93 0x63c5db81bb0686 0x240217ac2791d8e) (w 0xd0e49a88f10982 0x22525dbc6511149 0x3adc74984c100b2 0xbd676382f500b3)) (q (w 0x3b4e1e2843f15dd 0x23fa76ac8971126 0x3b5432988dd1da6 0x225644a88a49da7) (w 0xbd276ac4c111fd 0xadc1d342f58c3e 0x32947638ecc9daf 0xbd41c0833d070a)))) (q (q (q (w 0x23fa17ac61f04f2 0x3b6644b8ca58ca6 0x162a17ac62505e9 0x97c2cd80551b36) (w 0x30dc1a08a73145a 0x314466983810c3e 0xbd419e827d057e 0x97e31182791d8e)) (q (w 0x34aa13cc1a115ad 0x80465642f58496 0xd060508d7a867b 0x212a516c1cb0b5d) (w 0x1b474a4d7b8676 0x394c72a88069b37 0x331e7178cc69ca7 0x2fa108c22b0421))) (q (q (w 0xa220bac0c302ea 0x3a5a6e3c2831b8e 0x3a564b089bf197e 0x25844cd8d390c71) (w 0x14743a087390dea 0x3b1e1298bf69d2f 0x3b6e44781b10f85 0x22ea623cc471155)) (q (w 0x207a76ec8bf0c92 0x68c40d8edf8c92 0x3b8e0d188189dc3 0xe743778e950de5) (w 0x87412f8edd0546 0x39e412f8edd1dc2 0x29cc7638e289d2b 0xe959d2a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1522279351851835399),(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(17,117660227911766),(19,122406174417886809864421391),(42,1139543212648169648),(44,1117025762857664601),(66,544755278406032920444406988938),(69,963870386016665623),(85,1085489020795486384),(86,1292559484488859662),(92,1139543212178514096),(104,465561775529117575319551556915063255744546),(106,34457485285851971472023562),(108,2434136767347830231678982132613144),(116,14765605011),(121,64383048328715367900954771),(139,9187564032779745624237),(166,188022327369750),(179,25942769225122153660684405521057138665577108447258),(186,7674638254518985408648),(200,702614320642777113),(204,79167052046361),(212,1441187618107924497),(213,139104932995265),(215,83572548182049),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(234,20771479608897131179524977966769889294),(235,122105197422654854925770786),(236,92918531571846),(237,95117554827398),(238,99515601338502),(245,194621209395299),(254,10846928735012546469894),(255,10847144907794660253702),(263,1035927981531660455),(264,1035923583015133318),(265,1035927981128999046),(266,1035927981531652230),(269,1188999232510689289),(270,1425454),(284,1292568830874476569),(287,1085492868750647441),(289,2170465435547780508135207559380998),(290,8892294512816187121750),(291,1896143544348737592),(292,10994736881380184383498),(300,837765199746654346),(301,1053944579064430763),(302,1053937981860438154),(303,16644579511),(307,819708462857895969),(311,1067478468093370536),(315,869296444452053046),(316,12987016787981636984849),(317,130302598029450),(353,7121262966551994310710),(361,8855301948225745174700),(364,9335137971074227364009),(367,11437499272096421175318),(369,11289920815357093109778),(376,837769598330101906),(377,1089971177462849682),(378,8412557569709665771688),(382,1116992773347090489),(384,1135024762164027481),(386,116560246309013),(414,824255500577480843),(416,1058442681200550027),(417,1117024663345430617),(419,13097638680886774136866),(421,138554572169328),(425,1121502421899804825),(432,14362820694),(459,9187577559522083152025),(460,2398328957552807952398),(473,14794739153262386675778),(480,3579060206902842753046),(484,132506721067057),(485,12027736546106405347334),(486,12027736550504451858438),(514,1486246156249423882),(524,1058448728716075162),(527,14094540954),(532,513457640211603495),(533,83568722632727),(555,16107839632),(556,12987016787981905813536),(560,3579060207452397232153),(561,626472924403067052013064569032),(562,1522279351851835410),(576,102266796220470),(617,64684283546847403920375894),(618,1121521666105204940),(620,12953542686),(622,129207783759947),(623,111229846392136172734906443),(635,123315045737123898500644930),(640,307039356319737415769300418588),(644,125359158263965),(646,1139536064882999453),(647,1089992070465749194),(649,1540347076943732806),(655,299616551934913576221182001177),(657,16242262243),(658,133055269781590),(659,15705358563),(660,1859799),(661,16645005533),(665,206716307021912),(679,109413622153383),(680,8560329705973257461929),(683,2454431560583041301546289728946210),(684,13208413748962376736809),(685,29319845686869884500394006),(686,13282160193960348811304),(687,297137347494716228791800496162),(688,2434166482744992868098160277864488),(689,9187528005075795230806),(690,76473192009122789901680778),(697,1117024664621465800),(698,1117024664621465768),(699,1080992019110232232),(700,1117020816129196200),(714,12886081569),(716,307042076882487431396084695084),(718,132506923409578),(724,1085497268072161425),(725,1080994218401956012),(726,623996742093032377854448730280),(727,9298240006267967209642),(733,9335151512112900833489),(742,13208395741161340067878),(745,93696068076206599713513494),(746,13208386727914704101446),(753,74962293209726508034818217),(757,76171292834334577591214234),(765,297140974714950986839901093940),(766,13724936101522781667380),(774,1117027414004367540),(775,16443654365),(776,1135043461982617780),(789,64684246671374755394920582),(790,1020120928945452853645913292880),(800,1053940729431351434),(802,76473745654662473696542925),(810,1751968432419323962),(821,14351864145614343323654),(822,4464580488031405129753),(823,14499438098204019736582),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1508763056686546982),(830,3023169),(831,3514655),(832,963849490866233359),(833,166580374143008),(835,3350793),(836,3481873),(837,3514641),(838,2271889873848535090615370251567138),(839,3350805),(840,1085495067035435153),(841,3449113),(842,3514649),(843,3547417),(844,163425615864559321056148537350),(845,282270278373146871828672757766),(846,3416349),(847,9150404801458388541468),(848,3383583),(852,1116998272918749241),(853,3547423),(854,14794739135668052885538),(855,1053900589001482255),(856,1783493629810917434),(857,1801508028320399418),(858,120956615057555),(859,1053958323832209555),(862,3350823),(863,3186987),(865,129758144340138),(866,10551974489564368805902),(867,871585959133831136440144814112),(869,3481903),(871,34155991687194967395319822),(872,3186995),(875,3055923),(876,1589801458478759958),(877,1116958680366063631),(878,170978420654112),(881,3547447),(882,8412557571358597644445),(883,13872496542762075086873),(884,80273610948675),(890,3547457),(891,3187043),(892,299616552525258930575983132742),(893,1819522426829881402),(894,14647165200672710262850),(895,1837536825339363386),(896,14942313105852063088706),(897,15052993570294320398402),(898,3187015),(900,3187019),(902,3318091),(904,14765211723),(907,24181431311140196295327758),(908,3514703),(910,3187027),(912,1824020526885658642),(914,2515308503280075497729613917339700),(915,111229846392185101606518864),(917,1094500067938238664),(919,163425616491775641710397349894),(920,132506923581645),(921,80273610948638),(926,34156139369260889183739936),(927,3252579),(929,3285347),(930,1035908187906162790),(931,1089951383434608754),(934,1661885444017373222),(935,2941263),(936,1400676665629884454),(940,133053122240658),(942,79172421288017),(943,111526358554691710335696904),(945,1080944184179867760),(948,1139544862318485724),(949,702641815480746012),(952,1292558934397468686),(954,279794095952431733781381193750),(955,1116972981198831736),(957,1058448728716075035),(958,1053922586415644778),(961,4316799350066922192914),(962,3579064710499651502097),(963,3579060201952221806617),(964,1026919683100868776),(965,1053963272775221386),(966,1445717610041311280),(967,4169450593402942259232),(968,3416445),(969,14206428078128464511811598),(970,8892357580805304287377),(972,8855401009271242760281),(974,4464634531228745654297),(975,65288746528717261354746001),(983,810742502202146832),(991,1134975278972657679),(1006,626472622171585122908373622984),(1007,10551785325185745502233),(1023,23879015370781403396653070),(1024,1139547611097038878),(1040,1026935627563204762),(1041,100949475365906288218857546),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1048,9335151511563212128460),(1050,80273610948686),(1052,963869287847886934),(1054,80273610948704),(1055,1292595222710714416),(1057,6493907013966452818001),(1059,1053937981860438159),(1061,299615645461891771489036132384),(1063,596758433233301074223644999712),(1065,1135006073687965820),(1067,13556752411),(1068,20771641895413779856041442210100871202),(1072,12618009843415447429145),(1073,626472924366164552817562976456),(1074,9335174027361922941128),(1075,34156139337730741036646417),(1076,1026931779137937562),(1098,1117010367815032890),(1107,16913416378),(1157,1035926881885814886),(1167,1589797059895279630),(1183,13429788191944845393964),(1184,12322934001327489499206),(1185,196819561537603),(1186,196819561537571),(1187,125359158403281),(1188,11142049619144025038865),(1189,3383655),(1190,2629919),(1191,1445673074652561430),(1192,299601136580997818180438376462),(1193,1616818657659502606),(1194,1117019159009239136),(1195,1117019161626460249),(1196,1445681871819456550),(1197,1950094376537817120),(1198,2941215),(1199,1292568830941724704),(1200,3449209),(1201,9335169526511544508630),(1202,36574286156377732283760672),(1203,29319845722928921511723030),(1204,36574175493949131160223792),(1205,1026940026482163865),(1206,3383599),(1207,1544788004676763680),(1208,36574286124867380446691360),(1209,299615645461932312132019552281),(1210,36574286124865180886564896),(1211,12986944725439260139551),(1212,13872496542763753201752),(1213,2892063),(1214,279803768724178316658479456278),(1215,123616834470152191827386402),(1216,29319661219450040407744537),(1217,36573843430029008950460454),(1218,10551893412126692425745),(1219,1080943081916342302),(1220,282280555201983913344918634514),(1221,3481959),(1222,3088695),(1223,1026940026280878283),(1224,3023183),(1225,1058448728514674830),(1226,11142297321521979711530),(1227,8929066404872709161106),(1228,71635164107590728847581198),(1229,11806425149669892284448),(1230,5350195369497797992497),(1231,1080963972637270070),(1232,1020099166546597742856454406176),(1233,1094477525801844870),(1234,11437526296992653131814),(1235,8892375605098747134086),(1236,1062978716488294539),(1237,14508844018487257410519054),(1238,226503757856800),(1239,1139543212648366288),(1240,1139543212648317130),(1241,2398292919958622093326),(1242,86319984803898),(1243,1139547611231781084),(1244,963850593868234838),(1245,55314591967526261657600136),(1246,86319984803870),(1247,3514721),(1248,2892097),(1249,3579082725450198679581),(1250,3481935),(1251,1085473625417785504),(1252,2744623),(1253,3449143),(1254,1292586425543950368),(1255,86322065752122),(1256,1134987379708313724),(1257,2028448957264014187371642338213922),(1258,194068164771872),(1259,1445681871819423758),(1260,3383607),(1261,4464634531777360625696),(1262,11843201539279130247199),(1263,19647073926779507122053142),(1264,2810167),(1265,1292563883072208918),(1266,16980418780),(1267,3449175),(1268,2810143),(1269,26599578080260235488083990),(1270,3383639),(1271,34155069322960886986653713),(1272,2547999),(1273,106115020226720),(1274,1292563332980850710),(1275,3547439),(1276,16241868830),(1277,2810191),(1278,9150548936445525671993),(1279,139103523545288),(1280,1117010367546597430),(1281,2892119),(1282,7896075755588321493038),(1283,9298028306845622304814),(1284,14315123807345938333762),(1285,1058448728581857446),(1286,1062978718233223343),(1287,2398292928205429145614),(1288,3383631),(1289,2892111),(1290,2941271),(1291,2744607),(1292,10551929453568162258958),(1293,14832279698),(1294,26599578080260235488075790),(1295,9335137998013805895825),(1296,13208413754460270542886),(1297,19647110820264355939139598),(1298,8929278094948869767372),(1299,842269899086766219),(1300,14508844000472858901004302),(1301,9150670557827942449320),(1302,623994324019996159026714984582),(1303,1035930179346415643),(1304,117570471175457090184601610),(1305,3481969),(1306,9335137998015148269772),(1307,15772237997),(1308,11806208971939372072977),(1309,6494024117452704669832),(1310,1035929631336022183),(1311,68916704763853643288092822),(1312,1026938926702100680),(1313,65289669010057027776749704),(1314,7651246166),(1315,16624574905800796888285198),(1316,2028448957264014187361744988487686),(1317,2089335797133173826439968242941962),(1318,13872496542212319518776),(1319,13872496542762679066649),(1320,1135043453391888414),(1321,4462511427655165534861947929411616),(1322,16710942806),(1323,9150639008432972570679),(1324,16711041110),(1325,136355750281302),(1326,8053997654),(1327,7651115062),(1328,2398292928205697581070),(1329,1139543212648267893),(1330,1135028616293875868),(1331,1116998270905163831),(1332,534854176828936409132123234440),(1333,11437508310082001494038),(1334,972895731106103367),(1335,8053768270),(1336,13208332681418425950255),(1337,16242229475),(1338,76473708765686722736128212),(1339,129207784136843),(1340,129207784259693),(1341,129207783759915),(1342,1085497266260017296),(1343,129207784038539),(1344,1139543212648317098),(1345,139102985822317),(1346,1058448728581857422),(1347,864757652734271518),(1348,16710811702),(1349,2040035),(1350,1859767),(1351,1139536064144818376),(1352,118211057508499),(1353,792729753027199111),(1354,2398328961401299927062),(1355,175934276116512),(1356,128654538793098),(1357,120960373448851),(1358,139104060407989),(1359,11745468558),(1360,139096073543773),(1361,1139543212648366161),(1362,1103514963975757970),(1363,58336906516558436010918024),(1364,788222854663643278),(1365,1085497268072218825),(1366,1612416766616289350),(1367,1135040155125456974),(1368,1080943079768596527),(1369,139099496489018),(1370,133605092835482),(1371,3449191),(1372,8855301946026721869968),(1373,9298240006267967611082),(1374,130305752391818),(1375,128657626120396),(1376,13872496542762007986201),(1377,31435871654542306642878486),(1378,120960373383315),(1379,2028404386284037923462673126735878),(1380,98417969029258),(1381,1049464071731683532),(1382,1094477526070542490),(1383,100949475365906288218857486),(1384,139104060383445),(1385,954875282531164297),(1386,3579082729848245190688),(1387,12987016787981636993041),(1388,129207784259723),(1389,139103993176218),(1390,12986944727638752886809),(1391,26599578134303431016529945),(1392,26599578134303431016529942),(1393,55497419007051623021921723318199173186),(1394,10551929440923711389721),(1395,16926990841650492131688462),(1396,26296202859679909463449626),(1397,34155733486843123370377230),(1398,1544788004408262688),(1399,29319698144468883111936022),(1400,128656552321195),(1401,1292586425275514912),(1402,29319698112917294823981070),(1403,132506722083019),(1404,10551803340134145040406),(1405,34156139369251542462447686),(1406,139103993348301),(1407,29319698112943136233275424),(1408,1292563883072307222),(1409,26599578134303431016497166),(1410,29319698112917294823981078),(1411,13577312604388730871887),(1412,26599578080272879938953242),(1413,133605428011155),(1414,8966176068551893532811),(1415,12987052816778052313120),(1416,869295894494970001),(1417,1035925232752582790),(1418,1117020815256895700),(1419,9335174030111171805385),(1420,1085497268072095913),(1421,129206173646947),(1422,1094477525197996179),(1423,34156139369264188121284678),(1424,299615645646426784365235789894),(1425,3514711),(1426,1139544862318362829),(1427,29319845722928921377816598),(1428,1085481872358973600),(1429,111225344855148633803726895),(1430,34156139369260888311283782),(1431,8194885791725961309470857263071264),(1432,10551929453568162258970),(1433,13208413754460270772294),(1434,129207784259659),(1435,1139544311555858619),(1436,4103505916690493054526937070523963172245274690),(1437,36574286156395326617550880),(1438,62476231120297846563851675032787419202),(1439,918845935957803149),(1440,1508759207657734176),(1441,29319845686895725909377038),(1442,240188175867049786649616834577),(1443,1121521666105114777),(1444,86446313061697219199238175),(1445,115462278439051),(1446,11437373169657520209951),(1447,139104530301141),(1448,34156139369260888915304480),(1449,207262304370720),(1450,4464580488581832179744),(1451,1837526927184322570),(1452,792729753094414482),(1453,15704998003),(1454,238048629948448),(1455,188570606698528),(1456,12987052816778589241376),(1457,9335169527061703000269),(1458,14765604891),(1459,14764564507),(1460,34155991763780352463994912),(1461,14764630091),(1462,34155991763778151360233489),(1463,1085496718383251629),(1464,9335169527061367455956),(1465,3579082729848245190685),(1466,13577348635934461657136),(1467,827042477460455760500823244872),(1468,16926990841650492131713038),(1469,931039717331005828323848421448),(1470,963870386016215063),(1471,4868347821979087512670608763912222),(1472,9335169527061367455961),(1473,1441205211435040793),(1474,8892393618398818992328),(1475,9187568548474806501580),(1476,34155991763778153507848224),(1477,116009685147786),(1478,132506990485703),(1479,132506990485680),(1480,2908499),(1481,1085495067505336465),(1482,2150183023526277184971203076702218),(1483,931043344219167655751412547668),(1484,1504253408134668358),(1485,8296332496021207130562548075782162),(1486,103375628089503363965288518),(1487,75264524430413293931511944),(1488,100957481266335730660638790),(1489,194621410746467),(1490,100059182391311),(1491,3579082729848245256224),(1492,544988887400325145),(1493,1445681871819456526),(1494,76473708765686721662312603),(1495,123615100291544634567647238),(1496,1094492920508293259),(1497,1441218405574549536),(1498,129207381745803),(1499,136351925076083),(1500,117269494144196338226946082),(1501,102816485294234),(1502,819754099772031030),(1503,792729753027223687),(1504,120960843423898),(1505,14564368538),(1506,614092012926716688527107997874),(1507,29319698112943136232964110),(1508,100059182276633),(1509,106114214731921),(1510,869294794916208694),(1511,1049465169229701263),(1512,127243907148985244444270679),(1513,819717261098623030),(1514,1040428282691272873),(1515,136355885244596),(1516,1819518576525467666),(1517,13245271208861257801798),(1518,85771571437601),(1519,1139536064144801946),(1520,9150670557827942441133),(1521,114912589840528),(1522,623992811276126011666770133146),(1523,1135012671227568284),(1524,98416425255046),(1525,8929066404873044705419),(1526,788210208669253766),(1527,72845455238512378637303944),(1528,8855274904080005603375),(1529,11031603344631304355874),(1530,1445686270402904102),(1531,1135039063265132714),(1532,73147908202978552159813771),(1533,1089992620221554834),(1534,1035927976296177703),(1535,9335147001364501561498),(1536,1360178899908419626),(1537,1121528814205796553),(1538,9150675058121249792105),(1539,9664061455),(1540,12322888959833724805134),(1541,34155733468823776722681870),(1542,215418191336774990135071858702),(1543,12617969311018801094687),(1544,117657945710681),(1545,117653515919375),(1546,102265051004955),(1547,1080966175620202523),(1548,12987070831177165439005),(1549,1085496717980573866),(1550,62871226962395530910769183),(1551,26296202859679909463449614),(1552,12322934001327489499150),(1553,100954161410866409458188302),(1554,864753256096997423),(1555,105557411618831),(1556,2332756910304692370853152015638560),(1557,144292186425721043604700185687782081126423),(1558,8929021365024385925136),(1559,1089970077414260850),(1560,8412584591307564245127),(1561,68915892971992665942253714),(1562,837768498281513018),(1563,8412526042313250930856),(1564,98967590600734),(1565,842269899086971035),(1566,102816283967635),(1567,864790096045736000),(1568,58035339234529919429312576),(1569,1135039612953886896),(1570,864791740279365696),(1571,1035945574924869696),(1572,1094480267869478976),(1573,101716571013289),(1574,1508759207389298720),(1575,139104597278893),(1576,9335169526511208620205),(1577,1139539913509134509),(1578,1139539913509036205),(1579,131951059804241),(1580,13023838208638473871374),(1581,1139543212648366256),(1582,128656954572938),(1583,1860030081779941390),(1584,73146911988722732079726738),(1585,819711762869313590),(1586,435806883542358030672054009992),(1587,1058470170803527855),(1588,68915893003521161801621674),(1589,29319845718421472788291606),(1590,1121502421899878560),(1591,6494042137350382952583),(1592,788223404620783751),(1593,96768768532615),(1594,1085466478122491934),(1595,1085496717980590253),(1596,129207381500043),(1597,75263159357832243644145800),(1598,14295900304),(1599,1053944579802652841),(1600,13577348635934797389872),(1601,111225640025577860217970735),(1602,1085466478122246174),(1603,65289410570967669760229521),(1604,26599578134329822517215302),(1605,3925385817382702699704222881551757502893400078),(1606,1139543212648267957),(1607,16242262046),(1608,62871559003796005113151628),(1609,120960373448861),(1610,255041945181199821217651351566),(1611,16912957470),(1612,102264782872600),(1613,83568655515672),(1614,163425616196627736531044589574),(1615,136353804386393),(1616,1117027411990945979),(1617,684613670324084766),(1618,15704260667),(1619,824239005419749462),(1620,1053959970750283865),(1621,1089954680358510679),(1622,96768768655499),(1623,100611824230430),(1624,1135040159085330600),(1625,1085473625149415454),(1626,15503081502),(1627,128104850071694),(1628,10335526995),(1629,100059182276625),(1630,1134992876326101023),(1631,12987016787981637378080),(1632,102265051635847),(1633,963149692244623915106269544454),(1634,1134986279256858705),(1635,9298249001916980838525),(1636,130305752514731),(1637,108202698242195238399959087),(1638,96768768458791),(1639,96768767614991),(1640,224308023345251),(1641,16175112368),(1642,1135033558256771143),(1643,6789226077374404280454),(1644,16242262141),(1645,126449676247070),(1646,792729752087707787),(1647,131947905556510),(1648,9298276032309361516649),(1649,1139516820140916766),(1650,76473450479738993033724076),(1651,564555066033151200969620537478),(1652,8412584591307564245134),(1653,1116991675178483832),(1654,9298249001915302977622),(1655,1058442681200779430),(1656,8412584595155787833512),(1657,1035930174715650106),(1658,1026940026146660506),(1659,66526426882078),(1660,124806650757288),(1661,8412557571359201657000),(1662,1026919682631073959),(1663,819684821075894287),(1664,13872496542763753201720),(1665,123615100178952994481725446),(1666,120959836577949),(1667,8671010152272834715817),(1668,102816283967627),(1669,129206710657163),(1670,108202661326189092844003375),(1671,1085463728873414798),(1672,8670811983992216232071),(1673,842270998262898835),(1674,153824247165813226898073070772647151149090),(1675,130306893521050),(1676,120956614992011),(1677,824254950485901447),(1678,122407429003676895716900930),(1679,8670987630975357599883),(1680,13208413754460270772262),(1681,7896044216647773003834),(1682,138550948593688),(1683,1053941280395296874),(1684,1040437628540108969),(1685,1026919682631098536),(1686,98967590600782),(1687,792729753094529159),(1688,1035927975088218151),(1689,12987597757831394820128),(1690,98967590600800),(1691,963872585039691799),(1692,8486367031562886520896),(1693,2744631),(1694,255032272593907155633241767950),(1695,24181431311148993462222862),(1696,9150620988537844391975),(1697,1094476967924981783),(1698,12322780866295170981919),(1699,100949106358957323512569887),(1700,11437373169657520111647),(1701,10588822941716789379103),(1702,52780920479773),(1703,931039112868091513011654033446),(1704,6442835983),(1705,1441214007527989280),(1706,1441187618577702937),(1707,788222853254332551),(1708,968367938397724810),(1709,23878056036510077672480790),(1710,2398328957001978265617),(1711,963817602411536399),(1712,963832449174519889),(1713,117660629778465),(1714,122408351372412926619615298),(1715,1441218407722131481),(1716,1602473784304346536324238242103311),(1717,747805852612901954708832616486),(1718,7896017208799139078230),(1719,106393367841511005443768352),(1720,111063225049181),(1721,123617129618052973334986786),(1722,91281795051286094688944175),(1723,963817602411651087),(1724,133605428256915),(1725,299615645461891771488432029721),(1726,963823652342865937),(1727,12323339334091253866510),(1728,8892294512816187367510),(1729,8966081495708430155833),(1730,1058448728514478119),(1731,1292624905967648790),(1732,129204025663587),(1733,6899870507521614692486),(1734,64684652625860011387723862),(1735,15704498272),(1736,1085495067035623600),(1737,138550679789622),(1738,3210026233041166532633),(1739,842269349196734606),(1740,9335137998015349260457),(1741,8929188004809816531083),(1742,16308289622),(1743,8412670170694258139277),(1744,1085496717980688557),(1745,10551893420373096783894),(1746,86441406191725022686732313),(1747,86446091696236695900078097),(1748,824254950418817166),(1749,307039356319732912169673048092),(1750,75263602025642968384438408),(1751,75263602025642968384438417),(1752,8892357563211104788625),(1753,289712426013869455805281026054),(1754,16242262094),(1755,1089999760268206161),(1756,2914878323463230324753),(1757,9150404794861318774800),(1758,15906463915),(1759,133057014005867),(1760,129758144053387),(1761,9335137998015349203089),(1762,15705350259),(1763,11142698173774585741350),(1764,279803768724178326555694850080),(1765,133055269281878),(1766,4103816289604221638392339583088330153618685962),(1767,123314123386407213708361757),(1768,31435871654537908059422734),(1769,157784281120800),(1770,9298249013467222294733),(1771,1360181098864492558),(1772,240186664156269352916145717279),(1773,37783396393906147640672288),(1774,53198971783200660266270860),(1775,9335079424827954888843),(1776,102814740168782),(1777,163425616196627736531044548614),(1778,15369371760),(1779,8928926761944420720733),(1780,8929093420972781052018),(1781,138554572750960),(1782,16240984123),(1783,7859033637662647066764),(1784,6493974569610130817039),(1785,255042247670909137507758366745),(1786,55616823422429918951276689),(1787,68623707732133345900019043124610875426),(1788,138554573144176),(1789,8154420235271450837128),(1790,564566249851307184059699069068),(1791,7896048731247281938518),(1792,1116992768381034553),(1793,74960116241692341310070841),(1794,65289853400915678606860424),(1795,810742502202245148),(1796,139103925969064),(1797,1080962878159519856),(1798,702614873418768417),(1799,1002755310541277317199544049670),(1800,11142698146836550860838),(1801,129207784398987),(1802,7084252339176946802719),(1803,105565599457344),(1804,105565599539264),(1805,1026919682966642856),(1806,6862891410292029530143),(1807,106696190047079233931657230),(1808,1053944579467083944),(1809,16242262202),(1810,133056612188246),(1811,1053900590075338767),(1812,16913416426),(1813,15704997966),(1814,139103456207016),(1815,138554707198091),(1816,136355146842232),(1817,15704997918),(1818,16913350842),(1819,128658297012326),(1820,138548935098401),(1821,128655344189494),(1822,16913350686),(1823,1085473625417654417),(1824,102258474082319),(1825,1134975281120272399),(1826,10551974491763392094230),(1827,17678366104435189346673272208154565777410110947572537050144782),(1828,8671001163215454716076),(1829,1135009372759752872),(1830,16913416251),(1831,10470162465),(1832,1058457524204880006),(1833,105563317608481),(1834,83569393803297),(1835,9334917286994763817024),(1836,85772108308513),(1837,9335137998015349399721),(1838,10588940058399395668000),(1839,1089950282312065105),(1840,8855473044873370263623),(1841,133057014612080),(1842,138555110080632),(1843,1116976276981882958),(1844,9150422813660022513722),(1845,1135043455740772441),(1846,86447494225313027068387360),(1847,131957100331120),(1848,1134992874514653262),(1849,9298122867041077305433),(1850,869295894964707473),(1851,1053957773539303562),(1852,138554707411056),(1853,133051108384792),(1854,279803768576604378913216659487),(1855,12281905238),(1856,12483747870),(1857,138552827338838),(1858,1135040156803350662),(1859,133051108532248),(1860,1058470170803527819),(1861,12322861933837510909966),(1862,869295894494912657),(1863,100949106403997718168084494),(1864,1135006073687965811),(1865,136355683713144),(1866,41875712504042078660380539768955215960),(1867,38219199401075877707236701706165542944),(1868,8929278091646307811466),(1869,299615645461932316529529192465),(1870,8929188004810353401995),(1871,279805884750227058823260405774),(1872,102264246001680),(1873,12483190880),(1874,133053390389264),(1875,133053390454808),(1876,128655343943704),(1877,1116958685198475335),(1878,15680196381248863199246),(1879,16912375904),(1880,1134992876326101017),(1881,1116998823010697336),(1882,1089977225246474354),(1883,16241868896),(1884,100949475365900790123339790),(1885,188030850195478),(1886,8634040080387332194393),(1887,106114751733806),(1888,138555109081203),(1889,6789226075724599992455),(1890,133605428486346),(1891,9298240006267967332527),(1892,131953878524016),(1893,9150548929847785488473),(1894,1089973376486047912),(1895,126456320385126),(1896,133056343523430),(1897,579412157605598128713742155798),(1898,1053908840372445271),(1899,869295894897696928),(1900,15704997984),(1901,7084387477404552478753),(1903,16912375838),(1905,1080925489730166817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189452f86490601 0x3a5674a84c1061e 0x3a5276ec65b15a9 0x18941b04e958c3e) (w 0x229a772c4c11dc3 0x377a74ac61f1d2a 0x10fc4554ddf86f6 0xdac1bb8c409dcf)) (q (w 0x34261288d089883 0x22aa774c6670b1d 0x22ec31288ad1852 0x3bae45a85550c3e) (w 0x3bb607486670b15 0x22da775cc451dd5 0xdf43f24eef8c9e 0x97c7758807032e))) (q (q (w 0x30a43e44eeb9d2a 0x212c19d85550f96 0x212c19d87d50c4a 0x30a621f88da9097) (w 0x212c3e7833b1d2e 0x3bac10e825f0c3e 0x13042688c9a9097 0x97c729830f1096)) (q (w 0xdac11e8a609097 0x3a5e1e28afe9937 0x320a778c62517f1 0x1472641c9791506) (w 0x28cc4df8c831852 0x1bc437984f512c2 0x3a541ce8ad50dde 0x320e10e8eeb0546)))) (q (q (q (w 0x38926e2cdc5122d 0x3bce0078bf90816 0x320c260861f0c4a 0x134e09084d29deb) (w 0x1bac18f896d1801 0x8f4695839d068a 0xdac1bb88eb06f6 0x134c65382eb0c4a)) (q (w 0x3bac1518e951dea 0x320c260884b043a 0x56c0ac8ca689a7 0x134e64184c109a6) (w 0x6b474a837d0fb5 0x134e77584d30346 0x102c425c64f1255 0x1894499800f17f2))) (q (q (w 0x19a2600c4d30c3e 0x13d42f784ef0b0e 0x320e19d8ba913b6 0x2bfa4acc9590739) (w 0x237c05383c51086 0x25645588eed07fe 0x2c4c1088adb010e 0x46418f8a8d03da)) (q (w 0x34ac64187d3068a 0xd0c1be837b047a 0x15941b5837711e2 0x30043b182eb0c4a) (w 0x97c45c8e95043a 0x84626989231226 0x210e0ad81590ec5 0x22e477184d30422))))) (q (q (q (q (w 0x259a108c25f09a6 0x13cc277845b09ea 0x10fc0a38e1e89a7 0x309c45585190fca) (w 0x187427784f50a16 0x194445b88bb0816 0x223c62288070ca6 0x142c5b987e892cf)) (q (w 0x237420584ef09ea 0x2e2421f88930ca6 0x224a558c5550546 0x3b945584b739bda) (w 0x13d456a4ab1843a 0xffc73e88da9803 0x3b941518c0109de 0x97c4b38ab1102a))) (q (q (w 0x259e108821d1d2a 0x102c558c653116d 0x65c3f2850b09de 0x38ca641c88f100e) (w 0x1f6c28584ef0816 0x259c64181ad0346 0x259e1088e9504be 0x194427984731175)) (q (w 0x309c4558c0b07fe 0x20bc447821d188a 0xe2c72b4c8384be 0xe2c0094ca7809a) (w 0x329c09a833f068a 0x4640cb87e501e2 0x63c7298595100e 0x97c459882f1906)))) (q (q (q (w 0x320e4b382111d2a 0x329e07881b50269 0x76c0ee861f1d99 0x187c4704ded83b2) (w 0x2e2421f88930ca2 0x87470fc5550546 0x3b946004e579dca 0x1944492847309da)) (q (w 0x84472b889d0e8a 0x87464182a312ce 0x27e42858b0a9803 0x6b40d187330fb6) (w 0x3a544b38c831802 0x187c45d49678422 0x201a600c88f0ca2 0x387c6004c839c2a))) (q (q (w 0x385612f821d0422 0x1a840c4809f11b5 0x385440a839d0dd6 0x84460082a30282) (w 0x3b944b3825f043a 0x5543ed4e158422 0x300470a81a3035a 0x387e12f821112ce)) (q (w 0x387c39981510fb5 0x300470a81a3035a 0x259e12f821112ce 0x24ca70ac09f11bd) (w 0x387e45086510c3e 0x3bba108c21112ce 0x30fc45d82011a3e 0x9441b582ed14e6)))))) (q (q (q (q (q (w 0x11644bf8dce92cf 0x80429c8dde9caf 0x347e1288d1f0b1a 0x3b8e1ce82951959) (w 0x102423385ab14e9 0x13d477984ef09da 0x26fc28e84590982 0x36d421f8ee30de6)) (q (w 0x347c6e28ddf0402 0xdec1768a7312ce 0x97c128836b06ee 0x29d6026801092cf) (w 0x3b4e269840b1da5 0xaa42a18ba31901 0x19c435c874b03fa 0x19bc33b8339066e))) (q (q (w 0x14cc4bc86390cd6 0x28cc4b08943128a 0x1cd439d87391296 0x102c71541fd8aaa) (w 0x146421f84f509de 0x42c0fe45338a3a 0x14cc02b8ed30222 0x7f613e830f1dc2)) (q (w 0x1944299c61f1249 0x3a040fe866f913a 0x95456c41fd9802 0x259c77281fc8d73) (w 0x7f61088e9504be 0x16d239dc61f1c45 0x16442c985210e9a 0xa540f6873b0b1e)))) (q (q (q (w 0x3c2aa8b590526 0x56c039806d00ea 0x1e3a3a6c21103fa 0x163c5ac8593052a) (w 0x1d3445a8e371852 0x7f403a807302b6 0x1ce108825f001e 0x1d612982eb06d5)) (q (w 0x7f60e681cb06d5 0x193c45d474d9bda 0x39ec3e84943916e 0x2a6c27a8ba9128b) (w 0x2d524b3c11901ca 0xbac4b3831f0642 0x34ac10089430982 0xdec30f8e251b8a))) (q (q (w 0xbac03a836b06ee 0x2d4426e8afe92cf 0x224a5aac43f078a 0x2d545b94ba38ca2) (w 0x1cec30f8c2994e6 0x15544b383610982 0x248432785328e77 0x189439d866f00ea)) (q (w 0x84474a825f0e9a 0x2d546f0453380e6 0x187c3a3864f0efa 0x15540e789b90982) (w 0x1df45aa88348e77 0x1cec260882b0ca6 0x1d142aa86251372 0x30a41b0473b839e))))) (q (q (q (q (w 0x155430f86251c46 0x1cec0ac866f1dca 0x1f6a039c0730a66 0x320c299c1ad0346) (w 0x1cee0d187328cdf 0x202a3a2c37d0cdd 0x13b23a6c8ab0346 0x68c40a49678a16)) (q (w 0x1cec4174b55916a 0x30040d18e808e77 0x3a5412f80730e8a 0x24cc68f884a80e7) (w 0x9441b582ed14e6 0x187c6df47459c3e 0x1d8c03a8c299256 0x84474a87451c3e))) (q (q (w 0x210c70f421180e6 0x24ba039c0730422 0x24e45fc864f0816 0x21ba108c00f0c3e) (w 0xabc15187b70682 0x238c21f89c3052a 0x13bc27a850b0ff2 0x38c4326840b127a)) (q (w 0x84645e8211114a 0x208c33b8b9916ad 0x238c04c83c508b2 0x1bac3798a11137e) (w 0x25642bd839d03f2 0x21bc12e82a31936 0x23d449388cf109a 0xdac11e8777018e)))) (q (q (q (w 0x193c30f893883f3 0x9b40fc8075125e 0x8443bb82eb06d6 0x1cc49a825f117a) (w 0x1164509882283f3 0x13cc27a83ff11c6 0x7e4749847309da 0x24d447a82110eee)) (q (w 0x189412f8073124e 0x8460ac877683f3 0x1cc0ac815b0eed 0x187c74941f983f2) (w 0x20720fcc07303f2 0x22f40fc87458346 0x2382039c25f00e6 0x28468741f9878a))) (q (q (w 0x21be02680be9087 0xdaa4e1c30719ad 0x2d5e03a8253039a 0x2492641c119063d) (w 0x1f741de41f983f2 0xcf615d833c8fbb 0x335e672826d1501 0x347e15d82010519)) (q (w 0x2fe26dfc59f17c1 0x37b603a8b570816 0x2b665ab825315b1 0x21be3da886f0fa9) (w 0x2b5414a8cd30171 0x32345eb4e7b89ea 0x8bc18f4e818ed2 0x78c1de8b8f1626))))))) (q (q (q (q (q (q (w 0x270c13685871962 0xbac072846d06d6 0x13b42778bb503fa 0x29cc7148731114e) (w 0x19245d487d49627 0x4642528e6d188e 0x5ec1c84cb181f6 0xdac13680ed1386)) (q (w 0x372c73640ed85d6 0x1cd435589ed1962 0x327c08c85190e82 0x18940fe80ed0232) (w 0x8744538e291a16 0x97c0398b1309ea 0x335432481f881db 0x372c47b41198942))) (q (q (w 0x13044b7811883f3 0x3b422d862503f2 0x2b640398b1309ea 0x3b653988a71c52) (w 0x11443da864f0f61 0x2b5414a82a10b92 0x13d46ef856f0cce 0xbac0fe41199b8a)) (q (w 0x189471241fd8aca 0x7f408c85c98982 0x8746e28943077a 0x309c6238c5e8233) (w 0x146473d87351156 0xa5464d496f89ea 0x23ac469809f0172 0x25bc2608c45195e)))) (q (q (q (w 0x2a043128d0b1592 0x13cc28183ff0232 0x29cc12f84ed083e 0x46610e807301da) (w 0x25be492864f1241 0x151442088c90aad 0xa5c13f886f0c9e 0xcec1ce8433052a)) (q (w 0x1bd44e2898b066e 0x10dc396872916be 0x294c25084350882 0x389423a83c508ee) (w 0x13bc1ff862508b6 0x25bc2e48db51286 0x1adc038806b1bbe 0x46410e825f03fa))) (q (q (w 0x3a0407689e509de 0x9fe08c80ed00e6 0x3b40fe86b71de1 0x26c408c827f09c6) (w 0x1cc08c827f09c6 0x388a08cc0ed14e6 0x29cc039811919ae 0xcf46ef411981da)) (q (w 0x39ec2778b63081a 0x37144a18e250982 0x3b4312825f1c46 0x13b20fec0730232) (w 0x1646008e7b1d02 0x46431281fd1bda 0x3b6039825f01da 0x4662b78ad307f9))))) (q (q (q (q (w 0x7f666a864d19e5 0x1f92076c61f01d9 0x3a1213fc8bf09fe 0x29cc0768a7702b2) (w 0x72a2e4c8a71c52 0x1df24e1ca8114ee 0x56c4e187470c9e 0x172453980ed02b2)) (q (w 0x294e71189c380e6 0x72c64681510719 0x29dc2c58be109ce 0x294c2cd8a8119ae) (w 0x97c53985c91386 0x3b630f80ed00e6 0x27c2e4c64d11c9 0x26d24e1cc971c82))) (q (q (w 0x294e45d83590c92 0x68c40d837d1dbd 0x22ea529c66f14a6 0x294c53bc88f0ca2) (w 0x27e2564c25f01da 0x3b45298ac90346 0x22ca076c61f04be 0x1e52529c8130346)) (q (w 0x28ec6f780c1009e 0xb04421807f0142 0x20646bd87bc8f2b 0xa4c11782f49087) (w 0x79c72442f58522 0xbac2b24a3b8a6a 0x3c0ad8bf89593 0xee4210850e95b3)))) (q (q (q (w 0x14dc29c85c09627 0xc7618e836a8a6f 0x275a5f0c3ef07a5 0x2a6a5fcc99b0546) (w 0x27dc1444c0188e2 0x2afc20584ea98bf 0x22e215808a995f 0x2692215c57507f9)) (q (w 0x17bc4ed4cb183ee 0x221c658892299e7 0x73c0ed8a2c9963 0x30c139808683b7) (w 0x32c44354273817a 0x4f418480f890d7 0xd9c2c64a2d826e 0x1ec03e89d29963))) (q (q (w 0x299c43a407b82d2 0x22d469e887480fb 0x1ee20b4c807184e 0x66440749d38122) (w 0x23520ccc1af0f9a 0x68c45b41af8e9a 0x6cc3d4474d91fe 0x205a0d9c8d51156)) (q (w 0x4044a74a678e9a 0x316428d494f9aaa 0x377e220809318b3 0x37b622089cd1309) (w 0x7ce19881f3062d 0x37be0ce810112f9 0x39265e5837f10a5 0x334a736c34f1dad)))))) (q (q (q (q (q (w 0x35343f64e7b852a 0xa426a6c66f115e 0x278c0c34e818582 0x3c408d81369d0b) (w 0x3b4e2cd8b8e9d2b 0xe3276bc3370ce1 0x2ccc40a4ee183c2 0x383670688aa9dc7)) (q (w 0x283a772c2c918d9 0x11045a24eeb83ee 0xb1c1668c34968b 0x3bbe1aa813e9ddb) (w 0x221a5a2c1a11689 0x368a778c92303ee 0x15f464049e393c6 0x3bce08089e28afb))) (q (q (w 0x2402706ce0d11a9 0x241277ac7f5035a 0x99c43e47458e8a 0x3bde051803c84cf) (w 0x170277cc1f71de5 0x25346a94efb8ada 0x2abe55788e29dfb 0xc6c0e680310525)) (q (w 0xc468d41cd85d6 0x3c061178c2e9dff 0x200a781c28f0439 0x291a045cb7d0116) (w 0x27c50e4b7d83ee 0x3c1e4f484a69e0b 0xff2784c3c5094d 0x220a785c0350052)))) (q (q (q (w 0x3c364768815183e 0x356a787c0330425 0x2f3c1474f1183ee 0x34f44764bcf851a) (w 0x62a69ec80d10f6 0x10fc4814f138122 0x24415789b29e2b 0x132c26787029e2f)) (q (w 0x133e14a8c6c8997 0x51c0d4894d0311 0x3c6604f88e08353 0x206a78dc1bd0175) (w 0x10fc4704f1d9e32 0x3c8604f84309e3f 0x114a058c44d0161 0x285c6104f23883a))) (q (q (w 0x3c9e72f851c9e4b 0x622794c2af0f69 0x11644704f2b828e 0x9ac7804f2d89fe) (w 0x3cbe0d1881a9e03 0x368a056c0ad0315 0x3245244e5d9cba 0x18433b4485890a)) (q (w 0xa1c14280cd004a 0x1a844b68da30312 0x88c2af4a49813e 0x3cc637a839c8abf) (w 0x3f409580c9030d 0x3f630a89248193 0xdfc0b88aa7185d 0xd246174aa78706))))) (q (q (q (q (w 0xac5534f33869e 0x3840aa87470062 0x2a9e3fb87b51176 0x2d1c1f98bc109c1) (w 0xac08f80c3027e 0x1ad43a34bc1922e 0x5e40be8bc10d6b 0x204799808300fe)) (q (w 0x3cd61648de89783 0x2f063fb80811782 0xdfc61782c91bb9 0x2f063fb8bc10706) (w 0x37760bf8947027d 0x36c50d8d190e8d 0xc448b80c51bba 0x19c0be86b481b7))) (q (q (w 0xdfc617804d01b6 0xe0c79a8f330062 0x1ed43fb8aa71782 0x6740d081970faa) (w 0x3cbc45d818f1036 0xfcc4c7882081b7 0xb24026813d018a 0x245c07b80f5185e)) (q (w 0x37a235ac3831e66 0x1ad4410c135009a 0x208235ac3831e66 0xe0c79986b502f2) (w 0x6840cb87b50fee 0x3cbc45d818f1036 0x3ccc41046b581b6 0x251c062482182de)))) (q (q (q (w 0xe0c4104aa7826e 0x2f066fa8c2e9043 0x65c3da88210fed 0x3cbc45d818f0342) (w 0x36e40d86b501b6 0x36c3ea819d1035 0x1ad664988a681b7 0x2222410c0db1205)) (q (w 0x3c66e4de9865a 0x5fc09880c499bb 0x40452f41318106 0x3cbe4108ae51beb) (w 0xf4411820d1249 0x1f544b5804111e6 0xefc3558a111e5e 0x2bfc3a0873501f6))) (q (q (w 0x22410e851d160a 0x240c6058e7d087e 0x24cc47089ef0f6a 0x388c3a3881b0ed2) (w 0x324c0a883ff0282 0x208448b8a8f12ce 0x124c1dc83b70972 0x303a797c4890d6a)) (q (w 0x249431188891692 0x1cd41e286ab13da 0x10fc28e8aff0e82 0x101c4708a351266) (w 0x12e441089171c46 0x23cc40d837d07fe 0x39f44994b499206 0xdac12985c110da)))))))) (q (q (q (q (q (q (q (w 0x161c1b54f3587fe 0xef447083f71e6a 0x11d4274840701d6 0x2d2435a88a71c52) (w 0x206c25c88211206 0x2d267978917131e 0x374a79ac6ab0315 0x12a42764f378676)) (q (w 0x37d441081870282 0x206c410833b1ba6 0x25ac3ea8939093a 0x2d2448b8b810842) (w 0x3cee1c388ba9e73 0x101c7114f399e72 0x245c79c84d506fa 0x12a435a4f399692))) (q (q (w 0xe725a4cb491e72 0x6243508f398dd6 0x3cfe151809f1e7b 0x2d2427584a90a1d) (w 0xdf47114b499e5e 0x2d2463c8e291e5f 0x188466083d29693 0xef423388a717be)) (q (w 0x182c3344f41922e 0xa4c15c8587185e 0x27c3da886d0522 0x1ffc01a803b0122) (w 0xe2c0a8881b0e8e 0x5042758821077e 0x388c65788e117be 0xef423388a713fe)))) (q (q (q (w 0x27c4364caf922e 0x206c1ff89930ffe 0x50441084eb157e 0xffc6578f409e87) (w 0xd41df8f4309d6 0x26aa657c3d30076 0x24b42c7823d16ca 0x164c1ff88210afe)) (q (w 0x160c1af86fe96cb 0x1aac52482850312 0x16dc3b7876513ee 0x208442488cd16ca) (w 0x284c21846ff885e 0x1472509c43f0a3a 0x36c21f82a313aa 0x17f436b82e281b7))) (q (q (w 0x12e406d88e08bfb 0xee455f40db9206 0x36c49987690912 0x2e5a06dc4930922) (w 0x2822249c70307c6 0x272c6a446558caa 0xa944a446d78d4a 0x229c1ba87f69293)) (q (w 0x2d9649d865f09fe 0x9a45b2862f0bf5 0x1c0c42482f70cf2 0x17ee10f88cd122a) (w 0x2d963ac80eb09d9 0xdac1468c2f0402 0x2e5e0ab825306f2 0x344a7a0c377185d))))) (q (q (q (q (w 0x3b445e4d1385d6 0x26464c8842e9e87 0x63262cc44118b1 0x200440e4f459e0e) (w 0x3d261bb88389e8f 0x285c5984f4b86c2 0x13b41ff8141085a 0x346734f4d89d6)) (q (w 0xd346954ce78022 0x1dc56c4f4f86aa 0x2a345e2425d84ba 0xbf403e4a8d8bda) (w 0x16942cd8abe80fb 0x3c03b8c6095b3 0x10bc50b8984978b 0x3d46246876898c3))) (q (q (w 0x2f7c1ff81410e2d 0x97412d4f5389d6 0x129c5b5843284b7 0x1a9435389e7138a) (w 0x1ffa12eca190226 0x2f7c1ff8f558282 0x166c2314f5789d6 0x394c0cd88ae88c7)) (q (w 0x4f401b862a9eb3 0x13430b823b027e 0x15b430c82cd06aa 0x16ee2dd86468c57) (w 0x126a7adc08f0311 0x3d7618581dd08da 0x3d7e46c84631b69 0x146a56ccad90cd1)))) (q (q (q (w 0x34c44ac4f6189ea 0x224c0d9825310ba 0x300c3288295047e 0x238411e83b71da6) (w 0x23643098a811ebe 0x1864545859b1156 0x184c6da41b38c2a 0x25627b1c1b31ebf)) (q (w 0x34c415188ab1c1a 0xdf411e825310ba 0x237c45586190b1a 0x238432888931ec6) (w 0x277a7b2cf5f0c26 0x315a7b3c1010336 0x23541178235017e 0x16d421a85530c8e))) (q (q (w 0x1bc40448a330b6e 0x34c4151839d141e 0x282a11ac61911be 0x312c3238233045a) (w 0x9ec706823510ba 0xdf41bb8d2d176a 0x22ac7b186670cc6 0x184c47086511126)) (q (w 0x3d7c7b285a30b26 0x199c1b384ee846b 0x3d9411a858710bb 0x184c47086511126) (w 0x8d630a8a8b1ebe 0x264a4a7c19b129d 0xabc1ce4f65806a 0x15d611985749ed3)))))) (q (q (q (q (q (w 0x128a7b5ce011155 0x16da7b6c4c70206 0x27c0c64f6f855e 0x2946b6828c9ee3) (w 0xdac181800b001e 0x20340c4814106c2 0x22b41ce86eb0d42 0x31a41d34d6d8112)) (q (w 0x360a634c253057e 0x152c1464f738c3e 0x1a040c445bf8b7e 0x146c4734f75901a) (w 0x152c5b788389eef 0x94c6c0828d17aa 0x1f2c0d388e68a97 0xd820d3c7eb069e))) (q (q (w 0xdc40d34b6f86da 0x2dbc41c82c9074e 0x358c0c7836106de 0x1eac6be88e6834f) (w 0x4744dd41a7834e 0xc409b49bb808e 0x10406280c302da 0x2dbe1bc8dfe82db)) (q (w 0x37f26b1c1570045 0x374c0c540b38166 0x4fc09b832101f6 0x8c1b888ad034e) (w 0x37226bec089101a 0x217c11f88f11ae2 0xc8411780c511a6 0x4f403f80a100e2)))) (q (q (q (w 0x69c475812703b2 0x3dc0118371115a 0x239c0268d7d01e2 0xff46cf4d71836a) (w 0x4246f14d9f818a 0xa143508da30312 0x23c415189a112da 0x23d46cf8435047e)) (q (w 0x4f41aa822f046e 0xc401a885f11a6 0x3dc6b880170146 0x23ac46188371afa) (w 0x57c1ac887b034e 0x22b402688e7036a 0x224406802306e2 0x120c52487029343))) (q (q (w 0x27f41cf86370dd6 0x9140988b4711ea 0x10fc21b84f511e2 0x147428c84350876) (w 0x23a479887410f02 0x69c47588c3106e 0x22b40f088e7036a 0x12e46b1802306e2)) (q (w 0x4d407b84e08263 0x171a270c23707ee 0x138411d81330166 0x2e7a099c04d036a) (w 0xa8c478813306aa 0x217c4698131052a 0x23ac05180310066 0x8c1b888ad009a))))) (q (q (q (q (w 0x113c06241339ac6 0x3dc11f444f8106 0x1e02524c1b50166 0x138431c80fb1e6a) (w 0x27f452485c70aa6 0x23ac2278b4711ea 0xdc402681b5034e 0x12e40448d630046)) (q (w 0x3892270c80d1342 0x292630d8bd504a6 0xa8c76e837d11ed 0x15544768a4910be) (w 0x2d4c0d386370c72 0x20c5a388f513fa 0x22b447381a711d6 0x268425c802306e2))) (q (q (w 0x217a524c4e111e2 0x76437a80a11aa6 0x2cc4bb80f10e82 0x23c452480c5086a) (w 0x6d40d388eb09c2 0xdc4456804d11ce 0x4cc25c8d630046 0x234a059c80d1342)) (q (w 0xa5415c885f0262 0x2ce40689a10166 0x239c0d38d610a39 0xdc445681a713aa) (w 0x354a098c2950046 0x8ea099c8ad034e 0xfb4101803d025e 0x3c41de81d907ea)))) (q (q (q (w 0x2a5c09f44e181ee 0x23ac099821d09c2 0x25dc3a086f5034e 0x8c1b888ad086a) (w 0x2d1c4fe839a89c3 0x1d0437a84e11343 0x10d403f808312ee 0x23ac09880c30176)) (q (w 0x13447381b5034e 0x20340118371115a 0x23ac4d041318166 0x872270c8ad034e) (w 0x8a407d8da305ea 0x1aac270813f026e 0x3dc46987410dea 0x30c21a823f12ee))) (q (q (w 0x4c44788245089e 0x239c0da81a711d6 0xdc4456804d03c2 0x4c6059880d0046) (w 0xc5418b80210e5d 0x1a844ec818b030e 0xc8407d839b0dd6 0x230c41b813f026e)) (q (w 0x57c1ac887b034e 0xdc4456804d036a 0x4c425c880d0046 0xef41f6803c848b) (w 0x2ec03f808303b2 0x6d4097822f0452 0x4be07880f7009a 0x2ec11d80831595))))))) (q (q (q (q (q (q (w 0x1bac3508da285eb 0x217c09988d309c3 0x49c01b82f50572 0x23c4097813d01f6) (w 0x6d40d388eb047e 0x2034026802306e2 0x3dc09884b90166 0xff2097c24501e2)) (q (w 0x4f40ec83bd0072 0x8bc119807f0106 0x3c409780c3017a 0x4c425c824501ee) (w 0x1340da88eb0166 0x26ca01cc02316de 0x62c35086eb165e 0xdb41b788388167))) (q (q (w 0x4c632588ee825f 0x2fb2099c2050521 0x3c3c14642459526 0xcc10a42f5851e) (w 0x26861518f668e5f 0x4ba524cc1310bd 0x74c1714a938592 0x25b44ec8d6b0626)) (q (w 0x74e151899b0dd6 0x74a549ca93074d 0x74e33a86c10daa 0x34f40c481451461) (w 0x69c4618837101a 0xa8c50746c190f6 0x7dc0d388ad1597 0x234a597c85f10f6)))) (q (q (q (w 0xdcc47b84ff1bde 0x6ec40687eb0f96 0x2cbc54988e70372 0x292442f887b0046) (w 0x8941f5803e9527 0x1a2c22680b10d9e 0x239c15282870d9a 0x1b3433f86c10d0a)) (q (w 0x40408781f7050e 0x1eac1528a491a7a 0x69c29e885f1526 0x22b201fc80d10f6) (w 0xfc3f58371141e 0x1eac15281a70046 0x217c43d81f71526 0x186c6e5403f9492))) (q (q (w 0xfae01f822591da 0x8c1f5837311ed 0x13d422c88e687d7 0x3ac17946c1834e) (w 0x5045b28c9a9493 0x266c37586a10312 0x20340d3861513fa 0x217c1f588ad0546)) (q (w 0xfc476861b0046 0xfe406885f1aee 0x1d04549c6c111a5 0xa8c0d3803f1e62) (w 0xfe42f83eb115a 0x2c21f5c44d0a35 0x1a1447382790436 0x2fe403081011462))))) (q (q (q (q (w 0x1a047ba8d5d1292 0x21ec4618837101a 0x1bac4b686a10546 0x1bcc4df86f10d12) (w 0x217c01f83211336 0x234a058c7ab034e 0x184681870f1b9a 0x288c0c48285021e)) (q (w 0x1a8415188c3106e 0x28cc3758a1112da 0x266c37989bf0de2 0x1fac4738d77034e) (w 0x217c01f832110f6 0x2c60588039101a 0x2c40458da311a5 0x266c37586a1101a))) (q (q (w 0xfc190885f034e 0x2c41b988ac8163 0xd246c640b18046 0x203404589e28437) (w 0x7e213cc87b034e 0x21ec0fb88ed0c36 0xc5a342c0b110be 0x216431a4a318116)) (q (w 0x27644c587790a86 0x23b42aa8a310dbe 0x7e4324864b0c36 0xc8443d883711d2) (w 0xdbc10d80b111ee 0xe8c63688f5042e 0xfc1d08023025e 0x1554608896890b3)))) (q (q (q (w 0x186c14d859711da 0xc8442f81f910b2 0xdbc10d80b111ee 0x4bc1d18c6d11ea) (w 0xe8601f83a10046 0x21ec1d081f70449 0x89605888f710be 0x174067801f03a5)) (q (w 0x2fe41418313062e 0x192c4b689d90d0a 0xa8c4cd86eb0c92 0x2c447b8225115a) (w 0x20dc42f803f0642 0xd6443d81a71186 0x2d4c31a401f8046 0xab41548783007f))) (q (q (w 0x28cc2be854280bb 0xe7c37586f11296 0x184c47a855500ba 0x23bc47981a7019e) (w 0x362464040b191da 0x252c519805d0a86 0x297437586f10aaa 0x33c05882530736)) (q (w 0xd644768313062e 0x3dcc0d386dd034e 0x7c43d88f30c36 0x283202ec8ad0046) (w 0x1632058c5a1080e 0x89c7a541d39516 0x8c1298993051e 0x22461088e6844b)))))) (q (q (q (q (q (w 0x2a2c2c883ff044a 0x389412981d30b46 0x28444fe85cb003e 0x172c0fc88d30046) (w 0xab6741805c844b 0x25fc3b0864f127d 0xf9c58385b904d2 0x234c21f851d01b2)) (q (w 0x20dc47484f909fa 0xc8c19681a71186 0x1cd415686570eca 0x21ec195805d044a) (w 0x69c4738d6f115a 0x1fac02e82250e6a 0xe47b487aa81b3 0x1f2c11286eb01b2))) (q (q (w 0x22b443d81a70656 0x69c4d640d980ba 0x264a112c8ad01b2 0x203411381890112) (w 0x20e420c81411876 0x94c1bd837705ae 0x1a844ec8e250626 0x7c43d81a7044a)) (q (w 0x36402e85cb0046 0x17602e85cb03f2 0xdcc06cc64b11ed 0x174112c8ef0046) (w 0x10645028c3a855b 0xd641b985af0bce 0xdbc129827d0b62 0x8c02e801f055a)))) (q (q (q (w 0x16bc6838a728743 0xdbc1298373025e 0x165e0c4880c8afb 0x17415683a10af9) (w 0x176011801f0b62 0xd641298a050519 0x7b4011801f04fa 0x239a112c22500ba)) (q (w 0xe6a156c593160e 0xe8611288ad034e 0x234c36082ad0cd1 0x258451986350bde) (w 0x23dc1d086ef0de2 0x186c47685550c96 0x1d02156c57b1c4a 0x69c15683a196ba))) (q (q (w 0x345a156c225115a 0x17fc4db883106ca 0x193c1568a5c8afb 0x8942bd8e251b06) (w 0x6243ac877a855b 0x1bac350880d1ada 0x22b40d38613073a 0xa544c98089044a)) (q (w 0x7b40118253051a 0x7c15688ef00ba 0x1a16333858c8b5f 0xe6c37989bf1525) (w 0x89445685af13fa 0x5042cb46c1834e 0x69c6b687588b2f 0xa3414a8993044a))))) (q (q (q (q (w 0x1740f6802304a6 0x1dee00f82ad11de 0x10622cbc1a70b2d 0x2242cbc5970ef6) (w 0x1a8402e81ed1326 0x16bc4fe839b0dd6 0x89445682ad11de 0x1dee01181a7003e)) (q (w 0x164c32c866911ed 0x17742aa8c810c6a 0x1b043bd861b11da 0x7b4129828d052a) (w 0x1bbc4b088f500ba 0x27f41cd86f11466 0x22b415688ef0b5e 0x8c0d3801f044a))) (q (q (w 0x23b430d85968d83 0x1b042c685931902 0x1bac37886a11466 0x16bc47a89fd0736) (w 0x264c1468089052a 0x22b415688ef04a6 0x7c02e81ed044a 0x2a0200fc1a70046)) (q (w 0x884346405d84a6 0x8c02e8e248443 0xfa112c01f11e2 0x18a40d388ad13fa) (w 0x89611281f8855b 0x29cc2a5837703f1 0x23c401182250a46 0x2ddc4694225803e)))) (q (q (q (w 0xf9c2ae87570e0a 0x152e1ff86370c6a 0x17bc3b484f51eed 0x26fc47a89fd0a96) (w 0x1bcc30a8a1112c2 0x10d41ce86eb0dde 0x2c644d78295115a 0x20e410b85671b32)) (q (w 0x14f40d3837706f6 0x166c011858f14e6 0x152e00f88f10a46 0x170414a855312c9) (w 0x36e446945978b8a 0x22b40d382cd0f56 0x17067a480228b5f 0x217c2e085af1b31))) (q (q (w 0x29cc00f88f1044a 0x8c2a5824f047a 0x148e01183730a46 0x7e22a5c1411ee9) (w 0x91c37745238a46 0x16be0d3839c848f 0xe43e5832b1705 0x1a3643d84ff0fd6)) (q (w 0x1b063038a970b75 0x1d5e27f83710fd5 0x2f7a2a5c1a70a95 0x1eac11f8451091a) (w 0xdcc45683671b72 0x23ac0d380230ed2 0x8f400f88f110be 0x239c6ef87aa8ef7))))))))) (q (q (q (q (q (q (q (q (w 0x1dec27a8503047e 0x166c2c583ff11a6 0x69c71281f91502 0x217c00f88f111d6) (w 0x1702112c523044a 0x1544d7824f0466 0x7c47881f91502 0x389411280230a46)) (q (w 0x8961b9802283f3 0x6240c5810f1a05 0x373c40680910a47 0x8fc28d88d30f56) (w 0x15bc2e388e7086a 0x149c59b83bd07ae 0x23a43b48b250c36 0x23ac43d88c3106e))) (q (q (w 0xddc6c0837d0fd6 0x1bcc4df86eb0d42 0x7e430989fd0736 0x69c011801f11e2) (w 0x3dda2e0c225115a 0x13d433385c5086a 0xe6c37989bf0b82 0x7e40d3861313fa)) (q (w 0xddc6c08225115a 0x170600f88f10046 0x27f42e182470735 0x17bc2ff866311ea) (w 0xddc41c8d810b82 0x7c47881a70046 0x91e11288ad03f2 0xa8428d8a4f1c8d)))) (q (q (q (w 0x1eac4738093161e 0x258434489bf11a6 0x1bcc21a823f1422 0x165c37586ef0de2) (w 0xdf4331839b0fd6 0x23ac0d388c311d2 0x180c47a89fd0bde 0x7c478887b0bfe)) (q (w 0x894456802303f2 0x165e10b824710be 0x146c30d84350bc5 0x69c27a866711ce) (w 0x4ea2e0c62911d6 0x10d402985c7045e 0x146428d87cb0972 0x178e2b781a71752))) (q (q (w 0x1eac04982a11915 0x8bc2e3823f11a6 0x12e464f80530276 0x1a1c5ec8637149e) (w 0x13f427c8dcf0e02 0x230c47488e70bc6 0x2584508821711d6 0x26fc37886890dde)) (q (w 0xe6c37586290de6 0x33c2b783d7034e 0xc5c1de80f901f6 0x149c0fb8b37134a) (w 0x21ec30d8d7911da 0x7e400f88f111d6 0x1bac4ec87eb0046 0x89445681a70736))))) (q (q (q (q (w 0x217c2e08769164a 0xe6c37989bf06fa 0x8c00f88f103f2 0x297411288ad034e) (w 0x165c6c181f90b96 0x91c11281f91072 0x8c1bd802306ee 0x1cc439585ec844b)) (q (w 0x150c47782d70a42 0x27644a5864b0626 0x23b41cd81f70dd6 0x15b42b3856f13fa) (w 0x7e4475887b034e 0x7c478822511ee 0x1b4a123c8ad0aa6 0x33c17181eb0e86))) (q (q (w 0x7dc18983170a86 0x17061368c1a8b2f 0x150c17b85211072 0x186c47681f70b2e) (w 0x252c4ec85530b96 0xe6c375864b11de 0x22b447b8359034e 0x7e443d82471ee6)) (q (w 0x8c00f88f1044a 0xffc0a084f2848f 0x11ac4698ddf1bda 0x23ac0d3859d077a) (w 0x33422cec7ab11ce 0x2adc33f85430a46 0x8f414486c90d9a 0x239c34084ff0b3a)))) (q (q (q (w 0xccc3e5880d1c7e 0x172c0d388c3106e 0x154c11288f703f2 0x8dc2b688f50ade) (w 0x23c42b388ed03ee 0x178e477887b003e 0x13fc4fb8dd70b39 0x7ac2a188e70eaa)) (q (w 0x230c41b85230e96 0x23dc0fc85cb034e 0x7dc2b78553044a 0x7c478856711da) (w 0x1a0440688ef10f6 0x18d42fc85968adf 0x165e4b089cb156e 0x6ec4738c9f1831))) (q (q (w 0x1a9439c856f034e 0xd6443d85e30b2e 0x89447b81f90b96 0xe9c2b688f50aa6) (w 0x23b41658023046e 0x15be00f88f10ace 0x4bc1b887eb0c96 0x8c11288f7048e)) (q (w 0x2f3c1298130848f 0xd64502812f0ace 0x7c478822511ee 0x16760118247043a) (w 0x1ea2f1c22501b1 0xf5c2ac85f70cb6 0x184c52e8579055a 0x14840a0894b0d3a)))))) (q (q (q (q (q (w 0x163420c86eb0dda 0x2f9c1ce87ab05ee 0xa541608d810b7a 0x20dc47488ed05ea) (w 0x172c43d81a71186 0x23c411288f703f2 0x16744568553003e 0x8742f188ef04a6)) (q (w 0x8c5b787eb048e 0xa3203dc1f90c36 0x94c03d82bb045a 0x91c10e85e311de) (w 0x1ee00f88f10046 0x159c47a812f0559 0x23c401188ed0ac6 0x1ec2f78553003e))) (q (q (w 0xe6c2cb86ee848f 0x21ec0d388ad13fa 0x23dc0fc85cb06b2 0xab647a8023044a) (w 0xab41b8856f0fd5 0x8c30883b70af2 0x1ec1868553044a 0x45a156c2470a7a)) (q (w 0xef41388a37083a 0x15b42b586011072 0x23c447588ef055a 0x1ec18681f9003e) (w 0x123427641178bc6 0x20e42b686110a56 0x36045e7824b06ce 0x23c41128117043a)))) (q (q (q (w 0x1ec1868023003e 0x341203dc2470a7a 0x369c4064117880e 0x23bc20c8141034e) (w 0xe7437580d90d42 0xba414a8225034e 0x1eac0fc80231b02 0x23c415f88ad0582)) (q (w 0xb2c09740d9803e 0x4be011801f11e2 0x25b46ba8d9d03f1 0xa5443d85af0dd6) (w 0x4bc45680d910be 0x4be3408a0e81b3 0x1b244e589a514b9 0x172c60981f7050e))) (q (q (w 0x91e16b887b03f2 0x1bac39a868d0a35 0xab611288f7034e 0x62c1448c2b085d) (w 0x1a844b68a110312 0x2034473864b055a 0x234c60985c7086a 0x91c14b82a10f56)) (q (w 0xd640d388c3106e 0x23dc00f88f10046 0x7dc06c807b044a 0x38fc045424790f6) (w 0xc4c18c8321055b 0x156600f88f110f6 0x69c2b1c7570a35 0x26fc2e388e7086a))))) (q (q (q (q (w 0x89447b85590dc2 0x1ec011801f11e2 0x4c447b456f81b2 0x19414c8b948263) (w 0x24c74582870512 0x1e4432f82ff11a6 0x146c39a87371422 0xc4c1b887eb09fe)) (q (w 0x20dc47489f70dc6 0x15ec3d58359034e 0x158a17fc1f7086a 0x20e410b82ff0e82) (w 0x170c2c981310b3e 0x15bc47385c7086a 0x69c16b8247115a 0x7c478822511ee))) (q (q (w 0x7dc06c807b0046 0xa84097413190f6 0x4be0fb81a70152 0x234c3e5832b04f1) (w 0x22b409787ab0072 0x146c27f87eb06e2 0x69c3a085c7086a 0x7c478822511ee)) (q (w 0x7dc06c807b0046 0x3dcc1cd403990f6 0x1bd40fc81a7115a 0x368c406412f8072) (w 0x23c2123c1a70622 0x86a156c01f055a 0xc5c156827906de 0x7dc2ac88d3048e)))) (q (q (q (w 0xa2210dc02310f6 0x152c1b5823d1abe 0x1b8c097821b0f56 0x8c01c89f70d56) (w 0x10ba01cc87b03ee 0xe4473412f87fe 0xe2098c1310073 0x8c0fc813105d2)) (q (w 0xe60fc85cb148a 0x31a41b5814f0721 0x2d40f089a31372 0x186c1a082f50406) (w 0x170c2cf85c711d6 0x310c129828f051a 0x3640fc822500f6 0xe442f801f11e2))) (q (q (w 0x337405241318046 0x179c53f421b851e 0x4c410d84191346 0x94c146828f0066) (w 0x7e4112807b1886 0x217c06c801f11e2 0x1c0a00fc0230072 0x3182011c4bb097e)) (q (w 0x173c5ce40398122 0x1ee39184a108fa 0x36621e84390e05 0x1c3a098c59b16e1) (w 0xec422f8ba11736 0x28444f68df70942 0xf1428e87350ca6 0xa9c1558ed683f3))))))) (q (q (q (q (q (q (w 0x282210dc39d0736 0x1d8a112c4470896 0xdec705424782b6 0x39e213cc20106ee) (w 0xa4a13cc2790c3e 0x9c470542a79b36 0xaae183828d1896 0x212a156c61904bd)) (q (w 0x24ca17fc9331416 0x2cd461143119096 0x1bac3278a111256 0x22440c819f073a) (w 0xae43d983630526 0x29cc49982ff052a 0x9d42c6831085ff 0xbfc705824b051a))) (q (q (w 0x188c539862511e2 0x22e417282790c3e 0xaac18f4275855a 0x30a213ac27904ea) (w 0x9d613a827984a6 0x1d8a155c4c71439 0x9d41498eff00da 0xbfc104824685ff)) (q (w 0x91e13a8d1306d6 0x22e440c819f1365 0x28414a8c330f66 0xa4c14681cd0112) (w 0x244c12382e50636 0x73613a8d1301f6 0x732123c1a31201 0xcb444741cd84f2)))) (q (q (q (w 0x6543fc4275914a 0x208450c4279917a 0x13b217fc8891036 0xc4630985df0a56) (w 0x225a18dcd8f120d 0xad410e43418ca6 0x77c2d38a2a8873 0xa0e1518282887b)) (q (w 0x1192225c2bb17a9 0x117e25284a708f2 0x2caa098c50b0261 0x31ec617454b8cfa) (w 0x29841af8f3c8ab3 0x19c0434563813e 0x62450b86fe8adf 0x15e6410809f087e))) (q (q (w 0x167638480570809 0x1c0a2cfc2a30ac5 0x25dc23f841b07ce 0x10fc28d85b70b72) (w 0x27408486771206 0x26fc0c48187012e 0x1bc437986a11466 0x2334424839d0dd6)) (q (w 0x16da2d7c821122a 0x1adc62e45df9322 0x4da2f1c00f02b2 0x17fe08f804902de) (w 0x2972300c49d1be9 0x3c7c4108b0509a2 0xef42ff87d50c02 0x168448b849d08ce))))) (q (q (q (q (w 0x240c0a0859b1266 0x105c6d546019692 0x1cd435a8add0cae 0x2b7c1ec86a108b6) (w 0x2454466878715ca 0x184641084c302be 0x245c1de8adb1e5d 0x14041e088e08cfb)) (q (w 0x233432b867d08ee 0x23cc410815f122a 0x94c6874681882e 0x10fc6d1893310da) (w 0x38a445388e11cbe 0x62c56e80890d02 0x1cb44f686ab0e6a 0x504276845b0946))) (q (q (w 0x245c08185090c22 0x184647984c31042 0xdd40188bef185d 0x1f540da8041026e) (w 0x24cc40d83790c22 0x2d2421a8e5f087e 0x11b4663848f11c2 0x38a44348407077a)) (q (w 0x245c28488a71926 0x138443646119276 0xc8445d8d110736 0x4fc1b880fb1716) (w 0x13860da8041026e 0x12fc43685fb172d 0xe744bb82950542 0x1bd43c887350736)))) (q (q (q (w 0x22ec38d87131422 0x2d140db842f09f6 0x13843da80850122 0x13864538e291276) (w 0x32ac0818aed0945 0x116c27085fb8faa 0x23cc41086111036 0x23841ff8b491c5e)) (q (w 0x11b4663848f08ee 0x38a44348407077a 0x245c28488a71926 0x19f4270c9031276) (w 0xabc04885de8c23 0x167c4368c710f6a 0xe2445188bb1d9a 0xe2c2c98587070e))) (q (q (w 0xffc410866906fa 0x167e47087691266 0x1da449988e1087e 0x11b43a38f2f091a) (w 0x245c286890310d2 0x19f42058f2e8cfb 0x245c270861110d2 0x245c28684ec89c3)) (q (w 0x152e2a58d528c23 0x138630884e11035 0x2b82308c50b1a09 0x222447980590226) (w 0x29cc33ec6150c46 0x163c0b586010b22 0x50440d88211c46 0x116c074874709de)))))) (q (q (q (q (q (w 0x19f2340c50b09d6 0x1f5233ec1411042 0x189c02c89bb15be 0x11c777468791e6) (w 0x1864444894f0faa 0x5ac13788bb0d0e 0x245c33483870712 0x1a040a08b491042)) (q (w 0x2a9433e8475091e 0x206c3a384eb08b6 0x19f628584ef01d2 0x1802340c0490275) (w 0x206c539858b02d6 0x19f4074874709de 0x1884711850b09d6 0x253c79d46018cfa))) (q (q (w 0x12dc1e78cae8cfb 0x297c33e87d5023e 0x504274881b0c42 0x19f624e850b1692) (w 0xa3c14a878f1859 0x206c048809f10da 0x1d94508842f0112 0x24cc78a8c050b66)) (q (w 0x2dc409885930b0e 0x142c41086210c2e 0x119c71188e107fe 0x2384203867d12ce) (w 0x259a33ece230c02 0x19f43a3815108e2 0x147430c80588cfb 0x2844355873505fe)))) (q (q (q (w 0x23cc410842f0e36 0x6d464346879206 0x208448185fb0d13 0x1ed404886868bf7) (w 0x23842858b490bf6 0x37c072845b11e6 0x259c27083b708ea 0x18041ff867d1036)) (q (w 0x24cc58b81308bf7 0x17ec098c4351e2a 0x388c47084e1076e 0xedc09844e18cfa) (w 0x22241e28f4c8263 0x208430a8619124a 0x249410588888bf7 0x161c1e281130526))) (q (q (w 0x1645b88aff160a 0x27c43689030bf6 0x208409887170112 0x388c47083ff0a16) (w 0x3b32098c3b711e6 0x182c3da886d1aae 0x167c01c8089013e 0x23841ff88211ea6)) (q (w 0x142c48b83bd0716 0x3b3201cce23080e 0x323402a8e5f059a 0x10d478a89331206) (w 0x1d1c098838b0072 0x5040a884e91036 0x1804470867d09c2 0x15201cc50b1c46))))) (q (q (q (q (w 0x10fc4508c8d1dda 0x10d42858e231d6e 0x3a942208eb68263 0x14a428741318262) (w 0x13861dc840715fa 0x114a098c1311125 0x388c28584e10ed2 0x10c6f88f528b3f)) (q (w 0x114c22a81a31dda 0x26d40b581711d6e 0x273c44981310cae 0x167c24684ed13f2) (w 0x226c71184e1077a 0x182c76681e10a16 0x13841de838b0b3e 0x114e711850b1136))) (q (q (w 0x167e02a8233135d 0x3a9c734833b12e9 0x5ac4fc813f0346 0x181c24c84ed1d26) (w 0x26d428585ef091a 0x2acc118822f0cae 0x3a9c0c78e048933 0x1dbc37a8d67073a)) (q (w 0x191c2c98e930b6e 0x142c75b84990cd2 0x167c4508657136a 0x8c411782951c46) (w 0x25da24ccab30466 0x27e43b68eb7137e 0x12e456885930b6e 0x195c4da82950932)))) (q (q (q (w 0x388c559859f1142 0x68c79f821c8933 0x27e42c38eb716b2 0x12240a08151151e) (w 0x26d44498ad11786 0x2acc2cf88a10cae 0xef409884530932 0x142c44d8e2309c2)) (q (w 0x3a9469187848bf7 0xa4401480a3026e 0x3cfc10e820318e6 0x27e424d81a308ce) (w 0x26d40a089cf02de 0x22415185de8937 0x10c63880c3043a 0xffc2c380851056))) (q (q (w 0x259c277848f08da 0x142c2c986630936 0x167c4508657136a 0xe43288e231566) (w 0x2240608ea4891f 0x27e40d18f5313de 0x2a3c0a0817107fe 0x123c334848d09da)) (q (w 0x228432b89b51126 0x4c424c8ab30b3e 0x226c71184e1077a 0x194422985fb1d6e) (w 0x872247c50b0072 0x164c2c3854b1a5e 0x123423686691056 0x63c0b5896709de)))))))) (q (q (q (q (q (w 0x228424c8eb7091e 0x195c4da8ab30b3e 0x142c44d84e1077a 0x114c71188930262) (w 0x872098c0390ca2 0x2a8c45044538526 0x224c7208f3f0e2e 0x126609b8ea6891f)) (q (w 0x4fc439894f1d4d 0x2dc431f863d0c32 0x5ac02589f90cd2 0xedc0a089cf02de) (w 0x195c4da850b0262 0x12e01c86511566 0x11d224dc94f10e5 0x17ee1db800b0c2e))) (q (q (w 0x21cc1f9894f0931 0x1c5c0448da902ea 0xae476988a1087e 0x39406f808515a6) (w 0x123c10e85fb03b2 0xedc1da8b710ae2 0x224c1ff89671566 0x68c711804b09de)) (q (w 0x26d428581311d6e 0x21601c86510cae 0x21ca0bacda90935 0x12664a7848f8c32) (w 0x3a9c0298b471b59 0x17ec0ec80e50932 0x226c042817316e2 0x26d409883b7076a)))) (q (q (q (w 0x12c4b38ab30cae 0x21601c86510a16 0x11d407280df0275 0x14c5a383550c2e) (w 0x62a0b9c3b7076a 0x2a5435082e11ad2 0x3554080832b0dd6 0x123c24cc19b0ca2)) (q (w 0x226c5b881731d4e 0xedc32888291122 0x359c4e089768937 0x17ee7498ea71cd2) (w 0x4c40af849b0109 0x259c5598657136a 0x1944285804b1126 0x17fa025c9f90072))) (q (q (w 0x157a042c3b512d6 0xe6c154832d0646 0x1bac4118b07073a 0x1a844498a33138a) (w 0x143c59883ff0d4e 0x26ec43980850a4a 0x5044e7816f02d6 0xf5c1db88291136)) (q (w 0x142c75b81a31566 0x2272042c657136a 0x154c2aa83bf0aa2 0x5ae21f8b5115fe) (w 0x31c42ba84571e15 0xf3c310828d007a 0x11c44158203023e 0x8740b584b900b2))))) (q (q (q (w 0x161474988930a96 0x13bc0b983ff0b0e 0x3adc0d1808512ce 0x195c4da8ab300a6) (w 0x164c098889b0a16 0x388c025859b1142 0x1402042c0390ca2 0x2ea42fd8a4d082e)) (q (w 0x194444888991cd2 0xcec1cd86ef12c2 0x3adc753819b1d26 0x5ae1eb815f0c2e) (w 0x36a4572849910e5 0x3904375821d0d42 0x22444d9839d0112 0x1944449819b1052))) (q (q (w 0x2246b481748553 0x123a0bac8291122 0x3cdc3758e931aaa 0x31c0ba818b0d42) (w 0xa8c10e8c6f03b2 0x3c5c75282a9052a 0x143c69b85871126 0x2acc0cd816b0a4a)) (q (w 0x142c32b815f136a 0x166c4508131076e 0xe43288e230096 0xe64fc80851d4e) (w 0x12e15189d508b1 0x21619581011445 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1522279351851835399),(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(15,14362787926),(17,123314123386405015691821122),(19,122406174417886809864421391),(28,1139543759115231370),(31,4464634540573453647904),(37,34155733486838174628306976),(42,1139543212648169648),(44,1117025762857664601),(46,9335137998015013806255),(57,9150666050926625734753),(58,8670811988390866796691),(61,15054083459546891345990),(62,1116998272919207993),(66,19647073926776208520060942),(69,117659959230487),(85,1085489020795486384),(86,14508844018487257410486286),(88,1139539912099848367),(89,67128042189047446319950871067619409934),(92,1139543212178514096),(100,708186330525489717430808944659),(104,465561775529117575319551556915063255744546),(106,34457485285851971472023562),(108,123314603015258981840576578),(109,76473487292155195501846575),(116,14765605011),(118,9150620989088540336225),(121,64383048328715367900954771),(126,136905438937190),(139,1058466872469971101),(140,4888595568657767060404891605606545),(151,1504313881341321230),(153,1040428282691264654),(166,188022327369750),(179,25942769225122153660684405521057138665577108447258),(180,569510453225519528251844984854),(182,4381515510643743258064598974210183),(185,75264561522079068555911321),(200,702614320642777113),(204,10201727009),(211,14362001441),(212,160950038533970314825782403086),(213,139104932995265),(215,12885540897),(217,9335174030111171674190),(228,91819019944070),(229,94018043199622),(230,1080966727188471920),(231,124804368777350),(233,136905037275306),(234,20771479608897131179524977966769889294),(235,122105197422654854925770786),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(245,194621209395299),(249,11437526317883373985814),(252,1271282688770091462077457424766480533688680471),(254,1135033562417520711),(255,10847144907794660253702),(263,1035927981531660455),(264,9150427318911669158008),(265,1035927981128999046),(266,1035927981531652230),(269,960738189015586725192555298833),(270,1425454),(272,2271889873848535090615370587144226),(274,117269494288329120636485649),(282,1139547609419481166),(284,1292568830874476569),(287,1085492868750647441),(289,2170465435547780508135207559380998),(290,6494042136799083610250),(291,1080925487582421023),(292,10994736881380184383498),(300,837765199746654346),(301,8929278091647650201771),(302,544719914337044784998907109390),(303,16644579511),(307,100059920646177),(311,1067478468093370536),(313,515044717463179285298995609736),(314,9150449853946866901047),(315,869296444452053046),(316,9150449837458353037343),(317,130302598029450),(319,9298023790046486437952),(321,11142342363015744405542),(339,599227663445343942683814674571),(341,36573216092080926179401742),(342,1581239),(353,7121262966551994310710),(361,8855301948225745174700),(364,9335137971074227364009),(367,11437499272096421175318),(369,11289920815357093109778),(376,837769598330101906),(377,1089971177462849682),(378,8486322025807343861928),(382,1116992773347090489),(383,10552627581334896435214),(384,1135024762164027481),(386,116560246309013),(392,16443662490),(397,16913350752),(398,842273747041992855),(414,1085468127255666827),(416,12483125344),(417,1117024663345430617),(419,13097638680886774136866),(421,138554572169328),(425,1121502421899804825),(432,14362820694),(459,9187577559522083152025),(460,2398328957552807952398),(464,194068164837408),(473,14794739153262386675778),(480,3579060206902842753046),(484,132506721067057),(485,12027736546106405347334),(486,12027736550504451858438),(501,12987016787981905428497),(514,1486246156249423882),(524,1058448728716075162),(527,14094540954),(532,513457640211603495),(533,5030631862445675805811126671048840),(540,132503030833198),(542,9335169526511208628397),(549,1085494515534741673),(551,72845344589573134576918664),(553,93469629595694),(555,16107839632),(556,12987016787981905813536),(559,103375628089502813068115986),(560,3579060207452397232153),(561,76473745654670720772096200),(562,1522279351851835410),(576,102266796220470),(578,16617236399593237087901235419493253126),(585,4549863866991713334727723922855662039916445762),(613,123314123386405014953541657),(615,1121502421430042673),(617,61056435924611024069853206),(618,1121521666105204940),(620,12953542686),(622,129207783759947),(623,111229846392136172734906443),(624,1139543762404081869),(635,123315045737123898500644930),(640,307039356319737415769300418588),(644,125359158263965),(646,1139536064882999453),(647,1089992070465749194),(649,1540347076943732806),(655,299616551934913576221182001177),(657,8296213649545309759541139105619982),(658,133055269781590),(659,15705358563),(660,1859799),(661,16645005533),(665,85768417058849),(667,16175112400),(677,34156139337725794375295008),(679,109413622153383),(683,2454431560583041301546289728946210),(684,41377130217061116285878842228112162930),(685,29319845686869884500394006),(686,13282160193960348811304),(688,2434166482744992868098160277864488),(689,23878683279857277890461727),(690,76473192009122789901680778),(695,918828892453724301),(697,1117024664621465800),(699,1080992019110232232),(700,329429887464653593156549102234581332123674),(702,626472924476872042156119253171),(714,12886081569),(715,573056277536748356194017755358364885770287),(716,307042076882487431396084695084),(718,1751976678219415627),(719,1139543212648169641),(724,1085497268072161425),(725,1080994218401956012),(726,623996742093032377854448730280),(727,4908625408567730591739047676469274),(733,626472924513770026206316077240),(735,72846377854976078946623658),(736,132506923581613),(740,16912072763),(742,13208395741161340067878),(745,93696068076206599713513494),(746,13208386727914704101446),(751,34156139261164601313984526),(753,128655411232915),(757,76171292834334577591214234),(766,307044495029234019142147137554),(774,1117027414004367540),(775,16443654365),(776,139101778436253),(789,616566985314505794458559389841),(790,1020120928945452853645913292880),(800,1053940729431351434),(802,76473745654662473696542925),(810,2515301073221988146218706173182010),(821,14351864145614343323654),(822,4464580488031405129753),(823,105563586043937),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1508763056686546982),(831,3514655),(832,65289410679054060817121415),(833,166580374143008),(834,1139539913509413034),(836,65289410557456870878118033),(837,3514641),(839,3350805),(840,1085495067035435153),(841,3449113),(842,3514649),(843,3547417),(844,163425615864559321056148537350),(845,282270278373146871828672757766),(846,3416349),(847,9150404801458388541468),(848,3383583),(852,1116998272918749241),(853,3547423),(854,14794739135668052885538),(855,1053900589001482255),(856,1783493629810917434),(857,1801508028320399418),(859,1053958323832209555),(860,129207784300683),(862,3350823),(863,3186987),(864,53174251897593344251060986437058437152),(865,129758144340138),(866,10551974489564368805902),(867,871585959133831136440144814112),(869,3481903),(871,34155991687194967395319822),(872,3186995),(875,10588822942266880737311),(876,1589801458478759958),(877,1116958680366063631),(878,170978420654112),(881,3547447),(882,8412557571358597644445),(883,13872496542762075086873),(884,80273610948675),(890,3547457),(891,3187043),(892,299616552525258930575983132742),(893,1819522426829881402),(894,14647165200672710262850),(895,3724553878042078718229620873445212446706098190),(896,14942313105852063088706),(897,15052993570294320398402),(898,3187015),(900,3187019),(902,3318091),(904,14765211723),(907,24181431311140196295327758),(908,3514703),(910,3187027),(912,1824020526885658642),(914,2515308503280075497729613917339700),(915,111229846392185101606518864),(919,1035927981531652239),(920,132506923581645),(921,80273610948638),(925,7084207325725359611937),(926,34156139369260889183739936),(927,3252579),(930,136347495440417),(931,1089951383434608754),(934,1053947873034772511),(935,2941263),(936,1400676665629884454),(940,133053122240658),(942,79172421288017),(943,111526358554691710335696904),(945,1080944184179867760),(948,1139544862318485724),(949,702641815480746012),(952,1292558934397468686),(954,279794095952431733781381193750),(955,1116972981198831736),(958,1053922586415644778),(964,1026919683100868776),(965,1053963272775221386),(966,1445717610041311280),(967,4169450593402942259232),(968,3416445),(969,14206428078128464511811598),(970,4888625268034374978970069171839115),(972,8855401009271242760281),(974,4464634531228745654297),(975,65288746528717261354746001),(983,810742502202146832),(991,1134975278972657679),(1006,626472622171585122908642083016),(1007,10551785325185745502233),(1023,23879015370781403396653070),(1024,1139547611097038878),(1040,16241279009),(1041,100949475365906288218857546),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1048,9335151511563212128460),(1050,80273610948686),(1052,963869287847886934),(1054,80273610948704),(1055,1292595222710714416),(1057,4868154675222150126325130835787806),(1059,1053937981860438159),(1063,596758433233301074223644999712),(1065,1135006073687965820),(1067,13556752411),(1070,1139541011410149547),(1072,12618009843415447429145),(1073,626472924366164552817562976456),(1074,9335174027361922941128),(1075,34156139337730741036646417),(1076,1026931779137937562),(1077,6288141257870824840332470433357874),(1079,4908858160339018662918310913572880),(1098,1117010367815032890),(1107,16913416378),(1157,1035926881885814886),(1167,1589797059895279630),(1183,13429788191944845393964),(1184,12322934001327489499206),(1185,133056612008000),(1186,133056611680280),(1187,125359158403281),(1188,11142342353119804121105),(1189,3383655),(1190,2629919),(1192,299601136580997818180438376462),(1193,1616818657659502606),(1194,1117019159009239136),(1195,1117019161626460249),(1196,2398292928205697630240),(1197,1950094376537817120),(1198,2941215),(1199,1292568830941724704),(1200,3449209),(1201,9335169526511544508630),(1203,139102315061402),(1205,1026940026482163865),(1206,3383599),(1207,133056612319334),(1208,36574286124867380446691360),(1209,299615645461932312132019552281),(1210,36574286124865180886564896),(1211,12986944725439260139551),(1212,13872496542763753201752),(1213,2892063),(1214,279803768724178316658479456278),(1215,123616834470152191827386402),(1216,29319661219450040407744537),(1217,36573843430029008950460454),(1218,10551893412126692425745),(1219,1080943081916342302),(1220,282280555201983913344918634514),(1221,3481959),(1222,3088695),(1223,1026940026280878283),(1225,1058448728514674830),(1226,11142297321521979711530),(1227,8929066404872709161106),(1228,71635164107590728847581198),(1229,11806425149669892284448),(1230,5350195369497797992497),(1231,1080963972637270070),(1232,34154552728566677006180377),(1233,1094477525801844870),(1234,11437526296992653131814),(1235,8892375605098747134086),(1236,1062978716488294539),(1237,14508844018487257410519054),(1238,226503757856800),(1239,1139543212648366288),(1240,1139543212648317130),(1241,2398292919958622093326),(1242,86319984803898),(1246,86319984803870),(1247,3514721),(1248,2892097),(1249,138550947733519),(1250,3481935),(1251,1085473625417785504),(1252,2744623),(1253,3449143),(1254,1292586425543950368),(1256,1134987379708313724),(1257,9297807599670978142223),(1259,1445681871819423758),(1260,3383607),(1261,4464634531777360625696),(1262,11843201539279130247199),(1263,19647073926779507122053142),(1264,2810167),(1265,195611453197918226425913270294),(1266,16980418780),(1267,3449175),(1268,2810143),(1269,26599578080260235488083990),(1270,3383639),(1271,34155069322960886986653713),(1272,2547999),(1273,106115020226720),(1274,1292563332980850710),(1275,3547439),(1276,16241868830),(1277,2810191),(1279,139103523545288),(1280,1117010367546597430),(1281,2892119),(1283,9298028306845622304814),(1284,14315123807345938333762),(1285,1058448728581857446),(1286,1062978718233223343),(1287,2398292928205429145614),(1288,3383631),(1289,34155733468823776454246414),(1290,2941271),(1291,2744607),(1292,10551929453568162258958),(1293,14832279698),(1294,26599578080260235488075790),(1295,9335137998013805895825),(1296,13208413754460270542886),(1297,19647110820264355939139598),(1298,8929278094948869767372),(1299,842269899086766219),(1300,14508844000472858901004302),(1301,9150670557827942449320),(1302,534854175943384603354314457224),(1303,1035930179346415643),(1305,3481969),(1306,9335137998015148269772),(1307,15772237997),(1308,11806208971939372072977),(1309,129207985717422),(1310,1035929631336022183),(1311,68916704763853643288092822),(1312,1026938926702100680),(1313,65289669010057027776749704),(1314,7651246166),(1315,16624574905800796888285198),(1316,1089987120515678387),(1317,2089335797133173826439968242941962),(1318,13872496542212319518776),(1319,13872496542762679066649),(1320,1135043453391888414),(1321,125906967076897),(1322,16710942806),(1323,9150639008432972570679),(1324,16711041110),(1325,136355750281302),(1326,8053997654),(1327,7651115062),(1328,2398292928205697581070),(1329,1139543212648267893),(1330,1135028616293875868),(1331,128655746220065),(1332,534854176828936409132123234440),(1333,11437508310082001494038),(1334,972895731106103367),(1335,8053768270),(1336,13208332681418425950255),(1337,16242229475),(1338,68915413320603656676008073),(1339,133053793386560),(1340,129207784259693),(1341,129207783759915),(1342,1085497266260017296),(1344,1139543212648317098),(1345,139102985822317),(1346,1058448728581857422),(1347,864757652734271518),(1348,16710811702),(1349,2040035),(1350,74962403921718345767469234),(1351,1139536064144818376),(1352,118211057508499),(1354,2398328961401299927062),(1356,128654538793098),(1357,120960373448851),(1358,139104060407989),(1359,11745468558),(1360,139096073543773),(1362,1103514963975757970),(1363,37887480728195765903539943364824760456),(1364,788222854663643278),(1365,1085497268072218825),(1366,1612416766616289350),(1367,1135043461780512846),(1368,128655745876027),(1370,133605092835482),(1371,3449191),(1372,8855301946026721869968),(1373,9298240006267967611082),(1374,130305752391818),(1375,128657626120396),(1376,13872496542762007986201),(1377,31435871654542306642878486),(1378,120960373383315),(1379,2028404386284037923462673126735878),(1380,626468388938756412872705859722),(1381,4169256920475211399182),(1382,1094477526070542490),(1383,100949475365906288218857486),(1386,3579082729848245190688),(1387,12987016787981636993041),(1388,1139544862318362834),(1389,139103993176218),(1391,26599578134303431016529945),(1392,26599578134303431016529942),(1393,55497419007051623021921723318199173186),(1395,16926990841650492131688462),(1396,26296202859679909463449626),(1397,34155733486843123370377230),(1399,29319698144468883111936022),(1400,128656552321195),(1401,1292586425275514912),(1402,29319698112917294823981070),(1403,132506722083019),(1404,10551803340134145040406),(1405,34156139369251542462447686),(1406,139103993348301),(1407,29319698112943136233275424),(1408,1292563883072307222),(1409,26599578134303431016497166),(1410,29319698112917294823981078),(1411,13577312604388730871887),(1412,26599578080272879938953242),(1413,133605428011155),(1414,8966176068551893532811),(1415,12987052816778052313120),(1416,869295894494970001),(1417,1090001416717254861),(1418,1117020815256895700),(1421,129206173646947),(1422,1094477525197996179),(1423,34156139369264188121284678),(1424,299615645646426784365235789894),(1425,3514711),(1426,1139544862318362829),(1427,29319845722928921377816598),(1428,1085481872358973600),(1430,34156139369260888311283782),(1432,10551929453568162258970),(1433,13208413754460270772294),(1435,1139544311555858619),(1436,4103505916690493054526937070523963172245274690),(1437,36574286156395326617550880),(1438,62476231120297846563851675032787419202),(1439,918845935957803149),(1440,1508759207657734176),(1441,29319845686895725909377038),(1442,3579082724901046706193),(1443,1121521666105114777),(1445,115462278439051),(1446,11437373169657520209951),(1447,139104530301141),(1448,34156139369260888915304480),(1450,1035933474257379361),(1451,71031291808897980798419078),(1452,792729753094414482),(1453,15704998003),(1454,238048629948448),(1455,188570606698528),(1456,12987052816778589241376),(1457,9335169527061703000269),(1459,14764564507),(1460,34155991763780352463994912),(1461,14764630091),(1462,34155991763778151360233489),(1464,9335169527061367455956),(1465,16241868878),(1466,13577348635934461657136),(1467,827042477460455760500823244872),(1468,16926990841650492131713038),(1469,931039717331005828323848421448),(1470,31131869222130632009891854),(1471,4868347821979087512670608763912222),(1472,9335169527061367455961),(1474,8892393618398818992328),(1475,9187568548474806501580),(1476,34155991763778153507848224),(1477,116009685147786),(1478,132506990485703),(1479,132506990485680),(1480,2908499),(1481,1085495067505336465),(1484,1504253408134668358),(1485,8296332496021207130562548075782162),(1488,100957481266335730660638790),(1489,12483190862),(1490,100059182391311),(1491,3579082729848245256224),(1492,544988887400325145),(1493,1445681871819456526),(1494,76473708765686721662312603),(1495,123615100291544634567647238),(1496,1094492920508293259),(1497,1441218405574549536),(1498,129207381745803),(1499,136351925076083),(1500,117269494144196338226946082),(1501,102816485294234),(1502,819754099772031030),(1503,792729753027223687),(1504,40212879281571180919325734689263722610),(1506,73147502307052189104947339),(1507,29319698112943136232964110),(1508,100059182276633),(1509,106114214731921),(1510,869294794916208694),(1511,8597218666330316988586),(1512,127243907148985244444270679),(1513,819717261098623030),(1514,1040428282691272873),(1515,136355885244596),(1516,1819518576525467666),(1517,13245271208861257801798),(1518,85771571437601),(1519,1139536064144801946),(1520,128108541304966),(1521,114912589840528),(1522,623992811276126011666770133146),(1524,98416425255046),(1525,8929066404873044705419),(1526,788210208669253766),(1528,8855274904080005603375),(1529,11031603344631304355874),(1530,1445686270402904102),(1531,1135039063265132714),(1532,34154552733070276633559054),(1533,1089992620221554834),(1534,1035927976296177703),(1535,9335147001364501561498),(1536,120960708993171),(1537,1121528814205796553),(1538,9150675058121249792105),(1539,9664061455),(1540,12322888959833724805134),(1541,34155733468823776722681870),(1542,215418191336774990135071858702),(1543,12617969311018801094687),(1544,117657945710681),(1546,102265051004955),(1547,1080966175620202523),(1548,12987070831177165439005),(1550,62871226962395530910769183),(1551,26296202859679909463449614),(1552,12322934001327489499150),(1553,100954161410866409458188302),(1554,864753256096997423),(1555,105557411618831),(1558,8929021365024385925136),(1559,1089970077414260850),(1560,8412584591307564245127),(1561,68915892971992665942253714),(1562,837768498281513018),(1563,8412526042313250930856),(1564,98967590600734),(1565,842269899086971035),(1566,102816283967635),(1567,864790096045736000),(1568,626455695217627941818929987648),(1569,1135039612953886896),(1570,864791740279365696),(1571,1035945574924869696),(1572,1094480267869478976),(1573,101716571013289),(1574,1508759207389298720),(1575,139104597278893),(1576,9335169526511208620205),(1577,1139539913509134509),(1578,1139539913509036205),(1579,131951059804241),(1580,29319845682389374684241934),(1581,1139543212648366256),(1582,128656954572938),(1583,1950084479993561102),(1585,819711762869313590),(1586,435806883542358030672054009992),(1587,1058470170803527855),(1588,72846451628422881728651424),(1589,29319845718421472788291606),(1592,788223404620783751),(1594,1085466478122491934),(1595,1085496717980590253),(1596,129207381500043),(1598,14295900304),(1599,1053944579802652841),(1600,13577348635934797389872),(1601,6789226075724599992467),(1602,1085466478122246174),(1604,26599578134329822517215302),(1606,1139543212648267957),(1607,16242262046),(1608,62871559003796005113151628),(1609,120960373448861),(1610,255041945181199821217651351566),(1611,16912957470),(1612,102264782872600),(1613,463043377573595008880301309966),(1614,163425616196627736531044589574),(1615,136353804386393),(1616,1117027411990945979),(1617,684613670324084766),(1618,15704260667),(1619,55616380669045303061651592),(1620,1053959970750283865),(1621,1089954680358510679),(1622,96768768655499),(1624,1062978719843836059),(1625,1085473625149415454),(1626,15503081502),(1627,128104850071694),(1628,10335526995),(1629,100059182276625),(1630,1134992876326101023),(1631,12987016787981637378080),(1632,102265051635847),(1633,963149692244623915106269544454),(1634,1134986279256858705),(1636,130305752514731),(1637,108202698242195238399959087),(1638,96768768458791),(1639,96768767614991),(1641,16175112368),(1642,1135033558256771143),(1643,9335137998015013798062),(1644,16242262141),(1645,126449676247070),(1647,131947905556510),(1648,9298276032309361516649),(1649,1139516820140916766),(1650,76473450479738993033724076),(1651,8412526041763293757582),(1652,8412584591307564245134),(1653,1116991675178483832),(1654,9298249001915302977622),(1655,1058442681200779430),(1656,8412584595155787833512),(1657,9039449580055466278944),(1658,1026940026146660506),(1659,66526426882078),(1660,124806650757288),(1661,8412557571359201657000),(1662,1026919682631073959),(1663,819684821075894287),(1664,13872496542763753201720),(1665,123615100178952994481725446),(1667,8671010152272834715817),(1668,102816284008587),(1669,129206710657163),(1670,108202661326189092844003375),(1671,1085463728873414798),(1672,8670811983992216232071),(1674,153824247165813226898073070772647151149090),(1676,120956614992011),(1677,824254950485901447),(1678,122407429003676895716900930),(1679,1085468127255675049),(1680,13208413754460270772262),(1682,138550948593688),(1683,1053941280395296874),(1684,1040437628540108969),(1685,1026919682631098536),(1686,98967590600782),(1687,792729753094529159),(1688,1035927975088218151),(1689,12987597757831394820128),(1690,98967590600800),(1692,8486367031562886520896),(1693,2744631),(1695,24181431311148993462222862),(1696,9150620988537844391975),(1697,1094476967924981783),(1698,12322780866295170981919),(1699,100949106358957323512569887),(1700,11437373169657520111647),(1701,10588822941716789379103),(1702,12886179873),(1703,931039112868091513011654033446),(1704,6442835983),(1705,1441214007527989280),(1707,788222853254332551),(1708,968367938397724810),(1709,23878056036510077672480790),(1710,2398328957001978265617),(1714,122408351372412926619615298),(1715,1441218407722131481),(1721,123617129618052973334986786),(1725,299615645461891771488432029721),(1727,12323339334091253866510),(1730,1058448728514478119),(1731,1292624905967648790),(1733,6899870507521614692486),(1736,1085495067035623600),(1737,138550679789622),(1738,3210026233041166532633),(1739,842269349196734606),(1740,9335137998015349260457),(1744,1085496717980688557),(1745,10551893420373096783894),(1746,86441406191725022686732313),(1751,75263602025642968384438417),(1752,8892357563211104788625),(1753,289712426013869455805281026054),(1754,16242262094),(1755,1089999760268206161),(1757,9150404794861318774800),(1758,15906463915),(1759,9150670557278186627245),(1760,129758144053387),(1761,9335137998015349203089),(1762,16242262245),(1763,11142698173774585741350),(1764,279803768724178326555694850080),(1767,123314123386407213708361757),(1768,31435871654537908059422734),(1769,157784281120800),(1770,9298249013467222294733),(1772,240186664156269352916145717279),(1773,37783396393906147640672288),(1774,37887237359087562859652910133361606792),(1775,29319845682389375690997777),(1776,102814740168782),(1778,15369371760),(1779,8928926761944420720733),(1780,8929043853335708835897),(1781,138554572750960),(1782,29319845682366284873023505),(1785,255042247670909137507758366745),(1787,68623707732133345900019043124610875426),(1788,138554573144176),(1789,8154420235271450837128),(1792,1116992768381034553),(1793,74960116241692341310070841),(1795,810742502202245148),(1796,139103925969064),(1797,1080962878159519856),(1798,105563585888289),(1799,1002755310541277317199544049670),(1800,11142698146836550860838),(1801,129207784398987),(1802,1080925486374445071),(1803,105565599457344),(1804,105565599539264),(1805,1026919682966642856),(1806,6862891410292029530143),(1807,131953879081072),(1808,1053944579467083944),(1809,16242262202),(1810,133056612188246),(1811,1053900590075338767),(1812,16913416426),(1813,15704997966),(1814,139103456207016),(1816,136355146842232),(1817,15704997918),(1818,16913350842),(1819,128658297012326),(1820,138548935098401),(1821,128655344189494),(1822,16913350686),(1823,1085473625417654417),(1824,102258474082319),(1825,1134975281120272399),(1826,10551974491763392094230),(1828,76169447853639547732762748),(1829,1135009372759752872),(1830,16913416251),(1831,10470162465),(1832,1058457524204880006),(1833,105563317608481),(1834,83569393803297),(1835,32154296149512646441001482581962825534671677554717),(1836,85772108308513),(1837,9335137998015349399721),(1838,279803768576604364068803043350),(1839,1089950282312065105),(1840,8855473044873370263623),(1841,133057014612080),(1842,138555110080632),(1843,1116976276981882958),(1844,9150422813660022513722),(1845,1135043455740772441),(1846,869290946692645017),(1847,131957100331120),(1848,1134992874514653262),(1849,9298122867041077305433),(1850,869295894964707473),(1851,1053957773539303562),(1852,138554707411056),(1853,16175112241),(1854,279803768576604378913216659487),(1855,12281905238),(1856,1085463728604979342),(1857,138552827338838),(1858,16926990787607296603275286),(1859,133051108532248),(1860,1058470170803527819),(1861,12322861933837510909966),(1862,869295894494912657),(1863,100949106403997718168084494),(1864,1135006073687965811),(1866,65289927079803932852248712),(1867,255044967790932805512935850016),(1868,8929278091646307811466),(1869,299615645461932316529529192465),(1870,8929188004810353401995),(1871,279805884750227058823260405774),(1872,102264246001680),(1873,12483190880),(1875,133053390454808),(1876,128655343943704),(1877,1116958685198475335),(1878,15680196381248863199246),(1879,16912375904),(1880,1134992876326101017),(1881,1116998823010697336),(1882,1089977225246474354),(1883,16241868896),(1884,100949475365900790123339790),(1885,188030850195478),(1886,8634040080387332194393),(1887,106114751733806),(1888,138555109081203),(1889,6789226075724599992455),(1890,133605428486346),(1891,9298240006267967332527),(1892,131953878524016),(1893,9150548929847785488473),(1894,1089973376486047912),(1895,126456320385126),(1896,133056343523430),(1897,1139543212648112304),(1898,1053908840372445271),(1900,15704997984),(1901,7084387477404552478753),(1903,16912375838),(1904,864793394580627612),(1905,108207346902780901425987614),(1906,1121502421430042769),(1907,864753257372328000),(1908,1139539913173713066),(1909,31132238179530654429216782),(1910,8892168412026620747834),(1912,8855473083357954695207),(1913,195611453197918226425913270297),(1914,1080949679992610849),(1915,59848285179029953738506375),(1916,255039526444008785631066185753),(1917,1121528814205796521),(1918,1292595219824762912),(1920,8929057396574412693618),(1921,96768432914478),(1922,217903743965704388027491803161),(1923,1292580927314640918),(1924,12618036865013211848726),(1926,569517102317698549896393785358),(1928,255039526407083772286255489046),(1929,10551893412126692392977),(1930,1089933789570408527),(1931,34155069282428490340286481),(1932,1089933785140813839),(1933,475422173577717847109814812808),(1934,133048557756431),(1935,1089933789570539601),(1936,12322785372643577421855),(1937,131955422748872),(1938,10588940058398791647246),(1939,106394400998800067811541024),(1940,8928872712701510950961),(1941,10551803340134145040398),(1942,871582932281193889507878109213),(1944,238048629882912),(1945,8929093428119875035250),(1948,226503757791264),(1950,2398292919958622126094),(1952,9335142475222738075762),(1953,74961887183172657987985472),(1954,26297162157915291007500302),(1955,1139543208419590174),(1959,9187505471138766872729),(1960,9335137998014611366099),(1961,42041460300844690331594608128813162510),(1962,46848790428935384109146126),(1963,42041460300844690331590099581383467022),(1964,864774693553692697),(1965,10551749296938616569873),(1966,73752592536779441508008070),(1967,16712024142),(1968,1585388571379499040),(1969,1139547611097202766),(1970,8670866033785418596487),(1972,1441214007527866385),(1973,1116998272918601785),(1974,12618117929806504124441),(1975,13577312604387119996945),(1976,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c798871b0dfd 0x89c4c941319042 0x3d020b5c253051e 0x146a0bac1e503c2) (w 0x3bf40c441e5937e 0xaa61518c9b0282 0x123e2e885d90f39 0x343224cc43f12e5)) (q (w 0x126e0fb809f12a6 0x28e22a8c32b062d 0x157e150808f13ae 0x15d63aa87811a9d) (w 0x28622c2c1bb0189 0x13ca2c3c1131e0e 0x23922fdc4ef14ca 0x251c05545ff9812))) (q (q (w 0x18060cf8f168157 0xa34305c2b50f11 0x3c1231fc2e51a3e 0x1f3a33ec3c5033a) (w 0x1a1e40a88fd033a 0x394c3e68f59101d 0x1ad674387d88d1b 0x22fa369c7991201)) (q (w 0x237a37fc9370546 0x285c6a24713984a 0x27c40a472b9b46 0x1d0e52988fa8e6f) (w 0x1d5662b875d1201 0x16521fac3f51e45 0x16323abc18f0176 0xafc669475d84a6)))) (q (q (q (w 0x227432689288ef7 0x130c08384a48f07 0x1e1e0ca88168f0b 0x2f5a3ccc3731175) (w 0x14ac5b18abf061a 0xaec617479d9c52 0x143c57b8a248f57 0x185c31d86070c1e)) (q (w 0x217231dce290f3a 0x8a46258cad157a 0x2b6451284890b76 0x171c59286690c2e) (w 0x30ea114c56d0576 0x8a461745bb86ce 0x1eaa3cec377189e 0x15ac60185c70b4e))) (q (q (w 0x1d041908b5c8f97 0x10d44a3851b0c8e 0x27fc2b584f50f96 0x142c3fb81ad1b8a) (w 0x38a40d589431206 0xf144c089448f97 0x29644b7834d869a 0x251c30a8f630c8e)) (q (w 0x240c0d58943086a 0x15ac30c88890c12 0x1fae7148dc513fe 0x25bc52c84410699) (w 0x250c30a8f630c8e 0x222430489030356 0x37144ff856b0c32 0xcac4ad434d9c52))))) (q (q (q (q (w 0x2d1c69989450e82 0xb043da834d0972 0x22243f585c7052a 0x141c27a892d0c32) (w 0x6b46e289ff0ad6 0x250c481850b0fee 0x1f2a1a6ce290356 0x38a43ce834d0c1e)) (q (w 0x1e2a1a6c63b1c46 0x18ee15d85bb17d6 0x13bc31d833d0819 0xaec2dd834d16c6) (w 0x388c714837b185e 0xd366e98b30867b 0xddc19e463b865a 0x2e219ece231c52))) (q (q (w 0xcf41bb837b0f56 0xcf67148dc51c46 0x11c55b8aad0475 0x1f542c086a5068a) (w 0x27c6f987ff0312 0x3a641e28141191e 0x2c004892d1b6a 0x297c4b7843d1e82)) (q (w 0x87471486230c4a 0x18a4711830f067a 0x10f41038f40808f 0x38a43148623008e) (w 0x130448140479c46 0xc3c0238a5f0f17 0x240a023c6191272 0x2084023862301da)))) (q (q (q (w 0x1592023c6191272 0x13bc35b80770eb2 0x27c6da46b789da 0x8740a081890f3b) (w 0x10d443747ab867a 0x10bc03886c51d16 0x2cfc6da840d013e 0x28443d584ef07fe)) (q (w 0xcb41cd86eb0d42 0xdec1be8943185e 0x2d8c647837306ee 0xcf410e8e291c46) (w 0x24e441080471112 0x7dc1e6440d9206 0x10c4144810f0e0e 0x160c6d182ff0a46))) (q (q (w 0x377c4fb86ab1422 0x146c3da87410e6a 0x23344248435047e 0x160e04f88211112) (w 0x38a46e280b90819 0x3d8c2c185c6881b 0xf5c2b589030fee 0x13d44ff85030a16)) (q (w 0xedc5c345838356 0x25143508da48e0f 0x3d8c1cb86eb14b2 0x1c1c1de80db0d82) (w 0x171c2e184250cc6 0xddc1bd8c2f0ada 0x6ac4a18c8f0b06 0x388c6e28821081a)))))) (q (q (q (q (q (w 0xcf410e8e29125a 0x2143cc4047808e 0xa544108e231112 0xaaa042ce29008e) (w 0x297c4b78939078a 0x21418786230c32 0xcf4410821d013e 0x1e7410e40859b6a)) (q (w 0x44c52c42ab867a 0x18544b781f71ab6 0xa54410821d1b6a 0x1036444833d008e) (w 0x44c4b68429050d 0xcb41cf8a230dd6 0x11c14a8821043a 0x24e444482ab067a))) (q (q (w 0x38a47118799081a 0x10362838b628557 0x109627a878b1a65 0x4f409a80db01f1) (w 0x8bc005811d037e 0x5d407682cd0462 0x250c13889031e82 0x1864156837d1272)) (q (w 0x2143ea82ab0c46 0x11c10e8e291c46 0x1d1a023c81b067a 0x290455f408582b6) (w 0x5d64ff8b6301b7 0x8c651482a30f31 0xdec4cb85ab1759 0x25ac25b8a591532)))) (q (q (q (w 0x44c3ea801f079e 0x2c00480fb0202 0xaae18783b7076a 0x240c49c897d1ebd) (w 0x24cc49684f5084a 0x208424e8a25008e 0x1cd452283b7076a 0x62c11886a103ee)) (q (w 0x9f415588211266 0x38a46e28e23008e 0xaae26089788463 0x25ca118c79d0461) (w 0x208402389331b6e 0x20c43318b70867b 0xcf2214c3b7076a 0x3bdc0df433d8666))) (q (q (w 0x286c61781370406 0x47c1b9837706f6 0xcf43ea804912d6 0x2974214850b1206) (w 0x8740058dc514b2 0x388c02383b50462 0xc3c00f83cf1c52 0x5042ad4231948a)) (q (w 0x2c004843f1d32 0x24cc27a8db5067b 0x127448181131042 0xed451280470462) (w 0x8c61db8231093a 0x2bfc4b785811665 0x12401e83bf07a2 0x6243ea82090112))))) (q (q (q (q (w 0x50407d8103043a 0x3a6421f833d0096 0x2402389331b6a 0x13d412f89430016) (w 0x1d0435589030982 0x389421287351296 0x8c444486191272 0xed4512892d1042)) (q (w 0x8c44448625076e 0x2474c42319036 0xd34647425f8016 0x250c196825f0282) (w 0x11c431893906e6 0x371411889ff1042 0x388c71288891c52 0xd9c6388c2e84bf))) (q (q (w 0x1ed41bb833d86f6 0xffc0a08c8f13de 0xee42878db51d32 0x11c4998e2304be) (w 0x27fc00580091042 0x97e7148dc50462 0x323c15185791205 0x3a641b981411286)) (q (w 0x24cc7118cd91b6a 0x27fc0058009008e 0x8747148dc50462 0x3c54098425f84be) (w 0x36d41b989430546 0x388c66c821d191e 0x8c44ff80471266 0x18321a6ce291b8a)))) (q (q (q (w 0x19a41dc83770c2e 0x8c44ff84ef0842 0x388c12f8e291b8a 0x388c1bb8e2887a3) (w 0xcf479485ae8843 0x38a402389330282 0x388c647834d1112 0xf442108db51286)) (q (w 0x36c7148e2306e6 0x371411889ff04be 0xcf206dc6251c52 0x323c4f787b5153a) (w 0x2c4c287814107fe 0x24cc1dc80db1d32 0x2c0048821008e 0x38a46e2823113fe))) (q (q (w 0x20c206dcdb51c46 0xef455f8467154a 0x8c44ff800b008e 0x36e06d8e291b8a) (w 0xd32118c09f0551 0x56456440db81b6 0x36c311807284bf 0xcf630c8903008e)) (q (w 0x2121a6c5e30e8d 0xdec617408582b2 0x10865fa899a87a3 0x206a214c27d0bc5) (w 0x21464d855b813e 0xa8c007875901b6 0x24cc19e88211b6a 0x36c1a68e23008e))))))) (q (q (q (q (q (q (w 0x38a43cc827d1c46 0x1864039433d9c46 0x11c5f589030c46 0xcf410e80db010a) (w 0x3da43da433d9c46 0x32ac38d8daf0dea 0x3c541e28c89085a 0x36d430a863d12de)) (q (w 0x116c41080471266 0x13bc1ff80df01ca 0xdec6178c011c4a 0x13b41bb846d0c1a) (w 0x214714833d0e8e 0x19a21a6ce2301b6 0x38a41a688311626 0x1d1c7118c01008e))) (q (q (w 0x8a1a6c0db067a 0x128425384011736 0x1cd450889ed085a 0x36d421f8459078a) (w 0x2454466884908b6 0x20840238933125a 0x36c19e8747018e 0xd34712890309ea)) (q (w 0xcf40428c5d12de 0x11e711894301b6 0x24e4212832d0741 0x11c31186151112) (w 0xd34410892d1c4a 0x11c462e40479286 0x1d1c7118085008e 0x38a41b980db067a)))) (q (q (q (w 0x130428c40479c46 0x36e16085c6810b 0x2714604861512dd 0x97a19eca190d4e) (w 0x173c56f425f801e 0x504647833b13b6 0x47418e89451d7a 0x388c71483731286)) (q (w 0x11c3278619125e 0x3a6218ec6251c4a 0xc741a6c31f06ca 0x764103862504b6) (w 0x193c1bd8d2704be 0x388c7148377008e 0xdcc3c3894284bf 0x193c714837d0fe6))) (q (q (w 0x23fa18ece23008e 0xc7412f800901da 0x193c30c892f0c46 0x119c5ef425f808e) (w 0x3db46474365876e 0x389456085cf0743 0x25843128945008e 0xe6c37586ef13da)) (q (w 0xc841a28945034a 0x349c1b9894304be 0xdf43f9837706f6 0x18644978e231c52) (w 0x320a12fc0470c9e 0x4741a6440185d6 0x8041a2840103b2 0xd3412882a6869b))))) (q (q (q (q (w 0x97c10083450802 0x11c327837b1a4e 0x18947118e2906ee 0x1bac4f683a08403) (w 0xcec4ed839b0b9e 0x389410089451d7a 0xdcc4a1831d0c4a 0x18644978e231c52)) (q (w 0x128a100c0470c9e 0x365408385d91952 0x1bac4f681291c4a 0x804442832b0736) (w 0x193c1be87f3034a 0x38a41b98943008e 0x23fa12fc6171c46 0x40454a85d1149e))) (q (q (w 0x258412f892f191e 0x2214195839b0dde 0xdf43f981a50402 0xdcc4a180470c9e) (w 0x5920d2ce231c52 0x340c33b80ef00f2 0xf8c6e7868f0cf2 0x18e447f89770a32)) (q (w 0x25844df810f0212 0x1bcc6478a950d3a 0x17d42f986ed0dde 0x1e1c4ed839b0ba2) (w 0x2104486892f065a 0x1fcc1b989431192 0xdec693821706fa 0x22147118e2906ee)))) (q (q (q (w 0x11c32781a50402 0x31741e2851280f3 0xa542dd8beb1b6a 0x1cd437a89ed073a) (w 0x8041b989430e82 0x388c03c86171c4a 0x32fc46e40ef9c52 0x1fcc0d6892b01de)) (q (w 0x193c1b9894306fa 0x25bc7148e23008e 0x8a2077c0790c2a 0xaec05c85c30cc6) (w 0x349c6e280ef0ada 0x193c711837706f6 0x3be7148079008e 0xf140a08b09191d))) (q (q (w 0x18542f1896f132e 0x36d430b8e2504b6 0xdec03c8201110a 0x250c1be87f3035a) (w 0x3bc7118e2906e6 0x3baa03cc0470c9e 0x23fa077c2a1011e 0x1e6023864f00f2)) (q (w 0x146a0b2c3c504b9 0x148c6e78703088e 0x1bac37986a1137e 0xcb426684c90736) (w 0x36d4220833c842f 0x85c49786171c4a 0x210448687b111fe 0x1fcc1b989431192)))))) (q (q (q (q (q (w 0x22147148e2306fa 0x1e4023864f0402 0x9762b685c68453 0x24ac4bf84450045) (w 0x2104486843504ba 0x25fc49540239192 0x146c19e8dcf1ec6 0x1cd41cd83230046)) (q (w 0x28644d986a10dd6 0x185c71284bf0226 0x250c4648841121a 0xddc1bd8d2706e6) (w 0x38a4711837d0fe6 0x23fc03c8201110a 0x2372011c0470c9e 0x373c381851b086e))) (q (q (w 0x1bcc35089bf0a46 0x1334264839b0dd6 0x23fc011892f065a 0x250c4648841121a) (w 0x22141be87f306e6 0x349c15c80790402 0xddc023864f06f6 0x8e1148e231c52)) (q (w 0x11d45c580df1b5d 0x181c2dd84ed17d6 0xae411d86470c1e 0x185c65b8355009a) (w 0x38a41bb837b1a4e 0x12e40d287d10402 0x2443d88e2300f2 0x193c01180891b6a)))) (q (q (q (w 0x2ce422c40df808e 0x1a440ba4229887e 0x26fc65b82291256 0x7c37886f31466) (w 0x130426684c90736 0x25bc06f892f065a 0x23244868dc519b2 0x80444283731286)) (q (w 0x2443d882b900f2 0x349c01180891b6a 0xddc023864f06f6 0xae40998e231c52) (w 0x349c6da80910f62 0xddc023864f06f6 0x8c0448e231c52 0x323c023864f11fe))) (q (q (w 0x37e3c387f28047 0x2434647808f042d 0x8743f988c91082 0x80444288ff0046) (w 0x193c1be807901be 0x38a41b98943008e 0x3c2b241339c46 0xff20bac0f9060a)) (q (w 0x8bc119813b0962 0x2d2c28d8435017e 0x1a45e284f513fe 0x265c2b288470d6e) (w 0xd940ba85e305e6 0x23fc260801f0046 0xcb41cd86f3137e 0x12e406f8201110a))))) (q (q (q (q (w 0x250c6e2837d00f2 0x4cc3d8804d06e6 0x38a41bb837b1a4e 0x193c0d287d11c46) (w 0x389c0c44069808e 0x37c011821d0282 0x38a41be83731286 0x1a4023864f1c46)) (q (w 0xe6c37586a1191e 0x37c1008885065a 0x388c1be83731286 0x1a671480470c9e) (w 0x193c0348617125d 0xc1461e4133808e 0xe5c431417581f2 0xedc1dc85030c0e))) (q (q (w 0x36bc0df8138842f 0x27c05941bf86aa 0x103c64787011b6a 0x2324420890d077a) (w 0x12ec25f821d110a 0x6fc07d88ff1c4a 0x4cc12d821702ea 0x37c0118069125e)) (q (w 0x1f4403c84b91286 0xdec6938201034a 0x193c1b9837d06ee 0x38a46e28e23008e) (w 0x191c3078a248047 0x85c01183b50ae2 0x1a449783550266 0x6943e880790972)))) (q (q (q (w 0x388c1bb837b1a4e 0x38a46e280470c9e 0x81c1a2831e8047 0x15542e64047823a) (w 0xf1446e406992f2 0x2ce104821c80f3 0x30405f80410379 0xabc41f89848183)) (q (w 0x4ce30f802281bf 0x5d60ca809f0f25 0x203a0d2c53904dd 0x2ac444741bf96fe) (w 0x130465288948403 0x3532103c62906c2 0x68c1a0421792ce 0x1ec2114c2010e9a))) (q (q (w 0x10ca12dc7a30ca6 0x27140c4825d96ce 0x128439687290d56 0x9be309802284bf) (w 0x1fca114c2291c65 0x38ca153c7e30ca6 0xe1c71a42af832e 0x3b6415782a70452)) (q (w 0xdf41b98d4c8453 0x192c69342af8452 0xc7613e8a07056e 0x192c3f9819711fd) (w 0x8a41b88e3d1c72 0x68c4834229855e 0xabc45f8e3d067b 0x192c53342af8452)))))))) (q (q (q (q (q (q (q (w 0x2742114c229055e 0x22fa157c77d0c96 0xd063a6864b067a 0x157a094c1291eb1) (w 0x334c0554345833e 0xd361dd83648157 0x37b21aacafd1ba9 0x6540d443658342)) (q (w 0x88629782208353 0x6ca0b6c1b502d9 0x78c0b941b38356 0x3be0cf80ee82e7) (w 0x18aa08cc3b70231 0xc347ae43a1836a 0x37e22180de861b 0x12a1ddc1b50f29))) (q (q (w 0x27fc7a9404b8346 0x3b631480ec87c7 0x462200c15b1d39 0x67c06f411988a2) (w 0x5560aa83ba81bf 0xeee04782a11e79 0x2cc4207c61d003d 0x109611481330046)) (q (w 0x24ba223cc1911fd 0x1bac1cd832d0c26 0x127418044758d42 0xf2a289c93d0963) (w 0x14fc0ff855d1cba 0x1c1423280d70632 0x282435e875b0e3e 0x11ec6e787010766)))) (q (q (q (w 0xece1ee851909fa 0x18cc31b8223120e 0x27ac22d8a8d0bde 0x172c49e85130946) (w 0x258400b82290046 0x3aec35087351396 0xabc21286a513ce 0x44c0a0815b02b2)) (q (w 0x38d40ab87fb093a 0xf2e0118613123a 0xf761a783490019 0x111c289ced5125d) (w 0xf2c32587f304de 0x8a421286a10e6a 0xf2e71a81570282 0x2bc2212cd931109))) (q (q (w 0x14ac65084f10772 0xc044ed44f186d6 0x22fc19685ef127a 0x8a40118a8d09e2) (w 0x24f409984251c6a 0x12741808c0e89e3 0x18dc0108db28a57 0x14fe02d8d49169a)) (q (w 0x26c157825110e1 0x124a2aece35002e 0x157433a86770ee6 0xdac3fd814309f2) (w 0x14fc19688bf06e2 0x241c28c851d082e 0x2cc450c805b0962 0x1aac37187350ef2))))) (q (q (q (q (w 0x11cc295872d13da 0x172c49e84f108b6 0x38d41ac82290046 0x4cc21283cb093a) (w 0x124e48e885111a2 0x12c634c805b1431 0x124a278c09f0439 0x2482249c0230c26)) (q (w 0x27c3c981f70c36 0x8c1b5823d11ba 0x44c1e58e350452 0x124c3258133084a) (w 0x1a8439a84468a57 0x111c30a8512888f 0x8c23a818a888f 0x1a6c3508b3088eb))) (q (q (w 0xcb41cd8a950dd6 0x172c17b8613125e 0x232408983590046 0x1abc23a45138c96) (w 0x4cc21281130452 0x11d6249864b116e 0x17b22aec61b0045 0x28c6ab455f8622)) (q (w 0x8c2af8473055e 0x159671a836b04a2 0x24ba2bcc32d1ba5 0x184c3f981450c76) (w 0x159469383750a26 0x157c23982af002e 0x11d43d8855d0a4e 0x192c1148023116e)))) (q (q (q (w 0xdac128826d0926 0x38d409984250796 0x2efa23ac52b043a 0x2442c34513863a) (w 0x144c3d84565878a 0x11cc15788dd0aca 0x149c490855f08b6 0x34ac12882290046)) (q (w 0xdb4249864b121e 0x10941e5836b04da 0x14ac10e8e350266 0x111c0c542af88ea) (w 0xabc10282910112 0xdb43f98d2b063a 0xdac136847506e2 0x192c487852b043a))) (q (q (w 0x8a41e581130926 0x103c09984251c6a 0x24f2102c1330046 0x38f2157c92f0c96) (w 0x32c2fe4205840a 0x4ac18a82fb090e 0x131c08383330dce 0x1de439686e30d2e)) (q (w 0x130426942fb93da 0x2f6218ec8bd115e 0x194c44c43cb8e02 0x2d7c2514447921a) (w 0x121e260832d08eb 0x124e46486531121 0xf6420b84830e49 0x128431b85190a3a)))))) (q (q (q (q (q (w 0x1bcc4f68961137e 0xf6626086eb0dde 0x26221e5c0cb0795 0xc543c283df0196) (w 0x1b8c4f6812d0256 0x11ec3c087790d2e 0x25d44b88637082e 0x38c454683330bde)) (q (w 0x127411480230b96 0x38ec0838493088e 0x32e22d84c30266 0x382416482cb08ad) (w 0x25d41908205074e 0x303c22d8a8d0bde 0x130428e873513da 0x8c21a826f1c62))) (q (q (w 0x38ec719849d0452 0x39ba1efced90266 0xb24165825b1d36 0x144e1d38e09052a) (w 0x39bc0fb85550cd9 0xd3c594821d1d52 0x38c430d8e3718fe 0x144c70480230c26)) (q (w 0x184c71b8e310982 0x2d32289c0230c36 0x1cb417d835d0dc6 0x172c0658c0f15be) (w 0x81432b82290046 0x18a471981331c76 0xf7c28940cb8666 0x8a40998e3b1db2)))) (q (q (q (w 0xf7e1028373040a 0x812289c4c112e1 0x3c4c715452b86e6 0xc1d945838226) (w 0x89438e86370446 0x129428c851d09f2 0x279c39a8633181e 0x1a9435089611396)) (q (w 0x6dc12d82a70b06 0x111c01185cb0376 0xe26081130926 0x130409980cb1c75) (w 0x32e295826f1c62 0x23427c866b0449 0x1cd450c85190a3a 0x1cb44f688290d56))) (q (q (w 0x128c0a381450286 0xa046c11315c2 0x23422d8a8d0bde 0x6ec0db825b054e) (w 0x8c26080cb1d52 0x38ec1ef849d0452 0x38cc24984470266 0x3b64295826f1c62)) (q (w 0x121c76c40038a56 0x38cc089822908b6 0xc10081331c76 0x276c24e8206811b) (w 0xcb40468a8d0bde 0x127411480230c52 0x4cc71d80030402 0x2343098e30811b))))) (q (q (q (q (w 0xddc67c408d8046 0x5d447140cb86f6 0x8f4493821d03ee 0x1edc0448aa88287) (w 0x5d61e285650b0e 0x9440e5820311c6 0xdac1bd8ceb0286 0x116c11484e506ee)) (q (w 0x20740898003117a 0x249c23981331116 0x8141be87f90c36 0xa3a103c08d0046) (w 0x22410182271b16 0x116c471816502ea 0x33ac493802308e6 0x129a0bac37b06ee))) (q (q (w 0x2cc435289e71d56 0x5d40a1836b0282 0xdf449387f9040e 0x23410282290c36) (w 0x44c00188bd08b6 0x9bc099888b103a 0x2d7c60741438046 0x81e792818a82eb)) (q (w 0x8961da8665157d 0x31c467542a7840a 0x1edc1bd83670767 0x3d5c04f8091043a) (w 0x238c1e282a713fe 0x249c0ad81590eee 0x2a34302861b0622 0x50c309891b103a)))) (q (q (q (w 0x127410282290046 0x354c6244143811a 0x186c04f872b1846 0xae41ce8c3e854f) (w 0xa9c10e85bb052a 0xffc20e837b0fba 0x1a9c4e2861b151e 0x5040c386a10dd6)) (q (w 0x22e44f787a487bf 0x8742dd8295073a 0x271437583df054e 0x5040c386a70d42) (w 0x2a3c20e87dd07fe 0x31c427842a78c36 0x27bc1e287a11eae 0x221c4418bbd104e))) (q (q (w 0xd9c3ee82a70226 0x2a3c1ff841d06f6 0x186c31483bd0a0e 0x8940ac815b0282) (w 0x14ec00182290266 0xc4410286030c0a 0x50c314849d151a 0x203a112c08d0046)) (q (w 0x6fa153c4f50a26 0xed41ff841d0fba 0xcb41538abf09d6 0x186c1128803100e) (w 0x17bc00182290266 0x127454686030a76 0x8c10281430c52 0x8965438802837f))))))) (q (q (q (q (q (q (w 0xc72110c2970441 0x212153c8750226 0x203c1cd83119382 0x44c784431d900e) (w 0x21443e88fd076b 0x1bac37989ed137e 0xf7c1cd82a687bf 0x186c27a8629063a)) (q (w 0xc11481330046 0x138c272845b0286 0x186c44142a7837e 0x27b41efc4a1078a) (w 0x134c39a8113083b 0x1aa411284c1010a 0x8a40998023054e 0x116c0a186290006))) (q (q (w 0x6fc27184e509ea 0x1aec1e281fe854f 0x19d40e88d49094e 0x34c34d89d913da) (w 0xe6c54a86eb038a 0x2864598805b013a 0x74608983591b46 0xf7a223c49d1401)) (q (w 0x116c114802316be 0xc0998875037e 0x18a424e81331402 0x186c47e43df8286) (w 0x1aac0e84487878a 0x121c46284a70e5a 0xc11485cb115e 0x8c0df845b011a)))) (q (q (q (w 0x50c26083df0226 0x14fc0ba88a883a3 0x1aac37187791432 0x303c570872d13da) (w 0x172c1ef811303a2 0xd6400182290046 0x6fc22d8143011a 0x128430d8cda82eb)) (q (w 0x201c22d89ad13da 0xc114817519ee 0x5d601181bf0286 0x746314832d088d) (w 0x10bc088810b1985 0x1aac5088f130436 0x25dc3a087350dea 0x74443e80910882))) (q (q (w 0x209443b86291b76 0x3020e8c32d10fe 0xb0441385c504f6 0x22404f821d1a12) (w 0x186c44183c504be 0x11ac239845b047e 0x107439a40c19102 0xdf40608887197e)) (q (w 0x89444281d110fa 0x8a4046845b054e 0x8140df80030046 0x4cc0a18175065a) (w 0x18a424e832d1402 0x306099814302ea 0x342462082c10489 0x32fc044821d1172))))) (q (q (q (q (w 0x1aac39a8a191b46 0x2b8439689ed0282 0x44c45784c1181e 0x303c26086a883a3) (w 0x1e9478986a513ce 0x30443a811303a2 0x116c2398175044a 0x8a40998023037e)) (q (w 0x18a40468003040a 0xc455408d8286 0x130446a4003811a 0x5d604681430183) (w 0x11d422d8cf31519 0x18a424e82290046 0x21e470081130286 0x2340a186290266))) (q (q (w 0x23440581750006 0x8c099840f0007 0x50e05a8454811b 0x5d63d780911871) (w 0x225a0dfc9d3103d 0x30220e8c9070c9a 0x1caa102c3c50cf6 0x6443e6421b878a)) (q (w 0x8dc1ab41919cb2 0x93612682f4848b 0x29212fcb691155 0x1a6a153c00b001e) (w 0x1d1445e43df85f2 0x1076112881c881f 0x24d213ac27510e5 0x111e44388b9065a)))) (q (q (q (w 0x22f43e284991171 0x115645788ab116a 0x11ae40a88431039 0x3a5223ac11b194d) (w 0x399c6bd448792d6 0x236c46f87c911c6 0x139670a88188927 0x182a24cc3330931)) (q (w 0xf1425045138576 0x14ee1968a948a57 0x14fe4d2832d0db9 0x160e2778bfb09e5) (w 0x16422d5c37f1c9d 0x28820d2c58b034a 0x129a2d7c4310e9e 0x146a2f1c31913c2))) (q (q (w 0x398446f45fd8e6a 0x220c08988148c07 0x12940838ea68c0b 0xe32305c4b9168e) (w 0xd461838ecd06a2 0x18ae43986511111 0x3adc4e289411cc5 0x229c3058a350e52)) (q (w 0xffc3158a8b06aa 0x7c0118b73078a 0x185476886190c2e 0x78c0f38ecc8c77) (w 0x133c76d463d83d2 0x28cc57785b7031e 0x3a9c394843f020e 0x22845a3860b1d6e)))))) (q (q (q (q (q (w 0x164c31583550972 0x18f431d858b0b36 0xf1401188a71516 0x3b4430c8617003e) (w 0x1cd465f44cf8c2a 0x20843058eb713da 0x133c305c6511266 0x3b441aa84b9078a)) (q (w 0x185c00f862b0c2a 0x18ec2c5859b0c32 0x8c4538a8b0c7a 0x198e1c0888e899f) (w 0x3adc753843f1302 0x18ac1aa88a1168e 0xf14453858b0b36 0x3b4430c8617003e))) (q (q (w 0x2dcc26781a50c2a 0x18f431d80231516 0x166c5b983c50c16 0x3b44315801f0b16) (w 0x2a2c30b863b06aa 0x229c01186150c32 0xe21aac4b90c7a 0x229c011850b18f2)) (q (w 0x229c28384e08073 0x8640ff44cf8046 0x19d45a683190d76 0x5241e283c70dc6) (w 0x2bbc3a0814b06ba 0x2334089851d160a 0x198a0ffc6511092 0x208432887e3035a)))) (q (q (q (w 0x118a10cc039114e 0x10543c743c78ad6 0x1c34411897f1742 0x15040f587490e96) (w 0x10fc1e28a111296 0x1cd472b839c882b 0x1fdc20a84638dd6 0x233442489151176)) (q (w 0x129a20ac0230af6 0x118c4f6894b0baa 0x2604753813b01f6 0x224444c87e3111e) (w 0xfec20a86511052 0x398c2bb843f07ae 0x154c5b983c5078e 0xe0418583070c8e))) (q (q (w 0xe431e80230432 0x18ac30482f703c2 0x2a2c1aa88a70c32 0x185c29286151da2) (w 0x284457142199d6e 0x1d9420983ab0a5a 0x1cf457d8b1f097e 0xf1421f8b51160e)) (q (w 0xe9c292818f16e6 0x185411986171da2 0x168c1a88ecd071a 0xef443284770b26) (w 0x18f445380230af6 0x398c10c8039099e 0x1632119ceb70aa6 0x29cc76685a304da))))) (q (q (q (q (w 0x8c11985690ae2 0x31aa119c219114e 0x9b476643c7820e 0x208c75b43fb8432) (w 0x74a20acb7307fe 0x8c76685a307f6 0xd421fdc219114e 0xd461fd803903be)) (q (w 0x3a9c0c7805314d1 0xf1439a83c708b2 0x10545b98a11087e 0x13d43308eb70b16) (w 0x118e01c88a70046 0x5040c78b3113f1 0x5cc02984ed14d2 0x105438d86ab0072))) (q (q (w 0x133c1de84630a1e 0x18643158a8b0c7a 0x191c303821907f6 0x185c29286151da2) (w 0xd54731823306a2 0x1e1475b4053914e 0xf144f380531d4e 0x143c20a8b730e2a)) (q (w 0x3b4429283bd08c6 0x185454586170c0e 0x186431583510c8e 0x229c731823307f6) (w 0x86426783550c7a 0x9ac15d8ce480a7 0x2e3c54581d31c36 0x864029859b10ca)))) (q (q (q (w 0x8c453863d099e 0x866240888c80a7 0x2262119c50b0719 0x22e2135c91d0c9a) (w 0x102c5d843519dce 0xfee2e4889286ab 0x228220ac197192d 0x39b42ca4463887e)) (q (w 0x34ec6a44481831e 0x1f8c32687fa89c3 0x104c1d58ae28a4b 0x184c029452d885a) (w 0xf661ec839a80a7 0x12846078c630c09 0x15a62508cdb0946 0x10fc46d8c8111c5))) (q (q (w 0x280c295456b8b6e 0x10ec27b4577997e 0x59a27bc5190a3a 0x12040cc416787c2) (w 0x120672c880e87c3 0x3a7a2d1c23d0b21 0x44c56145c98aaa 0xa9464a45d5878a)) (q (w 0x2dd445e40938126 0x4da303c8b9116a 0xe7a184c13d0612 0x5d46964609832a) (w 0x15be2b780c282eb 0x3662305c2d70119 0x336c771463b8576 0x3dba31ec819103a))))))))) (q (q (q (q (q (q (q (q (w 0xa8c2db46478886 0x146c0b385188cc3 0x1bac39a839d0736 0x198e35186a10d3a) (w 0x199601182e90119 0xf9c1f4875f0b71 0xfac0b180ae87d3 0x2be226868b137e)) (q (w 0x11040488ead0d4d 0x103451a41639e26 0x2246c2888e8cf7 0x1a3e4d788b88d17) (w 0xb7c010805b0d31 0x1b140c380c9062e 0x1e0435586970dc6 0x22fc2f88c190c6e))) (q (q (w 0x22a428e8435135e 0x40409484d1105a 0xc5c16f868a8d23 0x40435586e30d8a) (w 0x154c348835085bf 0x1d043c0851d0c72 0x21d445e84d105be 0xb7e3e2812900fa)) (q (w 0x154c45f89af06a1 0x1e0452786390be2 0x12122f8c43509a2 0x8404a83e587ca) (w 0x61c096812b062e 0x1aac34b86e30d8a 0x147428c84170be2 0x134441688a91162)))) (q (q (q (w 0x2f62010c1010252 0xc545278a4d004e 0x1b8c4b086c50192 0x1d0439c86ab0d2e) (w 0x40416f821d0042 0x134441688a90252 0x1f443a88bd0f8a 0x9e29485908043)) (q (w 0x4a602a859f05a1 0x22e4623859b0b51 0x22f2168cc210866 0x121604282df8c26) (w 0x1e941688a110e6a 0x317a168c49d18b2 0x1412445f1847a 0x1a2e33886730d7e))) (q (q (w 0x22b2348c2951839 0x271460486af8c3a 0x121235bc1890d4e 0x21d2242c4eb09ea) (w 0x1af62c386bb8c3e 0x351c1ff848508b6 0x11043d280a3043a 0x1a844e287350d6e)) (q (w 0x201c04481890d4e 0x311c45588b5115a 0x1462242c61b0c3a 0x1aac39a818b093e) (w 0x13d4219871b1422 0x116c27984ed07fe 0x12140a086bd093f 0x22ac45688070112))))) (q (q (q (q (w 0x22bc30d861d188e 0x271412e818c890b 0x129439687290d56 0x97408986ba84bb) (w 0x22bc45682df0982 0x18744038c471156 0xf7a12ec0890c36 0x6346a485e300c6)) (q (w 0x13cc08981f708b6 0x223c30f815710ea 0x2714219864d07fe 0x1cb439486ab0dc6) (w 0x5c45485cb0112 0x138216fc61d115a 0x145409e8c090642 0x44c0fb84a50972))) (q (q (w 0x22fc16f861f10ea 0x311c10e825d0a16 0x353434680a31156 0x12140c788af0b2a) (w 0x22d4403861d115a 0x22401880290c36 0x1b40a8882e8053 0xb7e4d1841884bb)) (q (w 0x29e01480a71c32 0x13cc0388967117e 0xa1a242c02904ba 0x30240fb84350d22) (w 0x13c4fb89c5043a 0x1a3439687290142 0x44c2c384a70b2a 0x14a033c0670112)))) (q (q (q (w 0x19c43a8f43161a 0x201c01488ab188e 0x21a4457853d093a 0x116c239882f00e2) (w 0xa4459825d090a 0x27142088c0880cf 0x3cac3ff86a7080a 0x19dc3878d4d028e)) (q (w 0x51c7a2810b0222 0x1f94403882d1152 0x21d46a6858684bb 0x311c12e888f159a) (w 0x1c4279845b1156 0x15ec044805700de 0x19c29e849d100e 0x27fc33782d080af))) (q (q (w 0xffc05388bf115e 0x13b427988ab09ea 0x22402b882f08e6 0x15e03380291166) (w 0x13d445780851179 0xffc39a80e900a6 0x223c79587ff0d42 0x2244558c471a9a)) (q (w 0x1f9429e849d100e 0x1b44178159105e 0xa403380570282 0xa430d88b48053) (w 0x155434740298d5e 0xddc69540578aa6 0x19e6298a810b3e 0x258455b85cd0c65)))))) (q (q (q (q (q (w 0x371c53d8b0680df 0x22e403786c90ece 0x22bc45f805700ce 0x22cc011864914ee) (w 0x22ec30b88bd0a52 0x188445a81f70c3a 0x15e455862510ea 0x164c2c6823d1b8d)) (q (w 0x22d40fb85290b66 0x8c31288750c42 0x8f470840678c3a 0x1d9c03388b91502) (w 0x22f4294806f0d92 0x188445a81f70c2e 0x15c21a862510ea 0x22ec32488bf0046))) (q (q (w 0x309c69f40678c3a 0x8f42c5829507fe 0x22e4540859b18b6 0x22fc03385530aaa) (w 0x22f429480230c92 0x22ec31088b50c2e 0x15c21a88ab0c3a 0x19e58388ae80af)) (q (w 0x1d945088c21115d 0x164c45c855500ce 0x22f4294858d1502 0x22fc31088b50c2e) (w 0x34ac2718a9c80df 0xd446ac859f096e 0xefc21a88af0042 0x1b3438c8433085e)))) (q (q (q (w 0x1bc11e8dbd0512 0x7dc45983ff0816 0xdec02b84b91156 0x29dc45d8649117e) (w 0x309c0118617100e 0x189443a8621116a 0x1d9403340218c3a 0xa2445c896d0aaa)) (q (w 0x162c11e85930b36 0x192445f80210b22 0x14a44558c270046 0x187445d8617117a) (w 0x21d431088b503ee 0x137c21740218c4a 0x162c4cc859080af 0x33f45df89a280cf))) (q (q (w 0xa4404680230cca 0x1be5138a851b2e 0x1282053c2a11e61 0x2c14481425d8982) (w 0x91c40c42d19036 0xcfe19f831e848f 0x12160f181e71c41 0x2ae226fc9ed0941)) (q (w 0x270465f44e183c2 0xdb467445159336 0x8dc61b45cd950a 0x334c1d389f306de) (w 0x1f343368904846f 0x1c845ec45e390fa 0x41c430831501ae 0x1cd44f687410dc6))))) (q (q (q (q (w 0x19be1b78f328cdb 0x4145ec8e0f0511 0xc5c189823d01fe 0x319c43681f7004e) (w 0x27dc01188cd1092 0x156c43640ff8dc6 0xe8c48b8c69020b 0x39e407f83ff085e)) (q (w 0x18844928a73180a 0x19bc35a866d19da 0xe6c45d82ad1112 0x229c01183210c72) (w 0x1d0437a85f70c52 0x1ce44b087351422 0x208449d865b0a32 0x2242e6810481ff))) (q (q (w 0x4164538023122e 0x17ea189c3331de5 0x377c1b283ff0282 0xdc471f87b51206) (w 0x229c18987d51e66 0x206c41082ad1112 0xd96156888903ee 0x2ac25b83ed0285)) (q (w 0x11c460080e30b8e 0x30ec4cb836b179e 0x87412985cd057e 0x2914156891706ca) (w 0x1cc46d08621093a 0xd9601188a70a52 0xffc3a085f1004d 0x8c72f8c590a36)))) (q (q (q (w 0xdc43fb43a38f6a 0xe8c2e6c4ff0ab7 0x134407f43a39042 0x13fc21a86b50a3e) (w 0xe9c3fb8b29069e 0xe8c16783711d6a 0xab4444893b1206 0x3fe08288a71042)) (q (w 0x127452e85cd06c9 0x41647088a71276 0x316c51580b5196d 0x96415f8a7d00aa) (w 0x2a042c5840b06e6 0x185c08283850b36 0x8c29487310c42 0xb6451541059206))) (q (q (w 0xdcc12c82bf074e 0x166c540858b0816 0x238212cc023070a 0x31a443681f701fe) (w 0x222448b8259114e 0x29143108617055a 0x8c294849d14ba 0x215c1f540ff820a)) (q (w 0x1db435589bf0312 0x162c2c985b30ede 0x1d9459c4105889a 0x2d1450884cd0992) (w 0xffc4708c211816 0x2454466844d020a 0x41641080230af6 0x2f2c09c830b185d))))))) (q (q (q (q (q (q (w 0x62c3ea80fb1e66 0x9a42cc41398d8a 0x16e428d84cd0992 0x1a9c519862d0b66) (w 0x1f5212cc6a10e6a 0x964362813912d6 0x20842bd8917119a 0x1ed478f8afd14be)) (q (w 0x29743108c05020a 0x195c24e8a450a52 0x185c1c280ff1266 0xccc4b941398046) (w 0x3c7c09c81bb0faa 0x24cc60281050f6a 0x297c30b882101fe 0x127452e8621148a))) (q (q (w 0x3ad209cc6570a52 0x9667638a731a0e 0x13cc27a83ff1689 0x206c470890309da) (w 0xc2e3da80eb01ce 0x3f21b2c1930ab5 0x272c18c83a383ee 0xdbc5e0451f8d4a)) (q (w 0x30ba2e6c1bb0cde 0x240a2f8c36f1622 0x17de470809f0d8a 0xc8418a86e10cfe) (w 0x22243ea81010be2 0x3c645bc4321855a 0x24e428f85f68be3 0xc840c785f10666)))) (q (q (q (w 0xc2c2e687d50202 0x21b407182e701ba 0x206c16b82ad1112 0xc862608c188617) (w 0x25244d580af0d99 0x2c02057c08f054a 0x147e08087df0666 0xc2e156830b0eb1)) (q (w 0x24ec4108f2d1205 0x1736350873506e6 0x240a2f8c0ff11e5 0x173449985f10642) (w 0x3ccc74687b50326 0xdcc1b78eb51276 0x1fdc35087351272 0x3a3475a45cd86e2))) (q (q (w 0x3d6a2fbc36f1e66 0x17dc3da46298326 0x156c2e6886d0c52 0x7ac55b8d208ab7) (w 0x3fc32586c91266 0x23cc52281f70512 0x24e4156888905fe 0x8f43a587b5011e)) (q (w 0x1fdc2e6836b0a46 0x1ed4047836506e2 0x21b446688490bee 0xdcc49d82ad1112) (w 0x206c185855b0282 0x7dc60688f28617 0xa5430a89250c2e 0x64c156888906a6))))) (q (q (q (q (w 0x206c04783710fee 0x21b418585f70f6a 0xa9448f83ea86cb 0xbfc21a89cc854b) (w 0x24cc2b68a590b8e 0x13fc49281f7054a 0x3ad41d2893b0c2a 0x64c156888906e6)) (q (w 0xd94481881b011e 0xdc42fb87f70f6a 0x1a2a152c86d0616 0xc5c14d829f05f2) (w 0x212451487930632 0x62c35289cb122a 0x112422283ca85ff 0x146428e812b0906))) (q (q (w 0x240c19984d1149e 0x185449c833316f2 0x1cd417f81f7124a 0x1a842bd89610d26) (w 0x4040c580230d4a 0xab44448915119a 0xa9440d87d506b2 0x240a17fc86d1266)) (q (w 0xc2e40d87d5033a 0x21b478e82a505fe 0xd9665585f085ff 0x23cc3558da51035) (w 0xe9628c80ff0e82 0xe9427f83731275 0xbfc3ea890306ca 0x238443682a50616)))) (q (q (q (w 0x30ba152c3710fee 0x11f433642ff85ee 0x18844f688f310c2 0x32fc4ba89250e6a) (w 0x1344410843f0932 0x287c72f430b8666 0x397428e8933086a 0x14c39a893909a2)) (q (w 0x1b143508023114e 0xab44448101033a 0x1647934365813e 0xe1479980ff1c7e) (w 0x249207fc8a700a6 0x1642648b390c42 0x24cc21f8cbf08b2 0x28cc39a8b0f01fe))) (q (q (w 0x1fdc79586a70d42 0x14c32980391272 0x228c48a88cd0c9a 0x27c1b287d51042) (w 0x240c43682a51036 0xa9679983a681ff 0x238207fc0ff11c1 0xd9637989bf197e)) (q (w 0xcec0d8886d1336 0xe9626880ff1176 0x376c49d8cf30ed1 0x24cc5d4802309ea) (w 0x6c419d84d1074a 0xcee07f88bb0faa 0x206a1d2c1011b45 0x6c443683a31de6)))))) (q (q (q (q (q (w 0x24e407f88bb0656 0x24e430c888911c2 0x6c648187d50676 0x12c27a84ff0261) (w 0x22ec1518903087e 0x4c6470886d01fe 0x1c6c27a87111841 0x238404f8f310096)) (q (w 0x4c43fb803902ae 0x22ec15188211206 0x30ba025c86d01fe 0xef401a80810232) (w 0x10422780c3018a 0x1e4a01ac1b5122e 0x11c40fb88f30226 0x56407684f31112))) (q (q (w 0x2084481886d0016 0x29cc2c8823d124a 0x3c0401a41318046 0x6d44b5813d0612) (w 0x17ec27785830916 0x6c4020891709e6 0xe6c3178518806b 0x1e4437587350cbe)) (q (w 0x1fdc35186a109fe 0xd40a081570312 0x162c2c981310e8e 0x20844818e890b22) (w 0x238404f80ff1176 0x8c539873110da 0x229c49d804b1266 0xf1451f88f2806b)))) (q (q (q (w 0x50427487ff077e 0x27c0d88821122e 0x29cc398892510da 0xffc02589330046) (w 0xa242cb86c88263 0x265c1fe823d0aa6 0x1894520832d03ee 0x22ec43684b714be)) (q (w 0x245c4b5849d01fe 0x36f44cb433b8362 0xcec1e78625170a 0xcee3a38925122e) (w 0x127c6a389fb0a55 0xe8e04f83c50982 0x132421b85570a81 0x1bdc27b851b03d6))) (q (q (w 0x2ee458786791aca 0x2ecc14b829d03ae 0x284437a8f310e6a 0x233442484330e36) (w 0x22ec4108903122a 0x27c011857b01fe 0x13c19d43cb90da 0x6c448b8a4108e2)) (q (w 0x10cc3a783ca8677 0x25ac19d84b7077e 0x102c09883a311e6 0x229c726803507fe) (w 0x208448189171276 0x238404f857b0362 0x29cc398892510da 0xd602589330046))))) (q (q (q (q (w 0x335c54083771c35 0x245c01a80550b3e 0x12c499802314e6 0xa5411e80ac806b) (w 0x1292056c0551502 0x1d1a098c3c50982 0x23cc08f811b1c26 0x279c05688a70262)) (q (w 0xd407d8da30d4a 0x240c0d8892514e6 0x12c49980231042 0xd643688e1013e) (w 0x368a056c32d0735 0x2084470886d0af2 0x222219dc0ff1176 0xd419d83cb8c46))) (q (q (w 0x22240898a448677 0xd429e833b0c46 0xf8c2818f50806b 0x284409785828677) (w 0x147457a87350282 0x119c23688f30982 0x8fc21a88211206 0xd4470809f122e)) (q (w 0x4be436804b1266 0x13b41ff84f51685 0x13fc2fe43e389e6 0x55c0c487f70d42) (w 0x229c09783e30282 0x238404f833b1276 0xd421a823f08a2 0x2084481886d122e)))) (q (q (q (w 0xd6011804b1266 0xffc39a8f6109d5 0x5040c487170d42 0x13e432a412f87c6) (w 0x15ec48a88cd09fe 0xb1c7a0433b8046 0xe72163c0550b3e 0xcec28c839b02ce)) (q (w 0x1a8434e86eb0e6a 0x55c0c487f70d46 0x245446688490282 0x3fc45d88211206) (w 0xd449c805306b2 0xe5c17f81d682cf 0x11dc24a8a0f0e02 0x245446688490a22))) (q (q (w 0x3fc45d882110da 0xbfe48b81b1168e 0x14241d0804f0ab1 0x7dc6d082ff036a) (w 0x2d1c30a892514e6 0xb1c0b384ed083e 0x4bc21a84370876 0x240c4368917013e)) (q (w 0x14c30c88891042 0xd449c81b10046 0x12e470804b1266 0x29742c383c501f9) (w 0x24e430c88891042 0x27c025845b006a 0x347201ac86d11c2 0x146c37d83db08fe)))))))) (q (q (q (q (w 0x1d0474584310a3a 0x195c47080a70e36 0x20844818915119a 0x1ed404780ff1176) (w 0x15ec21a886d006a 0x29840128c9c8097 0x13fc50789b30776 0xa8405387410a36)) (q (w 0x12c49d8025811e 0x21b4466884906b2 0x3fc45d88211206 0x12e21a80350f6a) (w 0x228c0d480390fed 0x3fc45d82a10096 0x21b401a87b5011e 0x994057404b8046))) (q (q (w 0x197420d85990a02 0xfac33083e908fe 0x23c150844d15ae 0x1541388128811f) (w 0x24ec7268024815f 0x23c499804b015e 0x212405387410ede 0xd43da80230af6)) (q (w 0x3fc45d89031042 0x397c466891510da 0x1582012c0351206 0xd611183e70c62) (w 0x24e2012c0251035 0x22ea025c0530616 0xb04499408f873a 0xdc0188992814f)))) (q (q (w 0x3f61998316806f 0x23e14a82bf011d 0x1da207fc37707a1 0x23c01241298172) (w 0x32dc0a183a6811f 0x316c1c28c2f05b2 0x9402a89ff191a 0x206a0a1c9171da6)) (w 0x29cc2c583ff0e2e 0x9465b85670112 0x1678046 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15704932439),(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(15,14362787926),(16,118210385412143),(17,1982698),(18,16241770610),(19,129207046324394),(20,1094503914953367616),(26,277330306792439746886575341625),(27,1058448728514551943),(28,16241868957),(31,4464634540573453647904),(35,824256599686324359),(37,599219198271102742203086594073),(41,2039994),(42,1139543212648169648),(43,7464753749122787689680939686420494),(44,1117025762857664601),(46,9335137998015013806255),(51,581900130225930512271197724686),(52,931039112868091517959456620582),(55,8412557567510642303118),(57,9150666050926625734753),(58,8670811988390866796691),(60,1053900593833893959),(61,15054083459546891345990),(62,1116998272919207993),(66,12987052816778924843040),(69,117659959230487),(70,1917106),(71,11807006210786967044128),(73,279805581928444819058503049233),(83,8929021365026466709616),(85,132505983983792),(86,1441218405574565920),(87,76473450479729097831727248),(88,1139539912099848367),(89,100616522227758),(92,1139543212178514096),(96,66526426882126),(100,708186330525489717430808944659),(101,139103456157864),(104,465561775529117575319551556915063255744546),(106,34457485285851971472023562),(108,123314603015258981840576578),(109,1085495067505189009),(111,34156139256653302219358225),(116,14765605011),(118,1035928528602734689),(119,3800322043399670849553),(121,64383048328715367900954771),(126,11437526291493953937430),(127,1139543759182430322),(130,2698697804887390317009515632623384485223866382),(139,1058466872469971101),(140,72845750544066088493457553),(148,9335151512113035116720),(151,63472184558449734371762190),(152,103367622153040725921095702),(153,1917111),(156,626470807823458313265888878606),(161,5132048865549338261648196356145266),(166,188022327369750),(170,72846193135295276053045387),(177,255044967754003262176997064721),(178,544724750335511681091605094414),(179,40214035517586309915117328019969277978),(180,569510453225519528251844984854),(181,1058448728514699406),(182,534852967607865303783185719431),(185,9187568535829147361433),(186,810742502202146831),(200,85772107784223),(204,10201727009),(210,1058470170803470504),(211,14362001441),(213,139104932995265),(215,12885540897),(217,1139547611097555022),(223,1134986279256711183),(228,91819019944070),(229,94018043199622),(230,1080966727188471920),(231,124804368777350),(232,16912957536),(233,136905037275306),(234,20771479608897131179524977966769889294),(235,122105197422654854925770786),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(242,1932097572630560800),(245,194621209395299),(249,11437526317883373985814),(252,1271282688770091462077457424766480533688680471),(254,1135033562417520711),(255,329409449853984795607119475728595363823647),(256,128655746875456),(258,31435871731116696058249230),(259,279803768244540444497489870862),(263,1035927981531660455),(264,9150427318911669158008),(265,1035927981128999046),(266,1035927981531652230),(267,1139526167331815457),(268,138550948839478),(269,255041945144283810672975011862),(270,1425454),(272,2271889873847502041422045460684834),(274,864791192133902366),(276,1916961),(280,463043376061025054576750100511),(281,9335047902380281987244),(282,1139547609419481166),(283,72846377683817300659396768),(284,1292568830874476569),(287,1085492868750647441),(289,2170465435547780508135207559380998),(290,9150634504838647824564),(291,131948912058401),(292,10994736881380184383498),(294,71032878224385271357874344),(300,623994928667413951022668046450),(301,128655343878160),(302,12618117935304398225478),(303,475403131077349805912721063968),(307,100059920646177),(309,16912957541),(311,2040042),(313,515044717463179285298995609736),(314,9150449853955188408377),(315,869296444452053046),(316,9150449837458353037343),(317,130302598029450),(319,9298023790046486437952),(321,11142342363015744405542),(338,73147133322625620112515186),(339,9866182799),(340,463043376060961994285355622414),(341,113643491678320666228826199),(342,1581239),(343,138555110015096),(353,7121262966551994310710),(360,73144218340694620668903446),(361,8855301948225745174700),(367,73450914353572713774268550),(369,11289920815357093109778),(376,837769598330101906),(377,1089971177462849682),(378,8486322025807343861928),(381,6957173539756478022558477596229657),(382,1116992773347090489),(384,1135024762164027481),(386,116560246309013),(388,7969808679346279465096),(390,8117540287061850931334),(392,11843354684208932642848),(393,299605367821352953635194265625),(397,16913350752),(398,58032903867947036329639966),(400,106390084357094681826557981),(414,1134975280180633631),(415,6752323580377926148246),(416,1135035761842987039),(417,1117024663345430617),(418,2398328957002448101393),(419,13097638680886774136866),(421,138554572169328),(422,139102651064474),(424,1080969470195408960),(425,1121502421899804825),(426,1094503916496986251),(432,14362820694),(434,97025225761678153130639392),(460,2398328957552807952398),(465,25590093345466640159522868795617312799),(466,86441110935733452277014553),(473,614072667604566413065298436216),(474,103366957998188231465033759),(480,3579060206902842753046),(483,29319845718421472788537369),(484,132506721067057),(485,133056410042422),(486,12027736550504451858438),(492,1382810917918015790073611945639533639947943968),(494,8412584594056007590023),(495,282270278373169389826809610246),(496,96218610008097),(497,63474287563835883835883534),(498,136128400686889749762659555718424179056646),(506,131957033410763),(509,16912957518),(512,1089988770118361227),(514,1486246156249423882),(518,1139547061408899277),(519,136352327729185),(522,1135009367188578333),(524,1058448728716075162),(526,1116998272918429726),(527,14094540954),(528,279794095989347741577211330592),(530,138554170064950),(532,128655411011631),(533,5030631862445675805811126671048840),(540,132503030833198),(542,9335169526511208628397),(547,9150666030035837517881),(549,1085494515534741673),(553,93469629595694),(554,614090803521092542702476001312),(555,16107839632),(556,12987016787981905813536),(559,103375628089502813068115986),(560,3579060207452397232153),(561,8855274878243026100282),(562,1522279351851835410),(565,5030631862443314082062959638741022),(570,64986551913254707258335368),(576,85772107784222),(578,128658229903540),(579,564565645203929936007949082760),(583,4464630027627306311705),(585,5030631862443314122602504318738464),(588,299615645461932311582196629529),(589,255045269985458178479815516191),(600,3189124992620875076991142087282901426303549446),(613,123314123386405014953541657),(615,16242024634),(617,61056435924611024069853206),(618,1121521666105204940),(620,12953542686),(622,129207783759947),(623,1860035030454779974),(624,1080969475833340048),(626,131948911910927),(632,95662813470735),(635,8276094665860160089353458796740640),(644,125359158263965),(646,1139536064882999453),(647,1089992070465749194),(649,8892357563211104788655),(650,279803768576604373966018437152),(655,36572035410387666330664985),(657,8296213649545309759541139105619982),(658,138550948626460),(659,15705358563),(660,1859799),(661,12618036865563303231567),(662,6774587281134563385326454354542662),(665,85768417058849),(667,16175112400),(669,4464404830053416042518),(671,4464404830053416091680),(677,34156139337725794375295008),(679,109413622153383),(680,11437274089914821189654),(683,2454431560583041301546289728946210),(686,1917159),(687,1094498968359288986),(689,23878683279857277890461727),(690,255041945254986797511415685137),(692,12618608874393092939858),(693,111230326025496487961305136),(695,4219246330294658346999938901188744),(697,1117024664621465800),(698,130568453148416927244681254),(699,279805582297415733729571758112),(702,626472924476872042156119253171),(705,1089988771125084306),(706,62871263855890825760309384),(707,26297162157928485549760526),(714,12886081569),(718,1751976678219415627),(719,1139543212648169641),(721,129207784521771),(724,1085497268072161425),(725,106115019964449),(726,623996742093032377854448730280),(727,299615645461855750389538013198),(733,102816149790875),(735,72846377854976078946623658),(736,132506923581613),(740,299615645461887276137289482254),(745,93696068076206599713513494),(746,257522661221303457866307723295),(751,34156139261164601313984526),(753,74960116115554163516694566),(757,76171292834334577591214234),(765,1135019269840666778),(767,100954603655337670183878670),(768,4169319980765129392145),(769,1080990361923018823),(770,1035927976699158551),(771,911198831170329078187952701488),(772,11806208971939439173661),(773,1916979),(774,1117027414004367540),(775,16443654365),(776,139101778436253),(789,133053390700598),(797,9335137998015349252265),(798,108208011521560232057298974),(799,596756014607177867081553363110),(800,1053940729431351434),(802,76473745654662473696542925),(803,13577312604387052888081),(817,47688082829932397457944353213419593754),(818,15705006261),(821,14351864145614343323654),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,76473708765689471985025241),(830,255044967790932804961032200217),(831,3514655),(832,65289410679054060817121415),(833,166580374143008),(834,1139539913509413034),(835,126454038577185),(836,65289410557456870878118033),(838,12886147105),(842,3514649),(843,3547417),(844,163425615864559321056148537350),(845,282270278373146871828672757766),(847,9150404801458388541468),(848,3383583),(852,1116998272918749241),(853,3547423),(854,14794739135668052885538),(856,1783493629810917434),(857,1801508028320399418),(858,138554706690072),(860,129207784300683),(863,3186987),(865,129758144340138),(866,10551974489564368805902),(867,871585959133831136440144814112),(869,3481903),(871,34155991687194967395319822),(872,3186995),(873,1080981568514555993),(875,10588822942266880737311),(876,1589801458478759958),(877,1116958680366063631),(878,170978420654112),(881,3547447),(882,8412557571358597644445),(883,13872496542762075086873),(884,80273610948675),(890,3547457),(892,299616552525258930575983132742),(894,14647165200672710262850),(895,9298239982621621100591),(896,14942313105852063088706),(898,3187015),(900,3187019),(905,1080969468920078383),(908,3514703),(915,111229846392185101606518864),(917,23879015370789649801011222),(919,1035927981531652239),(920,132506923581645),(921,80273610948638),(923,1035883994690215951),(925,7084207325725359611937),(926,34156139369260889183739936),(927,3252579),(929,15369502753),(931,1089951383434608754),(936,1400676665629884454),(938,16107307089),(939,7084342435913606955041),(940,133053122240658),(942,1062978719843836079),(945,1080944184179867760),(948,1139544862318485724),(949,702641815480746012),(952,1292558934397468686),(954,279794095952431733781381193750),(955,1116972981198831736),(957,132506520658095),(961,138553901662310),(962,12618009843414642122777),(964,1026919683100868776),(966,1445717610041311280),(967,4169450593402942259232),(969,14206428078128464511811598),(975,65288746528717261354746001),(983,810742502202146832),(991,1134975278972657679),(1007,10551785325185745502233),(1023,23879015370781403396653070),(1024,1139547611097038878),(1040,16241279009),(1041,100949475365906288218857546),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1050,80273610948686),(1052,963869287847886934),(1054,80273610948704),(1063,596758433233301074223644999712),(1065,1135006073687965820),(1074,9335174027361922941128),(1075,34156139337730741036646417),(1076,1026931779137937562),(1077,6288141257870824840332470433357874),(1098,1117010367815032890),(1107,16913416378),(1157,1035926881885814886),(1183,13429788191944845393964),(1184,12322934001327489499206),(1187,125359158403281),(1189,3383655),(1190,2629919),(1192,299601136580997818180438376462),(1194,1117019159009239136),(1195,1117019161626460249),(1196,2398292928205697630240),(1198,2941215),(1199,1292568830941724704),(1200,3449209),(1201,9335169526511544508630),(1203,139102315061402),(1205,1026940026482163865),(1206,3383599),(1208,36574286124867380446691360),(1210,36574286124865180886564896),(1211,12986944725439260139551),(1213,2892063),(1214,279803768724178316658479456278),(1217,36573843430029008950460454),(1219,1080943081916342302),(1221,3481959),(1222,3088695),(1223,1026940026280878283),(1225,1058448728514674830),(1226,11142297321521979711530),(1227,8929066404872709161106),(1229,11806425149669892284448),(1230,5350195369497797992497),(1231,1080963972637270070),(1232,34154552728566677006180377),(1233,1094477525801844870),(1234,11437526296992653131814),(1235,8892375605098747134086),(1236,1062978716488294539),(1237,14508844018487257410519054),(1239,1139543212648366288),(1240,1139543212648317130),(1241,2398292919958622093326),(1242,86319984803898),(1246,86319984803870),(1247,3514721),(1248,2892097),(1249,138550947733519),(1250,3481935),(1251,1085473625417785504),(1252,2744623),(1253,3449143),(1256,1134987379708313724),(1260,3383607),(1262,11843201539279130247199),(1263,19647073926779507122053142),(1265,195611453197918226425913270294),(1266,16980418780),(1267,3449175),(1268,2810143),(1269,26599578080260235488083990),(1270,3383639),(1271,34155069322960886986653713),(1272,2547999),(1273,106115020226720),(1274,1292563332980850710),(1275,3547439),(1276,16241868830),(1279,139103523545288),(1280,1117010367546597430),(1284,14315123807345938333762),(1285,1058448728581857446),(1286,1062978718233223343),(1287,2398292928205429145614),(1288,3383631),(1289,34155733468823776454246414),(1290,2941271),(1291,2744607),(1292,10551929453568162258958),(1294,26599578080260235488075790),(1296,13208413754460270542886),(1297,19647110820264355939139598),(1299,842269899086766219),(1300,14508844000472858901004302),(1301,9150670557827942449320),(1302,534854175943384603354314457224),(1303,1035930179346415643),(1305,3481969),(1306,9335137998015148269772),(1307,15772237997),(1309,129207985717422),(1310,1035929631336022183),(1312,1026938926702100680),(1313,65289669010057027776749704),(1314,7651246166),(1315,16624574905800796888285198),(1316,1089987120515678387),(1317,2089335797133173826439968242941962),(1319,13872496542762679066649),(1320,1135043453391888414),(1322,16710942806),(1323,9150639008432972570679),(1324,16711041110),(1325,136355750281302),(1327,7651115062),(1328,2398292928205697581070),(1329,1139543212648267893),(1331,128655746220065),(1333,11437508310082001494038),(1334,972895731106103367),(1335,8053768270),(1336,13208332681418425950255),(1337,16242229475),(1338,68915413320603656676008073),(1340,129207784259693),(1342,1085497266260017296),(1344,1139543212648317098),(1345,139102985822317),(1346,1058448728581857422),(1348,16710811702),(1349,2040035),(1351,1139536064144818376),(1352,118211057508499),(1354,2398328961401299927062),(1357,120960373448851),(1358,139104060407989),(1359,11745468558),(1360,139096073543773),(1363,37887480728195765903539943364824760456),(1365,1085497268072218825),(1367,1135043461780512846),(1370,133605092835482),(1371,3449191),(1373,9298240006267967611082),(1378,120960373383315),(1379,2028404386284037923462673126735878),(1381,4169256920475211399182),(1382,1094477526070542490),(1383,100949475365906288218857486),(1386,3579082729848245190688),(1389,139103993176218),(1392,26599578134303431016529942),(1393,55497419007051623021921723318199173186),(1395,16926990841650492131688462),(1396,26296202859679909463449626),(1397,34155733486843123370377230),(1399,29319698144468883111936022),(1401,1292586425275514912),(1402,29319698112917294823981070),(1404,10551803340134145040406),(1405,34156139369251542462447686),(1406,139103993348301),(1407,29319698112943136233275424),(1409,26599578134303431016497166),(1410,29319698112917294823981078),(1411,13577312604388730871887),(1412,26599578080272879938953242),(1413,133605428011155),(1415,12987052816778052313120),(1418,1117020815256895700),(1421,129206173646947),(1422,1094477525197996179),(1424,299615645646426784365235789894),(1425,3514711),(1427,29319845722928921377816598),(1430,34156139369260888311283782),(1432,10551929453568162258970),(1433,13208413754460270772294),(1435,1139544311555858619),(1436,4103505916690493054526937070523963172245274690),(1437,36574286156395326617550880),(1438,62476231120297846563851675032787419202),(1440,1508759207657734176),(1443,1121521666105114777),(1445,115462278439051),(1446,11437373169657520209951),(1447,139104530301141),(1448,34156139369260888915304480),(1450,1035933474257379361),(1451,71031291808897980798419078),(1452,792729753094414482),(1453,15704998003),(1455,188570606698528),(1456,12987052816778589241376),(1457,9335169527061703000269),(1460,34155991763780352463994912),(1461,14764630091),(1462,34155991763778151360233489),(1464,9335169527061367455956),(1465,16241868878),(1467,827042477460455760500823244872),(1469,931039717331005828323848421448),(1470,31131869222130632009891854),(1472,9335169527061367455961),(1474,8892393618398818992328),(1476,34155991763778153507848224),(1478,132506990485703),(1480,2908499),(1481,1085495067505336465),(1484,1504253408134668358),(1485,8296332496021207130562548075782162),(1488,100957481266335730660638790),(1489,12483190862),(1490,100059182391311),(1491,3579082729848245256224),(1493,1445681871819456526),(1495,123615100291544634567647238),(1497,1441218405574549536),(1498,129207381745803),(1499,136351925076083),(1501,102816485294234),(1502,819754099772031030),(1503,792729753027223687),(1507,29319698112943136232964110),(1508,100059182276633),(1509,106114214731921),(1510,869294794916208694),(1511,8597218666330316988586),(1512,127243907148985244444270679),(1513,819717261098623030),(1514,1040428282691272873),(1515,136355885244596),(1517,13245271208861257801798),(1518,85771571437601),(1519,1139536064144801946),(1520,128108541304966),(1521,114912589840528),(1522,623992811276126011666770133146),(1524,98416425255046),(1525,8929066404873044705419),(1526,788210208669253766),(1528,8855274904080005603375),(1529,11031603344631304355874),(1531,1135039063265132714),(1532,34154552733070276633559054),(1534,1035927976296177703),(1535,9335147001364501561498),(1536,120960708993171),(1539,9664061455),(1540,12322888959833724805134),(1541,34155733468823776722681870),(1544,117657945710681),(1546,102265051004955),(1547,1080966175620202523),(1551,26296202859679909463449614),(1552,12322934001327489499150),(1555,105557411618831),(1558,8929021365024385925136),(1559,1089970077414260850),(1560,8412584591307564245127),(1561,68915892971992665942253714),(1562,837768498281513018),(1563,8412526042313250930856),(1564,98967590600734),(1565,842269899086971035),(1567,864790096045736000),(1569,1135039612953886896),(1570,864791740279365696),(1571,1035945574924869696),(1574,1508759207389298720),(1576,9335169526511208620205),(1577,1139539913509134509),(1578,1139539913509036205),(1581,1139543212648366256),(1582,128656954572938),(1586,435806883542358030672054009992),(1587,1058470170803527855),(1588,72846451628422881728651424),(1592,788223404620783751),(1594,1085466478122491934),(1595,1085496717980590253),(1596,129207381500043),(1598,14295900304),(1600,13577348635934797389872),(1602,1085466478122246174),(1604,26599578134329822517215302),(1606,1139543212648267957),(1608,62871559003796005113151628),(1609,120960373448861),(1611,16912957470),(1612,102264782872600),(1615,136353804386393),(1617,684613670324084766),(1622,96768768655499),(1624,1062978719843836059),(1625,1085473625149415454),(1626,15503081502),(1627,128104850071694),(1628,10335526995),(1629,100059182276625),(1630,1134992876326101023),(1631,12987016787981637378080),(1632,102265051635847),(1634,1134986279256858705),(1636,130305752514731),(1637,108202698242195238399959087),(1638,96768768458791),(1639,96768767614991),(1642,1135033558256771143),(1643,9335137998015013798062),(1645,126449676247070),(1647,131947905556510),(1648,9298276032309361516649),(1649,1139516820140916766),(1650,76473450479738993033724076),(1651,8412526041763293757582),(1653,1116991675178483832),(1655,1058442681200779430),(1656,8412584595155787833512),(1658,1026940026146660506),(1660,124806650757288),(1661,8412557571359201657000),(1663,819684821075894287),(1664,13872496542763753201720),(1665,123615100178952994481725446),(1669,129206710657163),(1670,108202661326189092844003375),(1671,1085463728873414798),(1672,8670811983992216232071),(1674,153824247165813226898073070772647151149090),(1676,120956614992011),(1677,824254950485901447),(1679,1085468127255675049),(1682,138550948593688),(1683,1053941280395296874),(1684,1040437628540108969),(1685,1026919682631098536),(1686,98967590600782),(1687,792729753094529159),(1688,1035927975088218151),(1690,98967590600800),(1692,8486367031562886520896),(1695,24181431311148993462222862),(1696,9150620988537844391975),(1697,1094476967924981783),(1698,12322780866295170981919),(1699,100949106358957323512569887),(1700,11437373169657520111647),(1701,10588822941716789379103),(1702,12886179873),(1704,6442835983),(1705,1441214007527989280),(1709,23878056036510077672480790),(1710,2398328957001978265617),(1714,122408351372412926619615298),(1715,1441218407722131481),(1721,123617129618052973334986786),(1725,299615645461891771488432029721),(1727,12323339334091253866510),(1731,1292624905967648790),(1736,1085495067035623600),(1738,3210026233041166532633),(1740,9335137998015349260457),(1744,1085496717980688557),(1745,10551893420373096783894),(1746,86441406191725022686732313),(1751,75263602025642968384438417),(1752,8892357563211104788625),(1758,15906463915),(1759,9150670557278186627245),(1760,129758144053387),(1761,9335137998015349203089),(1764,279803768724178326555694850080),(1767,123314123386407213708361757),(1768,31435871654537908059422734),(1769,157784281120800),(1772,240186664156269352916145717279),(1773,37783396393906147640672288),(1774,37887237359087562859652910133361606792),(1775,29319845682389375690997777),(1776,102814740168782),(1778,15369371760),(1779,8928926761944420720733),(1780,8929043853335708835897),(1781,138554572750960),(1785,255042247670909137507758366745),(1787,68623707732133345900019043124610875426),(1788,138554573144176),(1789,8154420235271450837128),(1792,1116992768381034553),(1793,74960116241692341310070841),(1795,810742502202245148),(1797,1080962878159519856),(1798,105563585888289),(1803,105565599457344),(1806,6862891410292029530143),(1807,131953879081072),(1813,15704997966),(1814,139103456207016),(1816,136355146842232),(1817,15704997918),(1818,16913350842),(1819,128658297012326),(1820,138548935098401),(1821,128655344189494),(1822,16913350686),(1823,1085473625417654417),(1824,102258474082319),(1825,1134975281120272399),(1826,10551974491763392094230),(1828,76169447853639547732762748),(1829,1135009372759752872),(1831,10470162465),(1832,1058457524204880006),(1834,83569393803297),(1836,85772108308513),(1837,9335137998015349399721),(1838,279803768576604364068803043350),(1839,1089950282312065105),(1842,138555110080632),(1843,1116976276981882958),(1844,9150422813660022513722),(1845,1135043455740772441),(1846,869290946692645017),(1848,1134992874514653262),(1849,9298122867041077305433),(1850,869295894964707473),(1851,1053957773539303562),(1853,16175112241),(1854,279803768576604378913216659487),(1855,12281905238),(1856,1085463728604979342),(1857,138552827338838),(1858,16926990787607296603275286),(1860,1058470170803527819),(1861,12322861933837510909966),(1863,100949106403997718168084494),(1864,1135006073687965811),(1867,255044967790932805512935850016),(1868,8929278091646307811466),(1872,102264246001680),(1873,12483190880),(1879,16912375904),(1880,1134992876326101017),(1881,1116998823010697336),(1884,100949475365900790123339790),(1885,188030850195478),(1887,106114751733806),(1888,138555109081203),(1889,6789226075724599992455),(1890,133605428486346),(1891,9298240006267967332527),(1892,131953878524016),(1893,9150548929847785488473),(1895,126456320385126),(1897,1139543212648112304),(1900,15704997984),(1903,16912375838),(1904,864793394580627612),(1906,1121502421430042769),(1908,1139539913173713066),(1910,8892168412026620747834),(1912,8855473083357954695207),(1914,1080949679992610849),(1916,255039526444008785631066185753),(1917,1121528814205796521),(1921,96768432914478),(1923,1292580927314640918),(1926,569517102317698549896393785358),(1928,255039526407083772286255489046),(1929,10551893412126692392977),(1933,475422173577717847109814812808),(1936,12322785372643577421855),(1944,238048629882912),(1948,226503757791264),(1950,2398292919958622126094),(1955,1139543208419590174),(1959,9187505471138766872729),(1962,46848790428935384109146126),(1968,1585388571379499040),(1970,8670866033785418596487),(1973,1116998272918601785),(1976,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30bc62a826d0b7d 0x238464681671456 0x154769843513fe 0x166c012891718b6) (w 0x62a0b3c0530046 0x22414682d71b0e 0x8c03782530832 0x6c608983ca8353)) (q (w 0x9415982b9185d 0x6c60d882d0836b 0x3b2111c1b71cd9 0x82c07642b38c46) (w 0xdcc12c42c78412 0x7fc40d4259804a 0x10fc451805300b2 0x9413e893304b2))) (q (q (w 0xab444480231042 0x50a0ffc8f311c2 0x50e01188a7099e 0x29242e3843507c5) (w 0xdb4044836b045a 0x94c6788a0b1876 0x208448b8143150a 0x238415680250046)) (q (w 0x206c04881048287 0x1f5415281bb0f6a 0x291402585290aaa 0x127432683851272) (w 0x7fc45188a700a6 0x23840a1893304b2 0x12e01182ad1112 0xf345bb80010809)))) (q (q (q (w 0x282457187050e12 0x2c3c26484fd1672 0x28cc4df851d0a36 0x1bac37886f31422) (w 0xcb452f4001887e 0x41624e88210736 0x24e4082800111c1 0xe4029864d0fee)) (q (w 0x208448a88cd1146 0x12c45d80230af6 0x18945244105893a 0xc0c470843f07c6) (w 0x94c61d80890832 0x8c4108105150a 0x14fc4444105804a 0x10640f682c705ae))) (q (q (w 0x20841298c3b051a 0x2f7a0a1c0250046 0x5040ffca9d17ae 0x166c76981290172) (w 0x24e40a188a702ce 0x1274082893314b2 0x22ec0118821122e 0x2e40ff41058096)) (q (w 0x2e62cd8ed30252 0x2241ff8c0b11c1 0x8c4108a9f146e 0x15dc4924143804a) (w 0xcb4444862311c2 0x208448a88cd07b2 0xe6c1058de883ff 0x22437a89250522))))) (q (q (q (q (w 0x2bfc5758741078a 0x13d41ff843f197e 0x116c27684f311c2 0x50c1c682f703fe) (w 0x208448b80b91266 0x22ec47980250046 0x228c32688a70096 0x14c02c89390072)) (q (w 0x3b0c15940b9820a 0xcb43ea8889058e 0x2084012839b1ace 0xe34181830706ca) (w 0x5040b389330286 0x12c45d88210172 0x16449c8039114e 0x6a2025c10500a6))) (q (q (w 0x222472f881b0226 0x238403a80eb07c6 0xa341b580330e8e 0x94c2008c3b0112) (w 0x414479804b150a 0x940118821122e 0x397c21f80a68097 0x19740f24075804a)) (q (w 0xe743c7893b0de6 0x6d4616893306ee 0x208401280a90582 0xb52053c04b052a) (w 0x2e613881e106da 0x164c5088d7f1419 0x22ec044878f1e72 0x2e461782b702d6)))) (q (q (q (w 0x8c41080250b62 0x1d40538271052a 0x379c28d40a78096 0x3fc4df83751276) (w 0x23c15d86f3185e 0x9403a80a71266 0x238402582711042 0x30b40488138811f)) (q (w 0x229c02580251176 0x7e449240a7811e 0x21240a38b050362 0x1fdc4518821119a) (w 0x130402580750072 0x3fe04780531272 0xaec15a8c8d185d 0x130427a80011266))) (q (q (w 0x1bcc4df851d0a36 0x20840128915119a 0x193445380230af6 0x24e401c87f71146) (w 0x12c03a808f00a6 0x23cc1ce80a6804b 0x2084012881b01fe 0x96470804b052a)) (q (w 0x117a025c20d1a21 0x16f45e740758e46 0x960128902811f 0x16e2053c4b1030d) (w 0x9207fc635072a 0x184c01241058c36 0x50e72a87cc8273 0x1ad20b3c61d0049)))))) (q (q (q (q (q (w 0x50c3e283870c3a 0x1e820a1c7cd1cb2 0x1b6c3db41b199fe 0x7965088f20836b) (w 0x20743db81a11209 0x24042aa85e283ff 0x8b64828bfd11fa 0x9663e98107110d)) (q (w 0x7bc6a4821f050d 0x1a9c36586a51396 0x87e6a288c083df 0x2714152c3a90756) (w 0xb5630b801e85a3 0x10b216cc5db0271 0x269c25b42f7878a 0xc2e2ee802485ff))) (q (q (w 0x310a19dc0911d71 0x110c0494237846e 0x2ad447a409391ca 0x24d430083658226) (w 0x30cc28987b7117a 0xa4c14680a100e2 0x20741b58b1d11c6 0x2b34445891b1776)) (q (w 0xe564fa8f128527 0x238c0cf836586ca 0x222c40e836b05ae 0x1edc147807103da) (w 0x241098227144e 0xd921cbc293159a 0x22f41b887f90326 0x289c03887b7072e)))) (q (q (q (w 0x7b41098227051e 0x222c471881d0526 0x241b582d7159a 0xa4e14a828c8327) (w 0x33ac542837b055d 0x296a1b2c2030066 0xa4c04489b30226 0x222c5dd83650516)) (q (w 0x286452d428b959a 0x1bac63886a1036a 0xa54138839d19d6 0x2eec445881d0516) (w 0xecc3db428b959a 0xa2c13c819f06f2 0xa2e40e8bbb117a 0xa2c6188d2f1d65))) (q (q (w 0x64c4d18bbb1236 0x29e4011419386d6 0x1edc0cf84430f1e 0x24d440e8d1b0146) (w 0x82445e863f0526 0x238c48d8759055a 0xa2e005819314e6 0x23d408982b90351)) (q (w 0x6b40b5881d014a 0x33ac45e89051802 0xdec1b986670ff2 0x8c732858d06fa) (w 0xb9c0c98a731236 0xa2c3bb82eb1116 0x6a435c80228353 0x64e1b5819314e6))))) (q (q (q (q (w 0x37e4f7857f01bd 0x2eec0b58a9f19d5 0x352c50c41a984a6 0x2074310827911ea) (w 0xa340f6820b1116 0x33ac759827106f2 0xdac16b8bbb0326 0x82e0d4808904a6)) (q (w 0xdac15386230eb1 0x2f5415c861b0352 0x6a6129820b0326 0x67e45e819f1e79) (w 0x2d6414a80b91862 0x22440e80a5054e 0x6a403681411236 0x84205cc7b704a6))) (q (q (w 0x6a403680b90146 0x94c1608c3a8173 0x67a105c0b90352 0xa9c5ac8295057e) (w 0x22405c820b0f6e 0x6a440e82530282 0x317423980228173 0x2e40cfc159001e)) (q (w 0x28c05087768353 0x82e1b982ae8143 0x82a108c61d0045 0x2e4108420b8172) (w 0xa2e05c802284f3 0x199428983691875 0x50406f8935011a 0x37e471892f1236)))) (q (q (q (w 0x144c65685e918b9 0xa4c30089348527 0x222c089839503da 0x23433282d705da) (w 0xa2c06f88e31236 0x82c45e827911ea 0x6a405087b703fe 0x373a050c81d0172)) (q (w 0x2740c28d030782 0x6a64ae854681bf 0x7fe472864b11b9 0x3354105c64b1241) (w 0x291a13cc1ff078a 0x7160e181c50382 0xb52145c2b519dd 0xdcc76f42938226))) (q (q (w 0x14a176c6511c82 0x27c32488e506e6 0x25c2176c02505da 0x2dca1b2caaf1ce2) (w 0x1f24199836506e6 0x29421b2c8e31cce 0xccc4ba89f906e6 0x20743de8cdf09a2)) (q (w 0x2e940128365013e 0x20721b2cd51055a 0x6ec1b243979946 0xb3c176818f0372) (w 0x11bc01241b9980e 0xd9630f802485db 0x92174c2e90049 0x172c30643a18bda))))))) (q (q (q (q (q (q (w 0xeee4d180248767 0x921e5c5e50049 0x178401243cd8bce 0xbce2e582f287a3) (w 0x921ecc4730049 0x172c31343db8bd2 0xbbe177802487c7 0x29ca1f3cab50049)) (q (w 0x172c5b843e98b96 0x10065a7802487d7 0x2e0221dc5cb0a1d 0x172c5b144438b96) (w 0x113e59b8024889b 0x92237cb0b0049 0x172c5f5447397fe 0x120e2e5860e88ef))) (q (q (w 0x229a245cd430049 0x17ac01244958b96 0x10362e5840c893f 0x162258c5cb13f1) (w 0x3b1401240598b96 0x143e2e587588a03 0x3a62288cacd0049 0x15f401245598b96)) (q (w 0x5ce2e581728ab7 0x8a2b0c5cb132d 0x172c35a40238b96 0x157e2af80248acf) (w 0x133a2bcc5cb0b05 0x172c31544cf8b96 0xe62e580388afb 0x921aac3550049)))) (q (q (q (w 0xb7c01240298052 0xb7e2e58a48804b 0x6e22c1c5cb0cf5 0xafc11b41b98b96) (w 0xf4c5f08d90846f 0x27d40c64597896e 0x16f62248d148b33 0x205a2dfc43f15fd)) (q (w 0x200a2e5c7f3032e 0x192444645cd832e 0x220426a85070bb7 0x21d403e839a89ab) (w 0x1bd44ff84db06e6 0x12e427a85190e82 0x21f42e6888110fa 0x13563f084d50bb6))) (q (q (w 0x8a2eec3730bb5 0x2234440896b0162 0x443c40b18c92 0x160c1cd888710fa) (w 0x21dc43f80230c9e 0x2234445849d1102 0x1f8440181950c92 0x177443a80b105fa)) (q (w 0x28d401140b18c2e 0x25ac3e08d7b110e 0x21d444584b91102 0x15545e98b888bc3) (w 0x178422688870546 0x21d40d68649111a 0x1884441887d0bba 0x2c410e86171116))))) (q (q (q (q (w 0x2c63f084b909aa 0x15f2226ccbf10f1 0x258c01140b18162 0x191451a44d58162) (w 0x10d444384d50046 0x220427a84b90a3a 0x220a226c4b9089a 0xa3c5ea80891812)) (q (w 0xa54151821d04a6 0x177621f839d09ab 0x28d41dc84070875 0x2ef443c85dd110e) (w 0xdcc43a837706f6 0x284432888730046 0x11343a087350dea 0x13d4058801f1102))) (q (q (w 0x15f2226c7e10b9a 0x12e456a45cd86e6 0x13541bb8bbc8bbb 0x221c21f837b0bba) (w 0x1cd45088881146a 0x6b4011857d0a32 0x21d425c80b1003e 0x11363f0844d0b9a)) (q (w 0xee420385070875 0xee422688788773 0x176c43e80b10046 0x19241be888c8163) (w 0xd4a058c0b10072 0x2f243e04353831e 0x200c0cb887c8877 0x99c1c38874889b)))) (q (q (q (w 0x113622687e089ab 0x32ec3d044d589aa 0x2e9432581d48a0f 0xaf4443885510f2) (w 0x7c1338875059e 0x220409f84b912d6 0xa5426a888d031e 0x99c43a41d590fa)) (q (w 0x3d42e6c2c309ab 0x2f4061808303aa 0x113205ec44d031e 0x5c467a417982f2) (w 0x4fc1f983bd0912 0x109c0c7888102f2 0xdfc16141d5889a 0x2ec22684d50587))) (q (q (w 0x2f60c780bd03aa 0xfd458a80b10a01 0xcc018823b027a 0x99c43a844d179a) (w 0x346441343f3831e 0xd4c0bd816f07e6 0x3c411f826710ea 0x113405e80b701ee)) (q (w 0xc441340b79102 0x377409a806d01c2 0x63c44081d5016e 0x31205bc0bd089a) (w 0x5be226818f0586 0x21d40b7817d09d9 0x209c07280e104ce 0x4d401880b7089a)))))) (q (q (q (q (q (w 0xf9a072c0bd031e 0x1c403681270162 0x4d401880e5001e 0x1b605e818f027e) (w 0x2dc0c781790189 0x1b407a85cd00da 0xe0c13b406d889a 0x1134133887500da)) (q (w 0x11345e684d480db 0x10ec283806d009a 0x9c4082843c80db 0x368402940b18272) (w 0x185405883e90046 0x2f60d68896816f 0xfa46288cd70045 0x2de05880b706f6))) (q (q (w 0x1632072c0230161 0x2dc2e180e50a92 0x2de2d3827104da 0xbd205ec0bd0fc5) (w 0xfa072c1df0496 0x16ac2ca403f865a 0x204c0cb87ee81eb 0x13c2c2412791f6)) (q (w 0x4d6167823f077a 0x3c043816f8a06 0x169421185c482f3 0x5e40c8417b859e) (w 0x2dc727817b024e 0x39620bcc50b1a9a 0x21c0bc880f02de 0x393c05b812702f6)))) (q (q (q (w 0x5be007850b1a9a 0x5e61ee8041027d 0x7561a4834f0021 0x75409f838114e9) (w 0x124424b81790e66 0x4d4027856e827f 0x396409f823f077a 0xb3c093816f101e)) (q (w 0x2dc0c78e4f02f6 0x7541d3413f9a9a 0x20f40cb876a82f3 0x37ec0188c6483ab) (w 0x21c0ea8041026a 0x2dc09f819102f2 0x393c09382cf02f6 0x4d60b7818f1a9a))) (q (q (w 0x5641e81a10029 0x49a09ac50b0269 0xe0469a413f8a16 0x3a8a0b7c3851cda) (w 0x1f8a0bcc373032e 0x5e61b981790ca2 0x5ee1c28e6d19c5 0x35341b981790961)) (q (w 0x7563338a9a82f3 0x10fc6fb847d0a55 0x280426f424b93da 0x119422c81390e6a) (w 0x1c8c20283b10826 0x10c45cd805f0e1e 0x1b443b88251282 0x10fc2bd8167003e))))) (q (q (q (q (w 0x32fc0298a0080bf 0x1b402f8a110e6a 0x11ec295405f82ce 0x21d42b1885484cf) (w 0x1e8414a82cf0582 0x7e421a844100aa 0x220c10c81391402 0x209402f8887020a)) (q (w 0x42c439806d10ee 0x17e43e8167003e 0x17c1e281051105 0x339a02fc167003e) (w 0x7543ae426d996e 0xbd63bd89128587 0x244a1a9ce910271 0x4fc4f243b19cf6))) (q (q (w 0x236441182f4827f 0x12140d28a3b07fe 0x20e428c87351422 0x4e40b3890b1d96) (w 0x78c29a81e9020a 0x4fc32888fb03ce 0x4fe44d89e509ea 0xbd614a82a31bc9)) (q (w 0x79c0f4813f0465 0xc44056413f93ca 0xc4641c88810467 0x4e40b383651236) (w 0x1fbc0d689e509ea 0xdcc61f88fb06fa 0x79c0f481e3027e 0xe8c61c43e78c9e)))) (q (q (q (w 0x139c1ff86251072 0x1d7410e87ef035a 0xf9c48781a511b2 0x23ec29c837d0a6a) (w 0x279409f8373187e 0x7a40f181e71216 0x37241d889588747 0xe8c4408e0303ee)) (q (w 0x1fbc0d684f51216 0x79c1b98c3f11f6 0x1d7410e858d047a 0x7a41f3890f11b2) (w 0x4fc1be853503c6 0xe8e48d89e50a72 0xe8c31186210621 0x6b44f284f51236))) (q (q (w 0x30fc47d837d0fde 0x7a40f1813f06e6 0xbd44ac431183ce 0x1864485888103ee) (w 0x8f410e83110c2a 0xf9c487858d0eba 0xdf461f87ef035a 0x14d40f4813f06e6)) (q (w 0x23ec29c81e703c6 0x78c0f38353027f 0x10fc46c42f583d2 0x10d429b88fb1226) (w 0x7a474881048623 0xd4e09f81e703c6 0x78c0f3813f1d21 0xbdc46c43a383d2)))))))) (q (q (q (q (q (q (q (w 0x243c50881a507fe 0x3b2c28e864b0e6a 0x242c1d181671072 0x23ec29a831106a6) (w 0x79c0f1813f10a6 0x392a0d2c2f503d2 0x4fc0f381e303d2 0x1d0c0d2812706e2)) (q (w 0x9941244127834a 0x69639d883c827f 0x24f20f1c7650b71 0x5439941e78602) (w 0x20140ce87c2802b 0x72c0e7859083d3 0x23418182f0839f 0xbde1a789c685eb))) (q (q (w 0xc0e0938383186d 0x255c40a8b0511f9 0xd4e39880228623 0x38d21d1c2bf0439) (w 0x49c1de43b18cca 0xf9e093898e877b 0x27fa1f9c12712d5 0x49c52043f5824e)) (q (w 0x4e09380128847 0x32008c1270021 0x49c5c2400d824e 0x10ee0938864884f) (w 0x142221ec127128d 0x49c5a3444d824e 0x1226093850c890b 0x11ca248c1270f11)))) (q (q (q (w 0x49c5474473824e 0x13560938bde892f 0x30da26fc1271861 0x49c67d4501824e) (w 0x14260938d2a8a0f 0x552286c12710d1 0x49c6d84155824e 0x14de0938f4e8a6b)) (q (w 0x2a9a11fc127047d 0x49c6734539824e 0x158e09386e48a93 0x18fa2b7c12718d1) (w 0x49c1ee4585824e 0x144e093851287bb 0x160a094c1270251 0x49c0374583824e))) (q (q (w 0x121e093848680df 0x3f2093c12704d9 0xdcc11b40fd820e 0x8de0b3801e820f) (w 0x4b2136c6a91699 0xf9620b812b07ca 0x13d46468c7500a9 0x146440f8435130e)) (q (w 0x105e26083210a3a 0x147646181131d75 0xa9638c82a51011 0x23122d2cd451011) (w 0x15ec2ae45a78346 0x88c1bf83028abb 0x2a1444845ab857e 0x1e9c35582c115f2))))) (q (q (q (q (w 0x53404480910e5a 0xeb41d481130b0e 0x53431088c2829b 0x157446487e7032e) (w 0x298c01f414d918a 0x170c76985530912 0x88c280403f8b36 0x1f1c15f838313e6)) (q (w 0x63c0d1819d1152 0x2a1401c81048913 0x22404887a70582 0x122431088c30b0e) (w 0xeb41d488c5029a 0x536460855d1192 0x3aec39489c5043d 0x216c31088c30226))) (q (q (w 0x20241d583a9029a 0x154c06d87a6829b 0x10b42a08091086a 0x1ca44e2898b0866) (w 0xeac1d481131d76 0x53446388c3075e 0x59c46080db9012 0x2342244c651043f)) (q (w 0x1224448805d0c92 0x87e0a6821f07d2 0xebc2a382a50ea5 0x87c42d81f70752) (w 0x169210fc14d118e 0x151c3a987190756 0xea41d7885b03ee 0x536460814d118e)))) (q (q (q (w 0x87c011816701b5 0x1bc206dc14d1182 0xa8c2d3839f05a2 0xcb440480db1196) (w 0x1cac460414d919e 0x169c30b88c30226 0x202442d83ab0752 0x216c454814d1152)) (q (w 0x87e4a088c4829b 0x4e446742a58e32 0x10fc64484c10c92 0x23141d683ab0752) (w 0x230c0a6837311a2 0xb4606d88cb1182 0x2344244c64902cd 0x5360a682d106e6))) (q (q (w 0x2244168c65102cd 0x1474404414d829a 0x1ca44e285a48a83 0xeac1d4814d0a82) (w 0xea412e414d90b6 0x534460425d875a 0x2ccc50a8540829b 0x271410f43ad919e)) (q (w 0x2ccc1528752843f 0xeac1d48053119e 0x36c46588c7075e 0x185c467455d9182) (w 0x250438a8ab71666 0xebc1d583a9118a 0x230406d88cb118e 0x10fc0d68b408b4b)))))) (q (q (q (q (q (w 0x142c46287e71282 0x169e1d583a909ea 0x169c1d6855b0119 0x192c46883731152) (w 0x232c1d783a91192 0xea415243ad81b6 0x230406d88cb0756 0x1c544f38540854b)) (q (w 0xeac4c980890866 0x16942ae88c1029a 0xa943a9854703da 0x150646383a9075e) (w 0xeb22adc64b1192 0x169446088c70a82 0x4c37443ad8aba 0x191c3d38d110572))) (q (q (w 0x314c2c9828d06ee 0x8c3ae86b904a6 0xdcc45483ad07d2 0x151c0f6855b11a2) (w 0x157415287530eda 0xebc1d488c71182 0x5360a680db1196 0x202428e821f0e51)) (q (w 0x36c46583ab0752 0x36e460814d0c42 0x21da0a6c619119d 0x233a10fc0db06ca) (w 0x189430c88c304ba 0x53212ec0db10ee 0x1742c988cb1642 0x8c1d783a90eba)))) (q (q (q (w 0x224406d88771182 0x87c32488d10ca2 0x1c544f3825c829b 0x23040a6885b1a8a) (w 0x231440483ab0752 0x188c10f88c707d2 0x72206dc0db10ee 0x82435c8b5702b2)) (q (w 0x4c45cd807a829b 0x3a8c02c843f0556 0x252c38c8b230ef2 0x15541e285450ea6) (w 0x31c3128bb706c2 0x20a441580531746 0x19440f68209029a 0x36c29e83e90d72))) (q (q (w 0x15dc2e78b3a80f7 0x12c2104c43f0aaa 0x3a8c02c82090346 0x14c5db8651111e) (w 0x18941568ba306c2 0x1ae46f08b5680b3 0x219c26080b8843f 0x87c68887a90c32)) (q (w 0xab470688d511a6 0x3b1c1be89930c4a 0xa543ae85930b62 0x203a10fc253051a) (w 0xf145ab8d4d1eaa 0x10fc3aa88e70146 0x22414a821f0bbe 0xdf4146859307fe))))) (q (q (q (q (w 0x1d7463386251326 0x1ec02c82531d8e 0x14f41f485b10d72 0xdcc4574059855a) (w 0x19dc03a407b920e 0x87e11f85c480eb 0x62212ecdd3030d 0x73445042a592be)) (q (w 0x3b3c328802300b2 0xcb4312888c8753 0x272c53586348757 0x67448343ad92c2) (w 0x15c21f8906875f 0x1b344b687190eca 0x2fdc670823d0512 0x8740fb834b0c2e))) (q (q (w 0x125401183e91d8e 0x207c04f86491252 0x8c1f48ec7043a 0x19244468621092a) (w 0x3b0202bc64911ca 0x239475883130c2e 0x47c10e856703ee 0x18844948023006e)) (q (w 0x192424a881f02ae 0x13a453687fe8a3b 0xa2411e859107fe 0x27c0c486a70d96) (w 0x3d922a0c14103ee 0x13a415d84b70a9e 0x15161298c6716b2 0x32f42adc54111c9)))) (q (q (q (w 0x207c28e8545043a 0x24a425c849502ae 0xfa40118649111a 0x10dc28d451d8c42) (w 0x241c2648dcf1412 0x1fec29181450cd6 0x36c04f891d10a2 0x22fc1d586828993)) (q (w 0x1e4c06684c906e2 0x19fc1eb80170312 0x27c14486cd137e 0x13261b888be8757) (w 0x32f4483855d8346 0x1584760823d0756 0x12dc2338617077a 0x23941f48731092a))) (q (q (w 0x7dc01184b90a3a 0x192444686211252 0x109c21a812e8757 0x15846de8cbd120e) (w 0x119c27684f3089a 0x27c1d583cf077a 0x18841f48731092a 0x1924011851d11ca)) (q (w 0x15821d5c649103e 0x278a213c02304a6 0x39aa2bbc19b0656 0x8741d5811f0c2e) (w 0x12544e8851d084e 0xc4a1d5c0570c92 0x185c1b88ec1197a 0x159c40f8577117e))))))) (q (q (q (q (q (q (w 0x125447280fb0236 0x3bc40f451d8c92 0x14d416587b9117e 0xdac5dd8e9101df) (w 0xfb45c685c71b7a 0x147425b83d317c2 0x192449484b903ee 0x18841f480231b42)) (q (w 0x56423884f30016 0x1144052451d892a 0x12dc0b585c707a6 0x38c0478e910a26) (w 0x94c20c875d1776 0x564238851d043a 0x15c6d083ab0016 0xfa425c84950046))) (q (q (w 0x15e324888d0c42 0x3c12b815b0ac1 0x189424a802300ae 0x144c05582fe80af) (w 0xfa42c68ec7011e 0x2c60084710c42 0x10642138bbb01c6 0xbfe0118625092a)) (q (w 0x214c07780ab0b2d 0x18841f489291b42 0x38c16f800b1802 0x12541b58bbb0ac2) (w 0x8c3248625111a 0xe92055c2ff043a 0xcf2071c19b0472 0x26d471c40ef8c92)))) (q (q (q (w 0x3be328864901de 0x27c0778c0b120d 0x192447283ff00ae 0x2ac1a582ff043a) (w 0x1502055c649103e 0xc4c3ec83f3023e 0x3be472840703ee 0xfcc04882fd0549)) (q (w 0xafc2a287b9117e 0x30ec01b82c1052a 0x3b0465e80ef043a 0x14a430b892917ee) (w 0x5644e8881f0c42 0x1254055814102ae 0x102c2038625111a 0x2ae324802311ca))) (q (q (w 0x1a942e889610dcd 0x1fec40f87df0a3e 0x1254324814102ae 0x8c055802681df) (w 0xfcc08f855a8157 0x55c0778cbd0fb2 0x874312888d00ae 0x95c54881cb04a6)) (q (w 0x192431089290156 0x3b0401184950a52 0x157428c40ef8c2e 0x1b344df85fb120e) (w 0x13d4472809f0512 0x8f402b80ef09de 0x874310892903ee 0x8c24a80ab04a6))))) (q (q (q (q (w 0x207c3248625111a 0x174436c40ef8c92 0x4040ce89710a32 0x1a41a5419b8666) (w 0x258429e83e906a6 0x35cc3b04069956e 0x188449441cb927e 0x192402b80690473)) (q (w 0x1b2430b8ec101de 0x3be0fb823880d3 0x874312888d00d2 0x2ac011864904a6) (w 0x3bc4464069892a 0x1924129821d0c4a 0x8e624a80ab0046 0x8e41448e4311c9))) (q (q (w 0x94c10e823d00d2 0x2ac01184950c92 0x17444b0863680d3 0xcb414489510d92) (w 0x33140d08c4c8473 0x15c3dc89071d16 0x94c10e809f07fe 0x1a447284950156)) (q (w 0x22fa17fc6490046 0x171476082cf0472 0x2f1c21a80ef0c2e 0x223402b8e7d0696) (w 0x36f41ff823d0c4a 0x2ac129821d013e 0x8c03488e5092a 0x32f202bc2ff0c92)))) (q (q (q (w 0x125402b81a30992 0x207c32489070c92 0x32dc51540578c92 0x2443d182c118b6) (w 0x19442cd86211746 0x8c029808900ae 0xedc1e984b680d3 0x12da055c3eb0886)) (q (w 0x2ac1fa843d07da 0x20ac1158471017e 0x194415c8bbf0522 0x3154043862100a6) (w 0x15c29484cf0072 0x153c25b40ab8046 0x1f0c14a83f30522 0x5e4751849916d2))) (q (q (w 0x152454e84f509c6 0x2e8c04887a30156 0x133c01c80890b16 0x14a462a86250afa) (w 0x1884767855500ae 0x3b240298bb70046 0x2ae328880500d2 0x13d40bc873d1d45)) (q (w 0x33045d184ef01df 0xa3c1488cc90426 0x3b3c2aa803900ae 0x8e62c98053176e) (w 0x9d43b786f50c11 0xa5415e8c811c2e 0x14c5db88050472 0x3b3c32880390fc6)))))) (q (q (q (q (q (w 0x3bc07442398b26 0x2efc147882b1992 0x2443d182390572 0x155405585931746) (w 0x15c31286211d9e 0xe40298bb70112 0x194440280691d92 0x13bc074815c80d3)) (q (w 0x1944720821c8157 0x1cca034c06901d3 0x13c2077c835013e 0x22441a873317da) (w 0x36f4274856082bb 0xedc1e783eb096e 0x16ca11ccc0100ae 0x252c3b285b5133a))) (q (q (w 0x237c69885551442 0x203a147ca6f11b6 0x206440e8555165a 0x166c147809f102a) (w 0x32c460380890b26 0xec0178993043a 0x324c25b8087077e 0x127411c842309aa)) (q (w 0x189420383ff0112 0x18841f48c530c2e 0x1a4600815d00ae 0xdcc78d402f8046) (w 0x89e01e820f044e 0x89c02183770019 0x10e044821d180e 0x10c0b583770a91)))) (q (q (q (w 0x12ac2548c93010e 0x30040ae802f07e6 0x314c31284070112 0x8c034862107d2) (w 0x89c603402f80ae 0x2240058427043a 0x2fc0dc81bc8473 0x21c0448c0704e6)) (q (w 0x264c0b582128373 0x8e40dc821d0427 0x12dc1f9843d07f2 0xfd427386250112) (w 0xbc285808709c6 0x1a431083e918a6 0x8e6011840700ae 0x7dc147c7371a61))) (q (q (w 0xc141b5823d12b2 0xa5416980210276 0x6e413980bf0376 0x84c10e8c07174a) (w 0xfc41f683ef135e 0x21c11c84ab079e 0x142c1fa850302f2 0x1894629802f09ce)) (q (w 0x22402b862107d2 0xbe011840700d2 0x84e249809f08d5 0x2fb4633820d07d1) (w 0xfcc02142399326 0x4ec11340438c4a 0x10c25b846701f2 0x83c0f0837d04f6))))) (q (q (q (q (w 0x162c6298625147a 0x301c02b83e915fa 0xbc5488239043a 0xec011808900d2) (w 0x125a016c621005a 0x125a01dc4af079e 0xf402283bd08ce 0x18841f48afd0076)) (q (w 0x8746038057005a 0x1a40178a910472 0x87407780230112 0x1a40178a910472) (w 0x73a016c0890046 0x264c278402f9522 0x22439981c9106a 0x84c04f83968077))) (q (q (w 0x12b425a81190926 0x309c28486210c2e 0x35441fa837306ee 0x314c342803d980e) (w 0x8742948c010236 0x300420c850b02f2 0xbc203803b02b2 0xb402b802317d2)) (q (w 0x10e268819a805f 0x201464c84f51d46 0x48c08d84ed0afa 0x2edc415847101c2) (w 0xb4017865100a6 0x84c7428396805f 0x7dc5d28c2700fa 0x2e9431086170622)))) (q (q (q (w 0x50409280fb1aa2 0xdc10e8d511cb2 0xbc08f81570046 0x32022c435005a) (w 0x2ec0228c8d059a 0x8746038373037a 0xac08f8089006e 0x8c02b802f005a)) (q (w 0x15c1bd8157010e 0x1141bd81b8808b 0x47c01b821d02ae 0x15c017802d0056) (w 0x1684361402b8046 0x139c01340458046 0x8c02b80450056 0x12cc276402b86ce))) (q (q (w 0xf2022c02d0056 0x4940058561049e 0x2b6c01b821d023e 0x142c0bc80230056) (w 0xb40178057008a 0x19dc170851e8057 0x10a01ec0db1a06 0xf444b80db1b9e)) (q (w 0x2b6c04b83bd07ae 0x32645d187e3069a 0xe4660857d100a 0x14c5db88291132) (w 0x5c092811f0056 0x1944011802d005e 0x954013402b80ae 0x8c015840b01d2))))))))) (q (q (q (q (q (q (q (q (w 0x95c7748bb4804f 0x8c015840b004e 0x2eec2a4402780ae 0xae129816b153e) (w 0xa22016cbab073d 0xb41518ef10d06 0x189431083730042 0xbe23480f2805b)) (q (w 0xf7a01ec1df0499 0x286418c8d4900b6 0x36c35586e31662 0x1a61c18e48808b) (w 0xaa05dc3af103d 0x286459880890282 0x96436984d281c3 0x61a074c901093a))) (q (q (w 0x2402077c31513e2 0x21aa079c4f5010a 0x15da08cc9cb0c42 0x65c48041238202) (w 0x387a092c7f51032 0x564764413b82b2 0x25c04e807482d7 0x1a944f388df0c06)) (q (w 0x59c47881131662 0x20640a08845018e 0x36c0b5813b110e 0x237c098890080eb) (w 0x59c47840978226 0x279c0298935012e 0x50403a81890d4a 0x221c491881902b2)))) (q (q (q (w 0x544092816b0276 0x1d60ac8ec9020a 0x22e204bc29514c1 0x259c6f540c7848e) (w 0x21209dc3d900ea 0x1fd40928af912f6 0x13b427a89010276 0x24d445083d900ea)) (q (w 0x59c47888190226 0x4ee1b2888700a6 0xeec2af858906d5 0xf64279813b0016) (w 0x3c62e800f00ea 0x18da09dc3d900ea 0x3b2409d416b931a 0x46437780ac82f3))) (q (q (w 0x221c123834b0586 0x3c31083e918ba 0x1d430b89350276 0x22e41b980568233) (w 0xbac16b813b0232 0x24d208cc17901d6 0x199c119858d1516 0x36ba0cdc4f504a6)) (q (w 0x8cc3e98935090a 0x221c1bd8e0b1b2a 0x13d420f82d70696 0x1fd445c8901035a) (w 0x377c3d9834b12ce 0x22e40d6819b043a 0x259c1b987f51202 0x317408c88f10696))))) (q (q (q (q (w 0x13d444383ff11be 0x2a6c17582e709e6 0x3745f480eb02f2 0x4ec03a800f0016) (w 0x1f4c21a83c681bb 0x8ec321853707fa 0x8547788959052a 0x15c444383d50c06)) (q (w 0x23c410e86190c2a 0xacc4434119847a 0x46449a819b8466 0xddc1278e0b00a2) (w 0x135400588f106d6 0x24046ef87b31172 0x87454d84f50696 0x13cc1ff819f0832))) (q (q (w 0x14609d807511be 0x111c1b5823d0059 0x14431280270c2e 0x87409d834b06e6) (w 0x1d406e819f0832 0x5cc30c80e8805b 0x146271819b126a 0x3a62778dbd0cd1)) (q (w 0x23c409d800b00a2 0x2b6c23683bd08e2 0x13d4074405180ea 0x93c705890100a2) (w 0x22e406e836b06ee 0x67c03a802d06e6 0x22e2016c13b0696 0xb41b9837d1dea)))) (q (q (q (w 0x13b2016c13b0696 0x1d409d802d0906 0x221c311892280a3 0x1f4c08180e30436) (w 0x13bc1de83ff02e6 0x106410e88f10772 0x22e47058819024a 0xdec1bb84830766)) (q (w 0xd2c016837d06e6 0x237c09d8075033e 0x374028846d08e2 0x3f2028c179005b) (w 0x253450c407583ee 0x36c12140dd815a 0x1e06d800681c7 0x19da074c0db0ce9))) (q (q (w 0x36c37e410381b6 0x49606d87008233 0x2b8a09dc0db1411 0x36c5d7417381b6) (w 0x66e06d8b3c82f3 0x155a0cfc0db1495 0x36c6b241ad81b6 0x34606d80d08373)) (q (w 0x373a0dec0db158d 0x36c34c41c981b6 0x77e06d869a839f 0x148a107c0db0995) (w 0x36c06c421381b6 0x7e606d81f881b3 0x13da10ac0db0b79 0x36c331421b81b6)))))) (q (q (q (q (q (w 0xd606d8034844f 0x29a000c0db0001 0x36c06f40a781b6 0x8e606d824a81bf) (w 0x1d8a06dc0db07c9 0xab4622424380a2 0x6460c88480848f 0xc0a01ac52f0069)) (q (w 0x130c33e42238446 0x44c7838b308497 0x107418e881c849b 0x9ce17684ec84b3) (w 0x1f6206dc33301b5 0x1ee445f806980d2 0x38e40d081a3033a 0x58a13dc81f120e))) (q (q (w 0xa4647b881f0226 0x1cd44bb861903cd 0x207c0df8c091422 0x22fc47b84410152) (w 0x2a6148888d055a 0x18da092c1250eb5 0x3a020dfc32d0ba6 0x32e428c42918146)) (q (w 0x1bcc4f689bf0946 0x7405342b38dd6 0x2c8c09680c9094a 0x2d3437086950cfe) (w 0x640e7401d8202 0x6602d812d0192 0xdfc1c18e6d0f5d 0x223c0d18804814f)))) (q (q (q (w 0x207c0d188be8193 0xb4e21f812e8587 0xb861e284c31439 0x3702175c4c115e5) (w 0x404077425584aa 0x32345de40ef8666 0xbfe15c83e085db 0xc0e08f80410611)) (q (w 0x26f2182ce1d1009 0x39640ce83930c92 0xd6401c430982ce 0x50e18481428623) (w 0x225a184c31102cd 0x6440a1830906e2 0xc2632487fa8287 0xc460b383710071))) (q (q (w 0x381c61c81971a69 0x339472d83e88627 0xc4c5e58142862b 0x172c47f41438622) (w 0x50c1c28056863b 0x10540e8414382ce 0x50c18883810a4a 0x34d20a1c14306da)) (q (w 0xb1465987af0342 0x4400a42c58596 0x68440f4015801a 0x1432188c9070f72) (w 0xe1c727433d8812 0x50e0a184890622 0x4f41fe86170489 0x136c31283cf0606))))) (q (q (q (q (w 0x165408f844d0082 0x50c0c7868d1a9a 0x299c325827a848b 0x50c6a6811706fa) (w 0x9140b383f30072 0x45e0a1868d1a9a 0xef400683cf1485 0xd5a040c0830102)) (q (w 0x31430b822f0c4a 0x4dc09e80f70102 0x47c02081170606 0x63c3468d4d0b2a) (w 0x2d5447e40818286 0x3260648896822f 0x1a32122c1430b29 0x9160a182450082))) (q (q (w 0x7dc15180270d9d 0x8bc5df821d0042 0x1b420783570aaa 0x10d431281670c2e) (w 0x188408b813d0606 0x1a34122818f023e 0x31c04081430b2a 0x47c09b80f7047e)) (q (w 0x35343468245031e 0x31e04081430b2a 0x135c1f3843d09d5 0x50c040868d018e) (w 0x82040c0c70952 0x85c13d40c78546 0x50c6a6847102a2 0x47e161890681ef)))) (q (q (q (w 0x385a09bc2c10439 0x2f601c8651017a 0x3dc53383550349 0x3534064864d0ca6) (w 0x3260408143017a 0x3de0a18d4d06f2 0x54c26d833d07e5 0x50c6a680c90d1a)) (q (w 0x3c2b0816682a3 0x3240a18d4d02a6 0x54c090879e82a7 0x1a342ca80f70022) (w 0xdd40a8818f0286 0x4860a180c91a9a 0x3243258611023d 0x1dc53381431a9a))) (q (q (w 0x50c064812104ae 0x11d4117853880ef 0xdd40bf8013009a 0x6940a7811b01e2) (w 0x324040818f00ee 0x50c2ca8d4d0d1a 0xb9c017407781ee 0x1a2402683bd0026)) (q (w 0x121c0a7811b01e2 0x1fc04181a507e6 0x35342ca80f700ee 0x2040a1818f0d1a) (w 0x2f2c693402f8192 0x1ec43e8838306fe 0x205c18e81a1033a 0x1de23782f4809b))))))) (q (q (q (q (q (q (w 0x1012026c04d14cd 0x38d2003c0070e16 0x195c27f87f306e2 0xdcc156807680ff) (w 0x13d403f89310046 0x23456282f48103 0x279c27a84a308b6 0x2043f98e450d4a)) (q (w 0x1fc4988373113e 0x221410888ef0226 0x24ba03fc817055a 0x23bc03f84c10272) (w 0x24ba03fc0230422 0x84447784c104de 0x1e408289208103 0x1cd44f68023094a))) (q (q (w 0x44c03f804d0a32 0x23bc40b82ad110a 0xec2026c0810422 0xb6418c40798702) (w 0x87203fc1f71a1a 0x37c57340819b46 0x10c199801d01de 0x12c44148899091e)) (q (w 0x19447518ba30afa 0x10e21a884e803b 0x1fb2041c1f915dd 0x6c06d40c98a16) (w 0x1cd409683170a32 0x27b40a586970dc6 0x1e1458484610e5a 0x36e070821c8037)))) (q (q (q (w 0x37e1cd894d01c1 0x1462015c02b0439 0x1cd4095801902c2 0x1cb44f686ab0d2e) (w 0x1e145848a1d0036 0x38404040198666 0x279c0df84a28037 0x1eea040c9611396)) (q (w 0x1a8439a832106e2 0x1f043eb8d250036 0x6e3de87d9055a 0xf202cc0590439) (w 0x39201ec2ad0562 0x3a40eb40e1856a 0x70c0e0828881cb 0x56009801481df))) (q (q (w 0x21e2078c2c1043d 0x238a02fc11300be 0x96a07bc459010a 0x46e7158e3702c6) (w 0x48622082eb1e25 0x1d2a095c6d71431 0xd82096c1eb0206 0x546089814382ce)) (q (w 0x22ac47180ad10f1 0x10dc27d851a82a7 0x58e107821a82c3 0x5fe0b083350cf2) (w 0xef4094848d09a9 0xfaa0dfc40d1da6 0x110463e851b09ea 0x2e8c7518ea1015e))))) (q (q (q (q (w 0x3232057c4950b36 0x1bcc61a89bf1ec2 0x706056863b016e 0x70437989bf015d) (w 0x1e8c2208495015a 0x224c4528873112e 0x18841b040af8c46 0x2be32880ae8383)) (q (w 0x32347768d991869 0x166c05b85a907ea 0x19440578495041f 0x44df8b60815f) (w 0x2b4000c43f0de6 0x21cc01c87e30423 0x22642bd86570c46 0x22844498897114a))) (q (q (w 0x2be3288495015e 0x3cc41ff871b1841 0x10fc72082a300ce 0x2be0578104848b) (w 0x385a12dc1130101 0x41405e8105015e 0x22940428896815f 0x21407b893484f7)) (q (w 0x14bc2988b06856b 0x41405780228587 0x43e087818a85b3 0x22540488441178d) (w 0xb1c14886250f46 0x229444b887301da 0x162c1ff86511126 0xb641f4859b19ae)))) (q (q (q (w 0xc341c642918046 0x29f411f84e71982 0x160c2cd8055037e 0x1e8c0488e8a85cf) (w 0x284401c82e70582 0x229444b80ad0dd6 0xa4405b8afd1126 0x162c1ff8cd704aa)) (q (w 0x194416c83e90b36 0x91410e40918046 0x228444983e90752 0x9140568872848b) (w 0x224c01c87e30002 0x22645db857b0cae 0x194416c80911142 0x1ee2048c0231d46))) (q (q (w 0x24424a40a98152 0xaec61f40919c2e 0x956798871a848b 0x2bba148c09106c9) (w 0x130421f8a13030a 0x130415980ac830b 0xd8445288970226 0x2440b3829110e6)) (q (w 0x3b4c23942b38282 0xf4466b42e795b6 0xf140c242eb8ed2 0xc0e5178c150fea) (w 0x1f84186c1511529 0x5d44d943118d3e 0x17c14a82bb0582 0xd8417a82e705d6)))))) (q (q (q (q (q (w 0xe24139838b08de 0xc320bac50b12ce 0xc3649e8219065a 0x1ca448289c51045) (w 0x44c47183c5094e 0xffc49389351116 0xcd64cf8b60863b 0x27b437a8735015a)) (q (w 0xcf626085690e5a 0xbd402f853b10f9 0x116c1b0831d067a 0x5d4277827308de) (w 0xc44186850b12ce 0xacc0a3835d0522 0x5d604882d90282 0xb04515803f1dc1))) (q (q (w 0x16fa139c0b70b36 0x13aa159cb510afe 0x87c1fa8be305d6 0x166c2008ed300aa) (w 0x1aa411387f88583 0x59412e84f50a16 0x6240b383610226 0x213448c809102ea)) (q (w 0xa4444582d9124e 0x6d4078821c82cb 0x166c2008165013e 0x21f20b2c0911c62) (w 0x2b402f88830262 0x59c1b086a513ce 0xb6404886a10dd6 0x89e0898130836b)))) (q (q (q (w 0x6d471b8e3b1db2 0x1a944f3816706c2 0x50a0dac09105b2 0xc3604882f580be) (w 0xc34188c1511c75 0x2440b281b5030e 0xc420b2c29102ea 0x1bac350818705ea)) (q (w 0x5d4048816502a6 0x10fc29641538522 0x11e448282b50782 0x222c1e2824d1612) (w 0xb6448c8927126a 0x1a9c4e281530522 0x5d40c386a10e6a 0x4c465f892282cb))) (q (q (w 0x1aa412e41b58982 0x279c39a8165036a 0x17c0c386a50d42 0x5d416c816706c2) (w 0x15ec0a980910522 0x3dac02f825c82a7 0x54c0b383610122 0x54e048829102ea)) (q (w 0xb5c1968ae906c1 0x38c40468e3b02ce 0xcb40a8825c82cb 0x5940a9893d111a) (w 0x54e04881750522 0x1a051c0a30439 0x3024219841100c6 0x8ca0b2c111000f))))) (q (q (q (q (w 0x229444b88951bb6 0x2440b3417586c2 0x21cc13a81750467 0x54c326829102a6) (w 0xbac1c5824482a7 0xe2417389670a16 0x223c0a081470fca 0x279c098814282eb)) (q (w 0xa4417a81870d4a 0x223c32688bf02ea 0x24416c88b5117a 0x50e0a988ab115e) (w 0x22ac1b08c470309 0x7e4582417582ce 0x8cc1b041f98982 0x22e41a8817503f2))) (q (q (w 0x20b404888ab0286 0xb6445a88bd111e 0x54c1008153115e 0x167c200823e8123) (w 0x279c22f41438b36 0x5e400387230e2a 0xf140c081830292 0x2ff20a9c02f034e)) (q (w 0x4f404f8dd1023a 0xa5415c822f043a 0x12e422d821702da 0x1040c784a5094e) (w 0x45c1e285950d1a 0x30a0b6c02f034e 0x3dc4044821d05fe 0x5b439686ab031a)))) (q (q (q (w 0x16543468041031e 0x69c1b2805e8187 0x17bc07f416d805e 0x164c4b087650cd2) (w 0x10b457d87151422 0x16cc54180fe82eb 0x1ca44f68a330ef2 0xffc275845b094e)) (q (w 0x5b4061843502ea 0x69c46a83c502a6 0x20ec2078117005e 0x69400b88970ca6) (w 0x24044aa846f18f2 0xe241c58d350286 0x16546a681950192 0x68c05e81d11db2))) (q (q (w 0x24f2061c2d90122 0x30fa064c8a50c9a 0x3fe1c583890286 0x1d943b3823917a1) (w 0x116c10b416d8982 0x19a42f781710df2 0x1d5c285802f034e 0x181c2d982950b26)) (q (w 0x22e41a8855502da 0x31e4417804101fe 0xa408f850b08de 0x311c05e82010c9a) (w 0x3534447882d1156 0x165434682d9116a 0x30c45e88af0982 0x246048802f034e)))))))) (q (q (q (q (q (q (w 0x43a05ec4631125 0x12143e4409d813a 0x10c41e181188187 0x1a9c20289c50e16) (w 0x13ba07fc18b040e 0x1864048410f9576 0x166c57e8a7c8233 0x5d6029809082e3)) (q (w 0xe1415e83810a01 0x7020bcc1bb1cda 0x5e475041818226 0x2254090801d1932) (w 0x2294156862106c2 0x83c750401d892a 0x8c24a80bd0882 0x4ec2ce80aa8243))) (q (q (w 0x13d427e84f907fe 0x2c3c090851b085e 0x1a9c35089c50e6a 0x7410e8da31c82) (w 0x229401c864f0fc6 0x3a8c0c086511132 0x13476c401d9746 0x7600e8104809b)) (q (w 0x29e3cb81b7014d 0xab42be86150039 0x16ac3f0401d820a 0x3d400a40ab8116) (w 0xe9c15b82bd0562 0xaf428040f5831e 0xe0c1bf8e6d002a 0xe41824015831e)))) (q (q (q (w 0x7600e8651112e 0x1dc2026c6530099 0x4862cc818d06b6 0x6f200ec01d0209) (w 0x242a09dc29f0536 0xdfc1c181b71cda 0x237a0bcc687145e 0x1fe20c0c9350262)) (q (w 0x16fc472418d870e 0x79c26983ff19aa 0xc0a0cac36100a6 0x740ca818d070e) (w 0x6561b0814100a6 0x65460b8387126d 0x19440b383610226 0x1fb20cac1470c9a))) (q (q (w 0x1f820dbc1d1070e 0x6dc0ca8219070e 0xfea0cac2ad028e 0x14c3c180c90262) (w 0x2e6423f8172837b 0x10fc1e283c1197e 0x249c48c88e3056a 0x5ce1b0857b003a)) (q (w 0x236c23d85550335 0x21457084450892 0x5cc2608b61036a 0x5ce00e836100a6) (w 0x1cd40b981811245 0x1a844b089e7138a 0x44c59886a50d4e 0x14c00e816706c2))))) (q (q (q (q (w 0x30440dd816e82e7 0xcec1e287ad13d6 0x2cc435389c511aa 0x7440b383610226) (w 0x5cc47e8901120a 0x7e20b7c053003a 0x222c1b08879133e 0x220c412887d02ce)) (q (w 0x14c326819502de 0x13400e82ad0ca2 0x4ee09d899482df 0x6d2096c1c70259) (w 0x249c46d89e70e6a 0x28645be86a50d42 0xc642aa875082e7 0x236c69888e3025a))) (q (q (w 0x5cc04f809b09ca 0xd74029816706c2 0x52c0a4835f02a2 0x2df20a4c57b0ca2) (w 0x5440a488fd1aa2 0x526328835d06be 0x4ea0a5c65102a1 0x13941ad88db11ae)) (q (w 0xc6404f809b012a 0x6d4698413b8242 0x279c4e5813b1a82 0x1cd435386cb0d4a) (w 0xb441b081870d42 0x4b209dc053043a 0x150c04d809505ba 0x2ff44aa81210632)))) (q (q (q (w 0x4ec32888fd1202 0x61c35289cb156e 0x15ec15681490296 0x740b7821d009a) (w 0x17c72e409580a6 0x59c1b08a0110f2 0x14c04a887d110e 0xab40b7821d0ca2)) (q (w 0x740bc4095809a 0x29e0538e4e8277 0x526029818d0191 0x54c21f81fb0409) (w 0xbc0d383fb10a2 0x52e0c1864d0ca2 0xe1c280834f0321 0xaf40c780f513e6))) (q (q (w 0x37ac670814a81eb 0xf409d80a701ea 0xab4036804d0af6 0x6843268053003a) (w 0x1e0a09dc095033a 0x8745be8a2f070e 0x69c089801d0276 0x60c156806d005e)) (q (w 0x6dc1af835d012a 0x35cc387413b828e 0x1de41348ba10c72 0x16e4593841b138a) (w 0x10fc583872913da 0x7f41fd84a502da 0x338413587830982 0x52407a8deb10a2)))))) (q (q (q (w 0x6840cb819d014e 0xbc0d381130af6 0xf402982ad00da 0x547274149803a) (w 0x5240e880f50332 0x1fc20a4c01d007a 0x52e00e8783070e 0x27c4e183870fd1)) (q (w 0x65c0a581f70242 0x1b401781a70226 0x52410e813b055a 0x13404a86510c9a) (w 0x2ff46a8812082a3 0x4ec0a4821d02a2 0x1b408986510c9a 0x13404a802f034e))) (w 0x4ac01d055a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337788649276247780024124473459605533),(1,15704932439),(3,454634856566621551944209795503267858464774),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,869290945887281185),(12,1349331213576545591808247678088578475061616662),(13,343045836691019451219208534286614892052502),(14,127006546542623),(15,14362787926),(16,118210385412143),(17,1917043),(18,71031291772857637833588850),(19,14429347855),(20,1058451475145834560),(21,1058448727105191982),(22,131953945895024),(23,1761313),(26,4132543599405718667321),(27,1058448728514551943),(28,12483534963),(29,8670811968047418490895),(30,1058472369222705325),(31,5132046387853694033956232042569760),(33,596758430023418982762189094944),(34,71946777681972486200700469567958466566),(35,824256599686324359),(37,8671010148973494280327),(38,128655813984315),(40,16107331696),(41,2039994),(42,1139543212648169648),(43,16913195123),(44,8670793936604800802862),(46,9335137998015013806255),(47,71031254910872694150127639),(51,581900130225930512271197724686),(52,9298028294199091101720),(54,12214255649),(55,842269899086766222),(57,9150666050926625734753),(58,93696215596118192817561625),(59,8634067120680888148082),(60,15705055413),(61,102812659482688),(62,1116998272919207993),(63,59489240974877389944358554225391034390),(64,1042382087327481035551121268758),(65,155185875094005305429377127048888541528096),(66,12987052816778924843040),(69,117659959230487),(70,1917106),(71,72846525437937515333279914),(72,136352328269855),(73,623959260669667791305999507473),(74,1080970025923731487),(75,6530440161910302441486),(78,10551893424771143294983),(80,1116995523670302840),(81,79724190687278),(83,7121231421553728749584),(84,623986462644401837423509233696),(85,596751783588165638957184548887),(86,1441218405574565920),(87,1117021915707867322),(88,139104395567218),(89,100616522227758),(91,16980517037),(92,9150643509288452087928),(93,138546786869273),(94,1080966171660525626),(96,66526426882126),(97,1121515617917714456),(99,968379480584626223),(100,138555109621880),(101,139103456157864),(104,56831271426894235268499945912483307554),(106,34457485285851971472023562),(108,15053052125886106181711),(109,708172733762614003680923615263),(110,36573216069575572493426702),(111,4766829299326549916224033975959583),(112,8892366574258851537069),(113,264949393471234821048244518918),(114,2028401908288117789427740214116358),(116,1823976541990764550),(118,1035928528602734689),(119,166029410197518),(120,1085497266796880017),(121,106394327558604793578184736),(122,9334921792243926966305),(123,106394622220108017693286432),(126,11437526309087280939033),(127,84566322326388543257114325661221930566318699504058378),(129,1841990940500246534),(130,1892466),(131,8892384591956231446688),(135,9298240006267967455386),(139,126456722931745),(140,105565600014367),(141,4746653355892925865400590131257366),(143,138551351017505),(144,146093549099859670347962040334),(145,23878683261842329021177881),(146,1625854446699905096),(147,1049437680969285774),(148,1139544862318485680),(149,26296202859673312393682958),(150,4206335084793312657414),(151,63472184558449734371762190),(152,103367622153040725921095702),(153,1917111),(154,139104395960353),(155,132503030603822),(156,2039922),(159,10994750418568285085706),(161,9335137998011188256882),(164,4868360195032398803875932691243039),(165,869296989509247004),(166,8670987630975894544551),(170,8892118859784725340299),(174,80273610948623),(176,12987070831176561827872),(177,8276094665860160089348510792810521),(178,3724368744993763753526966644780789643459313678),(179,1761394),(180,569510453225519528251844984854),(181,1400686012351053880),(182,7484508759695528735564744922619938),(184,9335137998015013716112),(186,12886425631),(189,9334921792243121725470),(191,3925101312742167678799194081404364583195639833),(194,2454451365810391832186183173267483),(200,10470228001),(201,74961887160650264221007992),(207,255045873156951779398740230154),(210,864771402066083873),(211,14362001441),(212,1292589724481404966),(213,139104932995265),(214,299613227610234533879222730786),(215,12885540897),(216,819734300642762767),(217,1139547611097555022),(218,58492968992901483835211836577024311318),(220,14942425704640249831496),(222,103372455771994119438262294),(223,76473708761182569862742131),(226,247723820377620494),(228,15052993577442286829597),(229,20605488376131206670254114306252963874),(230,1080966727188471920),(231,17530678889124769464139782),(232,16912957536),(233,136905037275306),(234,1139541011947020435),(235,122105197422654854925770786),(236,92918531571846),(237,9298240006262598221958),(238,99515601338502),(239,34456525915544701768908806),(241,1855545175863590960),(242,15237370936289686577183),(243,1135043459901522009),(244,837753100084658209),(245,194621209395299),(247,86743637538542289527496718),(249,11437526317883373985814),(254,1135033562417520711),(255,16913350734),(259,279803768244540444497489870862),(260,2454456322406842629050850762940448),(261,128658296512614),(264,168800160858396483458103248428399184838685),(265,1012721392360838498943123038222),(266,2292159902540046377447467346436130),(268,138550948839478),(269,1010265462141132823407404638240),(270,1425454),(271,1085497266796888209),(272,2271889873847502041422045460684834),(273,7121253957153582194841),(274,864791192133902366),(275,846787560677709626745616261151),(276,1916961),(278,614090803521047506708350033967),(280,463043376061025054576750100511),(282,1139547609419481166),(283,12214747222),(287,132505379938449),(289,131950657454192),(291,100611824230464),(292,10994736881380184383498),(293,31133418915283602346598425),(294,26297162157928485549760538),(298,184172560121888),(300,74960485185537028854644766),(301,1042382087327481035551121268767),(303,475403131077349805912721063968),(307,103366958025213128301256783),(309,16912957541),(310,6288161053426657768778425201737759),(311,2040042),(313,23112760260770772640955811565329113669711276990496),(315,869296444452053046),(316,1135035764393566279),(317,106394622548868041376481312),(319,9298023790046486437952),(321,11142342363015744405542),(325,1085496714558021798),(327,8486321985116822626319),(329,1121496366464622615),(338,19647110820264355939172366),(339,9866182799),(340,463043376060961994285355622414),(341,113643491678320666228826199),(342,1581239),(343,138555110015096),(345,279806791481530298336880934944),(352,76473450479717002130079858),(353,1657386792058101839),(354,8892199937224012333089),(355,824254950284402785),(360,1761339),(361,63472774930821286742712334),(362,16711598166),(367,950359589014364275),(368,255044967754003262176997089294),(369,11289920815357093109778),(371,9335137998011658092658),(372,102816485367922),(374,626470506329994807135345901622),(375,102816350888050),(376,837769598330101906),(377,819754100241612915),(378,8670807484237388963863),(379,1085473624411078809),(381,6957173539756478022558477596229657),(382,1116992773347090489),(384,1135024762164027481),(386,837755299107913761),(388,138548935024668),(389,16443531378),(393,810742502202245153),(394,5132046387854321353888271600787571),(397,16913350752),(400,106390084357094681826557981),(410,871582329921244422996807303200),(415,6752323580377926148246),(416,1135035761842987039),(417,1117024663345430617),(418,2398328957002448101393),(419,13097638680886774136866),(421,138554572169328),(424,1080969470195408960),(425,132506319429747),(432,14362820694),(434,1499250),(458,195611150781955346336275677201),(460,2398328957552807952398),(464,1099002567986659442),(465,132504104607790),(470,127243907144476693860114454),(474,103366957998188231465033759),(478,14228750536),(480,3579060206902842753046),(484,132506721067057),(485,15235440754),(486,15235178610),(492,14161174642),(493,14161436786),(494,869296444452053127),(497,1117019165787865203),(500,15436898419),(505,119311441690777),(506,16980353224),(509,16912957518),(512,139104060350578),(519,136352327729185),(523,58490798614115696094255323953840242717),(524,1058448728716075162),(526,1116998272918429726),(528,279794095989347741577211330592),(530,138554170064950),(532,128655411011631),(533,5030631862445675805811126671048840),(540,132503030833198),(541,1139547610761756872),(547,9150666030035837517881),(549,1085494515534741673),(551,1139534964834394226),(553,93469629595694),(554,614090803521092542702476001312),(555,16107839632),(556,12987016787981905813536),(562,1522279351851835410),(567,120956816351346),(571,6899902034917157068915),(581,837732206746263575),(584,98968060395688),(585,5030631862443314122602504318738464),(586,16912957555),(588,299615645461932311582196629529),(589,255045269985458178479815516191),(591,76171182131333993711485042),(600,12483190814),(615,13758840947),(617,61056435924611024069853206),(618,139102315413658),(620,12953542686),(622,129207783759947),(623,869293696008708231),(624,1080969475833340048),(626,131948911910927),(643,842273747646120104),(644,98967590625448),(647,100067571810419),(648,842273747041992818),(649,1085466478256726191),(650,279803768576604373966018437152),(658,138550948626460),(659,15705358563),(661,12618036865563303231567),(662,6774587281134563385326454354542662),(665,85768417058849),(666,1085466478256726161),(669,4464404830053416042518),(671,4464404830053416091680),(676,810744151738220686),(677,34156139337725794375295008),(680,11437274089914821189654),(684,8634040081488521805939),(688,6899902032168378056819),(689,842273747042107549),(690,255041945254986797511415685137),(691,138548666589208),(692,12618608874393092939858),(693,111230326025496487961305136),(695,8892389095555858817184),(697,1117024664621465800),(698,130568453148416927244681254),(700,963881381267652723),(706,72844680538322124993282214),(707,26297162157928485549760526),(714,12886081569),(716,16624574865262352122691598),(719,1139543212648169641),(721,129207784521771),(725,1085473624813707417),(726,623996742093032377854448730280),(727,299615645461855750389538013198),(733,102816149790875),(736,132506923581613),(740,299615645461887276137289482254),(746,257522661221303457866307723295),(749,138550679855158),(751,34156139261164601313984526),(767,100954603655337670183878670),(769,1080990361923018823),(770,1035927976699158551),(773,1916979),(798,108208011521560232057298974),(800,1053940729431351434),(818,15705006261),(824,14315123789751604543522),(825,2312442300355490579888528234397714),(828,15089887040847405711394),(831,3514655),(832,65289410679054060817121415),(838,12886147105),(848,3383583),(852,1116998272918749241),(853,3547423),(854,14794739135668052885538),(856,1783493629810917434),(857,1801508028320399418),(860,129207784300683),(863,3186987),(866,10551974489564368805902),(867,871585959133831136440144814112),(869,3481903),(871,34155991687194967395319822),(872,3186995),(878,170978420654112),(881,3547447),(890,3547457),(895,9298239982621621100591),(905,1080969468920078383),(908,3514703),(915,111229846392185101606518864),(919,1035927981531652239),(921,80273610948638),(926,34156139369260889183739936),(927,3252579),(938,16107307089),(942,1062978719843836079),(954,279794095952431733781381193750),(955,1116972981198831736),(961,138553901662310),(962,12618009843414642122777),(966,1445717610041311280),(969,14206428078128464511811598),(991,1134975278972657679),(1023,23879015370781403396653070),(1024,1139547611097038878),(1041,100949475365906288218857546),(1043,819735405792378934),(1045,837749804301860922),(1047,864771402066083904),(1063,596758433233301074223644999712),(1065,1135006073687965820),(1098,1117010367815032890),(1157,1035926881885814886),(1189,3383655),(1194,1117019159009239136),(1198,2941215),(1200,3449209),(1206,3383599),(1214,279803768724178316658479456278),(1217,36573843430029008950460454),(1221,3481959),(1225,1058448728514674830),(1226,11142297321521979711530),(1229,11806425149669892284448),(1231,1080963972637270070),(1232,34154552728566677006180377),(1234,11437526296992653131814),(1236,1062978716488294539),(1237,14508844018487257410519054),(1240,1139543212648317130),(1241,2398292919958622093326),(1247,3514721),(1248,2892097),(1249,138550947733519),(1250,3481935),(1252,2744623),(1253,3449143),(1260,3383607),(1262,11843201539279130247199),(1263,19647073926779507122053142),(1265,195611453197918226425913270294),(1267,3449175),(1268,2810143),(1270,3383639),(1273,106115020226720),(1274,1292563332980850710),(1275,3547439),(1280,1117010367546597430),(1286,1062978718233223343),(1287,2398292928205429145614),(1288,3383631),(1291,2744607),(1292,10551929453568162258958),(1297,19647110820264355939139598),(1300,14508844000472858901004302),(1301,9150670557827942449320),(1302,534854175943384603354314457224),(1303,1035930179346415643),(1305,3481969),(1319,13872496542762679066649),(1322,16710942806),(1323,9150639008432972570679),(1328,2398292928205697581070),(1336,13208332681418425950255),(1344,1139543212648317098),(1348,16710811702),(1349,2040035),(1357,120960373448851),(1358,139104060407989),(1360,139096073543773),(1365,1085497268072218825),(1371,3449191),(1381,4169256920475211399182),(1383,100949475365906288218857486),(1389,139103993176218),(1395,16926990841650492131688462),(1396,26296202859679909463449626),(1399,29319698144468883111936022),(1402,29319698112917294823981070),(1406,139103993348301),(1407,29319698112943136233275424),(1409,26599578134303431016497166),(1411,13577312604388730871887),(1412,26599578080272879938953242),(1415,12987052816778052313120),(1421,129206173646947),(1424,299615645646426784365235789894),(1425,3514711),(1430,34156139369260888311283782),(1432,10551929453568162258970),(1445,115462278439051),(1448,34156139369260888915304480),(1452,792729753094414482),(1453,15704998003),(1455,188570606698528),(1456,12987052816778589241376),(1461,14764630091),(1462,34155991763778151360233489),(1469,931039717331005828323848421448),(1470,31131869222130632009891854),(1480,2908499),(1481,1085495067505336465),(1490,100059182391311),(1491,3579082729848245256224),(1497,1441218405574549536),(1498,129207381745803),(1501,102816485294234),(1502,819754099772031030),(1507,29319698112943136232964110),(1509,106114214731921),(1511,8597218666330316988586),(1514,1040428282691272873),(1515,136355885244596),(1517,13245271208861257801798),(1518,85771571437601),(1522,623992811276126011666770133146),(1528,8855274904080005603375),(1529,11031603344631304355874),(1531,1135039063265132714),(1532,34154552733070276633559054),(1534,1035927976296177703),(1539,9664061455),(1546,102265051004955),(1551,26296202859679909463449614),(1552,12322934001327489499150),(1555,105557411618831),(1565,842269899086971035),(1567,864790096045736000),(1571,1035945574924869696),(1578,1139539913509036205),(1581,1139543212648366256),(1582,128656954572938),(1586,435806883542358030672054009992),(1592,788223404620783751),(1594,1085466478122491934),(1595,1085496717980590253),(1602,1085466478122246174),(1606,1139543212648267957),(1608,62871559003796005113151628),(1611,16912957470),(1615,136353804386393),(1626,15503081502),(1631,12987016787981637378080),(1632,102265051635847),(1637,108202698242195238399959087),(1638,96768768458791),(1639,96768767614991),(1642,1135033558256771143),(1643,9335137998015013798062),(1645,126449676247070),(1647,131947905556510),(1648,9298276032309361516649),(1650,76473450479738993033724076),(1653,1116991675178483832),(1660,124806650757288),(1664,13872496542763753201720),(1669,129206710657163),(1670,108202661326189092844003375),(1671,1085463728873414798),(1672,8670811983992216232071),(1679,1085468127255675049),(1684,1040437628540108969),(1686,98967590600782),(1688,1035927975088218151),(1690,98967590600800),(1692,8486367031562886520896),(1695,24181431311148993462222862),(1696,9150620988537844391975),(1698,12322780866295170981919),(1699,100949106358957323512569887),(1700,11437373169657520111647),(1702,12886179873),(1704,6442835983),(1705,1441214007527989280),(1709,23878056036510077672480790),(1710,2398328957001978265617),(1740,9335137998015349260457),(1745,10551893420373096783894),(1746,86441406191725022686732313),(1759,9150670557278186627245),(1761,9335137998015349203089),(1769,157784281120800),(1772,240186664156269352916145717279),(1773,37783396393906147640672288),(1785,255042247670909137507758366745),(1788,138554573144176),(1792,1116992768381034553),(1814,139103456207016),(1817,15704997918),(1818,16913350842),(1820,138548935098401),(1822,16913350686),(1823,1085473625417654417),(1824,102258474082319),(1831,10470162465),(1832,1058457524204880006),(1838,279803768576604364068803043350),(1844,9150422813660022513722),(1849,9298122867041077305433),(1850,869295894964707473),(1851,1053957773539303562),(1854,279803768576604378913216659487),(1855,12281905238),(1857,138552827338838),(1858,16926990787607296603275286),(1860,1058470170803527819),(1863,100949106403997718168084494),(1867,255044967790932805512935850016),(1879,16912375904),(1881,1116998823010697336),(1887,106114751733806),(1888,138555109081203),(1891,9298240006267967332527),(1897,1139543212648112304),(1903,16912375838),(1906,1121502421430042769),(1912,8855473083357954695207),(1916,255039526444008785631066185753),(1917,1121528814205796521),(1921,96768432914478),(1926,569517102317698549896393785358),(1928,255039526407083772286255489046),(1936,12322785372643577421855),(1944,238048629882912),(1955,1139543208419590174),(1973,1116998272918601785),(1976,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ee15681ab07c5 0x2ae15681130155 0xc042d580190035 0x7f429283fb10a2) (w 0x74173826b0192 0xafc026864d00a6 0xd840a380ab0282 0x6604a865102ce)) (q (w 0x50400c82e70431 0x25415f804d055a 0xab402f40198ca2 0x29200dc16706c2) (w 0x49c07882e71982 0x316c1c084011352 0xafc0de859b070e 0xd84029801d1b7e))) (q (q (w 0x1a944f3805f82ce 0x194400c801b030e 0x2df200cc095009a 0x2ae3c182191386) (w 0x28bc3f0849b1829 0xb041c38521052a 0x59c1b080ab19ae 0x6c10e801d055a)) (q (w 0x19440a3835d06be 0x6e328801a8157 0x1e0c4e181f70241 0xb041658e2c8193) (w 0xd840de8cd7024f 0x279c328801d05a2 0x2ac00d81870d4a 0x6604a804d0032)))) (q (q (q (w 0x3c4094830b02e1 0x6e2cd8401057e 0x2ff46a882f50241 0x1fb40a3801b043a) (w 0xab443e81d1070e 0x2540268651003a 0xe3c11187d88157 0x36fc05389f301ea)) (q (w 0x1934029801d057e 0x6840c78095009a 0x29e0558019033a 0xd741af8b7d0295) (w 0x69c08981970306 0x2ac00c806d005e 0x3c6053821d055a 0xb0454e82cf0589))) (q (q (w 0x74064859b026a 0xbc0d381130ca2 0xab4055801900da 0x25402680a7043a) (w 0xbe40ef401981e2 0x7dc04d8319062e 0x115c215405b80b6 0x28b407c81bb03c2)) (q (w 0x20ac02483dd0d02 0x11c423384af077a 0x1ae41698afd0952 0xfa401c8495004e) (w 0x224c24c87c3007a 0x227402988a51142 0xd8407d8897003a 0xab400c88730226))))) (q (q (q (q (w 0x1c9a01ec0190916 0x81c35383ff1466 0xfa41f180270316 0x15544498897055a) (w 0x14c452801d113a 0xf1457740498032 0x1240b38361112a 0x225c44980bd007a)) (q (w 0x14c00e889d1142 0xf6473b403d8032 0x2341c082f1001e 0xab401e8e350046) (w 0x6ec0278a2c801f 0x11c42338bf1077a 0x133c16986cf07e6 0xe40138893017a))) (q (q (w 0x22944508555112e 0x3c10e81f700a6 0xd8407d801d113a 0x21cc08087c30226) (w 0x642458019055a 0x61c02d818a807b 0x3fa024c6ab0dc6 0x81c23f841300ca)) (q (w 0x39044be8e5d0f26 0x15ec01e8893017a 0x7dc45088971132 0xab4439800f043a) (w 0xf600e8019113a 0x12427a874104f5 0xf64073811309da 0xe040b382f106c2)))) (q (q (q (w 0xf471a8023011a 0x7444e800f043a 0x14c156801910e6 0x19640a4821c801f) (w 0x1de45838f210556 0x1ca44f68a33138a 0x224c05e8131078a 0x7444e88a10aaa)) (q (w 0x69c0898053114a 0xe41568873005e 0x6444b800f060a 0x142c23782f0807b) (w 0xf471a808d00f2 0xab400783050072 0x28aa007c019112e 0x335c15f81711796))) (q (q (w 0x14c1f484950b36 0x4043e1848b007b 0x3c1568873003a 0x10d45e3404f8032) (w 0xafc01383ff00aa 0x335c09d89b11cd2 0x225c1f48495007a 0x11201ec89300a6)) (q (w 0x62c04e8089199a 0x1cb40b386ab06c2 0xab443982bf00be 0xf40278893112e) (w 0x11600e8019001e 0xc64124800505c5 0x19c44e586bf0da2 0x98c19383310d4a)))))) (q (q (q (q (q (w 0x356c4f18da30f26 0x11410e81f71c82 0x2264449804f007a 0x21cc00e889d1052) (w 0x6402988a5055a 0x19ca002c57b001e 0xc5c13180d305f2 0xa1c7b881f30632)) (q (w 0x27dc35586e30512 0x224c72081310e5a 0x44c01c821d03ee 0x69c18281e9002a) (w 0x20a444c8005005e 0xab4439801d113a 0x6402988a5112e 0xc64667821c800b))) (q (q (w 0x1aac37180490316 0x46c09882cf0e5a 0x229444b889d1126 0x23416b800f00a6) (w 0x8c0b383610226 0x64439801d000a 0x4d403b4015855a 0x38d40118015060a)) (q (w 0x6444b800f000a 0x3e2588005855a 0x11641e282c30a59 0x5625f84bb087e) (w 0xd8466d84c10105 0x202c40287fd02ce 0x1466f8cb5102a 0x64029881c8033)))) (q (q (q (w 0x66002800f101e 0x2c400d812719c9 0x3c0028019192e 0x1cb43718074801f) (w 0x3c0028e328033 0x6e2588cb4801f 0x87200ec2530439 0x80c10e4039841a)) (q (w 0x116146821c807b 0x872027c2bb0439 0xae410e405584a2 0x17e506821c80b7) (w 0x87203ac4770439 0x2f5410e407789be 0x20e63a821c80f3 0x87204acc710439))) (q (q (w 0x31dc10e409b96b2 0x29e4c9821c813b 0x872055cd0f0439 0x344410e40b19876) (w 0x32668f821c817b 0x872069c27d19ad 0x55410e40e78d72 0x3d65e7821c81e3)) (q (w 0x87207cc5490439 0x15bc10e40ff8832 0x4860e6821c8237 0x872093c75d0439) (w 0x17410e412998aa 0x4ee13e872e80bb 0x8720a3c44b0439 0x161410e41498b76))))) (q (q (q (q (w 0x546289821c8297 0x872012c0250439 0x2f9410e41539d8e 0x1be037821c82ab) (w 0x87201bc0370439 0x12c10e408f811e 0x5be0c9821c8097 0x872050c0a10439)) (q (w 0xa2c10e40b98172 0x5ce163821c82e3 0x8720bcc17b0439 0x41c10e40e181c2) (w 0x5ee20b821c820f 0x8720a6c14d0439 0x9f418a41819a52 0x37e06f821c8307))) (q (q (w 0x69a0c5c2730439 0xab41f1418d805e 0x2f6c0e54193805e 0x5e40fb8ccb1306) (w 0x16e413483870322 0x336c66f816d160e 0x1ff40c786571016 0x634260857b1022)) (q (w 0x205440e88190aaa 0x3c002880f0326 0x50a0b6c005192e 0x2f7418981790306) (w 0x4d41c38a9d0322 0x3c0c780b70b36 0x5b464b8005101e 0x20140268053000a)))) (q (q (q (w 0x1400d400f800a 0x1924082400f801e 0xab400788028037 0x99c0684005800a) (w 0x26fc65f8517031a 0x1de43bf8a1113da 0x2032007c5550c72 0x337c00784c102ce)) (q (w 0x1ff440c84b11016 0x107440a881d101e 0x13618780050122 0x34600280910961) (w 0x20e1c48083007d 0x16541c48c85043d 0x166c403880f0a66 0x7dc6038398826b))) (q (q (w 0xfc0418295190a 0x5ec00f403f8712 0x26fc407818b02ce 0xfc3ed80ad0de6) (w 0x3442cd8401026a 0x201c187841d009a 0x14048881d102a 0x1484686801e807f)) (q (w 0x252c01f80d302ce 0x100409a80ad0dd6 0x202c2cd8807061e 0x207440a804d01a2) (w 0x24464b80050122 0x10c5b0403f800a 0x2e4423240438982 0x18dc0f5810d08fa))))))) (q (q (q (q (q (q (w 0x1de468684a50942 0x1b844ec898b1646 0x1bd42ba404d8dbe 0xd2041c5551336) (w 0x14c01f40358976 0x14e00280af007f 0x2be05689c10085 0x2dc2cf8c8d187d)) (q (w 0xfc30a805281a3 0x14e15185b4807f 0x34e09c803f16b5 0x14048803f1c65) (w 0x6c40f403f81a6 0x140ba88028037 0x4e404840d3807e 0xd9401f80051006))) (q (q (w 0x1408c84b0807f 0x58a002c03f01a6 0x2a4494403f82c2 0x2a61ac80048123) (w 0x84a069c3730009 0x311c0e486ab004e 0x2cb439e84cd0ede 0x22c44168b51160e)) (q (w 0x35343f28d391156 0x201c45e88af10ea 0xdf41ff80d31172 0x49c0a985910b26) (w 0x436002801d07d2 0x9407f840b093d 0x3afc02280b1007a 0x741b7836d19f2)))) (q (q (q (w 0x78a08cc00502a6 0xa542a1894b06a2 0x114c78181eb03da 0x22d4014873f0aaa) (w 0x1ac445c88bd115e 0x742bd865701a6 0x97a09ac0a9000a 0x55c14a8d4d04fe)) (q (w 0xa42aa802b1e06 0x22e445e88af116a 0x7408681350232 0x91c5b64029800a) (w 0x1142ca87a5052a 0x15540398173017a 0x48445e88af116a 0x1400e8029055a))) (q (q (w 0x17d42f982148053 0x28cc680856b0b66 0x155437786f112c2 0x20cc46b88d50736) (w 0x164c70088df11c6 0x1ce00283e9024e 0x284400f80271841 0x2c1c5968765078a)) (q (w 0x9c15240bd8aaa 0x504058801f052a 0x2064223856101be 0xe4c00e8887005a) (w 0x17cc06c402d800a 0x2584109842f1a02 0x1bbc01386a11422 0x37c1cd801f0dd6))))) (q (q (q (q (w 0x23e441d87ed0d52 0x353405e887d101e 0x36a05ec0050726 0x9c3b788f50d56) (w 0x10fc14a82d30b6e 0x207448280b109d2 0x1cc05e888b02de 0x164c2c883ff005a)) (q (w 0x54c1be8d4d024e 0xa41c9801d07d2 0x8443f84073800a 0x242446d88fd017b) (w 0xb40398883124e 0x54c32b837d1a9a 0xa41c9857b07d2 0x59c469402d800a))) (q (q (w 0x3dac43c880b01be 0x8da039c0050726 0x23c206ccb21078a 0x59c40c844701be) (w 0x4360028393110e 0x59c00f84c11d2d 0x10fc2c9805f07fe 0x7a02fc00501b2)) (q (w 0x203c354816701be 0x366002839310fa 0x7c1e281a901b5 0x2e4229816703da) (w 0x7402f888b103a 0x2f202fc005021a 0x17c44189271212 0x7ac039810d01b2)))) (q (q (q (w 0xdf43588d4d0e7e 0xa41c9857b0cae 0x17e0548005005a 0x3dc06d865d1119) (w 0x28cc4df863d0ad6 0x1bc437986a11296 0xe7408680d90dd6 0x5240ab82951a9a)) (q (w 0x59c1e6801f06d6 0xb402f81530a42 0x140148393003a 0x1402c81208053) (w 0x236c21f85de805b 0x22414a802d11fa 0x164c053804507fe 0xfa4093814d0b22))) (q (q (w 0x140148121003a 0x208a014c02906ca 0x22bc45a80db142e 0x22ac43a88b9100e) (w 0x36c405402d800a 0x75202cc00510f2 0x17e002850f01d6 0x22401d809501f1)) (q (w 0x7421684330eaa 0x18140c3403b800a 0x16401d83c519b6 0xe7437586a11422) (w 0x5240a08159052a 0xb402f836b06ee 0x34c6a68617003e 0x1644094837d07fe)))))) (q (q (q (q (q (w 0xfa4093815301ce 0x4e40028029003a 0xa601486190052 0x3534016c37d0009) (w 0x1661b880048077 0xdac03a82df18b9 0x1202fc0051776 0xba4002407385ca)) (q (w 0x29e1b68004812b 0x1205cc3770009 0x95c00240bd849e 0x7600e800481b3) (w 0x1206dc15b0009 0x55c00240e782b2 0x4361b4800481f3 0x1208cc14f0009))) (q (q (w 0x2a4171412186d6 0x15602a8004824f 0x12094c2ef0009 0xdec002413586c6) (w 0x53e1b380048287 0x1aca0abcbb50009 0xdbc00241598152 0x586227800482b7)) (q (w 0x120b1ca9b0009 0x1d4002416d9696 0x5ce283800480eb 0x120bacd0b0009) (w 0x2c4002417989b2 0x5ee05481ce8163 0x1206ac0a901a9 0x3a2400241839d66)))) (q (q (q (w 0x62e2888004830f 0x1207fc0ff0009 0x46c00241938ac6 0x17602e80048237) (w 0x120cac4290009 0x52400240cb8196 0x52e0a580048293 0x19ca0ccc5610009)) (q (w 0xaa4002419b8152 0x6a605482fa834f 0x120d5c2310009 0x9400241b78cca) (w 0x54e0a98004804b 0x120aac1550009 0xdc002406f80de 0x12e0258004806f))) (q (q (w 0x120b7c16f0009 0x28400241bd9776 0x4fe054813e8143 0x12070c0e10009) (w 0x5340024107820e 0x1ee03d8004829b 0x12015c02b0009 0x2a4024400581be)) (q (w 0x2a601480228093 0x222c44683210fc1 0x192c19688be81bf 0xa409a808c8383) (w 0x13040c28b08826b 0x7fc71e82af04f2 0x6162128df90636 0x9320e3c0a902cd))))) (q (q (q (q (w 0x249c1e2882316d6 0x1cd407b81b509ea 0x111c7b589e7138a 0x2ba435286a70d42) (w 0xaca07bc1131662 0x22145008555078a 0x221c445888310f2 0x130400741b5803e)) (q (w 0x205440e8cdf083a 0x3e40c87fd1016 0x22ac1a88c4715fd 0x1304269853b07fe) (w 0x3dc089814102de 0x23416b81b5001e 0x44c29d40f7803e 0x21f44078905115e))) (q (q (w 0x7c04682d701ee 0xa40e380d30272 0x7a07bc1350152 0x3dc0e38139030a) (w 0xea054c0a90052 0xa411440f781a6 0xa601481330152 0x207449383b511c5)) (q (w 0x7c2b48a010982 0x4d600e808c8153 0x31720b7c01d0045 0x4d4086816f07b6) (w 0xf8a09ac01d00aa 0x6161f4805d00ae 0xe440be81770189 0x46c0aa40c59726)))) (q (q (q (w 0x31411f80b50a0a 0x4c0b180450456 0x6f415380eb02a2 0xa205ac02b0332) (w 0x32c54040c5830a 0x21d459888068197 0x3ae37a86ab073a 0x203c3548005115d)) (q (w 0x3ac3a086c710fa 0x13c0658167003e 0x52414a83a3026e 0x16090814101f2) (w 0x39440ba83cb030d 0x11404d803d004a 0x25409481510922 0xa407080c5000a))) (q (q (w 0x2e461f4005826a 0x3160028022809f 0x76403883db02d9 0x12440228f03007a) (w 0x23404a812902a2 0x38409a8005018a 0x2d401240058052 0x2ac05180ff01ea)) (q (w 0x3e401680f1026e 0x46c3468d4d0b2a 0x63c01480e1003a 0xbe01783e2804b) (w 0xf640d280a300dd 0x3c409b802f18ba 0x1a346a6859501f2 0x140c78025020e)))))))) (q (q (q (q (q (q (q (w 0x2d407f40058052 0x244472402f803a 0x4dc324803d920e 0x174047802f0162) (w 0x38400e81d3004a 0xa409c8a8b0c2e 0x9bc0024025800a 0xfa40a64005804a)) (q (w 0x7407f818b0296 0xdc059831e804b 0x32c1c8830703ba 0x39c058843902e6) (w 0x3240c9802501b6 0xa409982ad003a 0x5465f4005800a 0x22ac11388b4802b))) (q (q (w 0x4a012c8bd10ea 0x13841c840298286 0x62459881b0805f 0x1760e08a56806f) (w 0x15400286210ab1 0x23e07f808c80df 0x221c45c80ad1269 0x190400e806e8123)) (q (w 0x4140478055003a 0x9b443e4055800a 0x1e402d82a680df 0x6f401580050052) (w 0x112014c0550332 0x6f400982710a9a 0x15401481530332 0x16c03c4029800a)))) (q (q (q (w 0x66400580a50052 0x154002802b00ea 0xae02a805e8053 0x41400240298052) (w 0x192445f40298052 0x1564ee839a808b 0x12440b8854d0139 0xa40a380ff037a)) (q (w 0x4aa014c16f000a 0xa4015405b865a 0x232014c005020a 0x7600e8029021a) (w 0x20ba015c0f91a99 0x1884069801f01ba 0x574413873303b6 0x36c07380050eee))) (q (q (w 0x374457405f8052 0x1d545b0887d101e 0x188400f80eb0e82 0x2c414a814101a6) (w 0x284044804b0052 0x1400e803908a6 0x29c03b403980be 0x12c01c8271005e)) (q (w 0x1407c80b100be 0x33e2017c01d0052 0x8a01cc15b014e 0x2e467c402f805e) (w 0xe74022404b9502 0x6c01b86a10dd6 0x10e40258621003e 0x2c414a83a3026e))))) (q (q (q (q (w 0xbc0a380290282 0xbe0118005003a 0x34c0c0803902a5 0x74014802b000a) (w 0x41a015c023005e 0x46404d40378236 0xdc2ca8d4d026e 0xa4017818f0056)) (q (w 0x188c0028105003a 0x160028615000a 0x1ec2608e7d11c9 0x3b0474186490696) (w 0x761ff839300ae 0x43a014c6491c71 0xfa40bc8029003a 0x1ee200ec0d3000a))) (q (q (w 0xd2c44689290126 0xa602b8e830c92 0x7601180590039 0xd2c4728e731cf9) (w 0x43c75783ff0c92 0x63c5e583e90c2e 0x14240148ee502f2 0x740698005017a)) (q (w 0xfa45fb401d8046 0x662014c01d01a6 0x740028029032a 0x9c1518a60803b) (w 0x1ba014c3e30042 0x7c4e589e70152 0xb46a680288057 0xa22014c005047a)))) (q (q (q (w 0x1544b6801f004e 0x24445c84470dd6 0xa440c88871de2 0x8f4002802d1a9a) (w 0x161c43a4029803a 0x7c6138c47100e 0x239419685d4805f 0x207c49488bf19c2)) (q (w 0x3a0c324834b111a 0xa3a01bc0571d82 0xa8c1418285132a 0x7401b80048073) (w 0x8400f40298052 0x309c0fb87930226 0x1440388b510ea 0x25b43758d52808b))) (q (q (w 0x2e9453040398072 0x7402282a30072 0x1bac0484039800a 0x3bc4272828912da) (w 0xe6002801d0072 0x482022c43f0b5d 0x22ac45782d305be 0x1400e8807184e)) (q (w 0x447e404b8052 0x424030817b1212 0xa9469881f703ea 0xcb44cd8bf91446) (w 0x1415181c30cae 0x46a08a0e8003 0x600282a30af6 0x7c7b58dd911a9)))))) (q (q (q (q (q (w 0x40138281013e 0x12c1518039003a 0x267c43e4001800a 0x3cc42aa876f0b72) (w 0xa8c00088831116 0x20a000c0050096 0x200c40e822503ee 0x740258001102a)) (q (w 0x1440cc4001800a 0xec01180290002 0x740028037003a 0xa614987928003) (w 0xba01bc29310e9 0x272c18c85d90c2e 0x22ac01b8da30d4a 0x201c45a887503ee))) (q (q (w 0xde000801d000a 0x8d201cca0f0009 0x268401c809f0186 0x14151802315b6) (w 0x295408989b28073 0xe469881f7013e 0xdc1518001003a 0x2b3c43e4039800a)) (q (w 0x2e94798871b1512 0x401c888310f2 0xe600280370546 0x203a025cacb0009) (w 0x1c644df8765002a 0xa8c4ca86cd12da 0x252c538405f800a 0x266c21086eb0bae)))) (q (q (q (w 0x2fcc09f406183ee 0x203c2a5806f84ca 0x17c03083230652 0x9c04c801f19b6) (w 0x200c0fb880b0096 0xe43fe8811102a 0xde002864f006e 0x411e84e50051)) (q (w 0x1477888871032 0xdc0288199006e 0x23940898f108003 0x223437f881f1252) (w 0x402b8e830c92 0x482000c01d000a 0xec08f4029847a 0x7400080378c92))) (q (q (w 0x1a9c4e285fe8003 0x10d43df801d9432 0xf8c165856d0b8e 0x34c02b8e8310a6) (w 0x8c1f485c10c92 0xf8c04b80208073 0x1454081bf047a 0x16c760402187d2)) (q (w 0x8402b8e83117e 0xf8a025c6490046 0x12e0258051804e 0x3b4c21a82951a7d) (w 0x8f42848efb07fe 0x166c0d989b10876 0x16e2e080051502 0x742b683c91451))))) (q (q (q (q (w 0x15c74188530226 0x1704324835300b6 0x7600281f70046 0x7404f81b311c9) (w 0x140fb80390096 0x761f480230c92 0x2e9401cc05b0041 0xd4c002888d01a6)) (q (w 0x4011864907d2 0x236c04f80388097 0x1400e892901a6 0x8c32483e906a6) (w 0x20040288020803b 0x12c00e881f01a6 0x401185c10c92 0xbdc2b3401d87d2))) (q (q (w 0x192406980bb10a6 0x192408f4021831e 0x7401080368073 0xfa400080230b82) (w 0x7611e81bc8003 0x207a010c0b91251 0x743c940378172 0x15c7418113000a)) (q (w 0x7dc05c86490f7e 0x1400086490042 0x763248001006e 0x7432480b91119) (w 0x29c01c401d8002 0x7407b801d0002 0x161c2ec85988003 0x33540fb8113013e)))) (q (q (q (w 0x129a00ec88d11ca 0x7440f402180fe 0x192402b8e831252 0x760008141000a) (w 0xfa401bc14f1501 0x248c6a988b48097 0x14635086eb000a 0xbc25382a30c05)) (q (w 0x7dc2cc82870bb2 0xdc069800500a2 0x279c08983e9003a 0x2cc435386cb0d4a) (w 0x16e0008141003e 0x16c2728d53184d 0x7c59886a10dd6 0xdc0698141000a))) (q (q (w 0x16e1f48001003a 0x1f4c07d83f3096d 0x22e422381231d0a 0x35141df80c7000a) (w 0xffc27486170e26 0xa1c144823d0b22 0x1b2c4e2805103ee 0x16c01381890d4e)) (q (w 0x34c0a0800515fa 0xfa4000801d006e 0x16e069801c80a3 0x1c6416a8acf101d) (w 0xa1c5fc86cd083a 0x201c151880b03ee 0x1bc3c6405f800a 0x1be15182831aa6))))))) (q (q (q (q (q (q (w 0x1c644df87650029 0x337c03786cd12da 0x1841948323101e 0x9c04c801f19b6) (w 0xdc40c880b00be 0x20540fb805b100e 0x1402887fd1022 0x742bd800107d2)) (q (w 0x2e417981a6802b 0x21d45d28005110e 0x200c02580e701a6 0x4002801d002a) (w 0x10c40740018046 0x26fc2cd8621101a 0x2dc7a380ad0de6 0x200420e80d3100e))) (q (q (w 0x401180d3016e 0x203c66f8b60802b 0x1bcc4df8621101a 0x206420e881d1336) (w 0x40698807002a 0x560008615000a 0x766cc80b919d5 0x2b400e82951365)) (q (w 0x44c50c86a10dd6 0x7605b8621003e 0x12e20580d90b1d 0x13e0698d99009d) (w 0x10d40688aab07e9 0x8f42c783ff085e 0x27140278295050a 0x7c50c86a70d96)))) (q (q (q (w 0x1400e88ab0c42 0x2dc00a800101a6 0x34b200ec0230b36 0x27c60380b91b86) (w 0x540008005003a 0x430a8023016e 0x13e3108000803b 0x18dc31a84c50441)) (q (w 0x266c2e882db126a 0x25840898c1f1446 0x286435086eb0d4a 0x1446a9844680a3) (w 0x28640e286a10dd6 0x14f4027801f0226 0x7400a800101a6 0xd445b04051800a))) (q (q (w 0x28643508735115e 0x14445e804f003e 0x13e00e801501a6 0x1bbc08980c10101) (w 0x3dac013839f003e 0x27c613871311c6 0x7400a80d3009e 0x18540004015800a)) (q (w 0x21f200ac015003b 0x1d04310801f066a 0x21d444382a31e62 0x9e002888b01a6) (w 0x13e6cc80b91779 0x10d427a859f05d9 0x21f4028cb61010a 0x1d044458143003e))))) (q (q (q (q (w 0x188402782951e62 0x34c43a80270286 0x5400e80010046 0x3abc0f38cbe802b) (w 0x19241a5873511ca 0x188400f8a190d42 0x6c00080150c2a 0x49200ec001002a)) (q (w 0x11742e78b7b086e 0x1ec58183c116c2 0x1cd448e88e503ce 0x1a843248ec112c2) (w 0x7c0898a190d4a 0x18542d8853d0c42 0x9e0008015003a 0xeb426282db0441))) (q (q (w 0xcb412d8c1f1446 0x28640e286a51d82 0x14310801f0226 0x9c30a85b10a7a) (w 0x6c00e80150002 0x239200ec0150002 0x1404f80150c92 0xccc0b5401d803a)) (q (w 0x6a013c0fd098e 0x176c00a8001003a 0x563118001802a 0x6e0ab86670095) (w 0x200ec6250001 0x1304104404b8c32 0x22f445788ad009f 0x16e45a88b91156)))) (q (q (q (w 0x138c33485930bbd 0xb4c0338bd707fe 0x14a02fc09f087e 0x1c6c3b78d4509ba) (w 0x23f44738f31078a 0x6ac039805f12aa 0x14e00282a307d2 0x14642b58aa10555)) (q (w 0x13043a0876f0f02 0x235447188d31e62 0x14151805311b6 0x2daa029c2ad00b6) (w 0x1d046a3852b01e6 0x3cc202fc71b0e5a 0x5140748bb303ae 0x1aac6d181890216))) (q (q (w 0x90c00b805f0dea 0x23c41a189230fea 0x211427288df126a 0x6c02d80531222) (w 0x41568005005a 0x6e025801d002a 0x23940f38209120d 0xd2c7608e831252)) (q (w 0x74025801b0c92 0x13c40e401b802a 0x4312880d0c32 0x20644058015102a) (w 0x8c00d880f0036 0x761e281648037 0xa5c14e817f0735 0x14e3758735009f)))))) (q (q (q (q (q (w 0xa546a389c90509 0xffc11e81bf115a 0x26c454080370c4a 0x8c15688ab000a) (w 0xab445a83e9117e 0x41568c270c92 0x12c00a80050036 0x351c14a825480b7)) (q (w 0xdc73f83ff037e 0xfa449e89271362 0x8f404b405f800a 0x145408037037e) (w 0x368c4f4813080c3 0xcdc22e81ac80cf 0x279c31b86330a56 0x2bfc38a843712c2))) (q (q (w 0xcfa037c3c51a8e 0x10d405f85090066 0x43457a8087008e 0x15e42c8814101f2) (w 0x10408e800b0012 0x173c4f3852a8017 0xffc6a3806f0e2a 0x27c14a82970016)) (q (w 0xffc2d189aa8017 0x3cc438d8d45000e 0x159c033810b0016 0xc0401e83c505c2) (w 0x24a442880571d06 0x17042bd835300c2 0x5c002809f07d2 0x184483805f01da)))) (q (q (q (w 0x1e1f48005013e 0x2982005c0b91a59 0xa5400582cd180e 0x2a0401b81bf047a) (w 0x42e0800711ca 0x541f4804b0036 0x1e011805b000a 0x1a005c0cd0039)) (q (w 0x2e464240078c92 0xdc03081bf180e 0xab44038649103e 0x12c00280070002) (w 0x8c00d801507d2 0xc2403487b88003 0x65c0d080f7117e 0x1924000807b033a))) (q (q (w 0x5601d8000800f 0x600a80390001 0xc4a003c0070726 0x34c76f401582b6) (w 0x1f22000c0070002 0x82003cd310aa2 0x409c4017878a 0x21f412587c08037)) (q (w 0xd9200ecae71e1a 0x40b340218002 0xce00081048047 0x13944438ef10255) (w 0x8b424985151032 0x414346807d08aa 0x14011801f193e 0x22d201bc01b0002))))) (q (q (q (q (w 0x22bc45587c50496 0x374c6d14039900e 0x20740d48784807b 0x1ef4407880319b6) (w 0x8fc42740478cae 0xf43d488e30802 0xcc01c80471aba 0x8c00f808b193e)) (q (w 0x1434680370b36 0xde00d807d0002 0x21d44558ef91169 0xda01cc7c5100e) (w 0x21e201bc00106ca 0x200a01ec7c90656 0xfa025c7bd0656 0x1e4c39a82630cf2))) (q (q (w 0x4040fb86a102d2 0xe4362832f064a 0x1f1445f8c27116a 0x22c445788751156) (w 0xfe3468807105a 0x1f3c484804f1251 0x288c4f18bfd03ee 0x1a8439a86eb013e)) (q (w 0x13c44640579b46 0x15c43f887d0f82 0x1b2c375873501de 0x288c6d186a70d42) (w 0x2764029404f813e 0x152029c9df062e 0x13c43c80559a62 0x7dc029404f800a)))) (q (q (q (w 0x203c4018815103e 0x1ff440887bd1016 0x1f3a027c005009e 0x272c002832b002e) (w 0x220a00bcab713ce 0x5c43e87c10496 0xbf40028da30d4a 0x13c01e804b002f)) (q (w 0xfc011801f0116 0xcc01b80050d1a 0x4e403e40378042 0x400280330072) (w 0x182c3ba40398d1a 0xc16b801c807f 0x7c002809f002e 0x1b7400340038116))) (q (q (w 0x22c0018879007a 0xdc00280330046 0x11a001c0390d1a 0x206405b8801020a) (w 0x7c045803f1c7a 0xc3de88030046 0xdc000868d0072 0x2072001c021000a)) (q (w 0x166c401880f015e 0x5e0698002800f 0x1f0444182e110f9 0x293a00ecba510f2) (w 0x258439a80850cb6 0x1a8449488fd124e 0xde6d28df30d4a 0x12432d87410109))))))))) (q (q (q (q (q (q (w 0x238c46a88e5004e 0x401b8d3111b6 0x19c3e64027800a 0x9c3e487d70f9e) (w 0x9e00182ad000a 0x207440780190f09 0x9c3de8cdb102a 0x200a00bc017000a)) (q (w 0x6c64f8017003a 0x14011801f0116 0x5e0198003055a 0x64200cc20b1251) (w 0xe001801700b2 0x354448082a31451 0x5e40788af17fa 0x3764511809f1a61))) (q (q (w 0x28644ae8a70803b 0x206427286031246 0xbc22d82d2804f 0xbe0028c271156) (w 0x7ac1318323068d 0x7bc3c98d5b13c6 0x244401381131432 0x139442288df1de2)) (q (w 0x1400088191172 0xcb46a08d5a804f 0xbc151801d1ed6 0x7c0028113002e) (w 0x5c007880e802f 0x4011801f004e 0x3e00d80330af6 0xa8c4cf85c9003d)))) (q (q (q (w 0x221c43c8883174a 0x21d443e81671116 0xcc0008005001e 0x19c45a400f8036) (w 0x249a00bc8ab117a 0x129200ec09f01ba 0xf1466589e3006a 0x4bc21b801d03ee)) (q (w 0x279c55b80a908b6 0x1404f8da30d4a 0x15200ec01f0226 0x1400b801d1ed6) (w 0x8c00f81130b62 0x76019801b001e 0x1aa45fe89e311a9 0x7c0028113003a))) (q (q (w 0x76019801b0046 0x130440f8ddb04b1 0x1074407881d000e 0x8c00f801d100e) (w 0x792003c01b001e 0x10c4278735086a 0xa8410f87a0803b 0x142013c005052a)) (q (w 0x5643a086ad04c2 0xce419b80271e62 0x195c2cd8401003a 0x20942bd8001000a) (w 0x376c5d3401d90fe 0x28440058188804f 0x2e3a087350d56 0x19e40eb824114c1))))) (q (q (q (q (w 0x21410d81b90206 0xce419b800b161e 0x44400e888d004e 0x2e9403383c50216) (w 0x222c50088791106 0x209443f887510fa 0x8c00f80071006 0x6c019857b000a)) (q (w 0x1e0008365001e 0x2e94151899f0b91 0x222c44388791106 0x9a007c87510fa) (w 0x35c0cd401d8982 0xe540f783270532 0xbe1968d40804f 0x2c6a01ac03b000d))) (q (q (w 0x351c686823d07fe 0x27dc4e2898b0512 0x94613872d0e52 0x1b40fb818d035e) (w 0x45c00d8005000e 0x9600388af0066 0x129c03284bd01a9 0x351c7b88289094a)) (q (w 0x2c8c0d78d51078a 0x1b8436589c50cfe 0x103c3548d490dbe 0xcc08b8bfd0036) (w 0x1408980250346 0x1b40008d4d02be 0xa22012c007031a 0xb5c00281f70052)))) (q (q (q (w 0x116c29083a08053 0x18dc2b48d0d0bde 0x144b089e7156e 0x17e431b40378002) (w 0x1b544a581270ef2 0x1409680e91a1a 0x26401440398002 0x45401b86c90072)) (q (w 0x269418b82d7019e 0x3e40d78cdb009a 0xd408f8d4d0af6 0x20540fb88070ffa) (w 0x140368001196a 0x6c20784c1083a 0x944078007031a 0x17415740078042))) (q (q (w 0xa64fa8da2804b 0x27c014802f15cd 0x1400b88ae8053 0x14fc47140178226) (w 0x23416b80291a62 0x7c00b8113000a 0x6c01980070046 0xa65af80a8802f)) (q (w 0x100c3758bb3033d 0xa943ff86a1052e 0xbe43f81410312 0x13cc038806b1921) (w 0x14d401acc5d09aa 0x10d422087a1005e 0xc014845b025e 0xf145d2888510ea)))))) (q (q (q (q (q (w 0x21e4033810b001e 0x220c00d888b10fa 0x59c00f80050066 0x2340db8001002e) (w 0x18c0cf4029800e 0x3cc40c48433052e 0xac39686a50e2a 0xae00f83c50152)) (q (w 0x1ffc4d5840301c9 0xbc0a08034805f 0x10d422087a10a6a 0x38c015845b025e) (w 0xc0f88029066e 0x221443a887f104a 0x4441e2800f174a 0x21f443c80670216))) (q (q (w 0xcc441801b1116 0x5c0b3801f000a 0x23416b81b70002 0x8fc2e34029800e) (w 0x260c3d085530a6a 0x28044458875068a 0x5844418879078a 0x59c00f801b001e)) (q (w 0xcc2938005002e 0x1c04681b70002 0x1604219400f8052 0x1b3455b87190a8e) (w 0xcdc07182890d92 0x21fc014800f0672 0x2e94003888510ea 0x19c0858111078a)))) (q (q (q (w 0x6c445887d10f2 0x7c00280331106 0x3e000801702ce 0x5e45b864b117d) (w 0x94033801d11c9 0x44c157831b0032 0x7c2128005002e 0x1c000800f02ce)) (q (w 0x14fa007c01b0066 0xb5c019881503ee 0x1c4018005011a 0x6c007881d100e) (w 0xb41a0400f8042 0x5e00780071a9a 0x5c71e803b001d 0x3e0698007800e))) (q (q (w 0x4600380a70021 0x8ec09e83f70ae5 0xc002813b0062 0x319200bc007055a) (w 0x3416480171cea 0x6ec004804107ba 0x76a004c003000e 0x245e580130022)) (q (w 0x1c001815b014e 0x3608980668013 0x3c019801b0011 0x242c0068d348013) (w 0x9dc0bc81831a5a 0x38fc17b815b0692 0x6ec01980050012 0x8c00f801b0006))))) (q (q (q (q (w 0x52004c007055a 0xc0038bcb014e 0x26003800900b2 0xc6c212800d055d) (w 0x1471e801903fe 0x7c0078007055a 0x4019801b02ce 0x1c1568009001b)) (q (w 0x7dc04f80448023 0xc6c6fc82af04f2 0x1b471e801903fe 0x40b3801f0022) (w 0x2400d8005001e 0x4600382ad0066 0xbdc0ad82cf0b59 0x6ec004801b0022))) (q (q (w 0xcc00780070006 0x202c74788148007 0x1aac5088a190f36 0x1a004c7410e6a) (w 0x24363401180b2 0x356c013812a8013 0x2ff40898a190aca 0x1eb447e890511aa)) (q (w 0x2440788f91076 0xc603800f0002 0xcc011801f000a 0x1c00882ad0036) (w 0x37c00580668003 0x21e443e888b1106 0x3c0008803104a 0x15ec0028003180e)))) (q (w 0x6c0198023003e 0x393c0038011055a 0xab400680030022 0x1647274001800e) (w 0x380030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h31 h55 h59 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3963 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z948,Z1855,Z2994⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,Z1141,(R u34 Z2132 34),Z3339⟩,⟨⟨Z518,(R Z4137 u112 112),Z518,Z518⟩,(R u18 Z1308 18),(R Z2354 u45 45),Z3639⟩,⟨Z725,(R u94 Z1539 94),(R u61 Z2717 61),Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3981,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),(R u98 Z1937 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z329,Z4061,Z329,Z329⟩,Z1190,(R (R Z2191 u47 47) u59 59),Z3460⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,Z1394,Z2488,Z3704⟩,⟨Z786,(R u94 Z1643 94),Z2787,Z3901⟩⟩,⟨⟨⟨Z172,Z4007,Z172,Z172⟩,Z1026,Z2020,(R u123 Z3106 123)⟩,⟨⟨Z403,(R Z4079 u103 103),Z403,Z403⟩,Z1218,Z2229,Z3524⟩,⟨Z618,Z1425,(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,(R (R Z2906 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4025 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z2080,Z3220⟩,⟨⟨(R u65 Z443 65),(R Z4111 u103 103),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1251,(R Z2270 u112 112),Z3578⟩,⟨Z678,(R (R Z1468 u30 30) u31 31),Z2673,Z3817⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),Z2946,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3967 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u109 Z1887 109),Z3004⟩,⟨⟨Z300,Z4047,Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3395⟩,⟨⟨Z524,Z4141,Z524,Z524⟩,(R u82 Z1328 82),(R u109 Z2364 109),Z3661⟩,⟨(R (R Z748 u31 31) u47 47),(R u94 Z1545 94),Z2745,Z3869⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z998 82),(R u98 Z1948 98),Z3071⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,Z1197,(R u123 Z2199 123),Z3465⟩,⟨⟨Z565,Z4157,Z565,Z565⟩,Z1399,(R Z2538 u97 97),Z3721⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),Z2795,(R Z3906 u103 103)⟩⟩,⟨⟨⟨Z176,Z4011,Z176,Z176⟩,Z1048,Z2028,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z411 1),Z4093,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,Z2235,Z3539⟩,⟨Z630,Z1432,(R u123 Z2622 123),Z3773⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,(R Z2911 u128 128),(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4029,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),Z2094,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,(R u109 Z2320 109),Z3613⟩,⟨(R Z695 u30 30),Z1490,Z2681,Z3829⟩,⟨(R u82 Z914 82),(R u34 Z1814 34),(R u123 Z2954 123),(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3973 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R u34 Z1906 34),Z3017⟩,⟨⟨Z309,Z4051,Z309,Z309⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3428⟩,⟨⟨Z530,Z4145,Z530,Z530⟩,Z1344,(R Z2381 u112 112),Z3680⟩,⟨Z778,(R u94 Z1552 94),(R (R Z2752 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),Z3091⟩,⟨⟨Z378,Z4071,Z378,Z378⟩,Z1210,Z2211,Z3493⟩,⟨⟨Z606,Z4161,Z606,Z606⟩,Z1403,(R u34 (R u18 Z2560 18) 34),Z3745⟩,⟨Z796,(R u34 Z1723 34),Z2859,Z3913⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,Z1063,Z2056,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1229,Z2242,Z3553⟩,⟨(R u109 Z651 109),Z1438,(R Z2643 u119 119),Z3789⟩,⟨(R u18 Z891 18),Z1782,(R u61 Z2919 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4033,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u94 (R u82 Z1113 82) 94),(R u109 Z2103 109),Z3321⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,Z1282,(R (R u109 Z2327 109) u125 125),Z3617⟩,⟨(R u94 Z705 94),(R u94 Z1529 94),Z2693,Z3847⟩,⟨Z924,(R u98 Z1829 98),Z2966,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3977 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),(R u34 Z1918 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z316,Z4057,Z316,Z316⟩,Z1185,(R u98 Z2163 98),Z3445⟩,⟨⟨Z541,Z4149,Z541,Z541⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3686⟩,⟨Z782,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2778,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),Z2014,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z396,Z4075,Z396,Z396⟩,Z1214,Z2223,Z3500⟩,⟨⟨Z614,Z4165,Z614,Z614⟩,Z1412,(R u98 (R u82 Z2586 82) 98),Z3760⟩,⟨Z817,(R u98 Z1739 98),(R (R Z2884 u55 55) u64 64),Z3917⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4019,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1070,(R (R Z2062 u103 103) u112 112),(R u61 Z3182 61)⟩,⟨⟨Z429,(R Z4107 u103 103),Z429,Z429⟩,Z1236,Z2257,Z3572⟩,⟨(R u109 Z663 109),Z1447,Z2656,Z3794⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),(R u61 Z2931 61),Z3939⟩⟩,⟨⟨⟨Z255,(R Z4038 u103 103),Z255,Z255⟩,(R u94 (R u82 Z1120 82) 94),(R u34 Z2119 34),Z3328⟩,⟨⟨(R Z510 u66 66),(R Z4133 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1290 18),Z2342,Z3632⟩,⟨(R u94 Z714 94),(R u94 Z1534 94),Z2697,Z3858⟩,⟨Z936,(R u98 Z1840 98),Z2978,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3964 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,Z949,Z1868,Z2997⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3341⟩,⟨⟨Z519,(R Z4138 u112 112),Z519,Z519⟩,(R u94 (R u82 Z1319 82) 94),(R u109 Z2361 109),Z3641⟩,⟨Z726,(R u94 Z1540 94),(R u61 Z2720 61),Z3865⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3982,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u98 Z1942 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z332,Z4062,Z332,Z332⟩,Z1191,(R (R Z2193 u47 47) u59 59),Z3462⟩,⟨⟨Z554,Z4154,Z554,Z554⟩,Z1395,Z2513,Z3706⟩,⟨Z787,(R u94 Z1644 94),Z2788,Z3902⟩⟩,⟨⟨⟨Z173,Z4008,Z173,Z173⟩,Z1027,Z2021,(R u123 Z3107 123)⟩,⟨⟨Z404,Z4081,Z404,Z404⟩,Z1222,Z2230,Z3525⟩,⟨Z619,Z1426,(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,(R (R Z2907 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4026,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),(R Z2085 u45 45),(R u94 Z3221 94)⟩,⟨⟨(R u65 Z446 65),(R Z4112 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1260,(R u109 Z2307 109),Z3579⟩,⟨Z680,(R u94 Z1478 94),Z2678,Z3823⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),Z2948,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3969 u79 79) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u109 Z1898 109),Z3010⟩,⟨⟨Z302,Z4048,Z302,Z302⟩,(R Z1176 u95 95),(R u98 Z2148 98),Z3397⟩,⟨⟨Z525,Z4142,Z525,Z525⟩,(R u94 (R u82 Z1331 82) 94),(R u109 Z2365 109),Z3665⟩,⟨(R (R Z749 u31 31) u47 47),(R u94 Z1546 94),(R (R Z2747 u119 119) u125 125),Z3870⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z999 82),(R u98 Z1950 98),Z3085⟩,⟨⟨Z356,(R Z4067 u103 103),Z356,Z356⟩,Z1199,(R u123 Z2204 123),Z3467⟩,⟨⟨Z588,Z4158,Z588,Z588⟩,Z1400,(R Z2539 u97 97),Z3722⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),Z2802,Z3907⟩⟩,⟨⟨⟨Z177,Z4012,Z177,Z177⟩,Z1051,Z2029,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R u1 Z414 1),Z4095,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,Z2236,Z3540⟩,⟨Z632,Z1433,Z2624,Z3774⟩,⟨(R u82 (R u65 Z862 65) 82),Z1769,Z2912,Z3929⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),(R u109 Z2096 109),Z3317⟩,⟨⟨(R u65 Z452 65),Z4117,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1273,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3614⟩,⟨(R u94 Z700 94),(R (R Z1499 u95 95) u125 125),Z2690,Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1815 34),Z2958,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3974 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u34 Z1910 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z310,(R Z4053 u103 103),Z310,Z310⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3434⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,(R (R Z1363 u31 31) u59 59),Z2448,Z3682⟩,⟨Z779,Z1606,Z2753,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3993 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z383,Z4072,Z383,Z383⟩,Z1211,(R u123 Z2212 123),Z3495⟩,⟨⟨Z607,Z4162,Z607,Z607⟩,Z1404,(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨Z797,(R u34 (R Z1729 u2 2) 34),(R (R Z2880 u55 55) u64 64),Z3914⟩⟩,⟨⟨⟨Z187,Z4016,Z187,Z187⟩,Z1064,(R (R Z2058 u103 103) u112 112),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R u1 Z423 1),(R Z4103 u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1230,Z2247,Z3559⟩,⟨Z652,Z1439,Z2647,Z3791⟩,⟨(R u18 Z894 18),(R (R Z1795 u97 97) u103 103),Z2922,Z3936⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4034,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),(R u109 Z2109 109),Z3324⟩,⟨⟨Z489,Z4121,Z489,Z489⟩,Z1285,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3618⟩,⟨(R u94 Z709 94),(R u94 Z1530 94),Z2694,Z3848⟩,⟨Z926,(R u98 Z1836 98),Z2968,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3978 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z973 18),(R u34 Z1922 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z317,Z4058,Z317,Z317⟩,Z1186,Z2166,Z3449⟩,⟨⟨Z542,Z4150,Z542,Z542⟩,Z1381,(R (R Z2459 u47 47) u64 64),Z3688⟩,⟨Z783,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2781,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3999 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,Z2016,(R u123 Z3099 123)⟩,⟨⟨Z400,Z4076,Z400,Z400⟩,Z1215,Z2224,Z3505⟩,⟨⟨Z615,Z4166,Z615,Z615⟩,Z1413,(R u98 (R u82 Z2587 82) 98),Z3761⟩,⟨Z820,(R u98 Z1742 98),Z2897,Z3918⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4020,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1071,Z2064,(R u61 Z3183 61)⟩,⟨⟨(R u65 Z434 65),(R Z4108 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1239,Z2258,Z3574⟩,⟨(R u109 Z664 109),(R u61 Z1465 61),Z2665,Z3799⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2932,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z261,Z4039,Z261,Z261⟩,(R u82 Z1121 82),(R u34 Z2122 34),Z3333⟩,⟨⟨Z512,(R Z4134 u112 112),Z512,Z512⟩,(R u18 Z1297 18),Z2343,Z3633⟩,⟨(R u94 Z716 94),(R u94 Z1535 94),Z2700,Z3860⟩,⟨Z937,(R u98 Z1841 98),Z2989,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3965 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,Z950,(R Z1877 u45 45),Z2998⟩,⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3351⟩,⟨⟨Z520,(R Z4139 u112 112),Z520,Z520⟩,(R u82 Z1322 82),(R u109 Z2362 109),Z3642⟩,⟨Z735,(R u94 Z1541 94),Z2732,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z986 18),(R u98 Z1943 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4063,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1192,(R (R Z2195 u47 47) u59 59),Z3463⟩,⟨⟨Z558,Z4155,Z558,Z558⟩,Z1397,Z2525,Z3716⟩,⟨Z789,(R u94 Z1646 94),Z2793,Z3903⟩⟩,⟨⟨⟨Z174,Z4009,Z174,Z174⟩,Z1037,Z2025,Z3111⟩,⟨⟨Z405,(R Z4085 u112 112),Z405,Z405⟩,Z1223,Z2231,Z3536⟩,⟨Z620,Z1428,(R (R Z2619 u55 55) u59 59),Z3769⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,(R (R Z2909 u119 119) u128 128),Z3925⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4027,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R Z2089 u45 45),(R u94 Z3222 94)⟩,⟨⟨(R u65 Z447 65),(R Z4113 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1262,(R u109 Z2309 109),Z3591⟩,⟨(R Z692 u30 30),(R u94 Z1479 94),Z2679,Z3826⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),(R u123 Z2952 123),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3970 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R (R Z1901 u97 97) u103 103),Z3015⟩,⟨⟨Z305,Z4049,Z305,Z305⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),Z3403⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,(R u94 (R u82 Z1332 82) 94),Z2374,Z3668⟩,⟨(R (R Z750 u31 31) u47 47),(R u94 Z1547 94),(R (R Z2748 u119 119) u125 125),Z3871⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3987,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3086⟩,⟨⟨Z357,Z4068,Z357,Z357⟩,Z1200,(R u123 Z2206 123),Z3488⟩,⟨⟨Z590,Z4159,Z590,Z590⟩,Z1401,(R u34 (R u18 Z2551 18) 34),Z3724⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),Z2804,(R Z3909 u112 112)⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,Z1053,Z2031,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4097,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,Z2240,Z3542⟩,⟨(R Z643 u45 45),Z1436,(R u123 Z2635 123),Z3784⟩,⟨(R u82 (R u65 Z864 65) 82),Z1770,(R u61 Z2917 61),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4031,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u109 Z2097 109),Z3318⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,Z1274,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3615⟩,⟨Z702,(R u94 Z1527 94),Z2691,Z3831⟩,⟨Z917,(R u98 Z1826 98),(R Z2963 u125 125),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3975 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z969,(R u34 Z1911 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z314,Z4054,Z314,Z314⟩,Z1182,(R u98 Z2160 98),Z3437⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,(R (R Z1364 u31 31) u59 59),Z2453,Z3683⟩,⟨Z780,Z1623,Z2767,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3994 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),Z2011,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z388,Z4073,Z388,Z388⟩,Z1212,(R u123 Z2216 123),Z3496⟩,⟨⟨Z612,Z4163,Z612,Z612⟩,Z1406,(R u98 (R u82 Z2577 82) 98),Z3758⟩,⟨Z814,(R u98 Z1735 98),(R (R Z2881 u55 55) u64 64),Z3915⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4017,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R (R Z2059 u103 103) u112 112),(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨(R u1 Z424 1),(R (R Z4105 u103 103) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1234,Z2252,Z3560⟩,⟨(R u109 Z653 109),Z1440,Z2652,Z3792⟩,⟨(R u18 Z896 18),(R (R Z1798 u97 97) u103 103),(R u61 Z2929 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4035,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),(R Z2114 u97 97),Z3325⟩,⟨⟨Z497,Z4122,Z497,Z497⟩,Z1286,Z2329,Z3619⟩,⟨(R u94 Z711 94),(R u94 Z1532 94),Z2695,Z3849⟩,⟨Z934,(R u98 Z1837 98),Z2969,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3979 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z974 18),(R u98 Z1932 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z318,Z4059,Z318,Z318⟩,Z1187,Z2170,Z3452⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,(R u123 Z1383 123),(R (R Z2460 u47 47) u64 64),Z3697⟩,⟨Z784,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2782,Z3899⟩⟩,⟨⟨⟨Z139,(R Z4000 u112 112),Z139,Z139⟩,Z1023,Z2017,(R u123 Z3100 123)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,Z1216,Z2226,Z3506⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1421,Z2594,Z3762⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2898,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4022 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,Z2067,(R u61 Z3185 61)⟩,⟨⟨(R u65 Z440 65),(R Z4109 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1247,Z2265,Z3575⟩,⟨(R Z665 u79 79),(R u61 Z1466 61),Z2670,Z3800⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R u123 Z2940 123),Z3942⟩⟩,⟨⟨⟨Z262,(R Z4041 u112 112),Z262,Z262⟩,Z1129,(R u34 Z2125 34),Z3335⟩,⟨⟨Z513,(R Z4135 u112 112),Z513,Z513⟩,(R u18 Z1302 18),Z2344,Z3635⟩,⟨(R u94 Z717 94),(R u94 Z1536 94),(R u61 Z2705 61),Z3861⟩,⟨Z938,Z1850,Z2990,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3966 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,(R u109 Z1886 109),Z3003⟩,⟨⟨(R Z298 u66 66),Z4046,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3359⟩,⟨⟨Z522,(R Z4140 u112 112),Z522,Z522⟩,(R u94 (R u82 Z1325 82) 94),(R u109 Z2363 109),Z3651⟩,⟨(R (R Z747 u31 31) u47 47),(R u94 Z1542 94),Z2736,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),(R u98 Z1944 98),(R u123 Z3068 123)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4064,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1196,(R (R Z2196 u47 47) u59 59),Z3464⟩,⟨⟨(R Z564 u79 79),Z4156,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1398,(R Z2537 u97 97),Z3719⟩,⟨Z790,(R (R Z1657 u95 95) u128 128),Z2794,Z3904⟩⟩,⟨⟨⟨Z175,Z4010,Z175,Z175⟩,Z1039,Z2026,(R Z3123 u128 128)⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,Z1224,Z2233,Z3538⟩,⟨Z621,Z1429,(R (R Z2620 u55 55) u59 59),Z3771⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,(R (R Z2910 u119 119) u128 128),Z3926⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1088 18),(R u109 Z2091 109),(R u94 Z3223 94)⟩,⟨⟨(R u65 Z449 65),(R Z4115 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,(R u109 Z2311 109),Z3596⟩,⟨(R Z694 u30 30),(R u94 Z1481 94),Z2680,Z3828⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R u123 Z2953 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3972 u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z965,Z1905,Z3016⟩,⟨⟨Z308,Z4050,Z308,Z308⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3420⟩,⟨⟨Z529,Z4144,Z529,Z529⟩,Z1341,Z2375,Z3670⟩,⟨Z777,(R u94 Z1551 94),(R (R Z2750 u119 119) u125 125),Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3988,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),Z3087⟩,⟨⟨Z377,(R Z4070 u112 112),Z377,Z377⟩,Z1202,(R u123 Z2210 123),Z3489⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,Z1402,(R u34 (R u18 Z2557 18) 34),Z3726⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),Z2805,Z3911⟩⟩,⟨⟨⟨Z185,Z4014,Z185,Z185⟩,Z1058,Z2053,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R u1 Z420 1),Z4099,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,Z2241,Z3543⟩,⟨Z650,Z1437,(R u123 Z2640 123),Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,(R u61 Z2918 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4032,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),(R u109 Z2102 109),Z3319⟩,⟨⟨(R Z483 u2 2),Z4119,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1280,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3616⟩,⟨(R u94 Z703 94),(R u94 Z1528 94),Z2692,Z3832⟩,⟨Z922,(R u98 Z1828 98),Z2965,Z3954⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3976 u79 79),Z88,Z88⟩,Z970,(R u34 Z1916 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z315,(R Z4056 u112 112),Z315,Z315⟩,Z1184,(R u98 Z2161 98),Z3439⟩,⟨⟨Z534,Z4148,Z534,Z534⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3684⟩,⟨Z781,(R (R Z1627 u30 30) u31 31),Z2768,Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3995,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),Z2013,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z389,Z4074,Z389,Z389⟩,Z1213,(R Z2218 u111 111),Z3498⟩,⟨⟨Z613,Z4164,Z613,Z613⟩,Z1407,(R u98 (R u82 Z2583 82) 98),Z3759⟩,⟨Z815,(R u98 Z1736 98),(R (R Z2883 u55 55) u64 64),Z3916⟩⟩,⟨⟨⟨Z194,Z4018,Z194,Z194⟩,Z1069,(R (R Z2061 u103 103) u112 112),Z3177⟩,⟨⟨(R u1 Z426 1),(R Z4106 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2253,Z3561⟩,⟨(R u109 Z654 109),Z1442,Z2655,Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,(R u61 Z2930 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4036,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u94 (R u82 Z1119 82) 94),Z2117,Z3327⟩,⟨⟨Z498,Z4123,Z498,Z498⟩,Z1288,Z2341,Z3620⟩,⟨(R u94 Z713 94),(R u94 Z1533 94),Z2696,Z3854⟩,⟨Z935,(R u98 Z1839 98),Z2977,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3980 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u98 Z1936 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z320,Z4060,Z320,Z320⟩,Z1189,Z2174,Z3458⟩,⟨⟨Z547,Z4152,Z547,Z547⟩,(R Z1388 u95 95),(R Z2461 u64 64),Z3703⟩,⟨Z785,(R (R Z1631 u31 31) u64 64),Z2783,Z3900⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4006,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1025,Z2019,(R u123 Z3101 123)⟩,⟨⟨Z402,Z4078,Z402,Z402⟩,Z1217,Z2228,Z3517⟩,⟨Z617,Z1423,Z2604,Z3763⟩,⟨(R (R Z827 u79 79) u112 112),Z1746,Z2904,Z3922⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4023,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,Z2068,(R (R Z3203 u30 30) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4110 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1248,Z2269,Z3577⟩,⟨Z671,(R u61 Z1467 61),Z2671,Z3813⟩,⟨(R u82 Z906 82),(R u34 Z1803 34),(R u123 Z2941 123),Z3943⟩⟩,⟨⟨⟨Z275,Z4042,Z275,Z275⟩,Z1135,(R u34 Z2128 34),Z3337⟩,⟨⟨Z515,(R Z4136 u112 112),Z515,Z515⟩,(R u18 Z1303 18),Z2345,Z3637⟩,⟨Z719,(R u94 Z1538 94),(R u61 Z2708 61),Z3863⟩,⟨Z940,Z1852,Z2992,(R Z3962 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
