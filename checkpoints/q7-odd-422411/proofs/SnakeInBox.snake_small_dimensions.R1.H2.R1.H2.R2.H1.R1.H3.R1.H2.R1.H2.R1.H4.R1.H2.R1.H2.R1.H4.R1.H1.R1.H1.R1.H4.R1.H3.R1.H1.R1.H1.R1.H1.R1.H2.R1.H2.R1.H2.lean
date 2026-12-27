import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117659958689846) (lf 141838208024582) (lf 141838208024582)) (lf 62126769446957) (lf 62127843434513) (lf 133605898215603)) (node (node (lf 1187857) (lf 1966192) (lf 1187857) (lf 1187857)) (lf 12416639155) (lf 1540282755513507910) (lf 8658067521)) (node (lf 12550627475) (lf 68723839311917) (lf 53332555767837) (lf 3342667)) (node (lf 3825606697) (lf 1646665) (lf 15638257831) (lf 3473791))) (node (node (node (lf 22541666230281) (lf 133053390143546) (lf 22541666230281) (lf 22541666230281)) (lf 132503030800529) (lf 132506252353737) (lf 136905641320661)) (node (lf 1466515) (lf 66524279119897) (lf 66526963769417) (lf 3547567)) (node (lf 121508719730837) (lf 106115557073053) (lf 139103322218701) (lf 3244381)) (node (lf 32438747488267) (lf 15638143177) (lf 136905372803241) (lf 133050571571216))) (node (node (node (lf 10403045515) (lf 126457662455886) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 133605361361107) (lf 13872528070710125068344)) (node (lf 12282175623) (lf 136902151184553) (lf 123709622395033) (lf 3408175)) (node (lf 35736342700049) (lf 35738221944865) (lf 1843297) (lf 3342697)) (node (lf 7315365933) (lf 6241755211) (lf 138554371571884) (lf 136349643374616))) (node (node (node (lf 43431850270731) (lf 1785946) (lf 43431850270731) (lf 43431850270731)) (lf 12685058227) (lf 7852466261) (lf 14020102025498824769596)) (node (lf 12416393353) (lf 103916399583387) (lf 121510733373595) (lf 3277117)) (node (lf 56628540137479) (lf 14228750536) (lf 1859683) (lf 3375481)) (node (lf 11142112670088899674126) (lf 12322848423588720623686) (lf 16175177961) (lf 100067235512366)))) (node (node (node (node (lf 9799024774) (lf 1490998) (lf 9799024774) (lf 9799024774)) (lf 106114751783085) (lf 53331750363153) (lf 1099011914909499570)) (node (node (lf 792713258540826760) (lf 133057014022256) (lf 792713258540826760) (lf 792713258540826760)) (lf 1515577) (lf 14430134471) (lf 8657969249)) (node (lf 14698373275) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3490127)) (node (lf 12416524455) (lf 5973352521) (lf 1044962122311188646) (lf 85771570872336))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 139104933028053)) (node (lf 14161436819) (lf 94298575369917379513745432) (lf 136903762043093) (lf 3424537)) (node (lf 990895282651873428) (lf 7084401006900703232156) (lf 139103053652125) (lf 3440993)) (node (lf 96218878664843) (lf 50033081294923) (lf 1941613) (lf 95667712540696))) (node (node (node (lf 13624369291) (lf 136353267253326) (lf 13624369291) (lf 13624369291)) (lf 837769598330101906) (lf 133605092909203) (lf 136905641107641)) (node (lf 1761427) (lf 9150418326558640242840) (lf 8265118743802991411352) (lf 3522863)) (node (lf 434221) (lf 96718788228421268288176160) (lf 53332287299617) (lf 3375473)) (node (lf 15906218155) (lf 7315628109) (lf 1892559) (lf 102265050841116))) (node (node (node (lf 9731956875) (lf 138553095848026) (lf 9731956875) (lf 9731956875)) (lf 16443187381) (lf 14832804051) (lf 139104597410012)) (node (lf 50031738724379) (lf 103366643761306) (lf 120960977617050) (lf 3473729)) (node (lf 127005875314855) (lf 56630687948871) (lf 1982691) (lf 3506553)) (node (lf 11879702695) (lf 14027448523) (lf 132507057660081) (lf 117659421818926)))) (node (node (node (node (lf 9597689991) (lf 105565599039546) (lf 9597689991) (lf 9597689991)) (lf 97318524493969) (lf 114912858316945) (lf 66528306159701)) (node (node (lf 936845489248256136) (lf 138554706460786) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953558569) (lf 66526426882133) (lf 3187075)) (node (lf 1286173) (lf 139101174472891) (lf 123709890977997) (lf 3424599)) (node (lf 11879653513) (lf 7047028745) (lf 66527500754985) (lf 105562780467216))) (node (node (node (lf 900812294652502150) (lf 1572928) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878454323) (lf 63228026200147) (lf 1135041812513849524)) (node (lf 99516339658901) (lf 106115288719513) (lf 123709622509721) (lf 3195173)) (node (lf 1269903) (lf 4362592311) (lf 9298167940976811278492) (lf 3539297)) (node (lf 95669055742090) (lf 120410416455883) (lf 1639371844329504812) (lf 113259898847256))) (node (node (node (lf 95117487743115) (lf 126458199326806) (lf 95117487743115) (lf 95117487743115)) (lf 3825639475) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 1761463) (lf 33539064422427) (lf 51133398278219) (lf 3408183)) (node (lf 1482925) (lf 106115490054320) (lf 106390194929471083827036192) (lf 3359091)) (node (lf 12684992653) (lf 14832771277) (lf 1974385) (lf 119857237147676))) (node (node (node (lf 11745239183) (lf 133055940280416) (lf 11745239183) (lf 11745239183)) (lf 1499191) (lf 14564368533) (lf 1139544861982818492)) (node (lf 10537361547) (lf 35738222026797) (lf 53332555817045) (lf 3178821)) (node (lf 127005875298439) (lf 118211393167559) (lf 56631493189671) (lf 3391869)) (node (lf 1450033) (lf 936862535504150670) (lf 64329148424243) (lf 1425454)))) (node (node (node (node (lf 1171591) (lf 123157785346106) (lf 1171591) (lf 1171591)) (lf 132504104607917) (lf 123709085573265) (lf 13724918087124272185396)) (node (lf 1220755) (lf 66524279136297) (lf 66526426882121) (lf 3350935)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 139103053766861) (lf 3359067)) (node (lf 15637749897) (lf 13490512009) (lf 136905372803303) (lf 123154966773776))) (node (node (node (lf 5033517067) (lf 138551351017536) (lf 5033517067) (lf 5033517067)) (lf 11289668611578937106450) (lf 63227757748243) (lf 66528305946681)) (node (lf 12282175635) (lf 106115288703129) (lf 136904298930389) (lf 3326245)) (node (lf 53328528777241) (lf 4228309039) (lf 6510338127) (lf 3342691)) (node (lf 3288703019) (lf 113263389532298) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 136353804124246) (lf 112710479126669) (lf 112710479126669)) (lf 7852204085) (lf 5973385299) (lf 68727329235005)) (node (lf 48932092911641) (lf 11584834534455803985946) (lf 12765570287955625000986) (lf 3309881)) (node (lf 56628540153895) (lf 178126521466952) (lf 15101296856) (lf 3277173)) (node (lf 1433647) (lf 14832738445) (lf 13577380161132188991568) (lf 131951865233436))) (node (node (node (lf 11745222791) (lf 131956831289446) (lf 11745222791) (lf 11745222791)) (lf 1396149973103861810) (lf 1761367) (lf 210015311609918)) (node (lf 120407060603027) (lf 68723570860077) (lf 68725718605909) (lf 3293509)) (node (lf 1035927981531652230) (lf 127008023044231) (lf 1612345298024710182) (lf 3359103)) (node (lf 62125695688745) (lf 53331750412361) (lf 1666395090623021106) (lf 138550143057966))))) (node (node (node (node (node (lf 1138823) (lf 119858981978166) (lf 1138823) (lf 1138823)) (lf 35737416572945) (lf 62128917192781) (lf 134156727894226)) (node (node (lf 44532435656719) (lf 1982578) (lf 44532435656719) (lf 44532435656719)) (lf 12416639143) (lf 1540282755446358086) (lf 8658034801)) (node (lf 14698111123) (lf 68723839311901) (lf 68725987057741) (lf 3359055)) (node (lf 7046897705) (lf 5436416071) (lf 128108608413863) (lf 3506559))) (node (node (node (lf 84122371432583) (lf 136351925076026) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607889) (lf 123709085524113) (lf 136905641320629)) (node (lf 1728659) (lf 66524816023593) (lf 53332287234073) (lf 3383707)) (node (lf 121508719730829) (lf 139101174472877) (lf 123709890863261) (lf 3318163)) (node (lf 1342097980676988938) (lf 14564270217) (lf 136904835670185) (lf 136349106503696))) (node (node (node (lf 11476787339) (lf 1687630) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 120410819158163) (lf 13872528070709319761976)) (node (lf 14429659271) (lf 136902151184537) (lf 136904298930329) (lf 3440943)) (node (lf 53328528744465) (lf 35737953509409) (lf 53332555800657) (lf 3244397)) (node (lf 11879686315) (lf 6241787981) (lf 1974503) (lf 138548666662936))) (node (node (node (lf 43433863553039) (lf 131956025983066) (lf 43433863553039) (lf 43433863553039)) (lf 16443154611) (lf 5973385237) (lf 14020102025498287898684)) (node (lf 14563877001) (lf 846779546229620890) (lf 120410684874907) (lf 3375425)) (node (lf 10847144912192706764806) (lf 1630279) (lf 23757373539) (lf 3408249)) (node (lf 11142112670088899641358) (lf 12322848423588720623630) (lf 16175177937) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 97318524526737) (lf 62127843385361) (lf 133605831098546)) (node (node (lf 936828446616682632) (lf 136355548954736) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558581) (lf 118761685926086) (lf 8657969217)) (node (lf 120409073868947) (lf 106115557187765) (lf 68725718491165) (lf 3539279)) (node (lf 11342766217) (lf 7047094345) (lf 1908841) (lf 95667175669776))) (node (node (node (lf 110512261243017) (lf 119859653066816) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 1728595) (lf 139104933028021)) (node (lf 29139004497941) (lf 106115288719541) (lf 119311441764505) (lf 3490073)) (node (lf 990895282651873420) (lf 9298010295745849426076) (lf 9298167940976811344076) (lf 3473761)) (node (lf 102815948431499) (lf 50033081278475) (lf 68727060930637) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 138552290541646) (lf 13624500363) (lf 13624500363)) (lf 1089971177462849682) (lf 133605361344659) (lf 136905574121688)) (node (lf 14429905043) (lf 9150449853405299277976) (lf 9150562459341049888920) (lf 3162419)) (node (lf 160532187676712) (lf 96718788228421268019740704) (lf 106390194929471084095537232) (lf 3457393)) (node (lf 12685025453) (lf 14027432139) (lf 1892527) (lf 105563585773596))) (node (node (node (lf 113809185431691) (lf 126458870415456) (lf 113809185431691) (lf 113809185431691)) (lf 12685058197) (lf 16443416787) (lf 139104597409980)) (node (lf 50031738707987) (lf 102816283967642) (lf 120960977551514) (lf 3506497)) (node (lf 127004935774343) (lf 47834057990151) (lf 1892455) (lf 3187075)) (node (lf 11745452199) (lf 14027448519) (lf 132506789224625) (lf 119858445107246)))) (node (node (node (node (lf 1122439) (lf 113262180548666) (lf 1122439) (lf 1122439)) (lf 106114751783057) (lf 123709085573321) (lf 66528306159669)) (node (node (lf 936845489248239752) (lf 138555109113976) (lf 936845489248239752) (lf 936845489248239752)) (lf 35737953558553) (lf 53332287348809) (lf 3219847)) (node (lf 51129237069845) (lf 103916399665309) (lf 139103322218715) (lf 3473751)) (node (lf 15637815465) (lf 14027399367) (lf 66528037642313) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 131954281152576) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 63227623530515) (lf 1135043461982617780)) (node (lf 954862087250813074) (lf 136902151184567) (lf 136903762043081) (lf 3227941)) (node (lf 1261710) (lf 4362592303) (lf 9298154428528259072156) (lf 3162467)) (node (lf 102266125508746) (lf 120410282221707) (lf 1639378441399271468) (lf 117657945423896))) (node (node (node (lf 95118293049483) (lf 1753174) (lf 95118293049483) (lf 95118293049483)) (lf 7852171315) (lf 1089990970819895442) (lf 136904768684216)) (node (lf 14429905031) (lf 32439015923739) (lf 51133398278171) (lf 3424567)) (node (lf 12081004712) (lf 12953551032) (lf 123709890961617) (lf 3391859)) (node (lf 15906349229) (lf 15906513101) (lf 62129722695761) (lf 123155772080156))) (node (node (node (lf 13892722831) (lf 136354475212896) (lf 13892722831) (lf 13892722831)) (lf 34638441930803) (lf 16443482325) (lf 1056863)) (node (lf 12550643867) (lf 35738222026781) (lf 53332555817037) (lf 3195205)) (node (lf 819750800968704134) (lf 127008023060679) (lf 1612345848116297798) (lf 3416479)) (node (lf 35737416622125) (lf 1712209) (lf 1666395641519816786) (lf 131953073193006)))) (node (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 132506252353741) (lf 13724936101522781667380)) (node (lf 10403094675) (lf 66524279136281) (lf 66526426882073) (lf 3449251)) (node (lf 103914386186381) (lf 139100906021021) (lf 139103053766813) (lf 3391835)) (node (lf 8560118009301034123400) (lf 14564335817) (lf 136904835915977) (lf 126453501706256))) (node (node (node (lf 9597722763) (lf 117661569302606) (lf 9597722763) (lf 9597722763)) (lf 102816619602099) (lf 63228026183699) (lf 66527500640313)) (node (lf 1253511) (lf 136902151184565) (lf 123709622493337) (lf 3162407)) (node (lf 35736342732817) (lf 1581121) (lf 6376087639) (lf 3424615)) (node (lf 7315234859) (lf 119860459298954) (lf 139104127393965) (lf 1245208))) (node (node (node (lf 918828891648401546) (lf 138552827412566) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852236853) (lf 6241820755) (lf 68726792364093)) (node (lf 10330573028833030774804) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 3359035)) (node (lf 30239724199943) (lf 1679561) (lf 15101296848) (lf 3309941)) (node (lf 26941189349415) (lf 15906480269) (lf 13577380161132188991536) (lf 133051376877596))) (node (node (node (lf 13892706439) (lf 133056342933606) (lf 13892706439) (lf 13892706439)) (lf 1396149973103861798) (lf 48934106587207) (lf 8658067577)) (node (lf 102814874558603) (lf 68723570860061) (lf 68725718605901) (lf 3342661)) (node (lf 1384489) (lf 963883583378350214) (lf 15638257891) (lf 3383707)) (node (lf 35737416622097) (lf 62127843434569) (lf 134706483716307) (lf 102266795671606))))) (node (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 62126769446953) (lf 62127843418129) (lf 134156727894194)) (node (node (lf 44533509529617) (lf 2031736) (lf 44533509529617) (lf 44533509529617)) (lf 12282388647) (lf 14564384979) (lf 8658034785)) (node (lf 12550627467) (lf 68723570810909) (lf 53332555702301) (lf 3440975)) (node (lf 7046766601) (lf 5973286983) (lf 15504007367) (lf 3539327))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 7084346957107568115856) (lf 132505178546321) (lf 139104664576213)) (node (lf 12013756563) (lf 66524816023577) (lf 66526963769369) (lf 3277077)) (node (lf 846763051944411276) (lf 139101174472861) (lf 139103322218653) (lf 3375457)) (node (lf 1342104577746755594) (lf 15638012041) (lf 1080992019110232232) (lf 138548129792016))) (node (node (node (lf 13624270987) (lf 131955220676686) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 133605361377491) (lf 136905641238745)) (node (lf 14429905049) (lf 136901614182553) (lf 136903761928345) (lf 3457327)) (node (lf 53330676293657) (lf 96718788228421268288241712) (lf 53332555800609) (lf 3309933)) (node (lf 12684992683) (lf 7315529805) (lf 1974479) (lf 95667980976156))) (node (node (node (lf 43433863536651) (lf 133055537627226) (lf 43433863536651) (lf 43433863536651)) (lf 12685090997) (lf 7852499029) (lf 139104664527069)) (node (lf 972878684850651272) (lf 103366643826858) (lf 120960977617098) (lf 3408193)) (node (lf 100617059377319) (lf 47834058006599) (lf 23757471843) (lf 3424633)) (node (lf 97318524510375) (lf 12322848423588720590862) (lf 16175177905) (lf 105564793733166)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 132503030849709) (lf 62128917192721) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772813337) (lf 1777753) (lf 8657838145)) (node (lf 120409073868939) (lf 106115557187757) (lf 105181121517887267174711324) (lf 3359063)) (node (lf 15637749927) (lf 5436416009) (lf 66528037642343) (lf 100065222246416))) (node (node (node (lf 900803498022609030) (lf 123158187999296) (lf 900803498022609030) (lf 900803498022609030)) (lf 32439284441139) (lf 50033618231379) (lf 1135043461982863540)) (node (lf 10182981059645553156114) (lf 136901614297269) (lf 123709622509769) (lf 3490077)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 8265136760400524181660) (lf 3490145)) (node (lf 102816082649227) (lf 1486230763086635018) (lf 68727060930605) (lf 102264782405656))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1089973376486105234) (lf 1089990970954121427) (lf 136905574121656)) (node (lf 1499271) (lf 1531963) (lf 9150593986187708924056) (lf 3391797)) (node (lf 1417385) (lf 106115557171377) (lf 106390194929471084095537184) (lf 3482023)) (node (lf 11879686285) (lf 14832738507) (lf 1695919) (lf 113260167282716))) (node (node (node (lf 9731956871) (lf 1835104) (lf 9731956871) (lf 9731956871)) (lf 16443220149) (lf 14832836821) (lf 139104597278908)) (node (lf 50031738707979) (lf 1548349) (lf 120410617757850) (lf 3522881)) (node (lf 100617059360903) (lf 56630687883271) (lf 57731273482311) (lf 3219847)) (node (lf 11745452175) (lf 14027448463) (lf 1085497268139327664) (lf 123156980039726)))) (node (node (node (node (lf 11208302727) (lf 117660227125306) (lf 11208302727) (lf 11208302727)) (lf 132504104607919) (lf 114912858284177) (lf 68727597867093)) (node (lf 3422773267) (lf 66524816023607) (lf 66526963769431) (lf 3285391)) (node (lf 51131384569877) (lf 139100906021045) (lf 123709890977949) (lf 3490135)) (node (lf 12416524425) (lf 14564270279) (lf 66528037642281) (lf 117657408552976))) (node (node (node (lf 5033287691) (lf 133053792796736) (lf 5033287691) (lf 5033287691)) (lf 63225878470707) (lf 63228026216531) (lf 2039929)) (node (lf 954862087519248530) (lf 136901614297257) (lf 119311441666201) (lf 3260709)) (node (lf 18143888220177) (lf 4228341815) (lf 6510338139) (lf 3260771)) (node (lf 102266259726474) (lf 120410416439435) (lf 139104396091597) (lf 119856968712216))) (node (node (node (lf 112710479093899) (lf 131955757547606) (lf 112710479093899) (lf 112710479093899)) (lf 4094107701) (lf 1089990970954113170) (lf 1121530463204868280)) (node (lf 963870386017157254) (lf 11584834534455804051498) (lf 51133398212635) (lf 3506487)) (node (lf 1368103) (lf 12953551024) (lf 123709823844560) (lf 3424627)) (node (lf 15906218125) (lf 14027432077) (lf 62129722695729) (lf 126454307012636))) (node (node (node (lf 11745222795) (lf 138553498501216) (lf 11745222795) (lf 11745222795)) (lf 31339772796967) (lf 14832803989) (lf 1056831)) (node (lf 14698127515) (lf 68723839311931) (lf 68725987057755) (lf 3227973)) (node (lf 1035923583082487942) (lf 127007083520135) (lf 1612345848116297766) (lf 3441021)) (node (lf 62125695688749) (lf 53331750412365) (lf 1666395641519816754) (lf 133052584837166)))) (node (node (node (node (lf 1368199) (lf 1523770) (lf 1368199) (lf 1368199)) (lf 106114751733905) (lf 123709085556881) (lf 13724936103172250435636)) (node (lf 12013707411) (lf 35737953542169) (lf 66526963769429) (lf 3482023)) (node (lf 121506572230797) (lf 106115557138589) (lf 139103322218709) (lf 3440987)) (node (lf 1400875) (lf 15638077641) (lf 136904835915945) (lf 1179664))) (node (node (node (lf 10403029131) (lf 119860592590926) (lf 10403029131) (lf 10403029131)) (lf 133602945179827) (lf 120410953392339) (lf 13872528070710125199448)) (node (lf 1499289) (lf 136901614280857) (lf 136903762026649) (lf 3162411)) (node (lf 53328528777233) (lf 35738222010417) (lf 6376087631) (lf 3457383)) (node (lf 3288702989) (lf 1679437) (lf 138554573168844) (lf 131951596797976))) (node (node (node (lf 918828892453707914) (lf 123159932829786) (lf 918828892453707914) (lf 918828892453707914)) (lf 93091568025198314593337364) (lf 7852433491) (lf 14020102025498824900700)) (node (lf 10330573028833030774792) (lf 103916399648939) (lf 121510733439179) (lf 3391803)) (node (lf 56628540203047) (lf 1745097) (lf 15101264080) (lf 3342709)) (node (lf 25841409253391) (lf 1695823) (lf 13577380161132188794928) (lf 136349911810076))) (node (node (node (lf 13892968591) (lf 136354877866086) (lf 13892968591) (lf 13892968591)) (lf 1396149973036711974) (lf 12617996333166656897094) (lf 8658067569)) (node (lf 120407060603019) (lf 35738221977629) (lf 68725718605853) (lf 3211591)) (node (lf 3825541159) (lf 1035941177416278150) (lf 128108608643271) (lf 3408255)) (node (lf 62126769446959) (lf 62128917192783) (lf 134706483716275) (lf 105565330604086))))) (node (node (node (node (node (lf 1204363) (lf 126456051843126) (lf 1204363) (lf 1204363)) (lf 62126769446929) (lf 62128917192777) (lf 134156727763122)) (node (node (lf 114908697059469) (lf 2064508) (lf 114908697059469) (lf 114908697059469)) (lf 101167352135846) (lf 14564384967) (lf 8658034753)) (node (lf 14698111115) (lf 68723570745373) (lf 68725987057693) (lf 3457359)) (node (lf 11879653543) (lf 7047028807) (lf 15504007335) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 113262583201856) (lf 110511187435657) (lf 110511187435657)) (lf 8855301943827497320616) (lf 132506252353681) (lf 139104664576181)) (node (lf 14161240211) (lf 66524279021593) (lf 123709622509781) (lf 3375385)) (node (lf 990878240020267148) (lf 139100905906333) (lf 139103053717661) (lf 3408225)) (node (lf 102816082665643) (lf 1663051) (lf 1117020816129196200) (lf 85772107743256))) (node (node (node (lf 11476885643) (lf 133054732320846) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 120410953375891) (lf 136905641238713)) (node (lf 1499283) (lf 7084382990303170461848) (lf 9150593986187843240136) (lf 3506479)) (node (lf 53330676293649) (lf 96718788228421268288241696) (lf 53332555735073) (lf 3285391)) (node (lf 11611234445) (lf 5436448781) (lf 1974447) (lf 100066027552796))) (node (node (node (lf 43433863536647) (lf 136354072559706) (lf 43433863536647) (lf 43433863536647)) (lf 12416622741) (lf 14564368595) (lf 139104664395965)) (node (lf 1269787) (lf 103366643826842) (lf 990912328639266970) (lf 3440961)) (node (lf 100616656707719) (lf 56629748359175) (lf 1884387) (lf 3449251)) (node (lf 11879702699) (lf 12322848423038629232654) (lf 16175145169) (lf 113261375242286)))) (node (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 123709085573325) (lf 68727597867123)) (node (node (lf 936845489248256140) (lf 136355683172466) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524279136309) (lf 53332287348821) (lf 3162371)) (node (lf 8043618171440365453450) (lf 106115557187741) (lf 123709890978005) (lf 3408215)) (node (lf 12416589993) (lf 7047159881) (lf 66527500755017) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 126456722931776) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225610018867) (lf 63227757764691) (lf 1117027414004367540)) (node (lf 86321931657363) (lf 106115288719529) (lf 136904298930391) (lf 3178789)) (node (lf 990895282651824268) (lf 4362592315) (lf 9298167940976811344028) (lf 3514795)) (node (lf 102266259734699) (lf 1486237360156401674) (lf 68726792233005) (lf 105563317338136))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 1482805) (lf 981902380739747986) (lf 136905573990584)) (node (lf 1761415) (lf 33539064487979) (lf 1794139) (lf 3359031)) (node (lf 1482921) (lf 106115490054320) (lf 106390194929471084095471648) (lf 3506545)) (node (lf 15906250925) (lf 15906480331) (lf 131956832059566) (lf 117658213859356))) (node (node (node (lf 96216999387271) (lf 131956428636256) (lf 96216999387271) (lf 96216999387271)) (lf 16443154581) (lf 16443449557) (lf 139104060407996)) (node (lf 10537361555) (lf 35738222026805) (lf 1810525) (lf 3547567)) (node (lf 127005875364007) (lf 12027736546106405347334) (lf 57731273252903) (lf 3375485)) (node (lf 792729753094504590) (lf 13893197967) (lf 1990771) (lf 126455514972206)))) (node (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 132506252353743) (lf 68727597867061)) (node (lf 5570256915) (lf 31339772715033) (lf 53332287348761) (lf 3293443)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 139103053766869) (lf 3539287)) (node (lf 15637881001) (lf 15638012103) (lf 13282196222757367775272) (lf 119856431841296))) (node (node (node (lf 2885902347) (lf 136352327729216) (lf 2885902347) (lf 2885902347)) (lf 63225878437907) (lf 50033618214931) (lf 66528306077753)) (node (lf 1253523) (lf 136901614297241) (lf 136903762043033) (lf 3309861)) (node (lf 35736342732825) (lf 4228341807) (lf 6510338135) (lf 3309923)) (node (lf 1417261) (lf 119860593524939) (lf 139104396091565) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 133055269191766) (lf 95118293082253) (lf 95118293082253)) (lf 3825639445) (lf 1744981) (lf 2072701)) (node (lf 1253401) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3522871)) (node (lf 30239724216359) (lf 12953518256) (lf 123709823844560) (lf 3506547)) (node (lf 8707709976289488486540) (lf 15906611405) (lf 62129722499121) (lf 1277980))) (node (node (node (lf 13892706443) (lf 1884262) (lf 13892706443) (lf 13892706443)) (lf 11437260579666835947558) (lf 16443416725) (lf 778303)) (node (lf 102814874558611) (lf 33539064504349) (lf 53332555816989) (lf 3260741)) (node (lf 1035927981128999046) (lf 127008023109831) (lf 1612345848116068390) (lf 3506557)) (node (lf 35737416622121) (lf 62127843434573) (lf 1666395641519685682) (lf 136351119769646)))) (node (node (node (node (lf 1630343) (lf 131953878499386) (lf 1630343) (lf 1630343)) (lf 132504104607913) (lf 132505178579089) (lf 139104933028083)) (node (lf 1269907) (lf 66524816023605) (lf 53332287332377) (lf 3514795)) (node (lf 121508719730843) (lf 139101174472885) (lf 123709890928797) (lf 3490139)) (node (lf 32438747504683) (lf 14027399305) (lf 136905372803273) (lf 131951059927056))) (node (node (node (lf 11476770955) (lf 123159127523406) (lf 11476770955) (lf 11476770955)) (lf 133603213615283) (lf 133605092925651) (lf 13872528070710125199416)) (node (lf 1761433) (lf 106115288604825) (lf 136904298930377) (lf 3359023)) (node (lf 53330676293661) (lf 35738222010401) (lf 6376054863) (lf 3309929)) (node (lf 7315267629) (lf 5436448843) (lf 131957301805228) (lf 133051108442136))) (node (node (node (lf 1171471) (lf 126458467762266) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 6241853525) (lf 14020102025498824900668)) (node (lf 12416393365) (lf 103916399648923) (lf 121510733439131) (lf 3522875)) (node (lf 56628003266567) (lf 1745101) (lf 123709823844560) (lf 3252619)) (node (lf 11142112670088899674150) (lf 44535523139599) (lf 13577380161131920359472) (lf 138548935098396))) (node (node (node (lf 7600842263877932630150) (lf 138553901154406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 101717107957927) (lf 1540282755513507922) (lf 8658067553)) (node (lf 120409073885339) (lf 68723839311925) (lf 68725987057749) (lf 3162443)) (node (lf 7046766631) (lf 1035945575462789254) (lf 15638257863) (lf 3441023)) (node (lf 62125695688721) (lf 53331750412305) (lf 134706483585203) (lf 113261912113206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22560ff82070fc9 0x22543c581fd0f21 0xff429c83e0912b 0x22661cd8360912f) (w 0x1b8a44dc4a50f71 0x12943de489d8ef6 0x1bb244fc88b10de 0x226c43546ed8d42)) (q (w 0x39c173489b90fa 0x228e3b387649143 0x12d41b046e78dce 0x22963bd86be896b) (w 0x229e19983310fc1 0x1d94454c7670e51 0x18f2456c5511157 0x1de433c48af8b1a))) (q (q (w 0x1d9432046a38d46 0x1dec39247658d36 0x22ce3bd87789163 0x154445ac6790e4a) (w 0x1b6e3bd86da916f 0x22e643c840d0f35 0x1d8239ec69d0e79 0x22ee33c88b39166)) (q (w 0x2235fc89d0d7d 0xf2c44c48bd808a 0x1de43bd8748917f 0x104420a83609183) (w 0x23163af87429187 0x1bd2463c5b30d66 0x16ce1ac85b3118a 0xd2a462c15d03bd)))) (q (q (q (w 0x13dc3ec48c983fa 0x1e0c33c48cb90c6 0x233e17987dc919b 0x1f92468c2f30fb1) (w 0xcbc3f148d3866e 0x18ec2ef47e38666 0x1d241a585510c77 0x2246ac6e30e4a)) (q (w 0x1dac36548d7848e 0x236614a82768d97 0x18ca46dc2f50689 0x5401848dd84d2) (w 0x228617688a0802b 0x19aa46fc25f0491 0x52a470c1c50392 0x20e235ac6950d6a))) (q (q (w 0x238e415882d0a26 0x15642ad8467117d 0x68a472c4eb09d2 0x181a473c6910d7a) (w 0x1bdc1ac48e98c3e 0xae40a946958d2a 0x23ae15f82090def 0x22476c4c10ab9)) (q (w 0xba412088ef835a 0x1dcc39348f185ce 0x105c2ae48f38ee2 0x1f603e813291eb) (w 0x1f863f080750011 0x1cb247bc32f0691 0x23ee37588f98e5e 0x1d3438348fd8a9e))))) (q (q (q (q (w 0x23fe10f83568e0f 0x1c22480c4210ab9 0x240e36387098e5e 0x87c482c31f02a5) (w 0x241e1ab83530396 0x1b9234dc69b0da5 0x22369c7710ee6 0x242607b86e581f6)) (q (w 0x1c9438cc77b0e31 0x1b763b986dc9217 0x20aa486c68110e9 0x1dba487c85d0d1a) (w 0x3c400449118e32 0x1aba48ac0ef1227 0xcaa473c14b11ce 0x245e1a983570396))) (q (q (w 0x1ae41ac86990df5 0x246e20983609233 0x24762ae85210a3a 0x144448d491f8ab2) (w 0x156445f855a9243 0x1dfe3bf86789247 0xd84290840f0ab5 0x249648f84c10976)) (q (w 0x249e290851d06c1 0xc8c33781cf06a9 0x24ae15f86f69253 0x13aa496c3b5104d) (w 0x12d2497c5190762 0x1bfc1d644ab8956 0xeb61ac86f10d22 0x1b1225ac4450915)))) (q (q (q (w 0x1ba40f189318d3a 0x24d603b80089267 0x24de41385cd0fc9 0x12ec49cc40f06c1) (w 0x24ee2ac855b0982 0x40c49ec1070011 0x1b3e3bd86ce927f 0x1b8a4a0c6e70c81)) (q (w 0x1a7c36a49438d9e 0x156c45f84e4928b 0x1d9c38849478a26 0x1c363bd870c9293) (w 0x19e4362874d0f01 0x1a8436446c583c6 0x1c164a487048d93 0xc8c3a6c20906a9))) (q (q (w 0x253628c83609297 0x201440084951019 0x25463868724929f 0x54a4a9c7730ee1) (w 0xa5443949558326 0x153a4abc805105a 0x54a34fc69f0e5a 0x1dc0994959841e)) (q (w 0x2576104815292b7 0x4cc4afc1050011 0x258e378835892c3 0x1ae24b2c32306a9) (w 0x1bec34cc14b0d32 0x2212bc35904ae 0x259e08286b98202 0x193a4b4c0750265)))))) (q (q (q (q (q (w 0x83c4ae496b8c3e 0x25b6185815292bb 0x1a4e34986b10295 0x1f9a358c8fb0691) (w 0xee24b7c07700ea 0xce43f24971879a 0x231e463814a92e7 0x9f416b86dd0da1)) (q (w 0x25de1da800892eb 0x224bcc61f0c09 0x24cc1a4497b8482 0x1c0e3bd870292fb) (w 0x1084493497f8e4a 0x260e3b9871a9303 0x19ec41b470f8e1e 0x106c2aa49858d02))) (q (q (w 0x18a42cf892706c2 0x22324c3c64f0ca6 0x192a4c4c84b082e 0x1a2c41b498b8c3e) (w 0x19ec439498d8d06 0x1a24439498f8cfe 0x1a1441b49918d06 0x1a1c4394993905a)) (q (w 0x25924c9c9930d1a 0x25524b2c15312ba 0x72c327865304da 0x265610c835492ab) (w 0x26660a989978646 0x266e48382af0556 0xd4c1ab84c312a9 0x48405a499d8562)))) (q (q (q (w 0xa1a4cfc26b08ea 0x25740f489a184c2 0x267e04c899e9347 0x26860b789a112b9) (w 0x217a4d2c3b509c9 0x1f7a4d3c87b086a 0x1de24d4c2f505e6 0x227633c8349113a)) (q (w 0xbcc3ea49ab8606 0xc0c3fc49ad9036 0xc0c44347c58f8a 0x1cbc3c149af8fae) (w 0x21bc342888a8f07 0x8ec17249919322 0x1a743a549b18616 0x1fa424a87f69367))) (q (q (w 0x21d427e885c936b 0x54416449b78fa6 0x7ec1a549b9829a 0x26f629b886c9377) (w 0xb9417480a50495 0x1d563b38754937f 0x1b8c3a8c77b0ea1 0x13a44b884ec8ef7)) (q (w 0x26f64de885292e3 0xd1a112c18f0449 0x1dcc36846d38da6 0x24d24e1c7531383) (w 0x99419549c580f6 0x27263b08642938f 0x224e5c5391085 0x273e06789cd8192))))) (q (q (q (q (w 0xb9a4e8c0cf1279 0x259a4e9c25f04ca 0x6c24eac133019e 0xb9c17589d7838a) (w 0x276e3b5868e93b3 0x27760a580010d5e 0x1d4a4efc4a50c81 0x270c13c47538ee6)) (q (w 0x278e14a883093c3 0x1afc1a449e5910a 0x1a3c00046bf83c2 0x31c004468f8d22) (w 0x1dd24f3c0cd0d23 0x183c2fb47658eca 0xa4c14a87c093d3 0x27b6195835093d7))) (q (q (w 0x21b24f7c10909d1 0x14d443049cb9396 0x27c00449f190da 0x1a8635086de93e7) (w 0x15e236fc29b13bd 0xa541a549df82ba 0x27de2c6864293eb 0x1a763a5869d0dd1)) (q (w 0x1ba630682ed0cd9 0x25323a5c0430265 0x11bc317494d8a2e 0x250e4a1827893f3) (w 0x183433649fb868e 0x9b431749fd89de 0xb5a4ffc66f0cd2 0x11ac2284a01846a)))) (q (q (q (w 0x17a62f485be9407 0x1bfa502c4730cdd 0x183c42546ff8ed6 0x24862878920940f) (w 0x22504c5590aba 0xe8c0494a0b80f2 0x283e188866c941b 0x28463f981fb0f3d)) (q (w 0x2842509c1d903fa 0x1c343a44a11912a 0x285e14d8836942b 0x13b250cc4a706c1) (w 0x1d9c39d4a1b888a 0x287628883608e77 0xd8250fc0470265 0x11bc1b04a2188da))) (q (q (w 0x11bc1d183609447 0x129c2568360944b 0x28a61c98360944f 0x1c6a515c4bf06c1) (w 0x534165471b9382 0x270623483608597 0x192c32982690c61 0x28be0218008945b)) (q (w 0x1902518c50f1439 0x74c2df4a338936 0x19a451bc66d146b 0xa242c586529473) (w 0x28f612f82c69477 0x192c32781970b49 0x29060c98652947f 0x24fc098801f07e1))))))) (q (q (q (q (q (q (w 0x139428884ed1236 0x24e620989389487 0x290e521850f09c9 0x291620c807307e1) (w 0x2706209840f1381 0x122424283f10ab2 0x15741f5848a948f 0x129c49c83f09493)) (q (w 0x1245238a49090e 0x2182523c0770266 0x9941aa4a4b8a7a 0x5441148a4d86ae) (w 0x292c4214a4f829e 0x291e4e68a471497 0x23c10e80310115 0x276c3784a5180d2))) (q (q (w 0xd4a378c3590002 0x276e46f824904c2 0x2772529c5cb0acd 0x18ca4eec22d0466) (w 0x181252ac66704da 0x293c1308a5794a6 0x296e234855894b3 0xd541a9818f0591)) (q (w 0x26e40e583568593 0xd8252ec2c90656 0x29865278a5f8842 0x298412582eb14b9) (w 0x2403a80690086 0xe741b04a5d8266 0x144c2888a5d145a 0x12142ae85590a2a)))) (q (q (q (w 0x111c49f80d1017e 0x111e5238445087a 0x122a52ec0690265 0x1444287855d1452) (w 0x291c2238511144e 0xf2c1cd8a189453 0x28a4272855b0ab2 0x111e0678a47088e)) (q (w 0x28662ae83d10ab1 0x28a61ad835f0996 0x2182523c44710a5 0x291e5238a618a76) (w 0xee2531c09f0265 0x13b427483cd07de 0x1c08181330146 0x90c1754a65948e))) (q (q (w 0x29a629f884294cf 0x52a535c30d05d1 0x25541a949199232 0xd5c0e5835292ab) (w 0x29be2e1856694db 0x111c534ca6910a5 0x156c1cd855894e3 0x29d6176866e94e7)) (q (w 0xd8453bc46f0cd1 0x29c253cc41b0bc6 0x290a532ca65138a 0x24e2538c4e109be) (w 0x15641f48a4308ce 0x29940998a710ab6 0x111e2238a69148e 0x17143c981fb0fcd))))) (q (q (q (q (w 0x9b41964a439422 0xa41b04a478cce 0x286c05180d48053 0x1a3441c4a6589da) (w 0xe541bd4a718cfe 0x29f6358854c94f7 0x14be297835f0a61 0x1d3a298c40d0aa1)) (q (w 0x11cc301474f8e5e 0x2a06289866c94ff 0x2a0e32581970c9d 0x2a1627683cd09d1) (w 0x2572543c2430c15 0x10742ad4a898556 0x19e445986409517 0x1532546c60f1167))) (q (q (w 0x260c3be48b5916a 0x8415380dc951f 0x136438d82788043 0x1c6e19a8435046a) (w 0x2a461d483ab0de1 0xee2549c1d30cd1 0x2a5627484e50092 0x2a5e3408303068d)) (q (w 0x25063438941068d 0xb9a2e0c3d70b81 0xe640184a998212 0x25442a84399802e) (w 0x10b43784a9b8902 0x12ec1b04437886e 0x12e45154a9d8982 0x297e20d8a5e9457)))) (q (q (q (w 0x2a7e131826d05c9 0x163425288ad0c85 0x23c0088030915b 0x242c2a640118126) (w 0x1d3c396490b89b2 0x1d3e12186048e5b 0x1c52550c0f50265 0x22a42a64945928a)) (q (w 0xff42ec47118e22 0x2a8e1fc85509153 0x5d2552c4a50a99 0xc941a94aa7830e) (w 0x19e43c187149553 0x2aae3be86788f07 0x22d2556c5071169 0x1dcc3be4aaf89ea))) (q (q (w 0x19743b8c6790ee2 0x1bee37d83588efb 0x152a558c0e10111 0x1c523bcc7791162) (w 0x1a843c247158e5e 0xb6e33c82db1163 0x1e1436bc6ef0dad 0xa6c377c67904f2)) (q (w 0x2ad600f848a9567 0xb5a55bc1451169 0x1b5c13e4ab985f6 0x2ad41be848a9577) (w 0x2afe1fe85dc957b 0x1552560c4af147d 0x740ba4ac3895e 0x2b12563c287158b)))))) (q (q (q (q (q (w 0x1552562c287029e 0x28fa564c3d707a6 0x230433c4acb88d6 0x1be4391875a9183) (w 0x15ca566c3590c36 0xabc14345738b1a 0x188c11e8604959f 0x1bd637a835895a3)) (q (w 0x192a569c5990c95 0x187c3344ad588d6 0x6360c685a495af 0x152a56cc60d0cc1) (w 0x1be41ac4adb92a2 0x182c13186328df3 0x6fc2d94add8c06 0x16ce455863c837f))) (q (q (w 0x223bcc7790cf1 0x12f43274adf80da 0x1c7e397871e95c3 0x19e2571c10d09d9) (w 0x145c33448b19162 0x2b9e2538abc95cb 0x19a2458c8b105ad 0x2bae3128ae98a3a)) (q (w 0x2a3e33c8a8f09b1 0x2bb62ad846d0ab9 0xd42577c30f05cd 0x249c3344197832e) (w 0xdde1bb848a95e3 0xd2a579c2a51281 0xacc3274af58526 0x560c5801495ef)))) (q (q (q (w 0x29520c5c33b1421 0x1a0c4574a1188e6 0x1b7e34286de915f 0x236a521c33b1485) (w 0xcc446c48db865e 0x14c6344853091b3 0x25d24d0c34d1341 0x14dc54d4975866a)) (q (w 0x29e62a98a7894ab 0x2aba53ec68d14f9 0x14d44854a9b8a6a 0x26ae34089aa9217) (w 0x2352456c6851159 0x1a5c00048d58d0e 0x1a5e357814a8003 0x52a357c6b30295))) (q (q (w 0x1b3412e414b8d6e 0xd66379835884bb 0x19e2359c7850cf1 0x1dcc12e46798f02) (w 0x1aa63b386a884bb 0x1ab2355c72f0d55 0x1dac39946ad8e5e 0x1aee3b586ba8d6f)) (q (w 0xd6235ec76b0d79 0x1d7c35743598eda 0x1b363af86f48d5f 0x2379c7470e69) (w 0x1c8c37c40018e46 0x17a61e985e88deb 0x268a37cc68111b5 0x108453c4723869a))))) (q (q (q (q (w 0x1cce33f8a9a8e5f 0x296238dc53b0e35 0x124437a473584da 0x1cdc2b244918932) (w 0x1d1e0748ab88933 0x18fa3afc28111bd 0x1d842ed865f067a 0x2aac35189b312a6)) (q (w 0xbcc1a347678cf2 0x163c2c889188ed7 0x1db600c80d48b23 0xb9a3b9c0470361) (w 0x29c4ec478193ae 0x1a8c3714785800e 0x268e34e85dc91b7 0x182a4ebc46914fd))) (q (q (w 0x2ba252cc60508d6 0x3cc1734a37946e 0x29fe180869894f3 0x1bc254dc01f14f5) (w 0x49a557c36b06ca 0x2ae607881330076 0x2aaa574c32106a9 0x28c2274af99306)) (q (w 0x2bf6054844e95f7 0x4ac04c826b0165 0x148c545426b824e 0x2c0602181b095ff) (w 0xd2a4d1c9a30691 0x1b9c3214b0391b6 0x8640a946e78696 0x2c1e2158606960b)))) (q (q (q (w 0x140874b098456 0x32c06980089617 0x2c3e0c38286961b 0x299a588c42b09d1) (w 0x13923c0c2430f02 0x2b0c22283cb8796 0x10ec5484b138a22 0x2c5637683468877)) (q (w 0x1982488c91109b1 0xa241a94b178ede 0xaec16081529633 0x2c7646d83469637) (w 0xbec07489110cc1 0x1d1c2f884d8963f 0x31c4e24b218cc2 0x2c9610f81529647))) (q (q (w 0x2a42593c30b06ae 0x54a594c36b06ca 0x1bd43a24b2b855e 0x2cb60e087458b62) (w 0x54a58fc4fd163d 0x16ac48c4b2f863a 0x7c42ef4b318b5a 0x18de144863706ae)) (q (w 0xd5c1a981cb0451 0x1d8431b86429667 0x18de3b0863d0e92 0x2cd615282f51281) (w 0x86459bc30d06a9 0x2b562f38ad49673 0x19a259dc6291471 0x18343274b3d8c52)))))))) (q (q (q (q (q (q (q (w 0x13f40748b20967f 0xd2c34e85de9643 0x39c11582e69683 0x2d163aa871c9687) (w 0x4bc095809b0165 0x2d1e1b586f08137 0x54a53ec13f14f9 0xff43bc4b498396)) (q (w 0x149c29483609697 0x29de2368a76969b 0x2d3e110821b02a5 0xd1a53bca7713fd) (w 0x28c2294b51828a 0x1d0c2d84b538916 0x1d0e11183548b63 0x186a5aac36b0901))) (q (q (w 0x180a5abc64304b2 0x18f25acc625087e 0x189c3024b5796ae 0x2d7611e815296b7) (w 0x2d7e334846b13fd 0x225b0c18702a5 0x8740a94b638146 0x1b34390850c96cb)) (q (w 0x1b3639b85628a1b 0xf941f08035075d 0x177c1e481be806b 0x1d020dfc58d0bb2) (w 0xdcc24543af8d32 0x1984479854c8e43 0xbac18c81b08e83 0x18cc46e8ac491e7)))) (q (q (q (w 0x29f61798a7c958b 0xbac17482610495 0x2da6371834a96cf 0x2dae27580a708a1) (w 0x1be25b6ca5f0ab5 0x23da5b7c2050546 0x11f25b8c2f511b6 0x2a43c24b7386d2)) (q (w 0x2dd60e187728f0b 0x2cc415182050689 0x198c33086170c2a 0xd4c4cf80e496ef) (w 0xfdc2d585d8933f 0x2db4253855887ef 0xd741c98b528bb3 0xd741b98b5296f3))) (q (q (w 0x2df621585f696f7 0x29c5bfc3b909d5 0x2e0654a8451000e 0x2d25c1c243050d) (w 0x54a5c2c0e50132 0x1ba41a34b878632 0x88c1ab46e99166 0x2e2e306864c9713)) (q (w 0x1bfe01a86ff12c5 0xd4234fc69f1199 0x16d43344b8d8566 0x2e46246864e971f) (w 0x12a41b04b938512 0x12f41b044a98966 0xb0c1ab4b95898a 0x2e662398a2c972f))))) (q (q (q (q (w 0x226623683d11131 0x2e6e1ae859f1459 0xd1a5b5cb6b09c9 0x3e42744b9d85ea) (w 0x2e7e17a88f681f3 0x740c4828302e5 0xab43264ba18b12 0x2e843294ba38c56)) (q (w 0xe745164ba586e6 0x175c3314ba786ba 0x2eae2c585769753 0x19ba5d6c2ad0c9d) (w 0xad40a94baf864e 0x2ece15a86529763 0x10c421d4bb58b3a 0x10ee21a8b728863))) (q (q (w 0x188c5d64b738f06 0x1b4e3698660975b 0x16e45dbc21b0bd9 0xf5c1e784e48b73) (w 0x2eee28c8ad69773 0x2ee62228bb90951 0x181a5dec24305cd 0x2eea5dfc623047e)) (q (w 0x14b25dcc4a91772 0x187c56b866b0636 0x2f062db866a9777 0x25341b085b515ad) (w 0x2bf43024bc38882 0xc341a84afd8c06 0x2f1e1218ac6978b 0x4ca590c2fb1641)))) (q (q (q (w 0x64c2d24bc980e6 0x2f361d88b6a9797 0x2f3e1ae8629147d 0x5d25e8c46b06c1) (w 0x11fa5e9c5a10b32 0x2cec1b04bd5892e 0x2f5e1ce864a9677 0x2cf64a68b3d06c1)) (q (w 0x2f66206813d0a9d 0x19425edc0a105cd 0x2ec0044bdd8512 0x2f8613682e697bf) (w 0x19825f1c60d0ca9 0x22ac2a64be58c1e 0x2f9e19189049157 0x1a625f4c35d0a59))) (q (q (w 0xd4a5f5c201040a 0x1d6c30c4bed8566 0xf345104bef8dea 0x233438f84da97e3) (w 0x96c2308bee97e7 0x10fc310860297eb 0x198c5fa865c97ef 0xd6c1af84c697eb)) (q (w 0x2fe60248132898f 0xbaa5fdc2610491 0x85c37b4bfd848e 0x2ffe37a875a8def) (w 0x13a2600c4950aa1 0x112c07c44438886 0x16ce2d9855081f3 0x300e1af85b513fd)))))) (q (q (q (q (q (w 0x30162ce82c50ca5 0x19b433483d31469 0x301e1af85be946b 0x1034298872d0bbd) (w 0x302e19081529813 0x11f2606c43508fd 0x16342ef4c0f886a 0x250630789409823)) (q (w 0x193a609cbe706a5 0x11cc1b04c158c56 0x19a444c864a982f 0x156c25f89269833) (w 0x189c3364c1b8aba 0x307e313866a983b 0xb62610c2191649 0x103c5154c238d42))) (q (q (w 0x309e1608652984b 0x18c2614c1cf0cd5 0x30b63268c2b88de 0x1d06283813d0e81) (w 0x17d421982730471 0x1ce436585630be6 0x8e659886990d2e 0x19d430787650cc1)) (q (w 0x185c30a8b3084e7 0x16542c982388867 0x22bc183830505f6 0x198432e86410c7a) (w 0x1c943a886750c1e 0x1ca4451872712a6 0xc160e181b08473 0x1fa2183c0e909b1)))) (q (q (q (w 0x10cc33146cb892e 0x745b147658cc2 0x30c60348008985f 0x6f41e3846304ad) (w 0x45e08c81170302 0x1eaa08cc2a51019 0x23f45cf41bd817e 0x12940de425789ea)) (q (w 0x6f62a0880d129e 0x198a1e3c303101d 0x1654598446385f6 0xbfc1a348fd8b26) (w 0x9643304c33853e 0xd8212cc2ff068e 0x29f261ac5230a3e 0xa741a34a7d89ee))) (q (q (w 0x7dc0a54c3785de 0x9841754c3983e6 0xf1c3e34c3b85d2 0x180a1e3c5230a42) (w 0x113a61ec46f08ce 0x11b450e4c3f88ce 0x31060798132943b 0x2bea621c0a312e1)) (q (w 0x8fc1724afb88ce 0x2d5e5ff8b56988b 0xba40508019145d 0x156a517c13305ce) (w 0xafc1ab4bff8832 0x2cba624c21d188f 0x85c0a94b2f8642 0xd4c37b83549897))))) (q (q (q (q (w 0x313615c83528def 0x85c5744c4f863a 0x314e12382e698a3 0xe6262ac31d06a5) (w 0xe66045808f0322 0x1b9e0fe858d0dcd 0x24c0cc83a50021 0x8fc311860498af)) (q (w 0x25b6186896c98b3 0x316e17480a505c9 0x49c09481d100b5 0x31760ff81e08253) (w 0x317e04f80410011 0x192a630c94d09d1 0x30bc2454b999732 0x318e2b3860a985f))) (q (q (w 0x27ea632c6c903c1 0x27ee33b86730526 0x319e0e582610659 0x27ea634c28505d5) (w 0x28400449fb8456 0x180c131824898d7 0x27440994c6d8c16 0x31be222860a93a3)) (q (w 0x111430182630c15 0x31c4124860a98e3 0x6b45b34c73888a 0x31d60a287b4835b) (w 0x31de179813b11ed 0x4aa63cc1070265 0xdcc1b04c7b8a36 0x26f406489c498fb)))) (q (q (q (w 0x26f406489d11396 0xf5c29649bd93e2 0x17da4e5c66d0cd6 0x1af434b49d1846a) (w 0x31fe3a985f693e3 0x9da640c6c903bd 0x7f457a4c83846a 0x3216307863e95eb)) (q (w 0x321e0fd82f50691 0xb9a644c45109d9 0x11a427548f391e6 0xed4571cae308a2) (w 0xc00380d49917 0xa1c0668c6a991b 0x32462348450991f 0x27b2649c15d10d5))) (q (q (w 0x5d40a7814d030e 0x24e24f6c287019a 0x32562ac855d0a3e 0x156a64bc1931665) (w 0x16ec3374c9997e2 0x32760e981529937 0x156464fcc250ab5 0xf341dd4ca1937a)) (q (w 0x32962f785689947 0x1d3a653c39506fd 0xda41f24ca98c3e 0x32b620085de9957) (w 0x229e45389730ff9 0x1f4a4b9cc931009 0x1a244544c938606 0x6ce0e281b29153))))))) (q (q (q (q (q (q (w 0x5da657c10905d5 0x20220bbc1ef0b96 0xcd440e4cb18562 0x2cdc0a94cb19962) (w 0x54a59bc2bf0572 0x1d45054cb3861a 0x23ac59b8cb09417 0x1fc419c880891d7)) (q (w 0x20c415888eb166f 0x181452c88dc91d7 0x22ae455864091bb 0x20a2469c8d31021) (w 0x2c7a658c82f06d2 0x9941724b1f886a 0x32de18c89be996b 0x18ba65cc469089d))) (q (q (w 0x15a42c44a05940a 0x2dc3f081329977 0xcc419980bd0176 0x97c65a47e191d6) (w 0x63c0c481ee996b 0x18b6502862c997b 0x28161ff840d1089 0x32fe27a84f70fbd)) (q (w 0x2072660c1051039 0x330666080090202 0x3302661c9671031 0x1f84475832f0176) (w 0x23ae19987f08fc3 0x1f22660c1a70fe1 0x1e9a662c7ad0272 0x1ed2663c7dd094a)))) (q (q (q (w 0x234a664c867094a 0x103445647e38fc6 0x1fb43f988d38286 0x1fdc3d4878b0fde) (w 0x2ba657481529997 0x207419ac3351011 0x13dc3e44ccd81a2 0xf540974ccf9032)) (q (w 0x5da668c5230ab6 0x27546664177997a 0x20c265ec0c91416 0x334e4048ccd8662) (w 0x27560648a0b13a9 0x20c256fc06915bd 0xccc4184cd591d6 0x336608482e899af))) (q (q (w 0x54a66dc2bb02a5 0x337e1578cdd8556 0x32fc3e8850710d1 0x281e5038846997f) (w 0x220a670c59110fd 0x183c3d04ce38c1e 0x19d44554ce58f4a 0x12943dd4ce78cee)) (q (w 0x4cc02182e899d3 0x92c1754ceb820a 0x33be50c853299db 0x34459b4cf18ab2) (w 0x33d661e8adc99e7 0xb8a65eccbd19e5 0x70c0a94cf384be 0x19aa67cc18f19ef))))) (q (q (q (q (w 0x1c446064cfb8c3e 0x2441ea805c8e23 0xb840f74cfd8112 0xc2c1a94cff86aa) (w 0xeac1d484369a03 0x19ac1eb85be8757 0x34161348d038cda 0x4ca683c1050265)) (q (w 0x282c59b4d0992ce 0x32d41a94d0b8266 0x1e40f7895d0616 0x79e0f38cfe9a1b) (w 0x3432583c60d160d 0x2403c801d03ce 0x334c6858105166e 0x79c080813283cf))) (q (q (w 0x342e0038c4299ff 0x34361ad835d0a65 0x29ca4dbccbf136d 0x7b467f4d0f9a1a) (w 0x2841754cff966e 0x79e0f3810119fe 0xd4a67fc2c106ad 0xd82682c30b1a0a)) (q (w 0x632688c41d0846 0x19343278d138742 0xd740c686529a2b 0x63668a863108de) (w 0x176a68bc3fd0a9d 0x346e0fe8d198b1a 0xd4268ec22102a5 0x167c2f64d1f8622)))) (q (q (q (w 0x17b42e185a69a43 0x349652f85549a47 0xdf2693c42506c1 0xdf62298b53000a) (w 0xd82481c90303c5 0xacc5e24d298b36 0x21d434288929a57 0x2434416498f931e)) (q (w 0xc9c338490d94e2 0xa4c5814a71969a 0x2fca696c1450d1a 0x1fb25f9c33701d2) (w 0x126c3d649b5936a 0x126c3d54d2f9046 0x1d340a94d31901a 0xaec69acb2f1a67))) (q (q (w 0xa0c0f74d378582 0x334004428386ae 0x6a60d482829a73 0xaac141c72306a5) (w 0x34ee15986528e47 0xd5c0e5872302a5 0x8240d4472386a6 0x31c004807502a6)) (q (w 0xcd439182ab019a 0x125424d87b68353 0x1f0424b88728e47 0x34442c4d3d8e46) (w 0x213c25287b29a7f 0x34f469f80d11a83 0x350e15783569a7f 0xcd40d48d45841e)))))) (q (q (q (q (q (w 0x15641ce8c168353 0x194c19ac55d1432 0x20c26a3c64f182f 0x10a20d4c32f0352) (w 0x21626a4c35d06be 0x20ea6a5cd3d1a82 0xa1a6a6c7b1092e 0xecc2734d4f84c6)) (q (w 0xe5c55e4d518a22 0x125c3dd4d538916 0x355e4298d5590da 0xd426acc32302a5) (w 0x9326adc2090646 0x19c26aec2870142 0x357e1af851d0b7e 0x6a619b81a90fe1))) (q (q (w 0x240219bc8fd0bb9 0x29526b0c35b153a 0x194c6a54d6386d2 0x13a44db4d65891a) (w 0x22ec4574d6789de 0x35a610b8b649177 0x24e26b5c51511c9 0x15726b6c55b094e)) (q (w 0x34441144d6f944e 0xcdc2ef4d7194be 0x31ee07a8c7a866f 0x17a26b9c4ad1439) (w 0x111c4de45e9839e 0x2bee2428afa888f 0x2b92391c7231a81 0x1a045cf4ae58c4a)))) (q (q (q (w 0x16e620f85b8973f 0x30325f2c67b17c9 0xe6c5bc4d418a76 0x10ee29e843a96f3) (w 0x30da619c67b1865 0x1a2468b4c37865e 0x346e3418d1a9a2f 0x2dca5a8c68d16a1)) (q (w 0xcbc53e4b738a7a 0x321e1998c8694fb 0x341257ac33115e9 0x40c6854d0582a2) (w 0x22ee34188ba9a17 0x2a32528c00314a1 0x14fc5aa4a8d8cf6 0x2d2e3448b4a96ab))) (q (q (w 0x95a369c6810da5 0x1a0412c42578a6a 0x1d0633f874084b3 0x2dc235fc3330d7d) (w 0x26f4665432f865e 0x16ce34285b296e3 0x1b9a665c3311a59 0x1a3455b46e78666)) (q (w 0x18de3418636956f 0xfda3b3c67b0ecd 0x14dc5ea43f78cfa 0x303e29d8c0e97ab) (w 0x29f268bc5391a2d 0x1a046434a7d8a6a 0x6b600381ac990f 0x2d2a57ac68b15e9))))) (q (q (q (q (w 0x1a3412b4b4b8a72 0xcbe340832e84af 0x6fa373c68b0dcd 0xbcc44e41bf8d06) (w 0x35d60e485be9a5b 0xda41ff806307c9 0xc2c31945378a6e 0x26e45e24d778622)) (q (w 0x12427083ba9af3 0x296431986049af7 0x35fe18186d29afb 0x2cba6c0c4fd17c9) (w 0x360e1ab8353041e 0x13a20d9c1b303dd 0x70448c4d8589de 0x2c2e0018b0a9b0f))) (q (q (w 0x1e2c3f683ff0fcd 0xd423c5c5c70b8a 0x1e926c4c2ab063e 0x1f326c5c84b07fe) (w 0x15da6c6c78907fe 0xc8466f4d8f86d2 0x364e1ab83551b23 0x936126800502e9)) (q (w 0x21fa6cac2b306ad 0x1fc26cbc84b06d2 0xab45d84d998b8e 0x5be0b78d149763) (w 0x358a6cdc1390f95 0x36761fe8d638cea 0x367e43f858d1125 0x3686004893f12d1)))) (q (q (q (w 0x15726d1c0f10265 0x2886514855b1442 0x210a6d2c4f70f2d 0xebc2cb4da786d2) (w 0x36a62c38604875f 0x36ae52e803d0115 0xf45284dad80d2 0x36c662a81529b5f)) (q (w 0x36ce647816d0011 0x20fa6dac26d0c99 0x2f926dbc7990802 0x16344474db985f6) (w 0x16344424dbb90f6 0x1d463c4dbd90ee 0x21746a0884e9b7f 0x216a6e1c8711b83))) (q (q (w 0xc26e2c8570c1e 0x3dc00443a5874a 0x37260d4881c9b8f 0xb9a695c2191a55) (w 0xc2c0a889b10ee6 0x373612188dc9b97 0x159a6e7c5b70cdd 0x2f026e8cd7d02d2)) (q (w 0x339a5e0c5b70c5a 0x289a673c4a50a0e 0x102c5984dd38a46 0x2f1c0c38b828817) (w 0x375e1868cde9bab 0xb926ecc35706aa 0x22126edc1ef04fe 0x54a6eec8830c1e))))))))) (q (q (q (q (q (q (q (q (w 0x11ac3184ddf8476 0x223430788889bc3 0x1f7427e88669bc7 0x26c40f283509bcb) (w 0x1ad437041e58616 0xb0410783508d6b 0x200669888008dc3 0x2ad24d8c4450c05)) (q (w 0x19d45ec4d31888a 0xc2c5b24bd98cee 0x379e1a98357061a 0x377a56ccad90c9d) (w 0x37a617582e9062e 0x37ae189823b05c5 0xb926f6c2390a99 0x70c66f4def8486))) (q (q (w 0x37ce00e8b829be3 0x317a6facbeb0df5 0x18b43354c5f8032 0x19dc33a8aa48c5b) (w 0x37e624d8d409bef 0x340c3168c070c5d 0xe741cd8652980f 0x90c11d86309bf7)) (q (w 0x37ae07d8dea8c63 0x19dc27e891117c9 0x73c3164911886a 0x1c0d84dfd980e) (w 0x36162158d849bff 0x2f92700c70d1bf1 0x1982701c67b0ee2 0x1c7c3b784d9160e)))) (q (q (q (w 0x34ea583c8cd0d46 0x38162d08c2d985a 0x1d9258bc6a3162d 0x30ac3294e078ede) (w 0xb042ce8e098c9a 0x15640c8899e9c17 0xb043264e0d86ae 0x384611a82789c1f)) (q (w 0x336e3268e0f19b5 0x1d3a707c31505cd 0x12c50d4be197c2 0xb1c3274e13808e) (w 0x24ce49983449c2b 0x19b270bc7850c0d 0x123c48c4a939526 0x21040ae87fe9233))) (q (q (w 0x2e2e2c58b8a9c33 0x33fa70dc61f0c99 0x2c6c6098e1d843e 0x4e43c34c13932e) (w 0x22da70fc7d7027a 0x6a46414e218d0a 0x1294342854a9907 0x389618f83529c47)) (q (w 0x21f2640cc810d65 0x12d2713c80d02ba 0x12d21cbc3970742 0x354a714c3930736) (w 0x15f40508009076a 0x275c69884b50c0e 0xe5c1b08bf108e6 0x11142748a851436))))) (q (q (q (q (w 0x6a433e86789a63 0x22c60d488b09c57 0xd22716c23f16b5 0xacc1434e2f83fa) (w 0x38ce2ce8c269c63 0x351a4e8c43513a1 0x18345c84d478986 0xf941b488769723)) (q (w 0x284c44a88329c6b 0x38e60ae88769c6f 0x20c271dc1e31012 0x89a71ec8870df2) (w 0x1a1c4454227831e 0x148c54e4e3f8d16 0x2c0e14a8b029c83 0x37ba721c21306a9))) (q (q (w 0x2bd2722c30d0356 0x132a4a1c2931286 0x294c0d84e4788de 0x392e10b83549c93) (w 0x1ca2165c1510595 0x13fc37a46a98d52 0x39361528b508e53 0x1a7a17fc2ff14fd)) (q (w 0x8440a94a7f9752 0x13fc37d420b8416 0x128455142118a06 0x1ca628187289547) (w 0xeba5d4c5ef1ab9 0x340b141838306 0x1a62006c1df03c2 0x320b1c299051e)))) (q (q (q (w 0x4ca006c6970d76 0x28c30543af80e2 0x3c452e46bb848a 0x1932728c0091c9f) (w 0x130c3274e538b32 0x16c635785b09cab 0x1572357cc230d65 0x147c6884c238832)) (q (w 0x2a742ae8e578ab2 0x81c6564e5995fe 0x182c52c844e9cb7 0x141c1ff869e9cbb) (w 0x1ca40a54e5f8f9e 0xd7c2888bcc9cc3 0x188c15d864e979b 0x1034283869e9cc7))) (q (q (w 0x399633e89bd109e 0x352733cd110ab9 0x6a43514e6980f2 0x39b61e98a9c9cd7) (w 0x28aa737c59d0acd 0x13dc1834e718b6a 0x187622e861c9ce7 0x239a5bec60d16f9)) (q (w 0x12e42ac41b98372 0x11c40974e7596da 0x28060d48a009cef 0x15642ad84bb1a21) (w 0x39ee30f866c9cf3 0x39f637186db1401 0x19c2332c6650c95 0x1a7a73fc55b0bd2)))))) (q (q (q (q (q (w 0x3952740c1a909ee 0x315c2f64c17982e 0xa640ab82769d07 0x3a162888a2a8533) (w 0x2772743c5650ae9 0x67c0d0815b02ae 0x3a262888a9c8343 0xd4a745c4a10a95)) (q (w 0x3a3e0a98e8d8576 0x1572748ca2b1201 0x148c5154e939456 0x158a74ac55b0aba) (w 0x17e274bc6970d6e 0x1d742b185f50c3a 0x187634b86990d6e 0x52c2b186130be9))) (q (q (w 0x2a412446138e6e 0x3a66312866c8e6f 0x32b274dc4270ab5 0x39b453b4e9d8e92) (w 0x39b6289855b0ab2 0x395274fc9270ab1 0x19242ac4ea18586 0x3a9618f82489d47)) (q (w 0x349a753c7291871 0x8f45634d27883e 0x9a4132866a9d53 0x2e605c80089d57) (w 0x25ac70d83a11795 0x39ec1d08b4c9797 0x193a756c96b1c36 0x2e8c31585a50742)))) (q (q (q (w 0x2d6e11e8b5a9747 0x18fc32184610c35 0x98413282869d5f 0x3ace0fe832e9d63) (w 0x156275ac1651ab9 0x3a142ae4eb79456 0x108c4934eb98ab6 0x3af6071808a9d77)) (q (w 0xacc2cc8215158d 0x1f6c30787de9d7f 0x3b0e14a87c69d83 0x3b1644984f510cd) (w 0x2122763cd7d1105 0x15342a7849507fe 0xbac0e2832c9d93 0xd8c1f8432d85ce))) (q (q (w 0x246624989189d97 0x80e14882030695 0xc22766c42d0e89 0x103444643098d6a) (w 0x3b3e18187cc8d6b 0x1fc24efc36913bd 0xc0c3eb48ef91de 0x153424a87a29da3)) (q (w 0x36346004ec99d92 0x362c6004d8d8fba 0x3b246c685071126 0x363631181529803) (w 0x2f62502ca050f39 0x2212764c5070472 0x11cc3184ed3852a 0x3b5e33e886e9dab))))) (q (q (q (q (w 0x154427a83ff1079 0xffc6a64ed98a9a 0x132276dc69f116a 0x193c326846d0742) (w 0x1e3414987869dbb 0x3b8627a8b169dbf 0x4664f581190f55 0x1eae4f58a170f5d)) (q (w 0x1ea24f5c2930f75 0x227250bc7af0666 0x187c4414ee383fa 0x3b9e30f8afc9dcb) (w 0x54a6ffcdff0495 0x177a774c61f1506 0x16d433748c19182 0x1b12775cb4d06c2))) (q (q (w 0xff442146c582ba 0x373e18c8dce9ddb 0x3bbe3d182950f19 0x3bc61a4834703f6) (w 0x1e4255fc1fd157d 0x1fb2779c82700c6 0x1fba77ac82d0666 0x1fac3f387f50876)) (q (w 0x2afc3968d168877 0x1e9427a87968e5b 0x1f64181888c9def 0x345c47d88c89df3) (w 0x3bf637a8c389df7 0x3bfe28285010df5 0x1a3a780c2fd0d31 0xf7c26d84d7012e)))) (q (q (q (w 0x194a04bc06700ca 0x1a3443643df8512 0x3c0e17987d68d1f 0x240e0ae89031955) (w 0x1e72782cead1105 0x8ac4584f0783f6 0x3aa675481529e13 0x1202785c1691ab9)) (q (w 0x16643294f0d8706 0x19841e28b2c9e1f 0x383c0a9465d8cba 0x260c1df84da9c1f) (w 0xefe2798aab0d3e 0x2b1a707cddf1c1d 0x232477c4f119bbe 0xc0c4494f13868e))) (q (q (w 0xbb40eb4f158fba 0x3c66314864e9e2f 0x3c6e34381fd1605 0x22c2771c68b1dc5) (w 0x51c3c44f1d846a 0xfe47454f1f827e 0xaf4311864e9d17 0x363e0ae8d8e9e43)) (q (w 0x2202791c23f05cd 0x22640934f2587fa 0x3b0e76187dc9e4f 0x3ca63ff82951091) (w 0x3cae162859d0c99 0x1f324bec33312f9 0x10d42fc4f2d827e 0x4fc6964f2f846a))))))) (q (q (q (q (q (q (w 0x13d44304d2d8d1a 0x237a799c8871e63 0x3cd630186050152 0x279bc6231ca5) (w 0x1932000c0eb01da 0x17f432640ed8c46 0x3cee27b87ca9e73 0x3cf61888b25180d)) (q (w 0xd5279fc3231781 0x397c42d4f419ad2 0x304c4424e5f8f2a 0x19fc7a1c8871102) (w 0x2c141aa4f458d0a 0xafc15c89989e8f 0x14dc3c74907920e 0x24a40a949999036))) (q (q (w 0x31245f386f69e93 0x54418f8d028def 0x3d2e3428f429893 0x3d3644081ff0f39) (w 0x22327a7c26d0c09 0x31327a8c6890cfe 0x5441144f53863e 0x1a244404f55829e)) (q (w 0x3d663138d029eaf 0x22da7adc30d1c95 0x39943ca4f5d881a 0x39963e7885b10aa) (w 0x2c927afcb2f06a5 0x19b2592c3570642 0x5144194f619dba 0x12944244f638f7a)))) (q (q (q (w 0x12944114f658f62 0x1e8c25287869ecf 0x15342a78f6507fe 0x3dae031879c9ed3) (w 0xd4a712c2ab1c49 0xc4440e4f6d855e 0xc8c7254f6f9eda 0x224a7b8c1531c97)) (q (w 0x1eb27b9c7c3094a 0x141c4254f679ece 0x13d46c54f758f9a 0x1f627bbc5510a9a) (w 0x3dca7bcc88d0a0e 0x216a7bdcf6909ea 0x3dda7bec7c3092e 0x87467f4f7b9ef6))) (q (q (w 0x64c5c18c2c9eff 0x3e06157814f030e 0x23fa7a3cb2f1e8d 0x18c3cb48ff855e) (w 0x3e0467f4f83907a 0x1ec409c87cc9f0b 0x1ed427a87c29f0f 0x28143bc8ef70286)) (q (w 0x1f627c4c5411a96 0x2d2c7c5c7bd0272 0x3cc1744f8d9f0e 0x3e467588d5c9f1f) (w 0x21a4431823910c9 0x198211cc8670fa2 0x371642d88591b8a 0x49409584750165))))) (q (q (q (q (w 0x85c10c8a048167 0x3e5657487d69f27 0x228c3be85d30c79 0x2a4c48245d38efe) (w 0x1322482c61f1cf6 0x386c4b58c3d0b46 0x1c04f87808b47 0x187c76e89048f03)) (q (w 0x228c2328b569f2f 0x163445d84070786 0x2d5e71088b50efe 0x182a79fc1511e7d) (w 0x3ce27ccce310b0e 0x15fc25a4f398af6 0x121c2c4457f9a76 0x26c42bf8645050a))) (q (q (w 0x15fe2228f991e72 0x3b6269dc3fd116d 0x3dec77b88691992 0x3cc435a4cc99ed2) (w 0x1ad62a8854d1dee 0x2b3a76ccc5102a5 0x139a6e8c14f1ba2 0x2a3444440fd81fa)) (q (w 0xff47ba4f31911a 0x3c2a79cc54d0aa2 0x34ac7884f0b829e 0x8ec6e54d2b8566) (w 0x3c46798888a9b97 0x22e43cf8ce5115d 0x53c70248b98f46 0x7642e74e05855e)))) (q (q (q (w 0x272635189c89e63 0x3e5c301857f15f5 0x386c4b5859d0af6 0x13dc3e6457f8c3e) (w 0x30a46814f69907a 0x3dee2c689c89853 0x206c40f88d30f1d 0x11ac54a48d39046)) (q (w 0x19b4337862f0b76 0x333e66788168b77 0x233447c85d30a95 0x3e5e6278c0a8ba7) (w 0x3e6600f848714f5 0x19342fe85c90b12 0x5a4719859d1c62 0x3e7662781529f37))) (q (q (w 0x174a7cfc1cf0451 0x1efc3da860f09ea 0x3e863e187c10f7a 0xaa40a482310c25) (w 0x164c2ca87290db2 0x174c3b087530c7a 0x183c54686a31556 0x1f0c3de87bf0f82)) (q (w 0x9b45c641498f5a 0x6346ae42319eaa 0x10340ff85de8553 0x163446045d38b1a) (w 0x2b1c1268d5c8c27 0x1b660ec8ea8849b 0x23061588bcb172d 0x12dc57e894d1209)))))) (q (q (q (q (q (w 0x16742cd857b097a 0x386c4b5861f1182 0x7fc60444bd8562 0x241672281529183) (w 0x37cc0b480091b96 0x3de445a4e459706 0x3aa635187251e72 0xc2c1868f8102a5)) (q (w 0x372c2c38d7c9e73 0x222c3c2431706 0x397c41d4905920a 0x397e35187251802) (w 0x22dc45c840d1ef1 0x3de63518761116a 0x15047bc84951cc9 0x2c941a94e658c6a))) (q (q (w 0x14dc7ba4b2598aa 0x1e744298edb0e12 0x171406888cd10ee 0x37242e18b251c3e) (w 0x172450288b6964b 0x3dd60a187ba9db7 0x3446a5879d1db6 0x2c945998f9b0a82)) (q (w 0x1d0276dcdc903b2 0xbec0ff85df1716 0x221c440879d0fae 0x125c42a4741903a) (w 0x10343a04b8b8f7a 0x1f623a0c8810f3a 0x1d027c0c789081a 0x22da3a0c72b1366)))) (q (q (q (w 0x256a7c4ca051f12 0x173c6478f9b81e2 0x3b6c1ab8b33030e 0x204a76dc1d9164a) (w 0x20524ccc8151332 0x3e027d1c7ad092e 0x22327d2c8b7155a 0x3e947aec7a51eba)) (q (w 0x3e0417d8b169f4f 0x125c3e745438a86 0x1a7c2838b178f4e 0x3e8c327860d0a86) (w 0x387c7d3848d1efa 0x150e76d8b2501a2 0x387c2a08d4b1f4d 0x2c942a18fa981a2))) (q (q (w 0x35722a1cdc91db6 0xd5c5998edb830e 0x150c59281d918aa 0x3d5413083509f57) (w 0x1e1a1a8c2a913da 0x227c4d984a50ba6 0x8c43264fad9136 0x3d9c7644faf985a)) (q (w 0x162c7d781a91046 0x2f6439589b30bbe 0x207c283840d03fe 0x20943c787c91042) (w 0x1f625ecc1d90352 0x15327b3c7891182 0x22323a0c5070e82 0x1d047d8c7a51182))))) (q (q (q (q (w 0x16046ae47419ece 0x1d04246864f0462 0x387c0ec8faf0b16 0x8c62a18b251f56) (w 0x3e923a0cddd0cc1 0x10347104ddd9c3e 0x37743d28893111a 0x15041188d3f1c3e)) (q (w 0x2c942a18fab17b2 0x22147d686788463 0x2f6411883511ef2 0x2c942a18fab1c3e) (w 0x3ec2118c54103b2 0x279a1a8c88d1b3e 0x36a44f645439c9e 0xcac11e8eb104da))) (q (q (w 0x7641a98357042e 0x31e2592c2310a86 0x5c46474bd980d2 0x1a45fc4c8f8012) (w 0x37760668e509a7f 0x8c27b3c60f1175 0x16043264f798a86 0x984758826d13da)) (q (w 0x2fb41ab82170656 0x1f6c70187dc9f4b 0x52445a81390fbe 0x5262a089b71a96) (w 0x20543e48911102d 0x6a441288211046 0x2f6409980e70292 0x3442b5800900d2)))) (q (q (q (w 0x88c195826113da 0xd4c1ab82ed042e 0x3e9406380cd04e2 0xcec1188b251ef2) (w 0x3e3445a414983b2 0x52605e81488463 0x4cc01d8d910165 0x31c15882ab01e2)) (q (w 0x1eb2488c14913ce 0x6a47d348d391a6 0x352c4888e1f103a 0x52415982b10a82) (w 0x26644bf8c0093db 0x266672f81a9102a 0x27b606885c313d9 0x34470f85c51331))) (q (q (w 0x27b448882b30562 0x6a47d449998292 0x24444f6899911a6 0x52415982b10512) (w 0x24465ec869091a7 0xe7c0184999819a 0x27224f6c089011e 0x312c4f64b258352)) (q (w 0x240348133007a 0xaac46980cd018e 0x5260a482af0562 0x208c3e4860f19cd) (w 0x6a43d688251042 0x2656190899491a7 0x4cc01d8c0b0165 0x3006063800901e2)))))))) (q (q (q (q (q (q (q (w 0x234e0d48cc511a5 0x27b4605c0690d21 0xf346bd4c4b83a2 0xe960cc83a4998b) (w 0xb5a673c1d91c6d 0x6a416c42d78352 0xb560d482d485b3 0x32aa3a3c1a90e8d)) (q (w 0x1a2c72d453f8a7e 0x35ee29a8e729957 0x382a6c8cc131e7d 0xafc7064e0b829e) (w 0x2f8611d8be09c1b 0x2a8a464c68b1191 0x168475f4aa38a72 0x34663418d189c6f))) (q (q (w 0x80a4ddc3331375 0x1a1474542038662 0x38166098e049cb7 0x28da2e9c6830ba5) (w 0x5445e04a378a3a 0x385e1238e169783 0x3c6a362c3390d89 0x6a416d4e5f8672)) (q (w 0x38ee0d48e3a85b7 0x250a499c3331265 0x1a2460449438672 0x14ee29d8e349813) (w 0x3b82198c3311605 0x1a3477d4b038cfe 0x1abe0d486ae9c6b 0x30b2388c5350e21)))) (q (q (q (w 0x6a45904c2d8566 0x25e29e80969643 0x2dda19bc67b066d 0x6a4708453d8d16) (w 0x232619988c896ef 0xa62551c6851545 0x14e472d42998672 0x28de3128a368a73)) (q (w 0x2afa1cdc39b174d 0xaac0f24abf8d16 0xcc6343833083cb 0x1cb229ac5351605) (w 0xccc71a472d8d16 0x240e19c89029607 0x2b8a5d3c3ff0a7d 0xf442f64e11808a))) (q (q (w 0x2c9c1a94e3587ae 0x2c9e59c8cdf1672 0x70c5354e5b8292 0x281c4574bc5978a) (w 0x22e2503c8451082 0xd7c5bf48b9881a 0x2dfe4b8845108d2 0x1f5c4438ec91105)) (q (w 0x3e9c3ce8881110a 0x28ca739c5411a96 0x1ef444588551bc6 0x371460688909bc7) (w 0x1c344a982ed0e82 0x1c94393823919d6 0x352c7d386b50d22 0x26dc0998019017a))))) (q (q (q (q (w 0x174c44747278a82 0x269c21a87a11112 0x26dc7d3823910a6 0x352c35a872b1366) (w 0x8e44858c8f0a82 0x396c6a58fa70d6a 0x40405e8541136e 0x52439380e7020a)) (q (w 0x70c58042399cb6 0xc3c099834f05d2 0x384400446b581e6 0x4cc06380190e4f) (w 0x2f470f47418212 0x1ad43a082391217 0xd5a11cc14903b2 0x76411c8faf192e))) (q (q (w 0x302c09942399cb6 0x302e0668967019a 0xd5a11cc1490472 0x8e40638e451baa) (w 0x39ca11cc14903b2 0x7341144c0d9c3e 0xc3c06380b306aa 0xac415582af01e6)) (q (w 0x396c0ec8c0d192f 0x52411c82b10566 0xd52605c1491816 0x337c1868def0386) (w 0x3440a482391816 0x18b40e78f3c8293 0x369211cc3111b96 0x22dc4658f81081a)))) (q (q (q (w 0x2fb411c4c0b916a 0x5240ec831106aa 0x30367aa8dfc8473 0x218266fcdc91169) (w 0x337c6d2c7d709ee 0x7fc2c68c0899bf 0x207c40d88230f1e 0x54c0d48f0b1813)) (q (w 0x174c3c74c0b9816 0x26cc40f881b1046 0x153445a872b0352 0x24bc2df8b5e8ba7) (w 0x30240d488b7140a 0x174e2e984ef09d2 0x302c2e98f0b02a5 0x1cae23f88528ba7))) (q (q (w 0x2aa411c8b651815 0xd4c191831f06ae 0x2f46a5492f8292 0x24be2a0892f16bf) (w 0x2d9608381031a71 0x2aa411c821d0ba6 0xd4c191831f06ae 0xc7c0a98149125e)) (q (w 0x174e0a483530646 0xd5c554821d1215 0xc8c5af85d302a6 0x5242a08353063e) (w 0x22d42778f488ba7 0x24be2a08d4b1b92 0x302e3c781430f59 0x387c1928c0d06a9)))))) (q (q (q (q (q (w 0xaac158892f1ee2 0x5240ec85d3055e 0x174e0a4899b0472 0x24be1918b611ab9) (w 0xacc5f68357063e 0x8e60a482390ba6 0x21dc2e9c58d1181 0x2306442879d1102)) (q (w 0x17245028dc9116d 0xd5467583049337 0x23025b0c3111bde 0x52411c8b611336) (w 0x8746a148c183b2 0xac455487c89337 0x30363c78c0b027a 0x3972485caa91215))) (q (q (w 0x350e2b380c70502 0x17243bcca050ef1 0x24a463d84ef1a86 0xc941aa8229039a) (w 0x242c15782b11c3e 0x2d7c4608c0d0352 0x52411c8b610a82 0x17941aa48c183b2)) (q (w 0x242e47f81528bcb 0x38944608929932e 0x266c0a948c18292 0x52471288c11c96) (w 0x12f42bf8bca9183 0x23041598c1306ae 0x5260a485410472 0x1f5a11ccd7b0fad)))) (q (q (q (w 0x15fe45884bd81d2 0x54a460cf9f06a9 0x3440a44b619c4a 0x197a606c86d0293) (w 0x254c284863d11fa 0x2aac70182a11146 0x6a417d8a8d0efe 0xa9c20542a18c1e)) (q (w 0x176c2ef86170c2a 0x17ca153c63d0c86 0x228c607863d0ada 0x1dbc3ba870d0ea2) (w 0x162c2f6440b886a 0x15b658f87b48a13 0x15522edc49b0f75 0x31c64745f38a26))) (q (q (w 0x1f5c6c088608ea3 0x183c457876312a6 0x13f42058be48ec7 0x183c3b187d910c6) (w 0x22142ed840b90ee 0x1d8e3a0888305da 0xfcc31b870d1a81 0x367c1b0849b15da)) (q (w 0x22443e1888d10d2 0xc3c68787631126 0x3034514874106a6 0x1dd614082e48ec7) (w 0x1dd258fc22b05c5 0xabc1aa82290386 0xabc65981d90ec6 0x8a642987630556))))) (q (q (q (q (w 0x343c2c480cd06f5 0x172435a81690326 0x15a43a083571666 0x28842e4842886f7) (w 0x8a41bd8c971a1e 0x76405e8a290e82 0x10a45104229981a 0x380440b437b9452)) (q (w 0x2f940d4876f0f5a 0x2ae400446b59c06 0x156453984cb08e2 0x37e40d487828ec7) (w 0x1dd63e1882510d2 0x214c28a87838d6a 0x3343b184ef1106 0x3d5419580c7110a))) (q (q (w 0xd4c1ab82ed0396 0x7641148c0d017a 0x378c73587608ec7 0x126c5924c0f903e) (w 0x2c963e188251b3e 0x20740d485db1165 0x22144298b250c1e 0x34bc40a4b25981e)) (q (w 0x380c0d48273181f 0x8a405e8b2484e7 0x2722592c7630512 0x222424d81a91b76) (w 0x1efc42b888f1042 0x2f43b18289164a 0x3c2c59947638452 0xd740228c88964b)))) (q (q (q (w 0x4cc2e4837b00fe 0x334063893d017a 0x30046874c7b83b2 0x2f463d85c906f6) (w 0x2c9415582af019a 0x15b43d34b2583b2 0x15b6307849b1a5e 0x2be2600c4fd1c05)) (q (w 0x6a46004af98352 0x21345978c018f9e 0xbb442d8859102a 0x8a4592876298f7) (w 0x33746f34229981a 0x1d8e1148f5b1336 0x102a592ca5d0011 0x2f40a98c550ada))) (q (q (w 0x31ec1ab81cb05da 0x2214443899b06a6 0x102e44182290ec6 0x32261958e4f0ea1) (w 0x325e40b84fd0f91 0x32ce71589b3066d 0x22143c18c971102 0x2be41834783910e)) (q (w 0x219c6f28823086a 0xbb43c18c7a95f3 0x224465988888f07 0x115c3c1888f1042) (w 0x343c51083f306c2 0x102c644824f18aa 0x2f43b18a291336 0xd5c0e581f10452))))))) (q (q (q (q (q (q (w 0x3344888c0d06a6 0x312c0a9440b8452 0xaac7a0834d019a 0x8a405e899b0816) (w 0xd541558b048453 0x8a447f840b86a6 0xd5c0e5890a8ec7 0x20f421c8b468f07)) (q (w 0x120401983870792 0x18f432f8d4108fe 0x1d843b789490012 0x132c351877f08ae) (w 0x13bc64b85590352 0x15b430780c70d6a 0x224a35acd0f0eea 0x1ad23bac7dd15f2))) (q (q (w 0x213235ac77505da 0x216c42c88151802 0x343c51084170d6a 0xbb405e878318aa) (w 0x8a45938763019a 0x16c423146b5981a 0x1a9c3b783a90042 0x1abc3518bf3033e)) (q (w 0x13f409a8417108e 0x343c3ed8a2101d2 0x126c0d4824f18aa 0x2084448815310ca) (w 0x1efc42b888f0f42 0x17441ab81cb0d6a 0x8a459380bd11fe 0x863b182ed181a)))) (q (q (q (w 0x9cc45981a9192d 0x21fa2b6c60f0ada 0x126c0d48b730b86 0x1f0c41288691312) (w 0x343c3ba8a210ada 0xbb42e88153132a 0x1f3c27e82728adb 0x216c42c884d165e)) (q (w 0xaac44182ed0ada 0x2c9c05e88ff0512 0x9ce3b18c0d0452 0x9cc1ab82230041) (w 0x11427640218452 0x114400481070266 0x119c273427395da 0x4cc2ac80450adb))) (q (q (w 0x2452f81070a1e 0x9ce06380cd04e6 0x15742f683a11441 0x8a413980208b63) (w 0x2a346cf4021981a 0x39dc2ac42299392 0x22fc5b542738a3e 0x2a742ae46b58ab6)) (q (w 0x12ee25d8b6c8ec7 0x64c61647838ab2 0x3d7c19547db829e 0x34446d78a5c9123) (w 0x166c25c80c70012 0x2b1c326864f02e2 0x2244130826d1d62 0x764606899d1666))))) (q (q (q (q (w 0x1f6c5f68f390396 0x224601082b306ae 0x9841368e370c99 0x1664126490b8566) (w 0x1f6c448890b185a 0xacc5f683571e72 0x217a010c1d90042 0x16662408d4106d2)) (q (w 0xc447128edb06ad 0xd4c5f3802106a6 0x27e473f48918042 0x18bc61449898ab2) (w 0x52443689890a3a 0x2f9c0108e2506aa 0x24a40108891055e 0x24ba448c0211c4a))) (q (q (w 0xacc5f683570622 0x860108e251122 0x1bd2448cdf11bdd 0x164c0a58337080a) (w 0x272430b86150b2a 0x1e743dd849b1466 0x1d24442888710a6 0x101644086a30ec2)) (q (w 0x1012497c4010a7d 0x33740db82171b92 0xa24158889103e2 0x847b6835506a6) (w 0x3752205cf6d0816 0x126c15345878b0e 0x221c3dd87490ec2 0x163440e81a90d46)))) (q (q (q (w 0x22140f8885310ee 0xd342c3899b0f3a 0xa9e20581d90042 0x6a43518e07110d) (w 0xe0453984ef103a 0x5ec15385c906f6 0x161c436899b110a 0xbb40ec8021069a)) (q (w 0x220405e81490816 0x9b46d48eb0854f 0x161e36c8153047a 0x102c0e5834d054e) (w 0x13bc3b242a78042 0x207236cc38114e6 0x102c15383571bae 0x10160d484048ecb))) (q (q (w 0x16541f986d90021 0x185c30a89c91966 0x214c3dd8a330936 0x6a4351876f0ec2) (w 0x524202888510da 0x221c0e881b70512 0xac43b282af19ba 0x102c17682a706ae)) (q (w 0x142c23144059102 0x52c2c988fd0dea 0x126c30b86151392 0x214c7ca87bb1466) (w 0x6a4351876f0ec2 0x7e40fa8885110e 0xac41578289149a 0x1d94202888106ae)))))) (q (q (q (q (q (w 0x283400841f9854e 0x142c37a42a78aba 0x275c2ac44058296 0x82285c567187a) (w 0x102c1ab81cb0b0e 0x297a2c3c1f911fe 0x33740e985b10a16 0xac40fc88ff0042)) (q (w 0x21b42058587069a 0x176c429440b8292 0x7e42e1840a8a17 0x144c5088afc83f3) (w 0x28a461e836114e6 0x159c2e78925123e 0x3dbc0fc440b83b2 0x15fe2bf88608b0f))) (q (q (w 0x352457885ff128d 0x156c2ac8a730bd2 0x17242c3857f0a26 0x21b4192899b0816) (w 0xd5c0c38acf0456 0xabc1a982ed0042 0xd52205c14903f2 0x38941888def19ee)) (q (w 0x84205881d0aff 0x142c459402183f2 0xa2401081a9110a 0x30a430683530562) (w 0x102c6ac81f906aa 0x156a010c1f91c4a 0x24a4010440b8a26 0x1fc2010c1f91c4a)))) (q (q (q (w 0x22e443141f98b96 0x3d7445b876109ea 0x36ea2c3c6a3116a 0x1ee2114c9c90452) (w 0x1f0a2d8c8510936 0x176e3d387bf1b72 0x216c3e782fb1b89 0x155427785db0936)) (q (w 0x1d243b785df07e6 0x12340d4858d0d46 0x1e3c76487c88bff 0x2094410881f1032) (w 0xa8440c46d98352 0x21c443787b70fa6 0x25b436c8e6510ea 0x234c40c42a19a96))) (q (q (w 0x2a241a946d98352 0x1fc46ec820f12da 0x387c43647658042 0xd4c44282a10f9f) (w 0xa86109820f1512 0x54c4d082ab06a5 0xa82438c209041e 0x2212150c871017a)) (q (w 0x352c36c8f110452 0xd5c14482b10b96 0x2a246d842a18542 0x364c104820f0542) (w 0x843f887650542 0x32b42e68a068543 0x22043b087490b1a 0x13bc5f246d990ee))))) (q (q (q (q (w 0x17fc2ac8889111a 0x21dc3ce86d9091a 0x20740d486a30ede 0x84c0f882a105da) (w 0x1fc44388a8906a6 0x36822ffc0210eca 0x21643ba80c7019a 0x1d943f885ff111e)) (q (w 0x2a241a98b2f0042 0x2f401087f1041e 0x8a61148f108bff 0x3714697849b0bb5) (w 0x12342ac84ef0ee2 0x22141768dc90452 0x1d941508b2b0642 0xac41448355149a))) (q (q (w 0x1fc42e585ff06ae 0xa860108d990042 0x37346be81e51705 0x79612187f114a6) (w 0x37222edc50b1ef5 0x17fe150802103ca 0x21fa36cc49510d9 0x1cd4195476596ae)) (q (w 0xd5c1a982130412 0xa8401081e50fe2 0x118c0db84048e6b 0x206c3ea843302a6) (w 0x16542c986170c2a 0xabc32186411ef6 0x1d8439a82890556 0x840f286a30ede)))) (q (q (q (w 0x16c20f2c5ff0542 0x1cd40f282890bb6 0x176a0f2c5ff110a 0x224c43f87350512) (w 0x2ba20f2c5ff03ca 0x360c15582af1512 0x220401087f103ca 0xa86190874c83cb)) (q (w 0x794158828306ad 0x79601087f10b96 0x3440f280211b31 0x21e40ff879a83cb) (w 0xac666387d28507 0x1c6416b8b09060d 0x10342d944058db6 0x1e3c307858d094a))) (q (q (w 0x208440d87ad1032 0x176e0a78eb48b67 0x24122ffc2af1e15 0x37446e580d30196) (w 0xd8236dc2430b96 0x275c56e47218e42 0x1d3615785da8e6b 0x863f880d10041)) (q (w 0x156a3b8cb0f158d 0x12544374775924e 0xd5a438c88b10aa 0x35140a9488f841e) (w 0x219a448c94b1c4a 0x224401048b989ee 0xabc2bf402183ca 0xc441aa83531bfa)))))))))) (q (q (q (q (q (q (w 0x17a433741e59c4a 0x1494192855b06aa 0x22462838dec8aff 0x208c41285b3103d) (w 0x1efc2c68c848b67 0x226c7b9889f0ec2 0x234e11486a3094a 0x1e42482c2a50dcd)) (q (w 0xccc41788330ba6 0x1f941528b708ba7 0x174e50b85410ba6 0x20e441a88910f95) (w 0x174c72788eb1066 0x4cc03487909253 0x4144948143028a 0x322a494c009142e))) (q (q (w 0x161c0048a051212 0x15046a58e211f4e 0x3aa46458cbe8b0f 0x251e0828e4f116a) (w 0x262641c8f671069 0x24a42c389470011 0x161e01085411a96 0xa944a3c1430f21)) (q (w 0x34247d08c310452 0x8449485870e82 0x161e06385411a96 0x24a61da810709d5) (w 0x15047278ea9136e 0x20ca4d0c8b509de 0x1efa4c4c82f1312 0x1ef43e187b91ece)))) (q (q (q (w 0x1f8c1148989054a 0x15046a580210b0e 0x281e03a8d068b0f 0x1eea506c0c70012) (w 0x183c4574a4d854a 0x1ef43e187b90f7e 0x28342c347bf8ec2 0x22be72786908b0f)) (q (w 0x20842d988910f92 0x352c0d48825103e 0x1efa2d9c5870a82 0x352c46986a3054a) (w 0x16cc3dfc9890a82 0x16ce01085411a96 0x224640881450f59 0x16cc44881a90f7d))) (q (q (w 0x15046a580210b0e 0x2e0c0f58a9e8b0f 0x294c52b8dcd1afa 0x2f846be41eb8486) (w 0x4142d9c2430ace 0x7ae0f587810012 0x173440947818b0e 0x1eb415288ad07fa)) (q (w 0x204440f87bf9036 0x234e01081a90fc6 0xcbc710840d0f21 0x1fc41a88ce71812) (w 0x268450943519342 0x20cc446881f065e 0x20aa1a8c7f106a2 0x1d9439988171d66))))) (q (q (q (q (w 0x26261da85ce8ecb 0x1e04469802106a1 0x16421a8c5411a96 0x38841e184ff0c2e) (w 0x2adc45989c903e6 0x207c3de82a5065e 0x1fc4419888d10f2 0x9142258c628b23)) (q (w 0x16443b283510012 0x234c01085ef0fe2 0x15046a585870f02 0x164617a8e4c86a3) (w 0x24dc409884b0f62 0x1b8c69d81d90b9a 0xd443c088d30d46 0xd462a08d4b0042))) (q (q (w 0x223440f85910f79 0x1a8c37183511066 0xd46010878111a6 0x352c03480771f11) (w 0xfcc76545918a82 0x8c42a584810ecb 0x368c0998cbf0092 0x233439287150b22)) (q (w 0x16462a08d4b0d46 0x13bc5028adb08fd 0x13b427580770856 0x41c5ec89890266) (w 0x214c2a08d4b0b22 0x7ac44881a90d22 0x1e0601083510b0e 0x1a4403a8c790b21)))) (q (q (q (w 0x214c44881a90f02 0x842c3835103d6 0xa947bd41eb81a2 0xd4642f882b0f6a) (w 0x22720f5c0bd03d5 0x84439482ff1872 0x3144294587916a 0xd1c17a88208b23)) (q (w 0x3cea3c0c6390c1e 0x20a400487111c9e 0x2b8a388c0d1018e 0x244158d9d125a) (w 0x34406387111052 0x259c41a882f0ba6 0x30c43c845d38042 0x174c0a180c70266))) (q (q (w 0x2f40108a1712ce 0x125406888288ba7 0x1faa2e9c0210ba6 0x37e423f81051622) (w 0x13bc06887e913ce 0x1da438688f91bee 0x51415286430ec2 0x16343fa8021142e)) (q (w 0x2f42e983330fde 0x1c4406889b48e23 0x174e2a085d30666 0x1d3c72e866709d5) (w 0xb9c17585670096 0x31c00481050e23 0x7ac2e9824301a2 0xba418c8e0e8ba7)))))) (q (q (q (q (q (w 0x234e01088308ed3 0x1efa2e9ca0d0ba5 0x20443f180bd0352 0x1efe01081a90ba6) (w 0x174c3df80bd1121 0x1fca2e9c1a90042 0x20cc40f8333141a 0x174e01081a90ba6)) (q (w 0x23ca388c2430e21 0x6ac70747bf8482 0x1c38847698ed2 0x21dc52686e68e23) (w 0x234e67488d30fe2 0xc6c496c0f3145d 0x67417686be9313 0xb9a35fc2eb05ce))) (q (q (w 0x2f446949a192f6 0xa8c14f8d8691a7 0x23544648d1b0806 0x1a8c77186e30e92) (w 0x29743c348d583fa 0x251c3d74a0d817a 0x51c0a28a0c928f 0x844698a0d9062)) (q (w 0x2d5c30888ba91a7 0x184c20388d5093a 0x234c348461183fa 0x2f409c87ae91a7) (w 0x21da46ac0f10f96 0x20c43f886570c22 0x184601081eb0ba6 0x4fc07880bd0f4d)))) (q (q (q (w 0x844188611028a 0x220446989f311a6 0x234e2e688408c23 0x34ec38a8d4116ae) (w 0x2c4423f4a13919a 0x284c38a84ef06a2 0x214c32b88cd116a 0x8406880bd1a96)) (q (w 0x18442e981eb0a82 0x34ec7b488b483d7 0x70468c43518b9a 0x1bec5f58699113a) (w 0x22ec151829f08ca 0x284e35187491ef6 0x1254526c0d110a5 0x3c408383511513))) (q (q (w 0x100c2038a1286a3 0xd42509ce21116a 0x7ae0f586110ba6 0x20a21a8c43f0c0d) (w 0x24da54fc4950196 0x7640048a9f1a76 0x2e605c87b2926f 0x2e4065c0cb0011)) (q (w 0x24dc5098495094a 0x226c06288508173 0x34ec469489b892a 0x150401080b91136) (w 0x2e60f586110ba6 0x220f5cf3b1055 0x174e30880c712d2 0x3c409f81450f4d))))) (q (q (q (w 0x27cc308c0bd11aa 0x2e601080b90ba6 0x22022e9c61113cd 0x37d205cc8850172) (w 0x22c4203845904a2 0x35ec1a388b5077e 0x13dc69680e91d02 0x1c7c35186e305e6)) (q (w 0x29fa128c1a9119a 0x1dbc19782f509ea 0x182a308c1a90d46 0x16ca44dc2450896) (w 0x254421d48d38e22 0x15044da87e90a9a 0xccc5af88b48877 0x36942a0895b0876))) (q (q (w 0x4b221dc96911a6 0x18bc01f847788ee 0x19b417482e704c6 0x22d47bb84ef0636) (w 0x10ea01fc6a30e4a 0x235601088311f36 0x23542e388eb007d 0x10ec05e8d4b1c9e)) (q (w 0x2e401088d31062 0xda4423403f8a82 0xccc46d89ba91a7 0xa942e387eb11ab) (w 0x2f401f87b50f2e 0x84418843b1c9e 0xfe34880d10172 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1824007880823758854),(6,50180425800181033961131493015947657256),(8,62871522110316104501043340),(10,109962371203209),(16,1116998822741934174),(20,954875282531164297),(26,827043686091145484349154623558),(31,2765605500620620681804258736253537451858706464),(62,13892968602),(75,963221926042033300959301853199),(77,66498742345067553988214924),(89,56826155056903920744022156),(92,614090803521052000414520320094),(101,118209782038662),(118,1121529913448792245),(124,1094495670428213395),(126,8117553796212875042955),(139,386576056749472643801173466243810168381466),(140,1116992773347090489),(148,66498447057536491931697290),(164,7121267441558950232111),(165,222104838832168),(177,1842038771873669164),(183,75264635363083714307678375),(187,55919534564749182701256838),(193,36271648864101102483046444),(197,1080959577744744497),(198,623997044361407791257462669479),(203,1049444828667314345),(208,2176963526717933445159),(212,516155),(214,8929066404873044705419),(217,57128607958316401283940490),(220,1918682085339187970058),(222,1116992769656299574),(223,7464233779847732961745848897241160),(242,9335169525958969876663),(243,12550848575),(245,8043645193034236928064),(252,1892398),(257,96718788228417418722279441),(261,98967926202513),(264,1837537373954220104),(274,7084382987553988771984),(275,8855301948225745174700),(276,343045836833112708383660386748562493915192),(280,39881018436209064592208930336062242878),(284,12765849513881301041211),(294,599232499111769452597506064552),(296,2596428233036211833611294427316253),(299,309514329630138468605683433504),(300,940931148534558564588705980448),(302,126034796609696959604080660),(309,8117522241875204046988),(313,1013427026764472460),(321,8855473062466562695215),(332,11437526291494759424041),(336,106114617548957),(339,68009751991583457846370444),(340,5111783787408652625982233968566452),(344,9150593952648576835612),(356,9150454358654328406168),(357,1116998273120706712),(362,1414163272303001642),(363,1414163272303001626),(364,1414163272302936090),(365,4722789853673566847002),(383,1842040971433844776),(386,97318457401482),(387,104575551798932480008347677),(388,37478951172067865624117276),(406,76169411027718040785748122),(407,4612109392530448449568),(408,4464535439940503601184),(410,134705812611288),(411,911161652310523858267926855728),(424,1099011914171326642),(428,216059672625224),(443,1040450275608510671),(445,614090803336724210853124178064),(446,4908912642396202648349303235002568),(459,1094502817254269129),(460,7674741834561635860620),(461,1135044011537080521),(466,128103306305670),(469,27506272503543844001349638),(470,3099404326940615180298),(471,11745312913),(479,316941969976580760890507526170),(483,68010231737541454230691894),(485,990912328639324365),(495,136904768684089),(507,13577366650333038239821),(514,68626344792006845190309010120823250970),(517,139103322202320),(536,34759974995184208725999622),(537,37783396502006285545832488),(539,27506272503542194532073478),(545,990912328840200339),(547,1581151),(561,114852675792881974466011165),(571,74054823978158554413744268),(584,1824024375511933004),(588,27112915043),(596,136903762043084),(597,119311441690777),(602,1094495120471548102),(605,1085491220020142233),(606,85768014356507),(611,1117015867454570701),(644,1085497266528452713),(645,117657945710681),(646,37480131907821365445066780),(663,1135030266232520860),(664,106389641527148872540094481),(666,4612208489316584243260),(667,100949106403997718168330257),(668,12987052816778924777545),(669,100953791849970842697588750),(670,63144820480378256494233441151901745212),(671,12322888959833724805134),(673,12282208401),(694,8117553800061904306330),(697,13208413754460270772294),(703,139103321989277),(707,1427417850008216563584075850067695724994560032),(712,12282175574),(716,846820508149126330986011484239),(721,5132066197314019215469570044534936),(728,8486466127797655748697),(729,76171477315283363783172250),(732,1085495067303846033),(733,5132063721131487806354082523152557),(736,138554371711148),(745,864791744171745313),(748,132506252443863),(749,8929061902373466005673),(754,132507057529020),(756,15906513073),(761,1139534415481471184),(767,8929264569304701395113),(776,2596457948432968655185943898578976),(777,316949224232528776009104212016),(782,7504798598752878630140239046606888),(790,9335169527061367193780),(792,9298262511619103187123),(795,124526480408516941180502096),(797,911162559004888571988586995760),(814,7707632599820903830486333428211784),(818,9335174027911947329752),(828,233105055793214),(839,15033442369),(840,12282052742),(841,216057524879400),(842,220457719136328),(843,213308745809960),(844,224853617901608),(845,3449143),(846,3023169),(847,38689205319407381120532512),(848,3547451),(849,227057741840446),(852,2892057),(853,3514649),(854,3514653),(855,4722789854223926640666),(856,106692426240241958979502112),(857,237503102304318),(858,73148314112430563477078228),(859,3187043),(860,102814740201606),(861,133605830877331),(862,3186987),(863,3793251349085214679062460162637838),(866,38689426680315922522431502),(868,3547439),(869,7895990143215137570841),(870,27112816739),(871,3383607),(873,309520072064607570598071566368),(875,3547447),(876,123153423212631),(877,623996742166805835105208590519),(878,3416379),(879,13872496542762679066649),(880,1121502422705234089),(882,842259452384133254),(883,299615645461891771489036132384),(884,435603470956614993224499058610609563566112),(886,3547457),(887,4722789855323237048370),(888,3099395317538511470598),(889,3285347),(890,222656742391880),(891,139101174177937),(892,11806479192865622130736),(893,224306009833544),(895,6774557567550973927755008600244294),(897,3383631),(898,2810191),(899,3481935),(900,3514703),(902,3383639),(903,2842967),(904,626471110608410154864590667915),(906,3514711),(908,3383643),(909,284754017687187866719888007194),(911,3514715),(912,8523368657785053659340),(913,1008923974476701785),(915,599229175598796675348692066438),(916,1824026575072108616),(917,1540348726613835858),(918,279807093454708262015361998880),(919,1139543211977154769),(921,4612122917624927993888),(922,9298276039463033086162),(923,950361788171845811),(925,3449191),(926,3481959),(928,1089991520709730487),(929,132504104698001),(930,4132561611054912176172),(931,11585118278274758623261),(933,11476877451),(934,8929093428670369226921),(935,1099011914909311159),(936,127005942538378),(937,3416435),(938,3449203),(943,102266997989522),(945,123709018439833),(946,932356183070220359),(947,2535600817008984084450777093382206),(948,9334894775043940892811),(949,792320313167227029267520159773),(950,963870386017157263),(952,8486331036855090684078),(953,95669055742107),(954,139103322112200),(956,4868288379698638787930965758640190),(957,3039553),(958,38690238436163497690366014),(959,230906032537662),(960,435601642578518863650939095873888159514656),(961,132506252443801),(962,116011027513491),(965,1085490665162940462),(981,1116998270905163831),(991,76471457997163262328856714),(994,9297942725251046023214),(999,1008892088639684641),(1005,76171514204247570341306537),(1008,12416393279),(1009,105565599940671),(1024,9150548930945954291766),(1080,9150666047630171045977),(1095,106115221545129),(1096,7084387477404552478753),(1098,864786795631353905),(1099,12322934001327489499206),(1100,14832836817),(1101,1094498968963309715),(1102,38689094508322055652769824),(1103,9150666047626010296409),(1104,102816283074587),(1105,3449209),(1106,3383599),(1107,105565331505215),(1108,13577312604388730871887),(1109,2596448045819348736855267885908000),(1110,2454451367624149564049094705676313),(1111,100615851221126),(1112,4722789854223926706202),(1113,38690090862203211029659704),(1114,38689205319407381657403424),(1115,38689205319405182097276960),(1116,9150566911255912357917),(1117,36574286196931022201487422),(1118,111610229284998),(1119,119311240405195),(1120,72544293802866782663671952),(1121,116562259992721),(1122,91277699689437103546294314),(1123,4575283464424284061736),(1124,11806425149669892284448),(1125,8855419025868775497821),(1126,235304079048766),(1127,9150287688076867641403),(1128,8855139778499468304443),(1129,8929151935877737013319),(1130,38689094508318756245340177),(1131,1094477525801844870),(1132,11437526296992653131814),(1134,9298276039463032791218),(1135,837771247731761298),(1136,139104596893867),(1137,8154325639884241059904),(1138,123709823869082),(1139,1918668573440794230794),(1140,1139547611231568050),(1142,123709018415257),(1143,842267148361449518),(1144,6936818045462168944774),(1145,9334894772295564476554),(1146,132506252411087),(1147,96718788228420168709439520),(1148,3514721),(1149,2892097),(1150,37783396483989687744757812),(1151,132504104657065),(1152,132506252411081),(1153,2089320948200596116642836349575182),(1154,299615645461891771488432029721),(1155,139104395731097),(1156,102814874558598),(1157,75264524470952838343073969),(1158,138553499058305),(1159,1008926176184377434),(1160,120408805351558),(1161,86322065850502),(1162,10537361542),(1163,9298028310144627409052),(1164,29319735037954830299922472),(1165,1013426478418354380),(1166,1139534415615688911),(1167,139103322177743),(1168,1013431426891784399),(1169,123709823811787),(1170,139103322103961),(1171,139103322218696),(1172,120960977592459),(1173,106115288629401),(1174,12617998493),(1175,100949475365900790123339790),(1176,3481903),(1177,316932297315487604913977212942),(1178,113809252540550),(1180,123709286916303),(1181,123709823770777),(1182,120406926311558),(1183,14698111110),(1184,2535600816705830098665558319235104),(1185,34154552728568326877610009),(1186,2810167),(1187,7084234350619175419937),(1188,3449175),(1189,139101174358189),(1190,139103053766856),(1191,9150593984536427307062),(1192,2892119),(1193,3416445),(1194,1121515067424571569),(1195,9150593972441799458873),(1196,869293696008708268),(1197,13892796555),(1198,106114953126063),(1199,102814740267142),(1200,102814136254598),(1201,213310893555784),(1202,1139516820677845160),(1203,12550627462),(1204,11745312907),(1205,1139547611231617208),(1206,106115557187752),(1207,78624410157102),(1208,986403780940742794),(1209,8486511180284925698087),(1210,2213875031463086571546),(1211,986402131471908998),(1212,1139547611231699122),(1213,842273747645841542),(1214,316932297315451575566598406158),(1215,2892111),(1216,1139543211977187537),(1217,3416411),(1218,136352327803005),(1219,9335174030110500782264),(1220,16980074653),(1221,1139547611231748312),(1222,136352327802993),(1223,138555109933185),(1224,136355549806721),(1225,136354475802753),(1226,132504104575133),(1227,139104395731117),(1228,14698340497),(1229,106115154387089),(1230,1121520015226888345),(1231,8154433764214355206280),(1232,6936818045460759527558),(1233,2596428236360241211622221278478368),(1234,990912328639307915),(1235,8929260079443331440723),(1236,1134992872366907451),(1237,37782400143611082966302749),(1238,8486340029205837258813),(1239,138548934615101),(1240,1099011914909573335),(1241,3481969),(1243,1135030266030686301),(1244,1116994424628682904),(1245,96718788228417968880746513),(1246,1835103),(1247,8929070911221921120426),(1248,1013431426354913487),(1249,3039543),(1250,13892731023),(1251,9298010295746184970396),(1252,38690090808160015501213752),(1253,76473561110659443088392348),(1254,14429536390),(1255,1761418),(1256,111829918476942290041921591),(1257,102816753819802),(1258,14429937839),(1259,133605831188693),(1260,842270998531358858),(1261,869296994879168658),(1262,17833685210871661313736710),(1263,108202661326189092844003375),(1264,1670869550373462066),(1265,105561236906039),(1266,136352327213111),(1267,1499274),(1268,13651153631026661179442),(1269,83567246254135),(1270,53198934853679317580349574),(1271,120960977617083),(1272,164380478373928),(1274,792320315233275877971072516128),(1275,113643749955255696299327544),(1276,1117027414004408500),(1277,54102935601895625202073625),(1278,139100838338653),(1279,9335169527061367455956),(1280,11585073225236054728730),(1281,1103514963975757970),(1282,1080977169931051089),(1283,12550791307),(1284,123709756735695),(1285,11745247375),(1286,7084373967708000886817),(1287,1139544860908855483),(1288,136355885326525),(1290,3023191),(1291,864786796167815192),(1292,15101264077),(1293,1094495120404332698),(1294,1013431426891849928),(1295,11476779147),(1296,9150598488137800417432),(1297,134704738697416),(1298,134704738697353),(1299,123709622509772),(1300,1117016417008984216),(1301,136904298930380),(1302,9298280542513307254996),(1303,12617998490),(1304,123709890977992),(1305,113643749955257344492765209),(1306,1139544862251253969),(1307,9335147007962980720844),(1308,1139544862251253964),(1309,136903694032953),(1310,7084382990303103352984),(1311,9187577558973267247304),(1312,1121515066820534441),(1313,783705505234690097),(1314,1013423729169449105),(1315,9039899997201130422428),(1316,1013428677844287695),(1317,14631419999),(1318,1499222),(1319,1080970025589129360),(1320,62871522186868501603516555),(1321,1859759),(1322,38689205292383034577305632),(1323,134156727500975),(1324,133605831123122),(1325,123709555384531),(1326,10335953035),(1327,132506252378321),(1328,14630510679),(1329,1204366),(1330,73450324125320197769986182),(1331,1094477526070542490),(1332,14362984543),(1333,869297544030929050),(1334,12953518253),(1335,1974499),(1336,9335151509361906786461),(1337,15101296841),(1338,139104060407869),(1339,9335169527061367455961),(1340,103366643826845),(1341,977398780709625990),(1342,29319808829428677921341469),(1344,1139544861244612796),(1345,136905573990569),(1346,120410617782426),(1347,1094498968359362743),(1348,100613434908761),(1349,123709823754385),(1350,37783396492988639521259576),(1351,38689094629935189986885658),(1352,27506161805062804009533446),(1353,139104597278893),(1354,990912328639299788),(1355,96718677547956825762299933),(1356,120409141239986),(1357,119311374598343),(1358,123709622419609),(1360,14698127502),(1361,12987052816778052313120),(1362,871548477747684348347361263641),(1363,1035925232752582790),(1364,139101174431901),(1365,228707009282110),(1366,316950432568012044583183843357),(1367,26297235985448724523532298),(1368,6826088024929322778764),(1369,38690090763106424826773529),(1370,118761685926023),(1371,29319919527920163474620441),(1372,120956816359563),(1373,1950092727203282982),(1374,8486475169637500305608),(1375,111225344855148633803726895),(1376,75264635363109005894017224),(1377,1121520017039089872),(1378,623996742240588306150480822446),(1379,8486331036855090659496),(1380,130307229155533),(1381,75264487744112722557165768),(1382,37481017459623294560436276),(1384,1121529913046130869),(1385,1121530463808970968),(1386,9187564034979104710865),(1387,1139547611231781084),(1388,940909693458982192140555878460),(1390,9298276039463033012434),(1391,9799082127),(1392,1121530461929537689),(1393,599229175598864247485581377675),(1394,1139544312226996437),(1395,69521536631065378811396296),(1397,1139544312227045589),(1398,15101239504),(1399,869297544366366874),(1400,1139544861982859464),(1401,299616551602750575809201963033),(1402,96718234826095207838384153),(1403,1121530462130938039),(1405,14631510227),(1406,9003105606939157643476),(1407,123708816728209),(1408,95669055742095),(1409,279803768724178326555694850080),(1410,1085473625149415592),(1411,40378910957826702094111176657683841050),(1413,981886983818403975),(1414,14429905034),(1417,9187573047126564462797),(1418,130870942632534542473691168),(1419,7895909108658951888924),(1420,12953550905),(1421,136902151184556),(1422,38689094508322055652835360),(1423,846779545692618803),(1424,63145348290971402350547985950191345693),(1425,13893034127),(1426,84672194420870),(1427,132504104689847),(1428,27506272508047443628711954),(1430,4132561611054912176189),(1431,106115557032093),(1432,37783101318056363772248104),(1433,8855306451275415355536),(1434,2535600817008061553569215545606169),(1435,12215238719),(1436,132504104689837),(1437,9335174029560409325768),(1438,9335174027361318961352),(1439,136903694680181),(1440,2596428235151315392007591835336736),(1441,103366642786331),(1442,3039579),(1444,103915929870504),(1445,4169401060405654708286),(1446,139103053611165),(1447,132503232192657),(1448,96717644530288698296041497),(1449,8929206035155875692742),(1450,1540279456911450119),(1452,1139544311555875029),(1453,1139544311555612853),(1454,1094475326778867880),(1456,1139516820879147176),(1457,14161100934),(1458,14698340507),(1459,8929066404872709161106),(1460,124524082079557739037982752),(1461,8929215044004330766538),(1462,132506252443860),(1463,96718677800186443045756969),(1465,316947410474810426097557692478),(1466,97318457401499),(1467,1396179110363332663),(1468,1089990971021205705),(1469,8929264583050610270409),(1470,1666466566462398514),(1471,73148092724472930144239754),(1472,73148129640483477639512268),(1474,65289816507438526236926088),(1475,1139514622124392616),(1476,132504104665233),(1477,8855401009271242760281),(1478,1121502422705299632),(1479,1139544862318362829),(1480,136901546647641),(1481,136905572950073),(1482,136903761952921),(1483,136902151110809),(1484,9298280542513307295960),(1485,9298280542513911234761),(1486,792320315380849830561017430048),(1487,11806479192865622065184),(1488,8560329705973257543854),(1489,626472924366146514227314466984),(1490,616564265785070719723181252782),(1491,100949106403997718168084494),(1492,6863017558368784269427),(1493,1612416766616059942),(1494,1121529912375042229),(1495,1139540462862180509),(1496,136901614297260),(1497,1121523865061089449),(1498,1121523315305275561),(1499,8892393620597372199057),(1500,9335174031209609765079),(1501,5132066197314388150353245138157755),(1502,1094478076094898330),(1503,1121529911972421813),(1504,9335169527061702738093),(1505,76473745663681217957617864),(1506,869297544769151130),(1507,73450729886136926427529384),(1508,13892796561),(1509,76473745663680668939780273),(1510,8929237562002467578061),(1511,9335174029561080512725),(1512,134704336044232),(1513,9187564044322335940742),(1514,1540284404713799705),(1515,1121530462131069129),(1516,14698029195),(1517,103366643630227),(1518,1121530463204868153),(1519,10268852362),(1521,1121523865061097589),(1522,14020088512500852293692),(1523,139101174472872),(1524,8265136760399987286172),(1525,1842034374364004401),(1526,136902151209143),(1527,36272091640008665385730100),(1528,121510599155912),(1529,316941063208429071974319644701),(1530,63140926257734053179022696360545189960),(1531,1121529913046393045),(1532,13624262795),(1533,851282596369686674),(1534,1094477525197996179),(1535,123709823770769),(1537,9335169527061703000269),(1538,1121523315305160857),(1539,76473708765688919074701484),(1541,6862873421734660751393),(1543,9150548933144977547322),(1544,111225898316026437949849648),(1545,139104932995265),(1546,1139547609419415733),(1547,1121520016770400409),(1548,9335174031760506552529),(1549,139104932864208),(1550,1139544311153000629),(1551,1139544312226742453),(1552,132504104632497),(1553,123709555335313),(1554,1121520016837714127),(1555,1121523865061171369),(1556,1139544862250991793),(1557,1135041812513890484),(1559,972895730300936330),(1561,96718677800160054565314592),(1562,123709890822301),(1563,96718788228419618550841369),(1564,1819489987075645487),(1565,102816485294234),(1566,133605831155925),(1567,981904030141407378),(1568,12550643854),(1569,986401578427768970),(1570,1094478076094881962),(1571,106114684625049),(1572,1139544862251032757),(1574,106115490029721),(1575,106115020071065),(1576,106114483200145),(1577,1094478076094660755),(1578,106115221594269),(1579,8597119583838369095820),(1580,1121529913046163637),(1581,103366643761299),(1582,91278068624314179287916558),(1583,1269903),(1584,1139531116342476954),(1586,15975159617400802197518),(1587,9298023808193931911324),(1588,842273747042099354),(1589,12013617286),(1590,8966135548799832473746),(1591,1094498968963571890),(1592,1094498968963571893),(1593,73450582456316567458594962),(1594,8043465016613079097377),(1595,96718788228419618215272465),(1596,14698004619),(1598,1040449725651321031),(1599,1878064824006098994),(1600,38689094494803559316799526),(1601,11437499272096421175334),(1603,96718677547955175890878481),(1606,117659959230603),(1607,1040432681274458250),(1608,1089992620221554834),(1609,8264843975289668640829),(1610,123709555335325),(1612,1013429227130282184),(1613,1139531665762648237),(1614,130304812941480),(1615,1121520017039106255),(1616,136903963304031),(1617,121510666264714),(1618,1859699),(1619,1035947225669755014),(1620,9335174031210079281335),(1621,13577312602188029632529),(1622,111225898279992691517685777),(1623,120409074057386),(1624,8486466149785069477952),(1626,102816753819818),(1627,76473487157030168680571050),(1628,995415378779332754),(1629,1089998668676251814),(1630,1761343),(1632,102815948431406),(1633,1008891537675518010),(1634,14832722075),(1635,9150287705671201398812),(1636,479159448337125967234458777065634606596128),(1637,3579091724402445123609),(1638,12885418039),(1639,8265123232005697019962),(1640,1013422628717961364),(1641,12886392895),(1642,12886327359),(1643,12885418031),(1644,120409141239978),(1645,1121530463204679852),(1647,539798077934998545194948427808),(1648,5111736710019457214804648511569964),(1649,133049296560245),(1650,9298248963432396005392),(1651,1080969473349263407),(1653,12617998475),(1654,73146911988722732079726738),(1655,76170628665970186218274972),(1656,9298172442927037055132),(1657,6936818046562083356826),(1658,9298276039463033053394),(1659,98967926169768),(1660,101716906614955),(1661,1139547611231781052),(1662,53199082445646305766228104),(1663,136902151110825),(1664,106115422945461),(1665,1139544862250991788),(1666,1139542660073611445),(1669,14698528915),(1670,1135028616763613340),(1671,1135030815786868892),(1672,123709286916241),(1673,1080992019110371495),(1674,9187577558973266985127),(1675,12987016787981905813536),(1676,13577348635934797389872),(1678,1085466478122467473),(1679,1139516821147680944),(1680,9187564045973885362352),(1681,74962293209714411527602344),(1682,1085491220020134100),(1683,132505379938449),(1684,1121524415823773900),(1685,616566985831122729758635704488),(1688,1094502817254269082),(1689,869298094256545960),(1690,869293695874433181),(1691,1121502422503907485),(1692,12282118282),(1693,316946805790553200696800821280),(1694,1117015863091470423),(1695,13624287371),(1696,1540294300586934359),(1698,106115154436265),(1699,136904298659993),(1700,1080981022584717456),(1701,1117015867252736089),(1702,7896134288640320413774),(1703,1103483076057931942),(1704,8302021236950171861131),(1705,8597218685024632193230),(1706,123155503587415),(1707,123159664853081),(1709,1139516820946280621),(1710,8929061902373466046630),(1711,76473561182720885484126380),(1712,132506252288153),(1713,255044967790932805512935759904),(1714,8560298174177856389209),(1715,9298167934925336166493),(1716,106114953126033),(1717,123709756252314),(1718,1013430877001801935),(1719,123709488234700),(1720,68009899714159784504950952),(1721,1013431426891849943),(1722,131957301805227),(1723,9150688559029829476539),(1724,74960522101592658407694488),(1725,12765583798204147130397),(1726,9298276039463032750258),(1727,309520072064607570597802934301),(1730,120406858768467),(1732,1139516820879220912),(1733,9298086833846011830353),(1734,1121531013698519208),(1735,108202698242195238399959087),(1736,1139543762806513837),(1738,136902151168176),(1739,9298194954321929101383),(1740,1974318),(1741,7084252339176946802713),(1743,9298276032309361516649),(1745,10537255051),(1747,113256610586695),(1749,936828446616674440),(1750,114358941212808),(1753,828762948495360138),(1754,1121523863249158325),(1755,8265069165717538734161),(1758,136354877808745),(1759,14698274955),(1760,103371422700298190545748056),(1761,103372086810108647520862296),(1763,842259452384067718),(1764,1523775),(1765,869297544702107822),(1767,1139543211641364653),(1769,1013431426757615773),(1773,465521978879489530049099808910),(1774,100615851229329),(1775,842273747646120104),(1776,1135041812513841332),(1780,6899906535768945041562),(1781,6899906541816393212043),(1783,1094478076094898346),(1785,1094477526137757831),(1788,12618117945200271351833),(1789,136903225057464),(1791,73146727512274246242238635),(1793,37783396492988639789695036),(1794,9187568552321285021865),(1796,9298280542513306992820),(1797,9298280542513239957673),(1798,1013428676367556761),(1800,599229175598796675348692066443),(1801,1094495120404078731),(1802,616567892008974100318041473176),(1803,1099011912291958931),(1804,8486430115490425069607),(1805,1139547611231748280),(1806,136905372475561),(1807,702645114417979425),(1808,36573585135079581041541152),(1809,106389936675054052161749017),(1810,139101174423733),(1811,9150620988537844391975),(1812,1094495120404390089),(1814,1139544311555645621),(1815,792320314938127972792055226400),(1816,1121502422369714342),(1817,1121523315305357481),(1818,1085495068377850032),(1820,126447528566823),(1821,91282385702865980080119822),(1822,11807051219837286547504),(1823,136355549028417),(1824,1013431426757140633),(1825,106115489980561),(1827,9150688561780017922200),(1828,124806113878154),(1829,139101174341777),(1831,10537279627),(1832,86321461862534),(1833,1121530463808970936),(1834,1121530462734844057),(1835,1013428677441200273),(1836,123705595469969),(1838,8966135553199758000274),(1839,36574175430877293685628960),(1840,37782510950181812616658984),(1841,1121529912375124149),(1843,123709555376273),(1844,7896026214897338695823),(1845,227057741840443),(1846,9335169527060629250201),(1847,136904835883177),(1848,9335174030111306162393),(1850,136905372737756),(1852,123709823328401),(1853,1139547611231649980),(1854,11843327642267988451354),(1857,72846488431829688402452620),(1858,1121520017106231513),(1859,13209463093723271061542),(1860,1013431426891849881),(1862,136902151209141),(1863,1121502422705209512),(1864,1121528813467566281),(1865,136904298856652),(1866,136904298856605),(1867,459421591307386920),(1868,1139544311153205436),(1869,132506252443793),(1870,124524082295753612439453713),(1871,139103322177736),(1872,1121530462734917785),(1873,1121531012490952889),(1874,76471679385120343556776082),(1875,309514329703889416103032922159),(1877,139104060121269),(1878,9335174031207529119901),(1879,7627107077052457967525339045756980),(1880,103916131229862),(1881,37783101250491923128770592),(1883,136904298954956),(1884,136904298946768),(1885,1139534415615631505),(1886,8006823760834809938060),(1888,9298248970029465772060),(1889,9150404801458388541468),(1890,9298276025712023183453),(1891,9298276030114096889970),(1894,277331515386208960439967612972),(1895,7600761188634916823101),(1896,85770296107069),(1897,136343804387383),(1898,9298262516566905512115),(1899,1080987064529297504),(1900,869293695404581009),(1902,75264635291046463315312792),(1903,6715299469142836846608),(1905,34155622684767196247613472),(1906,139104933027954),(1907,76473745663672971553325268),(1908,9335174031209408135340),(1909,9335137985368885264541),(1910,113257281757265),(1911,9150404794861318774800),(1912,53174150319632040882461218977415028768),(1913,7600923328665922953231),(1914,1008911881324986431),(1915,9298140877039728304144),(1916,9298239962829606625341),(1918,25390246441301327309316143),(1919,1837521980522823709),(1920,15089729419808250069021),(1921,85766269542459),(1922,9335174000970690699378),(1923,79169199677487),(1924,6604510890821396422682),(1926,12617996333166656888905),(1927,1121528813870317752),(1929,53174231592875126823705870541974265888),(1930,9298275991627162460221),(1931,8707655931444491026493),(1932,1139547609419653304),(1934,38689869402176441069002778),(1935,702640713217089569),(1936,1121529912375025817),(1937,1094478076094881946),(1938,131947905556559),(1939,8006828266634064593036),(1940,9150512902143969075257),(1941,1121530463137374361),(1942,7600761173241754034209),(1943,111829881506892948957519927),(1944,131956832059439),(1945,138553095626845),(1946,9003105606937009922230),(1947,9187573055923462537397),(1948,76171513983568989845381297),(1953,106111194562672),(1954,106111530041441),(1955,1085473625149341853),(1957,869265654904914017),(1958,131951059410991),(1959,1094498966950027442),(1960,138554572284001),(1961,139101174407321),(1962,1080963428250927248),(1963,16107184225),(1964,9335147007960497430700),(1965,106115422855313),(1968,626472924513693461712236642456),(1969,8855301930079440609313),(1970,9150512885652569923662),(1973,79170139185167),(1974,106115490046121),(1978,83569393541137),(1981,316949224232528776009641082936),(1982,9298122867041077305433),(1983,136902151053457),(1985,8043708236831480209423),(1986,9298280515572252205225),(1987,7600761203479598972961),(1989,8855139800492855271457),(1990,4868288383326301690489291560960033),(1991,103366643761309),(1992,8929075414271926919334),(1993,7600927850414807457873),(1995,869298643206906009),(1996,14564311239),(1997,13892821131),(1998,869289297358069913),(1999,8855504605810728960144),(2001,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f4151858f0b0d 0x228c3078a8d1866 0x10ee35186e30efe 0x350424088d310f5) (w 0x2e2469c5c50c7b 0xdb443b48db8b8e 0x120423f8383086e 0x22d471084f310a6)) (q (w 0x12543f188cd0e2a 0x344010803310a6 0xdb605c85c7007e 0x233438a88d310a5) (w 0x8401f80b90fc6 0xfe544836d0196 0x159c065c6bb0011 0xfe46d836d007e))) (q (q (w 0x21821b6c2a51465 0x1284753403f807e 0x10ec1978c331c06 0x6a435186e305ea) (w 0x7dc7868586886f 0x125445b832f1866 0x233438a86a30dc6 0x1b8c37445878352)) (q (w 0x1ca433046bb8d46 0x30cc1a38c390c72 0x1dbc37182f5065e 0x18e625081a90d46) (w 0x2684025800715c5 0x1d0401f46e999b2 0x215c21d885a8e53 0x1ca221dc47f10a2)))) (q (q (q (w 0x1c5421d472981a2 0x34421587f1119a 0x8439487e31062 0x2e7c6198ea68877) (w 0x13a23a0c81b10fe 0x1f8c45a84ef0876 0x10ee01f80210e52 0x1e0433082f51039)) (q (w 0x10de21b881c8f03 0x1d0231cc6391041 0x12843c08639086e 0x221c351876f0dc6) (w 0x20c43f187f10876 0x2e42e380210e52 0x1eec062872a886f 0x13a435d842b054a))) (q (q (w 0xfc41888b509de 0x1f8c21b88cd0e2a 0x171c54480210e52 0x1d0465840c58172) (w 0x204a21bc85306d2 0x25dc6cb88270b0e 0x1c5423e8383086e 0x233445a88b70dc6)) (q (w 0x1fc442984950d46 0x32c441344378fc6 0x16cc46d84368877 0x13ac215844b088a) (w 0xfc062802109d2 0x13bc54488b4886f 0x843f184370b0f 0x10de46d80c50b66))))) (q (q (q (q (w 0x299c4798e130e21 0x1c5439545b38486 0x16cc3f18445119a 0x1254274842b0042) (w 0x10dc274844510a6 0x1f8c2c3803f018a 0xfc06284370b66 0xfe05c85c70042)) (q (w 0x337c01f81050d72 0x27c544803f1226 0x24f401f40c5807e 0x31401f8103018a) (w 0x294053860a807f 0x51c0a28786814b 0x31c5068008818b 0x161e01085d2886f))) (q (q (w 0x161c0108437007d 0x4f43c8403f807e 0x221221bcf1f0f96 0x3443744587807e) (w 0x174e50489bc8b67 0x250231cca6110a5 0x1f144a046b98606 0x27a2388c7f50ff2)) (q (w 0x24fc4ad47298ef6 0x226c066872b8012 0x13aa3a0ca690ace 0x3443a0477b8766) (w 0x1d0406886388e83 0xd4631283508e83 0x129c3c0cafb15b9 0xa945a047c5895e)))) (q (q (q (w 0x1f8e33b86730b1a 0x182a410c6211581 0x2b8a428c2450892 0x1142086c007021a) (w 0x26f427684eb0a1e 0x5440e985ba90af 0x2a5421e89ff0b7e 0x13922ddc9bd0a26)) (q (w 0x27e454043b38766 0x144c53b815103a6 0x2f342898a770b7e 0x40c221485b937a) (w 0x41c1da88568887 0x1d0406680c70012 0xed60688a6901a2 0x18e23a0c39b0851))) (q (q (w 0x1dea1dac0d1076a 0x156c4de477b820e 0x29a42e483b490af 0xece1d98a94876b) (w 0x2cd21dac0d10769 0xf4c53b48d38cee 0x2a5246dc4af144e 0x2b242dd43cb8796)) (q (w 0x1be22ddc9bd13fe 0x1be614a82350e52 0x1be22ddca5f0b75 0x81c5a046f9840e) (w 0x103c51b89388e53 0x389c4be48eb882e 0x224c3ee87f70606 0x1eea3fbc3b50ce6)))))) (q (q (q (q (q (w 0x1ae443f49378536 0x250235cc87b0faa 0x1ef44468ef9026e 0x424517487b9112) (w 0x250609d87869113 0x3b043d388d30f91 0x35cc4de48d38fbe 0x236242bc8571496)) (q (w 0x15544de422f845e 0x215e4de8a3110ae 0x26f24d0ca310aa9 0x215c52545f38be6) (w 0xd7c2208a9490af 0x215e42b8a68936b 0x23624f9c49b0f61 0x5043c448d99c72))) (q (q (w 0x159c3e24a0d826e 0x15744de85c91427 0x20c253fc857137a 0x249c53f4a81888e) (w 0x29fe4de855b137a 0x19dc6718ed10da5 0x291403983988da7 0x28343694399937a)) (q (w 0x13bc29983d90732 0x4dc37343998f76 0x1f7c446887f0ff2 0x1eec1da81190732) (w 0x2fc461a8a810b9a 0x123425885c90b8a 0x26f42ae8aed0ab6 0xe664428a7f10ae)))) (q (q (q (w 0xe661cc87751379 0x223443184fd0da5 0x1f643cf813b0fb2 0x1dd64a087a68dcf) (w 0x1fe63cf81410f79 0x33943d28d7f0f11 0x241443d48578cee 0x19dc46986b90e22)) (q (w 0xe644d089bc8d73 0x26f450e855a8e23 0xe6631c87110732 0xe644de8a310ab5) (w 0x26f4256855c8733 0x298442987118732 0x215e42b87a290f7 0x1723f1c2070fc5))) (q (q (w 0x234e0458091039a 0x26f42ae84ad14d1 0x25062e489058732 0x24122f9c85b0be5) (w 0x1ec532485b8b8a 0x2b7426f84dd0266 0x23b453985670a26 0xe641ae83b5137a)) (q (w 0x25064a0887b120a 0x21ec09984e107e1 0x15741ca8a73120a 0x1fda1cac399137a) (w 0x40c27687850d72 0xfbc0048a43141a 0x17c03d807300ee 0x14543dd8119072a))))) (q (q (q (q (w 0x15745398831091a 0x26f42e485cd088e 0xf7443d8399076a 0x40e4a0885b120a) (w 0x1c4448285f310f5 0x40a1cac94110b6 0x26f41cc839511da 0xe5663e84b48207)) (q (w 0x20221ccc0630d7d 0x28f430244e18526 0x1e722f9c64f1506 0x12bc31c46b99956) (w 0x1afe08189bd0aba 0x1afc4de8eb90205 0x40c1f987e28207 0x182418189fa8d7f))) (q (q (w 0x11a42398a0d0f12 0x1e343d28939186a 0x26f42098419076a 0x1afc43b47118206) (w 0x50444288810d7f 0x40c4de84170e22 0x1822388c5c90ace 0x2a023f1c46908e6)) (q (w 0x222a388ca4b0e22 0x292c20c84170dce 0x2212373c103137a 0x2d046cf86d38da6) (w 0x28343738857040e 0xed433b86730232 0x26f4525841907e6 0x30d454080d70206)))) (q (q (q (w 0x13bc20987110b92 0x35e5258103137a 0x35c339c0bf0f75 0x40c4de8553123e) (w 0x1afc44240d79496 0x1afe51385588cef 0x220233bc1410ced 0x103c35f46e7882e)) (q (w 0x35c4de8a4b0206 0x2b0206bca6110a6 0x12bc234847306ee 0x105c20989390ab2) (w 0x35c2578a4b0206 0x298c06a40d7937a 0x35e06b8638882f 0x38a42228a310795))) (q (q (w 0x18e606b8103137a 0x26f42108a310bb1 0x108606b88810206 0x1eec08c8a0d0da5) (w 0x143c28a8d11017e 0x40c1da89bd09de 0x207235fc63901ae 0xed4404879d0df2)) (q (w 0x35c47289bc876b 0x4241da88848da7 0x10f468888830da6 0x26f435f83cb0856) (w 0x108431c80d70206 0x271a1dac8871502 0x10861ab83551372 0x111421e88db0b75))))))) (q (q (q (q (q (q (w 0x26f41da85130796 0x174a1dac0d70206 0x40c4de840f144e 0xe6a1dac0d7076a) (w 0x40c2898a311c52 0xed42578559137a 0xed653480d7137a 0x26f406b850f1236)) (q (w 0xed21e5c10307a2 0x103e08189bd0dce 0x1e743dd85c90ced 0x103c08189bd0832) (w 0x103e2238831076a 0x40c49c844317bd 0x35c20789bd1252 0x32821e5c3b50796))) (q (q (w 0x26f41e580d71242 0x97206bc3b50206 0x2972055c0ab045a 0x11a455e4103820a) (w 0xed6506877484bb 0xf2e3d681370f91 0x2232207c7ab0ff9 0xeda221c6830cf6)) (q (w 0x12f443043b7879a 0x111e49b8884879b 0x222a25ece3b1039 0x95a2ddc67b0cfa) (w 0x21b4418879d07fe 0x3d940a188b48ba7 0x35c41f87930f62 0xffc0a1869e8c73)))) (q (q (q (w 0x35c436879d0f76 0x153a31cc1a90c72 0x21d441c890d028e 0x51c3c9467781ae) (w 0x1e7235fc83f104e 0x6a45ce46d3828e 0x1eec09b87d68dcf 0x1f42388c8310df3)) (q (w 0x20aa3bac7b5026e 0x5143dd47f798ea 0x1d6430c47fd9062 0x215e15d8c548eb3) (w 0x54a42dcf7f02a5 0x30d243dcd69188e 0x97429949059202 0x9766868a190b86))) (q (q (w 0x35c0d48f09160d 0x2486482825c9237 0x22197c0d7065d 0x290c727808f0032) (w 0x275c29583d107b2 0x7c4064852f14de 0xd6c1ae852a9253 0x1fc478385d2926f)) (q (w 0x250605f8c568ba7 0xcbc0f885ed0ba6 0xf5c1ec88610b8e 0x29bc4eb852b07a2) (w 0x21b22e9c8431242 0x2f7c3dd46d38da6 0x21b436981451c9e 0x174c49080c90a5e))))) (q (q (q (q (w 0x5043cc45d39062 0x18e2062c0c50f6e 0x38740a94639931e 0x265405f863910ae) (w 0x88c4a085ec8c73 0x14ac1e883d90c72 0x170c2e0856713ae 0x14bc27785d3132a)) (q (w 0x1e922e0c8871242 0x174e43a8d8b0cee 0xfd41fc825917dd 0x1a7c376895308c2) (w 0x1acc55585350e66 0xa2456c446181ae 0x19de2d08bb28c73 0x2bdc32780a111bd))) (q (q (w 0x248623484730c0e 0x250648d82f51061 0xbd461a83810a79 0x1f5c4188881110a) (w 0x2504376895301d2 0x6a427786b31556 0x21842e080d70b76 0x221429c853c9283)) (q (w 0xbd429cc86d1102 0x254c47c88431062 0x1acc55588cd0dda 0x13bc06b85bb0352) (w 0x246a4a0c5c11282 0x317248dc2fb01d2 0x1bbc3f8805f05a6 0x39c14d89691b46)))) (q (q (q (w 0x1e7440487bb0012 0x10ac26c8881110a 0xe4c05f80cf0916 0x28642ae8d110852) (w 0x1acc36480210192 0x6a42dd8aab1306 0x246c3eb851f01ae 0x25042e085bb09de)) (q (w 0xff4711867285a7 0x23e44368881110a 0x35c0d485bb119a 0x170427782d31086) (w 0x112412442d390c2 0x148c694864a9283 0x514339498f8a3e 0x20c4440886d0c22))) (q (q (w 0x1984306898f01ae 0x254c41887d705ea 0x6a42778aab1236 0x184606b82d30b82) (w 0x26865608bd71d29 0x18344d08937147d 0x20c43eb82f50cc2 0x254c277891b05a6)) (q (w 0x6a42e086111556 0x172c5d0461181ae 0x166c1b985fb0ca6 0x26864c78c350e42) (w 0x184433e86811065 0x15ec32546118b82 0x2e824dec47313ae 0x166c1b98dfb0bf6)))))) (q (q (q (q (q (w 0x14cc1b08721131e 0x33c22fdc5cb137a 0x34dc2e749219242 0x248461a8dfb131f) (w 0xb3450c855d0bf6 0x17ee16986110b82 0x192c4ed857b0c09 0x3dd43ce492195ee)) (q (w 0x345c5368c510586 0x23e4440886d02a6 0x223bbc6610eee 0x2cc07889fb819e) (w 0x1ddc17683530586 0x14ac1ec89210c1a 0x13bc71989bd1086 0x14bc42b80c9059a))) (q (q (w 0x248606b8e6a8eef 0x1984176898f06a5 0x28fc30689210ede 0x17ec29789370eee) (w 0xb4c30885c109de 0x192c2be860285a7 0x181415d89408bf7 0x184657b864f0c06)) (q (w 0x1dde1608a4119fd 0xb4c4a0c67d1101 0x17ec24542d38b82 0x263e23484730b83) (w 0xb4e44382d310c1 0x1f5a4dec4431125 0x19ec4424a3d9236 0x374c4308a3d1483)))) (q (q (q (w 0x28f616984ef095e 0x254c47c86ed0a71 0x2aac46686b305ea 0x35c48681a91062) (w 0x28f427788430b86 0x2adc5a587bc8a73 0x95a525c0d710da 0xff441881fd028a)) (q (w 0x7e443688810f76 0x12dc2e1884310c2 0x95e51e82d30a72 0xb4c23685670f01) (w 0x315c3ce425784ae 0xcbc0f881fb0bda 0x20c443687bb028a 0x292a29cc5c70fe2))) (q (q (w 0x12dc24681a909de 0xf5c1e885391062 0x210c236852b07b2 0xb4c51e8257096e) (w 0x14e61078cfe84af 0x24dc266c0bf0999 0x1e061698a3d08da 0x42525ce1d1e8d)) (q (w 0x152c5028d691efe 0x292c06b88cd11f2 0xf440d484ef10ae 0x14bc246867f07b2) (w 0x21b4236852b126e 0xb4c51e8781096e 0xff4431401184ae 0xafc4474257907a))))) (q (q (q (q (w 0x313c150815305a7 0x4600888868f03 0x35c447c3070fad 0x3240688c6c947b) (w 0x2aac4c18a3c9497 0x218451ec0d70352 0x159c525842b14c3 0x149416684ef0b86)) (q (w 0x16346554a658022 0x20ac42f88630f2e 0x1a8c51e874910ce 0x1e5a534c0d70352) (w 0x1bb441587d118ee 0x35c0d486b3147a 0x172c5344a3d99ce 0x10ac4218a3d0fe2))) (q (q (w 0x157468883930916 0x249c28e84ef14ca 0x157251ec0110a4a 0x1a1c4424a658846) (w 0x38fc4194a699062 0x29a451e498d931a 0x221455287ba947b 0x35c46688f910da)) (q (w 0x21b2540c4ef14ff 0x264c54087fd8ffa 0x28f40d48a81817e 0x2a2605f87fc947b) (w 0x2a7e63680a10c15 0x1f42552c35b17d1 0xd12560c82b027e 0xe7460d4ac983fa)))) (q (q (q (w 0x2b3e30f864b124e 0x272c13280bf058d 0x25ac06888df06a2 0xb34064861f1506) (w 0xd460088a3d159e 0x354c30284490ebd 0xd445a6859b0ace 0x187c325896b059a)) (q (w 0x20ca1a8c011147a 0x20b23afc6890d1a 0x21b246fc0c5128e 0x92401089479e96) (w 0x195c49389cb063e 0x11243028b590ba2 0xb342e185670c06 0x28f606b801106a2))) (q (q (w 0x28f651e89011549 0x292e24585851495 0x21b45028e1f0d3d 0x294406b81a91322) (w 0xf441ec8009017e 0x33c52584690a5a 0x292e06482cd09de 0x2d643028ea51395)) (q (w 0xb340648a4b0ace 0x249c06b89910042 0x292e0088351147a 0x2b6644286831101) (w 0xe4c245842b14c2 0x28f45258aa50aba 0xc942f24a3d89de 0xd44192866b0bcb)))))))) (q (q (q (q (q (q (q (w 0xd52525ca3d0022 0x28f41928a619852 0x28f600883511496 0x308469181970bd9) (w 0x292e05f82c8832f 0x189c508835101a2 0x122a51ec011147a 0x166c2be836108d2)) (q (w 0x2f9c67d856707ae 0x187c3258a830c22 0x441668351147a 0x12b6256892686a3) (w 0x13322becf2d104d 0x44256846d154a 0x1494436461186a2 0x1ff251ec0110c22))) (q (q (w 0x13bc24688b50956 0x14a44c980d70352 0xd440088a3d0a4a 0x12b44364a3d8c22) (w 0x1f6256dc01106a2 0x15f45a58833027e 0x29f2571c0d7116a 0x20c43eb888103fa)) (q (w 0x2346468883294fb 0xb22574c1190695 0xc9455485e51d56 0x195c4a380d70042) (w 0x17443088adb0a82 0x14a42558a3d0022 0x17961a886110022 0xd5416486271851)))) (q (q (q (w 0x17944c88021064a 0xd4430885290956 0x2b6c2a08011147a 0x12bc43644ab81ae) (w 0x112406882488bcb 0x159c4bc860304c2 0x187c4e582cd0b86 0x12ac257846d0022)) (q (w 0xff47b1424986a2 0x1d7c2a6854b0afa 0x10ac447461181ae 0x1fc42e585670c06) (w 0x1844392871914fa 0x179425b848d0492 0x441a884ab0c3e 0x1012124c0d709de))) (q (q (w 0x35c39287d701d2 0x152c1fe8f8a880b 0x3d5c06b88430a9a 0x17941248c13080a) (w 0xbb425b848d09de 0x4430f846d1396 0x9261a884ab095e 0x2d4414980d11005)) (q (w 0x243c2a687310dda 0x13bc24687d10272 0x272c176885d0352 0x12bc008861f08da) (w 0xd4425584b70f6a 0x101612480d71056 0x10146098b4b10c5 0x13bc124883d10ba))))) (q (q (q (q (w 0xd44257848d0352 0x445a680110956 0x461a884ab0966 0x20e2124c0d71139) (w 0xd464c288930d0e 0x10163a782431589 0x284a12ec25d0a5d 0x976297825d0b86)) (q (w 0x20c406b81191639 0x397c78a44ab86a2 0x20c406b8ef9078e 0x14cc06888a70956) (w 0x14bc12e85cb0fe2 0x240818786878f 0x2832081c1370276 0x1e9c004810514ba))) (q (q (w 0x20c406480cf0206 0xf1e008881d078e 0x159c255c7c519e1 0x212a1e3c52f078e) (w 0x2fc1e345e59d9e 0x122c2c28abc878f 0xf1c23489d7094e 0x2b9a1e3c52f1a1a)) (q (w 0xccc717461188d2 0x1f16008881c8e33 0x184456e8afb19e1 0x14bc68685c314de) (w 0x122c2c28734911f 0x1ef4559880a8e6b 0xfec31b489d81ae 0x185444e88fd1662)))) (q (q (q (w 0x1dbc33186610c2e 0x8ac44280d70d46 0x54c421860702f6 0x293c176830d1422) (w 0x33c0048a5119d6 0x79c2e58d0d09de 0x14cc1ec83d10192 0x1b6c67884b1091a)) (q (w 0x33c457d88870a5e 0x129c39a417b8a5e 0x5ee297817b08d2 0x5ec1fdc5bb1379) (w 0x159c30884aa82f7 0x1f14686888f02f6 0x221a0bdc52f078e 0x20aa1e3c8310d02))) (q (q (w 0x2082255c8690d02 0x97467884af131e 0x14bc0bd84af1a1a 0x1e6c0ae878c82f7) (w 0x14be46b89d884bb 0x37bc5de80471b8d 0x30d46e989008b77 0x2a0230ac17b0c23)) (q (w 0x207430a8405114e 0x159c4eb80110b8e 0x12bc48246158b86 0x1ec44948cca8db7) (w 0x35c41f88270ffe 0x118424f8b2c9043 0xe2444387bb17ea 0x2aac45a869f12a6)))))) (q (q (q (q (q (w 0x18d42f7886d01ae 0x208441885d1121a 0xef42e384ef114e 0x159c4eb86db0a56) (w 0x18540bd80bf0b86 0x31ac72788de88c3 0xc5c0678b0105d6 0x3442308133145e)) (q (w 0x1b6c2e380f3017e 0x11860bd86150f8a 0xa540ae869b04f5 0x101419988030efe) (w 0x275c43385c70fd6 0x12ac42f882b102e 0x96477e440581ae 0x332c55b84a3093e))) (q (q (w 0x20ac19987b50fee 0x254c37180bf01ae 0x20ac1998aab0d46 0x70c2f6461581ae) (w 0x2f1c18b864705ca 0x1d3c57d867702a6 0x18544018243150e 0xf441eb85c70fd6)) (q (w 0x1b6c295885d077a 0x205c255840518b2 0x159c4eb846110d2 0x5ec00884ef0b86) (w 0x1186187892c880b 0x5ec20284ab8f8a 0x148c6e98720880b 0x228429e452b8a3e)))) (q (q (q (w 0x260c4a986e309b2 0x20c44408aab0d46 0x30d41c08887110a 0x10ac1a884ef0c02) (w 0x20c229ec8a701ae 0x34429e4615868a 0x3202295c5cb0a56 0x14f606b82e9033a)) (q (w 0x17c41881191265 0x48416e804d01ca 0x35f429e82ed0246 0x7407d8173029e) (w 0x16245d08155185e 0x34441ce839f19ce 0x229c3f883510aba 0xdcc295851f0b96))) (q (q (w 0x16ea026cdd3186a 0x34e069874f1422 0x4ca026c52b009a 0x47c18b82eb1602) (w 0x172c39a860114f2 0x486008817b103a 0x24dc090846d0999 0x10141db881d009a)) (q (w 0x312090c01102f6 0x33c4188a7f1ca2 0x34c4538351017e 0x4844eb8add0892) (w 0x13bc40e804d0b96 0x10141db817b0022 0x148c25789a0809b 0x1b9409240c58a3e))))) (q (q (q (q (w 0x4862c2848a81a7 0x48e00480fb0165 0x3de09180f718a5 0x48e06b8f2507c9) (w 0xf6425b8bbf01ed 0x207409080cf0952 0x3de008817b009a 0x1804067890905cd)) (q (w 0x440bd881d01ee 0x1c2c376861481ef 0x19441b182890246 0x339c30085fd0916) (w 0x17c5808e4f05d6 0x243406481330012 0x167445387f110da 0x486008881d1086))) (q (q (w 0x90c5d88169050d 0x4440e81210247 0x2472787788243 0x123443680d70192) (w 0x47c176890d0242 0xc4c0a98123114e 0x31440e80f7062e 0x13bc008840502f6)) (q (w 0x4ca090c5cb009a 0x3dc08f81210032 0x24b440e40f782f6 0x153c35888308243) (w 0x28143fe812381ae 0x235c7278ce710da 0x2fc0998b0105d6 0xbb445387f1121a)))) (q (q (q (w 0x2ed40a942dd862e 0xb7618b8c5905ba 0x54c617859d0b11 0xc5c16e800306f2) (w 0x207462c8121023e 0x174a090c4ef018a 0x1b1c4a988f90cc2 0x16240aa81e30d82)) (q (w 0x180c673859d0c1a 0x121c57d8e4f02a6 0x2434099852f00be 0xb7645387f118b2) (w 0x1622189cafb150d 0xde40a9859d02d6 0x47c18b831305ba 0x3164090892d05da))) (q (q (w 0x3142e580f7103a 0x5ec00884ef009a 0x5ec2558861080a 0x7b446b82ea809b) (w 0x3cc620896900f2 0x134008881d0b9e 0x2af2008c17b080a 0x202a026c46908da)) (q (w 0x21d2062c87902ba 0x385207bcf511dae 0x11a42398bbf1506 0x486115860a823f) (w 0x442568901124d 0x1e74115839882d7 0x41452e81fd1286 0x1eec00488810206))))))) (q (q (q (q (q (q (w 0x2fc06787d71062 0x11244c685cb0fe2 0x147429084ad0e42 0x443e2816b1086) (w 0xfcc2ae41039012 0x5ec09b872882f7 0x22043dd879d0b1a 0x221441887d710ee)) (q (w 0x263405f87ab14ca 0x5ac00884ad124e 0x40e66988090206 0xa544408b0310d9) (w 0x21b20b5c4ef03f2 0x22140b587d7027e 0x170c08188431062 0x1b3c13d416b9012))) (q (q (w 0xa540ae834b0dc6 0x1e740cc809282f7 0x7c40fd85ed1a46 0xf641eb83d102f6) (w 0x21dc41888850fe2 0x1f5c09f883082f7 0x264c436817b0333 0x2d642968aa50b8e)) (q (w 0x5ac08180110ace 0x22b4339417b9012 0x21dc440829507fa 0x35c43688851062) (w 0xb740cc886c85bb 0x40c0b5817b1086 0x20fa081ccd31012 0x2624008416b8afa)))) (q (q (q (w 0x292a081c7c50206 0x40c5298e2d0622 0x35e20bdc0110f8a 0xb761888d031852) (w 0xc4416e86270591 0x1f1408180bf0b86 0xf5c0cb42dd8022 0x173c716852d07a2)) (q (w 0xc444938567009a 0x40c0bd82dd0022 0x293c164417b8f8a 0x172c2e180bf032f) (w 0xc441ad8a2714ca 0x159c7168a4a85bb 0xc440bd8aa505ba 0x5ee00881030f8a))) (q (q (w 0x5ea16ec0d7151d 0x40e3e2810308c2 0x2f2a0bdc4af159d 0x2bec51f4313831e) (w 0x171c2e585670c06 0x40c0bd8aa50c3e 0x2bec2f943518022 0x187c53783738c06)) (q (w 0x47a1bcc0110206 0x2b7c046411f88da 0x54c70d8227032a 0x281409142278af6) (w 0x21b4673875f1c3e 0xdcc2e787f1044e 0xd442778e1706f2 0x272c18c831505da))))) (q (q (q (q (w 0x14b41ec83d10c3e 0x40c0bd87c5023e 0x2e1c4e5411f8022 0x187c3e2804d0247) (w 0x89e55280110206 0x89c2e084690245 0x12dc4b58a83057a 0x187c3e2817b023e)) (q (w 0x47e65e80110206 0x47c609831114c1 0x44081861f0f8a 0x30c06f80d2823f) (w 0x7544bc85f3048e 0x167c7568d030ace 0xc6c254864b0b36 0x29845a685290c3e))) (q (q (w 0x2d34254864b0b3e 0x149c292831b1776 0x40c30f811f0a52 0x4606880110f8a) (w 0x30e6f980bd0595 0x34e5de80471bdd 0x4455e804d06f9 0x37e06b88aa809b)) (q (w 0x1542081c0d708f9 0x35c2a6411f81ae 0x5ee06b84da8247 0x135a113c0d709b1) (w 0x35c2a7435181ae 0xde606b854a86e7 0x120a1ccc0d70901 0x35c23f43b781ae)))) (q (q (q (w 0xf8e06b83e2880b 0xf821f2c0d707c9 0x35c1f343e181ae 0x11f606b89aa87cf) (w 0x14c223fc0d71169 0x35c546448181ae 0x12ae06b86ee8907 0x1a8a266c0d71565)) (q (w 0x35c45944d781ae 0x136e06b876689b3 0x1dfa295c0d70d65 0x35c555453181ae) (w 0x152e06b88cc8a7b 0xd22a6c0d70cf1 0x35c16d403581ae 0x153e06b8b2085b7))) (q (q (w 0x22da2a8c0d70dfd 0x35c5f9457d81ae 0xc1e06b83068b0b 0x332a2ddc0d7156d) (w 0x35c34f45c181ae 0x17ce06b88ba8ba7 0x380a300c0d70ef9 0x35c458461581ae)) (q (w 0xcc606b83308c8f 0x3aca328c0d71c41 0x35c640467381ae 0x1a7e06b86c48cf3) (w 0xefa351c0d71205 0x35c35743bf81ae 0x1ac606b8e5e8d5f 0x3c72359c0d71dc5)))))) (q (q (q (q (q (w 0x35c0a446c181ae 0x8a606b82288293 0x1662362c0d71ef5 0x35c664459981ae) (w 0x1b3e06b89c88d8f 0x8c236dc0d71559 0x35c010423181ae 0xfe06b803e8043)) (q (w 0x18f2372c0d711a9 0x35c05c463d81ae 0x1bbe06b8d3a8173 0x942309c0d70c25) (w 0x35c35d425181ae 0x35e06b85868d77 0x309a026ca310099 0x39c42f645878b42))) (q (q (w 0x1c2e38a83988dff 0x1822390cda710ed 0x363457e460995f6 0x1cd61328ee88e53) (w 0x2bf22dcc5b91a39 0x187c28e851314de 0x192c2cf89268e9f 0x1d3e30f874f095e)) (q (w 0x44394899519dd 0x171453789d71462 0x1d3c1e385871202 0x54a394c8831cea) (w 0x2bf4311864914da 0x1d3c1e38a6f1c3a 0x1ca425784b91106 0x1ca425f8a1d1cea)))) (q (q (q (w 0x14ec42947299cea 0x217c29f884c8a77 0x2504443475f8a76 0x1de61448e548ecf) (w 0x1bea3bec51316f1 0x2223bfc49f0946 0x353c32747c580d2 0x2d241ab47f7855a)) (q (w 0x217e1888f389043 0x16745da8a7b0b11 0x193c2cf8bd0911f 0x13cc1b9489d8ca6) (w 0x5f40ef48a187ea 0x23e41bc400d801a 0x5f634284950a96 0x229e1118ab11711))) (q (q (w 0x14f2012c0251a45 0x71c0d848ab92a6 0x1ace19986b2838f 0x20aa456c3030e31) (w 0x27c17548b19a82 0x10043c848b38482 0x22de01f8836916b 0x71417582410e4d)) (q (w 0x28ca374c1090dd2 0x33141f847278c1e 0x233621a82dc9177 0xe62347c68f1061) (w 0x99433648d5928a 0x72c0e880929207 0x24263458880920b 0x2b542aa490d9062))))) (q (q (q (q (w 0x170c55e804d1a4a 0x32d44df490f8b8a 0xaf615e86549253 0x4360d8804b0219) (w 0x106c3478a2b14d1 0x6ec16c49338d1e 0x46420742d98382 0x24de2898b80881f)) (q (w 0xf1a4a0c5211805 0x1a3c53489331836 0x250e688855a9267 0x24224a2c57b0acd) (w 0x1562484c8311266 0x299474f49338a4a 0xd741af8b3a928f 0x2b4c6a9864a930b))) (q (q (w 0x24064808e9e931b 0x33b24c7c51310c1 0x11324c8c0070096 0x89a1bec62906fa) (w 0x8ac07385f7168a 0x2434480868e889b 0x17b21e3c3c71212 0x4340d746658cca)) (q (w 0x6be2db8bae821b 0x1da2347c4d716d1 0x10d41134909820a 0x264e21a83b6921b) (w 0x20b440c876b0fa5 0x50437249a1878e 0x26f62e288429357 0x15324e4c1fd1681)))) (q (q (q (w 0x3ca441349cb9366 0x287610385dc9427 0x153434789b30c75 0x246e27e891a8c77) (w 0xeda51ec67d1095 0x2fb40f24a4b8e2a 0x298663f853c83cb 0x392c5b04a69886a)) (q (w 0x2a6c3294a7b9336 0x29fe58a852a94fb 0x3102540c10513cd 0x35241354a8d8032) (w 0x358461a8782951f 0x2ab627a81229557 0x49a043c0871e4d 0x2d2558c009015e))) (q (q (w 0x9946da40b588ea 0x3b615d80ec84cb 0x25820bcc01b02f1 0x2e544b544758176) (w 0x261628b898492c3 0xdca559c0a90495 0x13045324ab7881a 0x2b1673c89270983)) (q (w 0x70c0e78cfb1251 0x2b3e1fe811e9253 0xd82569c4f702f5 0x2ffc54589b514e6) (w 0x5443158d02936b 0x2b6e384854a95ab 0x2b767298c2b1e1d 0x2ce470e896d1d1d))))))))) (q (q (q (q (q (q (q (q (w 0xb9c3b982e492db 0x2b9e69385ec8ee7 0x11a426f80a7089d 0x29bc7a78772814f) (w 0x198a11fc23f02a2 0x119c54a4af99156 0x2c1e7a681e2952b 0x2c2624784930df5)) (q (w 0x203434189f7100d 0xd5467c8352900f 0x47c4a88d40901b 0x141c2e94951892e) (w 0x3a456949f78cfe 0xbcc1e3824895a7 0x152a587c33b0276 0x2be2588c3690e16))) (q (q (w 0x183c3004af985ea 0x15940af85788c03 0x149474a83fa82bf 0x29b41e345798ab6) (w 0x2b0c257804c962b 0x221c27e87d6963b 0x208c14a88109643 0x155e65185569657)) (q (w 0xb6a55dcabb0a55 0x7f40ef42db846a 0x1e1c14d87a283bf 0x2fb479c8356965b) (w 0xe842d24b358566 0x197c2328618968b 0x135c3b782f515f2 0x2afe34e8abe8c33)))) (q (q (q (w 0x244049803b00b9 0x42c3c2897080bb 0x27c5ed4785800e 0x2afe55f8718968f) (w 0xba455489d31019 0x156a5a8c0f30636 0xc6c7c74b578a4a 0x62413f817296b3)) (q (w 0xc6c53c401b8036 0x7ec04987a482e7 0x3814695418983e2 0x1144233864e94f3) (w 0x125c3c344519bc2 0x11fc6c2840496bf 0x3ada5b4c5311292 0x21825b8cc3515fe))) (q (q (w 0x7f44184b81886a 0x264e1b489929707 0x306a046c1c70119 0x20a20e3c91f184a) (w 0xc6464d48b19162 0x54c4938b3b170f 0x2e7665d859d0b36 0x25ea5c3c521170d)) (q (w 0x107c2f64b9f819a 0x38c512802d0b6a 0x37a2016c19b0746 0x11dc31840fb81f6) (w 0x14c05944779daa 0x41405e8241062e 0x38242d08153173e 0x16d611d82810486))))) (q (q (q (q (w 0x25246e18e1f08fd 0x41417446318a62 0x25bc3c58d62944b 0x283419987e90fde) (w 0x18c450b88311dea 0xf1c2748d670266 0x28940e586318f8a 0x114408284b908da)) (q (w 0x29e405e83a50482 0x6ac06880030b8e 0x38242d08153173e 0x90c140823b15ba) (w 0x1e522dac5b5091a 0x10123c5c79b1622 0x210c4298b11134e 0x1fc466b85311292))) (q (q (w 0x13246a885c50f8b 0x132624683c706c2 0x13242da81d105d1 0x9042288105017a) (w 0x3442e38a790b3e 0x16840a98b9f0356 0xa0411d8add1c12 0xec09944c98486)) (q (w 0x3bd466b86ca8b6b 0x319c51246cb942e 0x2e7c0d585c714f2 0x2b7470485a102a6) (w 0x1fbe14082430476 0x1dbc3308f7d10e9 0xbb431886cb09ae 0x1ba44db87ef05d2)))) (q (q (q (w 0x114408285b50266 0xc05e83a50482 0x171c53c83c701a2 0x16840a98b9f0356) (w 0x90c11d8add1c12 0x13243278ed50c1a 0x14c23b44518502 0x1444f64477862e)) (q (w 0x11442f385548b6b 0x13243278ed508ee 0x90c70485a102a6 0x2e7c08282810476) (w 0x27bc1e387c488a3 0x291c2e28f991976 0x304c06882e916b2 0x18c3c54477891a))) (q (q (w 0x14ac36481e1137a 0x6742e187f119ae 0x280c0f8822108ee 0xf1c326848d005a) (w 0x304c0a685a10cee 0x34408284511212 0xa0412082430b8e 0xb65cf8003050a)) (q (w 0x8864368f570291 0x11461e38cd70a95 0x21ba23bc14910d9 0x1c2c22844c99716) (w 0x18c6082895a8bcf 0x2f140a946cb973e 0x2e7c08282810476 0x3e141888f6c8dd3)))))) (q (q (q (q (q (w 0x2b8c43646e98dd2 0x1c2e4db83c719ae 0x1fb41fe814512a1 0x1fa43f987eb0fca) (w 0x1c2c3f387a90fea 0x54c0d580fb1aae 0xc2e7888f1212 0xf1c2b480bd01a2)) (q (w 0x2e7c01686cb0dd2 0x25a4121823b050a 0x32aa07dcb9f020a 0x26cc35c470b942a) (w 0x210c2cc87131062 0x1e84385863c8d73 0x1ae44238865106a 0x1c2e5c085f68d73))) (q (q (w 0x18f4389c5991079 0x220c38587570e2a 0x12343068cbb10a6 0x1d5e329864d14fa) (w 0x3ec3ab86450669 0xa0414280d10d96 0x1ae207dc2430456 0x162c07d864f091a)) (q (w 0x1ba414280d10eae 0x1b2c5cf810514ba 0x220411582430502 0x32b43c340fb805a) (w 0x1acc26b8a0d0e92 0x1e4219ac3c719ae 0x335c19a84d71d3a 0xcd61e388950fe2)))) (q (q (q (w 0x1fe40c58cd70491 0x1ae61e388330fe6 0x1ec43c981410d65 0x1ae419a87e7104e) (w 0x6ac6f482e905da 0x3ec44785cb02a6 0x41452e85690006 0x1b2c37487570b16)) (q (w 0x2e7c01680d1017a 0x90c11d8281050a 0xb606888530456 0x4140168e110265) (w 0x2e7c120824301a2 0x3ee2358452805b 0xd22120c1ab03ad 0x3c62121c8331df2))) (q (q (w 0x324c41642818972 0x28146db886e866b 0x16d600185b48ad3 0x37a35cc3030f11) (w 0x84c1ab40df8d0a 0x13241fe8d4c8d97 0x61c1898d5c8dd3 0x88611087f08627)) (q (w 0x2b523abc4770fe1 0x2e0c2ef4789863e 0x10041f247a1878e 0x1f161568f368f53) (w 0x8f431186091759 0xadc26186528c13 0x1f9624b83988c47 0x29120f3c1e71b91))))) (q (q (q (q (w 0x9940ba8f550b06 0x245c0a78eb11216 0x240e380f10092 0x2fb41ab885f1026) (w 0x6a406380cd1986 0x160e33a80210566 0x1f9e409895b0011 0x1fa65f683111669)) (q (w 0x6a406680c70fce 0x5242c186750042 0x1fc459b8cd70cea 0x329a2c1c8430b9a) (w 0x17344214487890e 0x1fb61598b328fcf 0xd5a3f7c9cb0bbd 0x8415985c9154e))) (q (q (w 0x266c41047f3803a 0x2fb45ae8f908feb 0xacc1ab821d042e 0x208601087f99c62) (w 0x327a41ac61f1851 0x221c455866109de 0x193470d860d08ee 0x1ddc1768f910326)) (q (w 0x20845f683571666 0x1fc401082b30fe6 0xd5c0c38b3288ef 0x266c1308b488fe7) (w 0x20861598bed06ae 0x160c3f384771085 0x38943fa8bec88ef 0x211433e884b0fcf)))) (q (q (q (w 0x17243b847f58566 0x1dc615986cb06ae 0x1fd23f3c2b30fcd 0xfea3b8c4770ee2) (w 0x20843b847f594f6 0x1fca3b8c4770fea 0x596157877102ca 0x357470d819306ad)) (q (w 0x596157814f02ca 0x15e23f9ca3d1089 0x245c25c87f31272 0x11dc0b280f70eee) (w 0x11dc56c82af029e 0x59656c847681ef 0x59407b87710fd9 0x356c3c48152855f))) (q (q (w 0x3dc15785798566 0x344c71840f782ca 0x59611e8e6301da 0x220433e80f7110d) (w 0x290444340f788ee 0xaac7588352847b 0x8f611e80208557 0x3de42185c501ed)) (q (w 0x2fb41ab890b1609 0x792157c2b311fe 0x3dc01083fb0622 0xfee0168e3083cb) (w 0x79607b87e903c9 0x3de0f28b2701ed 0x79645981c5168d 0x28c0f28e49150d))))))) (q (q (q (q (q (q (w 0x299a0f2c0071166 0x3344af80090e96 0x54465b447783ca 0x1fb66ba85bf0ee3) (w 0x48a085c10b0f7d 0xb414347f3892a 0x2204573879c850f 0x42a3fac1fd03f6)) (q (w 0xad4143410b800e 0x236c35a416782ce 0x11be2ac840b08de 0x1ad62c58d8f10a5) (w 0x22410c59b1299 0x2dc05d885f97b2 0x87415f834e90cb 0x180e30f8602869f))) (q (q (w 0x28da11fc5c7047d 0x14443bd488f86be 0x1b9e34086e69157 0x231238cc68b0e31) (w 0x1a2455b48b38672 0x236e33f8aac918b 0xfa485c689159d 0x26941d9403f8d0a)) (q (w 0x22b634588ac8767 0x1efa393c67b0e4d 0x6a43b547bf800e 0x77e19981de8ed7) (w 0x1fe22dac14d0b69 0xbdc05547f98fd2 0xbde1e388b68157 0x2c3a024c0491321)))) (q (q (q (w 0x6a457c48b78352 0x256e3468abe92a3 0x16f2494c1cb1251 0x19fc36d45bd8fda) (w 0x1fb63458b408db7 0x16ca309c6830c25 0xccc77845b3820a 0x90e1e3824292bf)) (q (w 0xd5a4b7c3331e25 0x1a2c4e4499183e2 0x1fd60f887f48d17 0x8a21bec64506f9) (w 0x4fc12842298886 0x110e34386ba84a3 0x172400f84871845 0x1a1e20c807307e2))) (q (q (w 0xd2619d83c70691 0x17242c48f991765 0x121a35dc59d02d2 0x18d401f4487803e) (w 0x1a0e34186c4807f 0x1802055c28d0155 0x1a044a846018cf6 0x1b161568ba28d03)) (q (w 0x1a2a377c6890ddd 0x187c1be43338666 0x8a631a822886fb 0x181a128c68d04a1) (w 0x125406f468b9422 0x269608488e492a3 0x2a521e7c3cf1471 0x269e2058b6d0836))))) (q (q (q (q (w 0x3a0a4e4c31f1839 0x8f20e8c1d103a6 0x2d8411e49cb932e 0x2ca11ec9cb11fe) (w 0x2b6401040b38076 0xacc1894021847a 0x221a11ec14f0042 0x386c2ff43138cfa)) (q (w 0x17fe01082b30b3a 0x38940a9823d847a 0xacc18987e906ae 0x841598b150042) (w 0x23fe031879e8627 0x1b12189c3131101 0x272e010814f0b96 0x1c1649787050731))) (q (q (w 0x35c451583d914a1 0xe844ce89430ea2 0x9b457b84b904ca 0xacc1ab81cb02a6) (w 0x5bc599802117da 0x54c155826d1a2a 0x2fb415983570396 0x6a4588416f8042)) (q (w 0x207c42a887904cb 0x123458888768ea3 0x17f435d885301ee 0x1f6c71881930c9a) (w 0x12bc1598357030e 0xc4c010816f0eee 0x18c1b4870490f3 0x1c163c7881b102a)))) (q (q (q (w 0x1d4438281a910f1 0x38c432685fd0d76 0x64c3f8848d095e 0x35143bb81870fb6) (w 0x1fa41ab816f1336 0xc4c01082b301ee 0x1aee6ca802082df 0x1b140a98d5b0499)) (q (w 0x841598bcb047a 0x840b786bb0fd2 0x16062c086528e0b 0x2cca3a8c7e90041) (w 0x8f401082b30fce 0x54a3edc16f0ea2 0x8f43ed8d5b1396 0x5bc01082b30ea2))) (q (q (w 0xc8c2ff81528ea3 0x1d445c68d891a3e 0x84159816f0e0a 0x8f42bc802082df) (w 0x5bc18987570d76 0xa1c0c38908847b 0x8f435d80210566 0x33dc62d81710012)) (q (w 0xa1c0c381e91b96 0xc4435d80210566 0xa1c0f485cf047a 0x3dc1ee86bb047a) (w 0x88211ec0210566 0x2d14326422182de 0xaa43a682630fee 0x8842e5823d0566)))))) (q (q (q (q (q (w 0xaa601083fb1c62 0x644ae81b31719 0x172c154816507f6 0x28400480210442) (w 0x32a0b2c0211c62 0x172c2b3816502da 0x9b45f640cb8442 0x345411e80cb031a)) (q (w 0x59401085cb0566 0x359413240cb8442 0x64c40c886b109e 0x2f43f88b330292) (w 0x3dc078835712d2 0x5bc18980210566 0x24ba07bc0d10196 0x7a4553414995b6))) (q (q (w 0x3dc19541658006 0x72c0b287f90556 0xacc3f48bed06ae 0x32e065823d0042) (w 0x32e06585cb0441 0x8606582af0041 0x1c2a065c75f1085 0x13d43da40f78ea6)) (q (w 0x47c1b984971efa 0x224440c416588f2 0x6ce31085fa82df 0x7a63d682a51045) (w 0x20c2110c29b09b1 0x182a11ec81d1352 0x2b5a132c449048e 0x1fea154ce7b193a)))) (q (q (q (w 0xa5444542ab9656 0x222a157c80b1066 0x74c56b42b38dde 0xa5437341d39cf6) (w 0xcae10382488627 0xfee41e84f51095 0x1fc2224c3690205 0x324427645798b9a)) (q (w 0x326461145fb89d6 0x17fe68784190d0e 0x1012015c02b1709 0x4ec3cc46bb8856) (w 0x10de21b87d3105a 0x1c1641983fd104d 0xf061f083c10aa1 0x8422a8c18b0491))) (q (q (w 0x1c2e091811f07f2 0xb5c16a80370371 0x45e1c481168373 0x2dc23a6c0ff1ad5) (w 0x288a211ce950846 0x1d46292893314e6 0x2bfc6b78a271cad 0x12bc47a804c8eaf)) (q (w 0x2a7401589268fb7 0x1474292814f057e 0x2004403402b8a42 0x18c0ff86a28fcf) (w 0x1fde75186708fd3 0x17ae1ce85eb0b49 0x20c440489f51109 0x20bc60888368ff3))))) (q (q (q (q (w 0x19ba3fdc3c71066 0x34a2400c1cb039e 0x2004403c5210a3a 0x212e6d987f0902b) (w 0x39c07482e91039 0x20542f5855c90f3 0x33ec44145eb829a 0x22460e581cf102b)) (q (w 0x1c743aa89d11011 0x23d64308435060e 0x1f1c11a89e113a1 0x183447a81a90fa2) (w 0x149427782890c96 0x842f588010a26 0x23d644885eb0ca6 0xa241a284d70dc5))) (q (q (w 0x6a42f581f10ca6 0x24be1e3883105e6 0x1f1c21a823514c1 0x144c292892f0fa2) (w 0x17ac325860d1002 0x1a3a497c3c70352 0x1f2c3d38947141a 0x6a4400852503e2)) (q (w 0x194c1448623078e 0x23324aec5eb125e 0x266e0d484ef01d2 0x1ed441581370d1d) (w 0x194c144895d1336 0x23d41e3892f0c46 0x22442f581f10352 0x2002311c8010a26)))) (q (q (q (w 0xb9440e48f5931e 0x89a497c5f70456 0x1d54497422790f2 0x23d421a82270e3a) (w 0x192c30684ef0386 0x89e2f581cb1002 0xba417284350899 0x70c11387c90fa2)) (q (w 0x1834289852509de 0x72c40085eb0c96 0x70e42988910c46 0x2d4c49383930ab9) (w 0x72c0e78cfb0386 0x70e40085130a3a 0x54419183550592 0xd941d542278042))) (q (q (w 0xa402e444d82f6 0x187c5414029843a 0x1f34179882680bb 0x188e1cf80e48bd7) (w 0xb2238ec4c31e1d 0x20aa400c021064a 0x211a43cc7b50526 0x224641d883d14d2)) (q (w 0x20ac433836d0f69 0x1e721b6c3c7109a 0x100450e484d8802 0x24be5c38eb691eb) (w 0x35224aec1fd0bb9 0x5b42e681ef00de 0x290c2ee888080df 0x20c42e783dd0832)))))))) (q (q (q (q (q (q (q (w 0x35220b6c3f3078e 0x26cc0b685c9128e 0x1bc3f88cd70a9a 0x22037c021078e) (w 0x16a40a6806f1212 0x16dc0e48c5b039e 0x155431783190cde 0x544549892f13f2)) (q (w 0x5344848d3880df 0x5b60e4831918b6 0x18b4515891d00dd 0x2e1c18c815102da) (w 0x28ac0e1824082db 0x90618c8b87007a 0x173c0d3802d05c9 0x5b418c81510c5a))) (q (q (w 0xa1409881ee8c5f 0x72417482e50b9e 0xc640b6862f039e 0x18be5138b7a850b) (w 0x2384115860d1121 0x233407382e905ce 0x211c493862f1076 0xc645c38583107a)) (q (w 0x2982423c51309de 0x224621a88cd1686 0x172c277831919aa 0xa143068021078e) (w 0xb2a48ec85300de 0x9fc3f08375173a 0x23344848c8f0012 0x316c17480e710a6)))) (q (q (q (w 0x54448e88e105ca 0xa142778319029a 0x1bc4938021078e 0x2e7431642cb9106) (w 0x240e4817106ea 0x54417487690f7e 0xa142e58319029a 0x251a0b8c06f124e)) (q (w 0x7843168f831456 0x2e1c0a8819d0392 0xdd45ce47698632 0x904329800904fe) (w 0x5443168a2b0b36 0x249c1428319170e 0xa9a0b8c17100de 0x17743cb83f3158a))) (q (q (w 0x16a40e781d511ea 0x1da41728c5b02e2 0x335c2a689b31262 0x238c43187eb03fa) (w 0x5342a086570596 0x211c2e585130632 0xf1c037816d050a 0x18bc493416d8042)) (q (w 0x144c5c3828502da 0x297c690416d80de 0x28ac0e1851d124e 0x1bc0b68bc10b6e) (w 0x30a037c319170e 0x7940e4800919f6 0xc640378def01a6 0x484323406f8042))))) (q (q (q (q (w 0x3a418382f30856 0x30e0d4854b0e3e 0xa943e380210f95 0x9a448141218536) (w 0x2124159887282db 0x3504387830682e3 0x2b1443941c3886a 0x4ec09f87c10f46)) (q (w 0x286c00841cf826e 0x21cc0a387a283ab 0x90609087a683cb 0x25aa13fc5ef1735) (w 0x3a62142ce7b0e6a 0x3cd432742a78a4e 0xb2e2dd8d9a8567 0x1e9c3db813f0f5d))) (q (q (w 0xb2c0a281ea86eb 0x149e09b87d28597 0xb2e1ba82cb105a 0x74c73d8ca90651) (w 0x12542be437596b6 0x1c3e61a855a8c5f 0x28c239ac70907cd 0x74c14244c18982)) (q (w 0x1ce40b1827a850b 0x153439e85750aca 0x3c8a2bac52b0dae 0xc2c62247698616) (w 0x191c0d086ae8fc3 0x25ac5158edc8fd7 0x2742423c61f12c2 0x6455048e38c1e)))) (q (q (q (w 0x240e010883091eb 0x1f52046c3050119 0x1a3a182c87f0606 0x3dc29e491d83e2) (w 0x62e0c5868e81ef 0x22da497c7150809 0x1b943cc4961840e 0xd1c0f88f1692d7)) (q (w 0x2a4c194498f8696 0x1c8c57943298cda 0x266e7a283c68e47 0xcbc2e985d70d01) (w 0x1d603a87f08d03 0x19424cec1fd0d1d 0x7f419d8cd70c76 0x194667a8ab48c77))) (q (q (w 0x197e1a285d50cbd 0x23ee46488fb1215 0x1c9e12087270f4d 0x15a2345cbfb0d15) (w 0x20c24d4c3f31586 0x15724e5c79d040e 0x159c15949e1895e 0x27d67b5884293df)) (q (w 0x122a2dac0690b69 0x6ce25483610366 0x174a506c02103cd 0x186233fc67f09ea) (w 0x18660d48beb0eba 0x1d4413980571abd 0x14942ad8aff1a22 0x33c72789cc84e7)))))) (q (q (q (q (q (w 0x2dc56f84748ea3 0x15645458a2a88eb 0x2856746880c939b 0x2bba50bc2670249) (w 0x130c70640ff81fe 0x288e1768b18943b 0x78c0d087eb0956 0x289629586c903c2)) (q (w 0xbb414487eb04f5 0x7c4515c35506ae 0x289629586d7144a 0x28ae29586d71455) (w 0x28de6b08a310f05 0x39d42888e911461 0x13c41fc86fa947b 0x22843bf847f0afa))) (q (q (w 0x45a450c54b11f2 0x1b6c4fb8a7f0d5a 0x231a08bc5070a96 0x3c44b443c5878a) (w 0x231e14d827a8d5b 0xe62520c3fd13ed 0x13441f04a438936 0x291628984ea89a3)) (q (w 0x4ca2f3c49b0bcd 0xbec30a40b38166 0x1f8e2b387e2948f 0x201e14288071315) (w 0x29fa533ce291461 0x29a63d783c7081e 0x18e617a86390dcd 0x10a2533ca670021)))) (q (q (q (w 0x1d061e887410efa 0x84403861f13dd 0x1b042698a608efb 0x134e30782350c2a) (w 0x124c2a483ab07c1 0x1c241b48b11076e 0xf921f0c54b0e2a 0xd44548806706d6)) (q (w 0x124c2a4848f0a8a 0x14fc03383e086a3 0x19e2a587090a92 0xeaa1b5c4d106f1) (w 0x1adc04b83e702be 0xfe41fa854712c6 0x1c7c47c873d06d6 0x10d466b84510a9a))) (q (q (w 0x101204bc369085a 0x1c2438a871f06a2 0xb720afc68d0a96 0x3ae346815f01d6) (w 0x8d464181db05a9 0x76e637888282bf 0xd521a8cbd9139d 0x3d640a9436b8622)) (q (w 0xdac10a820f0412 0x854682436b8622 0xc441aa820f02a6 0x83c0d38770841f) (w 0x1dc20d3c02106d6 0x5441888021101a 0xd5449482c8841f 0x544188802106a6))))) (q (q (q (q (w 0xb9405d88d686d7 0xc44675880d06d6 0x340a107c20f02a2 0x304c10783110c3e) (w 0x26fc6ff877286d7 0x69c18880210c56 0x83c681836b041e 0x65a1b5cc130622)) (q (w 0x8440441978042 0xf9e342811e87c3 0x10d43da849b10cd 0x274a1dbc399076e) (w 0xd541648cb516ea 0xc44010836b06a6 0x24ac1a9436b834e 0x83e188820f06d6))) (q (q (w 0x3a521b5c6891335 0x25d2268c51f14be 0x13443eb80e905f6 0x170c43b815d1cea) (w 0x3d0c11a8a3d10c2 0x8440486350e52 0x22041b5886d078e 0x240425685d88a3f)) (q (w 0x240428989a68a7f 0x235413d45478b8a 0x170c43b815d06d2 0x14fc421848d10a6) (w 0x19d414d85c51202 0x21b41e380211012 0x249c25d461f86d6 0x1eec25dcd611202)))) (q (q (q (w 0x221433d88870c3e 0xdac436881d0a3e 0x83c1e3451f9102 0x19ec4b688848c3f) (w 0x220428f861f110e 0x12bc54d451f878e 0x9f230fce331976 0x1b0c34d82350cea)) (q (w 0x187c43b8e3b02ba 0x1e7470d80631106 0x54c10e81870326 0xd5c58a8353063e) (w 0x210c01088091322 0x221c2e88ad9038e 0xf1c1b5886d0cfa 0x3e7c2a987f68c3f))) (q (q (w 0xc8c725822706aa 0x76430f82c11636 0x306c1e3820f103a 0x19f444385d115b2) (w 0x89e1b5886d0a3e 0x2b142ac802b1665 0x221c11382c30986 0x147c2e8867d15b2)) (q (w 0x7641e3836b10da 0x323400c807e8057 0x132113c0210266 0x171400842c18b86) (w 0xd541e3436b896a 0x147e28984e8896b 0x220a2a9c60b1105 0x277416a460b906a))))))) (q (q (q (q (q (q (w 0x25e44a28e1a8c3f 0x3aec4e6462b9106 0x189c62446759836 0x298c08781328cf7) (w 0x87e10f8c468cfb 0x2b5a342c8e91105 0x85456c46898022 0xf1c01587f1096a)) (q (w 0x12bc6a08852842b 0xaec60a44b5891a 0xac4a587f08d1b 0x1fc43708e8f078e) (w 0x8561e382150056 0xc8c01589590fe1 0x1ade1e38215063e 0x8561e38be70429))) (q (q (w 0xf1c10a86b719fd 0x1fc42e38ad8842b 0x221210ac2150056 0x8543b343c78536) (w 0xae01587f10b8e 0x8560ac816113b9 0x220a35bc4010fd1 0xac56446c397fa)) (q (w 0x152e015854a8e53 0x220239ec02b0fdd 0x2ca41f147679b7a 0x8d414581b88fd3) (w 0xac25541b98302 0x8d40ee8aba8957 0xb6e015833905b6 0xce612e80631c31)))) (q (q (q (w 0xb6a3f7c8ff1089 0xb6e02f813301ce 0x194a3fbc2bb1a01 0x27f423f480d9756) (w 0x20d601584a50442 0x220a222c4451105 0x181444146278c4e 0x181e30388828c0b)) (q (w 0x220a46ac8d71105 0xac1a545fd8bfa 0xd1601583448697 0x114a125c5ef0495) (w 0xac08f44538bde 0x48e0158122823f 0x1902312c6251105 0xac32146418056))) (q (q (w 0x18fe015863e8c87 0x220a21fc43f1105 0x17bc22a44418882 0x112e225888288ab) (w 0x198a2eec02b0bb9 0xac1b946638056 0xde6015837886e7 0x220a330c02b0cc1)) (q (w 0x91c44146218c42 0x9161228882848f 0x177a1a3c02b068d 0xac47b45df8056) (w 0x23a650d888291af 0x27e247bc5ef1405 0xac52a48ff8bde 0x25162f78a2c9253))))) (q (q (q (q (w 0x220a23fc02b08fd 0xac266495995ae 0x258e5758882899b 0x220a447c88f1105) (w 0x17bc4ff496d9626 0x135e01584d692eb 0x14aa26cc02b09b1 0xac298452b8056)) (q (w 0x14f6015853c8a63 0x220a2a6c02b0a99 0x2964441499b93ae 0x274e5728882934f) (w 0x220a2a7c02b0a9d 0x2ee444149d797ee 0x27be2f78b6a93bb 0x2de21cdc5ef0735))) (q (q (w 0x2f0c44149f98bde 0x27fe57e888293fb 0x29da501c02b16e5 0xac4904a1b8bde) (w 0x28b661e88829243 0x220a52ac02b186d 0x31cc44140f981f2 0x29de638888294b3)) (q (w 0x220a2bec02b0af9 0x17bc0d64a7998b2 0x29ee0158c76835b 0x161253ec5ef1731) (w 0x17bc0c645858056 0x2a0e0158cac831b 0x220a46ec8dd1105 0x295c441497992f2)))) (q (q (q (w 0x2a1e2f78ce494af 0x174a4d8c9b11105 0x17bc5e045d38056 0x18b62f7862c9523) (w 0x28ca54ac5ef180d 0x17bc7054a338056 0x2a9e70d88829537 0x220a556cc6d1105)) (q (w 0xac3234ab59c26 0x2ade69888828c8f 0x220a55dce291105 0x17bc6154abf9c2e) (w 0xe5e1cb88829593 0x922567c5ef1cd9 0x39ec44142498056 0x2b665ad888295af))) (q (q (w 0x220a568cad11105 0xac7574adb9cba 0x19e6015867895bb 0x1a7a4ddc02b1375) (w 0xac32e469f8056 0xefe01583be8cbb 0x80a357c02b0d5d 0xac4be42038056)) (q (w 0x1b0601586c092fb 0x932114c5ef0451 0x17bc6c8424d8bde 0x1b1e01586c695c7) (w 0x1b3a2d1c5a31105 0xac23146cf8056 0x8c6015823088c7 0x1b922edc5ef0bb5)))))) (q (q (q (w 0x17bc31e46e58056 0x2e601580b88c7b 0x220a428c8511105 0xac06b489b9136) (w 0x16ce2f785b281af 0x220a052c0a51105 0xac57440118022 0x2a7e54f888295cb)) (q (w 0x220a069c0d31105 0xac16e4395872a 0x220c015891a85bb 0x14be29788829237) (w 0x23324a0c5ef1281 0x17bc65d48cd8056 0x4362f7810c95cf 0x24da574c5ef16fd))) (q (w 0x17bc4df49378bde 0x1a3e015868e937f 0x220a575cee71105 0x262c44146038c06) (w 0x1317 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1824007880823758854),(6,50180425800181940729301195231133532202),(8,995415378846400626),(10,109962371203209),(13,833264349032538255),(16,1581239),(18,5030634340138847922045896944132233),(20,524949448326762068645235622033),(21,129),(22,136901748514995),(26,100957481194278136622710854),(31,1035928528602734689),(36,8929138465216331677835),(38,69521536658088626178605256),(46,1139547611231617193),(51,21269737260935704056186887398274490401),(55,1139534413333717165),(58,9597706286),(62,13892968602),(67,65591937160266257146192015),(70,62870562857093628412641416),(75,3724485806282146606312108842524185420504621089),(77,66498742345067553988214924),(82,124255217016946),(83,121510397894811),(85,126034796605192810220724249),(89,56826155056903920744022155),(90,995394484165582994),(92,9150666050926625734753),(97,601707168124283904216850194461),(98,8855473083357954695207),(101,100953792421997822817730574),(105,846779546564911218),(107,1117019163707097185),(111,36574286124867380446691360),(117,132044846333190350641359586643360394633249),(118,1121529913448865973),(123,65891180057960944199254066),(124,990912325082046578),(125,1103514964244193426),(126,8117553796212875042955),(127,986394433817034909),(129,1540279456911474758),(133,9335038892432046801043),(134,8080637770274096636019),(139,21270183473939125378862925483224571930),(140,1116992773347090489),(143,1585320401054597152),(144,702628066148712473),(145,1585320401323098144),(148,66498447057536491931697290),(164,316946806011882599434980302862),(165,222104838832168),(175,6369444173129812637842476311650351),(177,1842038771873669164),(178,7140032168157253376597763792961568),(179,1121499123834757255),(181,8265069192108703334433),(182,139102986379445),(183,8265006138415116664865),(184,614090803299794646622169186336),(185,139100771729565),(187,55919534564749182701256838),(188,1035927981531652239),(189,1558296054712582170),(190,4464548965584940433470),(193,36271648864101102483046444),(196,623984649108152517628323569711),(197,594263812443374558039622746144),(198,623997044287575753677314777203),(203,74962256122560483270262928),(204,105563586043937),(208,2176963526717933445159),(211,139101174456495),(212,516155),(214,6899902034917157068915),(215,1139543211641249949),(217,75264598429080214484648136),(220,6368961361402918594352950725189678),(222,1116992769656299574),(223,7464233779847732961745848897241160),(225,34760011924706101771591709),(227,139104932864207),(231,9335169459979681013789),(232,72845455328593169156866193),(233,1139547611231649965),(234,8966113033551817031834),(237,1017933926738837618),(239,11142342363015744405542),(242,9150593946049359388705),(243,1491007),(244,9150422813657874776121),(245,8043645193034236928064),(252,1892398),(257,11806208971389213605905),(261,98967926202513),(263,16980123835),(264,1837537373954220104),(266,31132016818603418980769802),(271,132504104542361),(272,38690090862199910749888537),(274,7084382987553988771984),(275,64685132277231425112178832),(276,623994323835055808988771237944),(279,93696215650149293718151206),(280,594273484292761436827306098750),(284,12765849513881301041211),(286,1135012671697158205),(287,133606837543093),(288,702645112874147868),(289,6490995067490967796546843202420768),(290,100617327632498),(291,102816350888050),(292,292768064666468384),(293,819754100241612915),(294,569508639911113083534869594227),(296,4169401059854355226653),(299,8855419053355559501905),(300,940931148534558564588705980448),(302,8486322008206566809616),(306,1094498968694907027),(309,8117522241875204046988),(313,9335133488915277914257),(319,9298280541962477576307),(320,1139547610023633080),(321,8855473062466562695215),(322,1139547611231650008),(323,1121499123901980838),(332,11437526291494759424041),(336,106114617548957),(339,1139544310683238557),(340,9335174031209676570792),(341,9150449853955188408377),(343,9150666030035837517881),(344,9150593952648576835612),(345,75264635376617605148655798),(350,9187577554574280925337),(352,72846082662028856409047240),(356,9150454358654328406168),(357,554663031141271729859956555809),(361,106114617516185),(362,1414163272303001642),(363,1414163272303001626),(364,1414190210337841178),(365,517946396431998991),(366,414381199000584218),(379,74961887183172657987985472),(383,1842040971433844776),(386,9298194926832661831741),(387,12765561280206010277917),(388,37478951172067865624117276),(393,96718677800160054364004384),(404,76473561092630749182853276),(405,38689795484596856615600145),(406,76169411027718040785748122),(407,562985691509030944),(408,544971292731113504),(409,34155991687204313848209440),(410,8265006121920630620221),(411,911161652310523858267926855728),(412,69520835506133846053937167),(418,11806208975238779568176),(419,11806208975238779568160),(420,11806208975238779502624),(421,11806208975238511067168),(423,869298093518168209),(424,14698602641),(428,216059672625224),(437,8966203108843570520262),(438,931005870987166365753912754266),(441,1585320401323032608),(442,626472924476808984062875590812),(443,1040450275608510671),(444,1585320401323098192),(445,614090803336724210853124178064),(446,5132066197918740406717715165331656),(458,69823546729544850863652978),(459,1049459124130619506),(460,188022394642502),(461,1135044009322422387),(466,128103306305670),(469,27506272503543844001349638),(470,3099404326940615180298),(471,11745312913),(473,120960977617035),(474,702645114417717281),(475,103372308143979643743690822),(479,3579078220201102409754),(480,826972057088732343383112613958),(482,4575283467173063131176),(483,136343267500057),(485,6862891440529069260833),(486,119857236893723),(487,9335151511563413455051),(495,136904768684089),(496,1581110),(497,1504246261309063182),(498,1504246261309030414),(499,12987052816778656350240),(507,13577366650333038239821),(509,9298140911124588765262),(514,188022394642514),(517,139103322202320),(519,1116998272919207993),(523,963870386017124486),(528,623996740321928747607938793624),(529,136904298438801),(536,34759974995184208725999622),(537,37783396502006285545832488),(539,1008911880117420065),(541,8486466157489234174016),(543,118211795902578),(544,120410819158130),(545,626464155262989642046774902816),(546,120410953375858),(547,136349642858551),(548,12618036865563303231567),(549,120410684416114),(550,7017941531336978980200174116356102),(552,28724166703),(553,981901281160478835),(554,981902380672106611),(560,12953542813),(561,14020088505352482938909),(567,9335156016261747146971),(570,12550611089),(571,16308986039),(574,4611978786491248934941),(575,436899747295903776),(576,12987016787981636993041),(577,4612231017210124419128),(579,15436816583),(584,1824024375511933004),(588,27112915043),(596,136903762043084),(597,34088619008050),(598,1139534415615697111),(602,12618694466434170249307),(605,139104395993241),(606,91282385720947998554710030),(608,1013431426891325585),(611,1117015867454570701),(612,8855446079355061403737),(614,544969643463688217),(616,1121528813467705501),(617,2596457950851484363675113655590967),(619,3383358),(620,544999332492329016),(621,309521584107542002496432513086),(624,100059920670745),(644,1085497266528452713),(645,117657945710681),(646,37480131907821365445066780),(655,1139534415481421978),(659,8264843959344669401113),(661,3539006),(663,6899865994574192230514),(664,3440702),(666,4612208489316584243260),(667,100949106403997718168330257),(668,136902151102633),(669,100953792403915795887415310),(670,3407934),(671,139104395993303),(673,12282208401),(675,139104395993307),(677,3506238),(678,3473470),(679,940939013525403965817992208413),(680,594263812443374558039622778912),(681,124258908258418),(683,8302016736649281101962),(692,1080987069696835665),(694,8117553800061904306330),(697,13208413754460270772294),(698,2596448045215144121980886989504550),(700,1695790),(702,436897547735777312),(703,139103321989277),(704,1121523315305283751),(705,639039),(706,3394610777814538248221),(707,1121528812863496361),(712,12282175574),(716,103371644061172647422779471),(721,5132066192176010650078611258933362),(728,8486466127797655748697),(729,66195625441946407068024947),(730,792728652374745227),(732,8892375591353576726673),(733,3579082729848245305369),(734,8929305125891811532982),(736,436884901674221593),(745,436899746759032864),(748,132506252443863),(749,6863017558368448749683),(750,1657386792527724592),(751,1657386792259289136),(754,9298086840439994327101),(755,7084094707692833464345),(756,15906513073),(757,7600923335263932358715),(761,4464634545523806371902),(765,8929210537655118545042),(766,134705409581170),(767,9298172442926432616593),(768,4612231017211466842174),(769,1139547610090717298),(770,134155586650226),(771,134154512908402),(772,9187573047676252905653),(773,9335174029558261620850),(776,1085491220087234717),(777,4464621029225822404656),(778,4612231017210392854588),(780,21270183530899178409064774434367635505),(782,7504798598752878630140239046606888),(783,6368825186185023938097789209231366),(784,136905641074802),(785,7969934802677914607764),(786,139104664330354),(787,139104664068210),(789,1139547607271882866),(790,9335169523759611019379),(791,38690090776630969282052128),(792,13893066891),(795,124526480408516941180502096),(796,63144820787416098778774548763889852448),(797,316949224232501746713751838752),(798,103371644007129452095668311),(799,1693419988130267192),(800,1693419988130136120),(801,1693419987324829752),(803,32989308665882),(808,76171477315281166639186055),(814,940872213068901044927098134600),(815,517282369436115810439498920811275429052472),(816,1711436585662906428),(817,1711436585126035516),(818,626472924403049029917168238768),(825,4612194960923368480800),(826,139104932864145),(827,1121528812863414441),(828,279249568330498086),(829,1139544312495218869),(830,981886983818297482),(831,4612122917624391122976),(832,2596457948432968646164450791350304),(833,4464621029226359275576),(834,1139547609016713330),(835,123708951314577),(836,76473745663678469111472334),(837,614091709883496945490031198354),(838,1139547609419489461),(839,292768064398032928),(840,12282052742),(841,216057524879400),(842,220457719136328),(843,213308745809960),(844,224853617901608),(845,3449143),(846,3023169),(847,463901001410535438),(848,3547451),(849,255041945181199821217651351566),(852,2892057),(853,3514649),(854,11745337483),(855,32989308600346),(856,4464621008333423632416),(857,508942496047685664),(858,108207458002074610195423279),(859,34155954825249060334985233),(860,5756032738067560767504),(861,188030649040983),(862,3186987),(863,8265069192107898028065),(864,517946946456313882),(865,842266599142613106),(866,76473745650164369345388712),(867,7140032177226632345236223594078240),(868,3547439),(869,106115221545105),(870,27112816739),(871,544992735422562360),(873,123154966519841),(875,3547447),(876,123153423212631),(877,4612122915973915475997),(878,3416379),(879,13872496542762679066649),(880,1121502422705234089),(882,292764765259038737),(883,11806479192865622130720),(884,594278926599015239825683587153),(886,3547457),(887,4169401058206027333664),(888,3099395317538511470598),(889,3285347),(890,222656742391880),(891,139101174177937),(892,85772108046369),(893,224306009833544),(895,626472924403049032116258603184),(897,3383631),(898,8855365002463449587776),(899,3481935),(900,3514703),(901,1010265462251925877840346210336),(902,3383639),(903,123709018407069),(904,105563586494497),(905,846820508149536170097108516951),(906,3514711),(908,11806425149670160719904),(909,284754017687187866719888007194),(910,9187564043226247004313),(911,3514715),(912,126457662332999),(913,37222724694003172127513661666775793689),(915,930978063257944152151251673116),(916,96718234826099057001693231),(917,120410415972486),(918,279807093454708262015361998880),(919,1139543211977154769),(921,4612122917624927993888),(922,1932087675817869326),(923,950361788171845811),(925,3449191),(926,508963937866727472),(928,5050919226832131266740565703245968),(929,132504104698001),(930,4132561611054912176172),(931,11585118278274758623261),(933,11476877451),(934,123709756498077),(935,9335174031211086225629),(936,14429692049),(937,3416435),(938,3449203),(939,123709487816849),(940,14757935755252007075892),(943,100953792421997814362005518),(945,123709018439833),(946,932356183070220359),(947,136355549855849),(948,1094480824873951386),(949,96718788228419618752167965),(950,963870386017157263),(952,9335142475223409205418),(953,846779546229653676),(954,8043483061248158343201),(955,136903694753961),(956,1121530462734590009),(957,120960977576075),(958,76473745663672421663121594),(959,1837521980254421017),(960,106114617417881),(961,132506252443801),(962,986401580642582675),(964,1139547611030102197),(965,569517100915863111478911942672),(976,13577668391508072071215),(980,12322933991431280402446),(981,1116998270905163831),(991,9334894775044343546003),(994,9187573055923462529205),(999,1008892088639684641),(1005,75264524637605818315497672),(1008,1094480824873951402),(1009,1094501168121028786),(1010,1540284404713701401),(1011,7626800098753644282063944331755574),(1012,6774550139004043850762386988482574),(1013,38687840102699596475850778),(1014,279805883901577742343670726688),(1015,8855364976076176875535),(1017,106390195037559124419862560),(1018,8707908154457053339695),(1019,136902151200949),(1020,792356585627828932753825857568),(1021,911198831170329078187952701488),(1022,123158188458017),(1024,9335169500119573962904),(1027,9335174031210415136984),(1030,108208048306936699987476518),(1034,1139547610761625714),(1040,9335174025712856965339),(1050,626454483856473255760286187545),(1059,76473745663670222505738424),(1061,828762946549137454),(1062,79172421165135),(1064,1017931725567844466),(1067,136902151151773),(1069,1121502422168338577),(1071,120406322323590),(1074,14698094737),(1080,9150666047630171045977),(1084,8043645190834743615543),(1085,869293695672983697),(1092,14698381499),(1095,1139542662221308018),(1096,3813556033751113162182670510907454),(1098,864786795631353905),(1099,12322934001327489499206),(1100,14832836817),(1101,1017933924591100018),(1102,9187564034978970435768),(1103,9150666047626010296409),(1104,1010197761262176193751890001945),(1105,3449209),(1106,3383599),(1107,8892199922378457858188),(1108,13577312604388730871887),(1109,123709756645515),(1110,96718677764131256539545629),(1111,100615851221126),(1112,103371201321342812893675584),(1113,11142297321521979711530),(1114,7084198304778652606528),(1115,292766414593564689),(1116,9150566911255912357917),(1117,8154397743114857177230),(1118,111610229284998),(1119,119311240405195),(1120,72544293802866782663671952),(1121,116562259992721),(1122,12987016787981905428497),(1123,11437526295343385591833),(1124,11806425149669892284448),(1125,8855419025868775497821),(1126,4243165518152533000218),(1127,9150287688076867641403),(1128,8855301932278463569979),(1129,62871669594184056575180936),(1130,842271545871089778),(1131,11806208974139200765984),(1132,93700237067378960164601903),(1133,12987070831177367224352),(1134,9298276030114432434290),(1135,1008911879848984609),(1136,139104596893867),(1137,916113412467674390415538610231),(1138,123709823869082),(1139,1918668573440794230794),(1140,986406529451376754),(1141,1139544311488717007),(1142,123709018415257),(1143,842267148361449518),(1144,6936818045462168944774),(1145,9334894772295564476554),(1146,14698127495),(1147,1103499570611110003),(1148,3514721),(1149,279803768576604373966018437152),(1150,37783396483989687744757812),(1151,1117027412326383731),(1152,139104395993304),(1153,1499200),(1154,936852637952909448),(1155,139104395731097),(1156,1139513522344231051),(1157,12987016787981637378080),(1158,12765664863547799822362),(1159,9187564039927108395208),(1160,120408805351558),(1161,86322065850502),(1162,10537361542),(1163,9298028310144627409052),(1164,29319735037954830299922472),(1165,563012631691485213),(1166,6530723898583773806624),(1167,139103322177743),(1168,3383355),(1169,123709823811787),(1170,139103322103961),(1171,139103322218696),(1172,3579064714900986708000),(1173,106115288629401),(1174,12617998493),(1175,235851150450770),(1176,3481903),(1177,139103322177693),(1178,113809252540550),(1179,626465670036393533157133615219),(1180,123709286916303),(1181,123709823770777),(1182,120406926311558),(1183,14698111110),(1184,9335169526510873321587),(1185,123709823811729),(1186,9298280537014675341427),(1187,139103322177681),(1188,3449175),(1189,139101174358189),(1190,139103053766856),(1191,9150593984536427307062),(1192,36574286124867380379582496),(1193,3416445),(1194,1121515067424571569),(1195,9150593972441799458873),(1196,1139547610761887858),(1197,279807093454649707523289243680),(1198,111225898279994890608189487),(1199,6490985146439458115534816635379744),(1200,508942495980429329),(1201,1139540463198052466),(1202,1139516820677845160),(1203,12550627462),(1204,11745312907),(1205,554640663652155353976856240160),(1206,9187491979034468393074),(1207,6490995067489639504846907622416416),(1208,986403780940742794),(1209,8486511180284925698087),(1210,9335169523761758765171),(1211,986402131471908998),(1212,1139547610090455154),(1213,842273747645841542),(1214,19647258394225192422604814),(1215,2892111),(1216,1139543211977187537),(1217,3416411),(1218,1139547611030315221),(1219,9335174030110500782264),(1220,16980074653),(1221,1139547610493419634),(1222,75264635367604908268863694),(1223,53173906908441734816112367946806263840),(1224,12953518129),(1225,12618090917005437362255),(1226,132504104575133),(1227,139104395731117),(1228,14698340497),(1229,124259646742642),(1230,38689795484596856347287584),(1231,8154433764214355206280),(1232,6490925728341436618938218147414048),(1233,2596428236360241211622221278478368),(1234,123709823869115),(1235,124259109585010),(1236,75264487699076176057335889),(1237,4722659247634904195089),(1238,8486340029205837258813),(1239,138548934615101),(1240,1099002568590942322),(1241,3481969),(1242,1094498419274899601),(1243,1135030266030686301),(1244,1116994424628682904),(1245,11806208971939372072977),(1246,1974350),(1247,6936818044912748806259),(1248,1013431426354913487),(1249,3039543),(1250,13892731023),(1251,9298010295746184970396),(1252,1139544311153041589),(1253,105562780868657),(1254,136904298954897),(1255,1761418),(1256,111829918476942290041921591),(1257,1139540462795399282),(1258,14429937839),(1259,1121520566459342962),(1260,842270998531358858),(1261,869296994879168658),(1262,9335174018015335997554),(1263,108202661326189092844003375),(1264,136904298914000),(1265,105561236906039),(1266,136352327213111),(1267,1499274),(1268,13651153631026661179442),(1269,83567246254135),(1270,53198934853679317580349574),(1271,8117553798412569755763),(1272,164380478373928),(1273,7600743172038122463310),(1274,113259361722383),(1275,4612122911575868964893),(1276,981902930294153331),(1277,14429601930),(1278,76473745654661923538010226),(1279,9003029041347177382002),(1280,11585073225236054728730),(1281,34760417753075723381891134),(1282,1080977169931051089),(1283,12550791307),(1284,123709756735695),(1285,11745247375),(1286,1581119),(1287,1139544860908855483),(1288,136355885326525),(1289,9150512907648506642489),(1290,136902151209131),(1291,6936809037162194616460),(1292,15101264077),(1293,9335169523761758806131),(1294,1121520015226773657),(1295,11476779147),(1296,9150598488137800417432),(1297,12952510521),(1298,477883543078046462002375901198),(1299,123709622509772),(1300,1117016417008984216),(1301,477898052622865568280575598618),(1302,124259378307186),(1303,12617998490),(1304,123709890977992),(1305,13872496542762007986201),(1306,1139544862251253969),(1307,132506252435609),(1308,1139544862251253964),(1309,136903694032953),(1310,136905372737755),(1311,9187577558973267247304),(1312,37783101264010418793480221),(1313,1540297598853234713),(1314,1139534415481356442),(1315,37783396492987538264776733),(1316,1013428677844287695),(1317,235851083300934),(1318,1499222),(1319,1080970025589129360),(1320,62871522186868501603516555),(1321,1859759),(1322,11806208973589042167833),(1323,134152365400178),(1324,68312389450507019835555954),(1325,123709555384531),(1326,10335953035),(1327,132506252378321),(1328,4722888963653842223154),(1329,1204366),(1330,123709555286161),(1331,8966131051249465434318),(1332,614076294640189542612875870232),(1333,869297544030929050),(1334,12953518253),(1335,1974499),(1336,9335151509361906786461),(1337,15101296841),(1338,139104060407869),(1339,1017933926738862194),(1340,1121520564580032626),(1341,11806208973588706598929),(1342,9298280537015010918515),(1343,4722659250934311747616),(1344,12550856859),(1345,13577312602188029493265),(1346,120410617782426),(1347,9297807598024261525520),(1348,123159732289569),(1349,123709823754385),(1350,12550643847),(1351,4868323061667661309640852731199628),(1352,9335169526508390031475),(1353,139104597278893),(1354,76473708756653131980701811),(1355,96718677547956825762299933),(1356,120409141239986),(1357,9298280536463375671411),(1358,123709622419609),(1359,1017928976990388338),(1360,14698127502),(1361,12987052816778052313120),(1362,1008927827197239452),(1363,1139547610493157490),(1364,139101174431901),(1365,132506251927705),(1366,8338874179505261527154),(1367,26297235985448724523532298),(1368,66496713050082214058999942),(1369,1089987120515678387),(1370,986406527370879090),(1371,1049459124130234482),(1372,120956816359563),(1373,986406529921523826),(1374,8486475169637500305608),(1375,1098981125093744754),(1376,8043645193034236903457),(1377,1121520017039089872),(1378,139103321661585),(1379,8486331036855090659496),(1380,1135041810835865715),(1381,75264487744112722557165768),(1382,37481017459623294560436276),(1383,9335169517714377220211),(1384,1121520564311597170),(1385,12765583798203610259485),(1386,1139547611030061237),(1387,1139547609687883890),(1388,1139534962821079154),(1389,8338910223695174844530),(1390,931043344219167655751412285492),(1391,9799082127),(1392,1121530461929537689),(1393,1139543209829310579),(1394,792356585258758908656197435424),(1395,1044962120431878259),(1396,66196584758190690435940467),(1397,76473745587107379573063794),(1398,15101239504),(1400,1139544861982859464),(1402,96718234826095207838384153),(1405,14631510227),(1408,95669055742095),(1409,279803768724178326555694850080),(1411,91282754466612317631332366),(1412,1837521980254511180),(1413,981886983818403975),(1414,14429905034),(1416,4722830402015615115326),(1419,7895909108658951888924),(1421,136902151184556),(1422,75264118786712700137881800),(1423,846779545692618803),(1424,138548934844507),(1425,13893034127),(1426,84672194420870),(1430,9150269686871960772624),(1431,106115557032093),(1432,37783101318056363772248104),(1433,8855306451275415355536),(1435,12215238719),(1436,132504104689837),(1437,9335174029560409325768),(1438,9335174027361318961352),(1439,136903694680181),(1443,12617998483),(1445,4169401060405654708286),(1446,139103053611165),(1447,132503232192657),(1448,139101174456477),(1450,1540279456911450119),(1451,139103322112157),(1455,5608458770086332391440),(1457,14161100934),(1458,14698340507),(1459,8929066404872709161106),(1460,542264285573855104046893350944),(1462,132506252443860),(1463,96718677800186443045756969),(1467,1396179110363332663),(1470,1666466566462398514),(1476,132504104665233),(1479,1139544862318362829),(1480,136901546647641),(1481,136905572950073),(1482,136903761952921),(1483,136902151110809),(1490,616564265785070719723181252782),(1491,100949106403997718168084494),(1492,6863017558368784269427),(1499,8892393620597372199057),(1508,13892796561),(1511,9335174029561080512725),(1513,9187564044322335940742),(1514,1540284404713799705),(1516,14698029195),(1518,1121530463204868153),(1519,10268852362),(1521,1121523865061097589),(1522,14020088512500852293692),(1525,1842034374364004401),(1528,121510599155912),(1532,13624262795),(1533,851282596369686674),(1535,123709823770769),(1538,1121523315305160857),(1541,6862873421734660751393),(1543,9150548933144977547322),(1545,139104932995265),(1547,1121520016770400409),(1548,9335174031760506552529),(1549,139104932864208),(1551,1139544312226742453),(1553,123709555335313),(1554,1121520016837714127),(1561,96718677800160054565314592),(1562,123709890822301),(1565,102816485294234),(1567,981904030141407378),(1568,12550643854),(1569,986401578427768970),(1574,106115490029721),(1583,1269903),(1584,1139531116342476954),(1586,15975159617400802197518),(1588,842273747042099354),(1589,12013617286),(1596,14698004619),(1601,11437499272096421175334),(1603,96718677547955175890878481),(1606,117659959230603),(1607,1040432681274458250),(1610,123709555335325),(1615,1121520017039106255),(1618,1859699),(1621,13577312602188029632529),(1623,120409074057386),(1628,995415378779332754),(1632,102815948431406),(1635,9150287705671201398812),(1638,12885418039),(1639,8265123232005697019962),(1640,1013422628717961364),(1642,12886327359),(1643,12885418031),(1644,120409141239978),(1645,1121530463204679852),(1648,5111736710019457214804648511569964),(1651,1080969473349263407),(1657,6936818046562083356826),(1659,98967926169768),(1662,53199082445646305766228104),(1669,14698528915),(1670,1135028616763613340),(1671,1135030815786868892),(1672,123709286916241),(1674,9187577558973266985127),(1675,12987016787981905813536),(1676,13577348635934797389872),(1681,74962293209714411527602344),(1682,1085491220020134100),(1683,132505379938449),(1689,869298094256545960),(1690,869293695874433181),(1692,12282118282),(1694,1117015863091470423),(1695,13624287371),(1696,1540294300586934359),(1699,136904298659993),(1700,1080981022584717456),(1701,1117015867252736089),(1702,7896134288640320413774),(1704,8302021236950171861131),(1705,8597218685024632193230),(1706,123155503587415),(1707,123159664853081),(1712,132506252288153),(1717,123709756252314),(1718,1013430877001801935),(1719,123709488234700),(1721,1013431426891849943),(1723,9150688559029829476539),(1725,12765583798204147130397),(1730,120406858768467),(1735,108202698242195238399959087),(1739,9298194954321929101383),(1740,1974318),(1741,7084252339176946802713),(1743,9298276032309361516649),(1745,10537255051),(1749,936828446616674440),(1750,114358941212808),(1758,136354877808745),(1759,14698274955),(1760,103371422700298190545748056),(1764,1523775),(1767,1139543211641364653),(1769,1013431426757615773),(1773,465521978879489530049099808910),(1774,100615851229329),(1775,842273747646120104),(1781,6899906541816393212043),(1788,12618117945200271351833),(1789,136903225057464),(1796,9298280542513306992820),(1806,136905372475561),(1807,702645114417979425),(1811,9150620988537844391975),(1818,1085495068377850032),(1820,126447528566823),(1822,11807051219837286547504),(1824,1013431426757140633),(1825,106115489980561),(1827,9150688561780017922200),(1829,139101174341777),(1831,10537279627),(1832,86321461862534),(1836,123705595469969),(1840,37782510950181812616658984),(1843,123709555376273),(1844,7896026214897338695823),(1847,136904835883177),(1850,136905372737756),(1852,123709823328401),(1854,11843327642267988451354),(1858,1121520017106231513),(1859,13209463093723271061542),(1860,1013431426891849881),(1865,136904298856652),(1866,136904298856605),(1867,459421591307386920),(1869,132506252443793),(1872,1121530462734917785),(1886,8006823760834809938060),(1889,9150404801458388541468),(1890,9298276025712023183453),(1891,9298276030114096889970),(1894,277331515386208960439967612972),(1897,136343804387383),(1900,869293695404581009),(1902,75264635291046463315312792),(1903,6715299469142836846608),(1906,139104933027954),(1909,9335137985368885264541),(1910,113257281757265),(1911,9150404794861318774800),(1913,7600923328665922953231),(1915,9298140877039728304144),(1919,1837521980522823709),(1920,15089729419808250069021),(1921,85766269542459),(1922,9335174000970690699378),(1923,79169199677487),(1927,1121528813870317752),(1936,1121529912375025817),(1941,1121530463137374361),(1943,111829881506892948957519927),(1944,131956832059439),(1945,138553095626845),(1953,106111194562672),(1961,139101174407321),(1965,106115422855313),(1968,626472924513693461712236642456),(1983,136902151053457),(1985,8043708236831480209423),(1987,7600761203479598972961),(1989,8855139800492855271457),(1990,4868288383326301690489291560960033),(1993,7600927850414807457873),(1995,869298643206906009),(1997,13892821131),(1998,869289297358069913),(2001,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26aa3a7c74f1105 0x17bc02449ab8056 0x26d64da88828093 0x257a3b5c02b0ed5) (w 0xac588495f8056 0x3b6076888295df 0x1fca11fc23f1105 0xac5b447f38056)) (q (w 0x16f62f785bc95e7 0x5923c5c02b0f15 0x11dc44141658056 0x1f163e2888288ef) (w 0x2d9a57bc5ef1c11 0x17bc2374af98bde 0x29860158a6088df 0x25ba0a4c02b0291))) (q (q (w 0x17bc07d496f8056 0x1826304888281f7 0x17ea3b8c5ef0ee1 0x74c44145fb8bde) (w 0x7560ea888283a7 0x220a4e4c9c91105 0xac2a842a98552 0xcae015832a8aa3)) (q (w 0x268a53fc02b14fd 0xac11049a38056 0x17602e88828443 0x220a385c02b0e15) (w 0xac448426584ca 0xac06188829123 0x1fe601587f88187 0x220a48ec02b1239)))) (q (q (q (w 0x211c44142a7854e 0x1da63b48882908f 0x28aa3f0c7e11105 0xac3f54a2b8056) (w 0x1a2e34588828fd7 0x26724b5c02b12d5 0xac0c5499d8056 0x1a0601586808317)) (q (w 0x18ea0d9c1b31105 0xac07b463b8056 0x228601588a081ef 0x220a32fc02b0cbd) (w 0xac4ae4285850a 0x263e015898e92bb 0x2aca512c02b1449 0xacc4414ab38bde))) (q (q (w 0x194632888828567 0x220a475c8eb1105 0xac30c437586ea 0x45e01581168c33) (w 0x18ba2bac02b0ae9 0x1f8c441462f8056 0x201e40388828fc7 0x220a31cc02b0c71)) (q (w 0x17bc3a04a6794ce 0x1d063be88828bdf 0x19a269c02b09a5 0xac04b40678056) (w 0x25e1b588828057 0x220a1b5cc1f1105 0x1a24441467b8cf6 0x1df679088828d13))))) (q (q (q (q (w 0x39e2441ceef0f21 0x6ec45944c18982 0x1bd439f814b0b2e 0x25742ef83c9071e) (w 0xf260fe89b31262 0x21b22cbc8d1103d 0x22e4439473f8ba6 0x22e622289709167)) (q (w 0x2072468c29314fd 0x4643474afd9906 0x1f142b386088233 0x21cc6bd87dc8c13) (w 0x1b160a786c48f8b 0x11fa57fc0cf1ca1 0x1362582c819199e 0x121a587c6070c1a))) (q (q (w 0x4c609888bb0b92 0x2332263c521098d 0x4e436d4b1181d2 0x139423389ee9627) (w 0x1e603c87f089cb 0xf5413549ef8012 0x21c0944b1586c2 0xd7c2538471191a)) (q (w 0x29cc2ad8133162a 0x14c2043c0f50a2a 0x1f1a094cd411292 0x2ac23e3c80b115a) (w 0x2ec0174ab1922a 0xb0c2ae899f073e 0x1df2017ca1d0986 0x8ac303439f8986)))) (q (q (q (w 0x267e07a8d6a8efb 0x35ba50ecd6d0ab1 0x287461a85230826 0x3a546128c948827) (w 0x2c661e9866e943b 0x3c02593c31b16ae 0x1e8c58483490406 0x1b8c24a87dd106e)) (q (w 0x150421b84d708fe 0x21b44f189508407 0x10dc335860d110a 0x16dc10d82190396) (w 0x2546289851b09de 0x1cec1f985090aed 0x13bc1b4853102fa 0x171c3f8815d199a))) (q (q (w 0x21b442188770b6e 0x17142e18885132e 0x1426289885312a2 0x28445568cf719b1) (w 0x26c40ed80a10bda 0x142422283971576 0x544138894d14de 0x5f21cbc5b7029a)) (q (w 0x294274450987e6 0x10ec08140a5955a 0x252442984d9052a 0x1b64081cccd0a62) (w 0x123469246d990a6 0x111444281030db2 0x171453780a50856 0x2a4c306832313a6)))))) (q (q (q (q (q (w 0xe5c33782711b9e 0x3b4c1a340a58b6e 0x40e29586ed1062 0x17b2052c5c30149) (w 0x72c59e859f1832 0x74c77288150a32 0x263a052c5b7014a 0x73432987910512)) (q (w 0xffc2f6821b19ee 0x5340a885d307e6 0x73629586ed0b3e 0x16dc2f683df1239) (w 0x18c34f43978b3e 0x8360f8820d0fe2 0x194c3f882891375 0xe5c69387990b8e))) (q (q (w 0x145c4de81cd105a 0x13bc289894d0b3e 0x333429586ed0b6e 0x24721efc0a515c6) (w 0x17b43db882d0526 0x123444c8b950246 0x25342cf851907be 0x1c942db84ef0a26)) (q (w 0x2945718ccd09ae 0x10962128bb687bf 0x167c212843707bd 0x146c28985b7129a) (w 0x31821efc0a515c6 0x1b042fb80e70856 0x18342cf881d046a 0x2b8c66685310eaa)))) (q (q (q (w 0x16dc33782ed1526 0x145e05283df1b9e 0x17de41887f511ad 0x20443c781fb0491) (w 0x171c21b87f10bee 0x145c2f68d2714be 0x72c314852b0dda 0x6bc6e78a9305da)) (q (w 0x33342db83df0cde 0x20621efc0a515c6 0xaac53f813f0a8e 0x20c228bc8110f92) (w 0x145c11a888511b2 0x171c3f8852b0dae 0xbb45718ccd04e2 0xf7c54883270632))) (q (q (w 0x2dda052c5c3014a 0x218440e89d11386 0xc9c55243df90a6 0xf7e05283de8a2f) (w 0x16dc548851712e9 0x73c3ee451786ba 0x5f443641cf906e 0x348c1f98a9309de)) (q (w 0x29c421b81cf0436 0x333442985b7029a 0xf7c3068901132e 0xf7e05289010a2e) (w 0x2a4228bc3271521 0xd841d085ed0396 0x16dc44c846d098e 0x131e1da883088db))))) (q (q (q (q (w 0xf7c47f846d1525 0xc6431643df82a2 0x16dc1ef846d82a2 0x7960f2883687bf) (w 0x12543cc820d10d5 0x17142e184d90d7e 0x214c10c8ccd03ca 0x8362db866b0c1a)) (q (w 0x794436849509b1 0x214c1068355199a 0x8362db866b0c1a 0x75c727892d0369) (w 0x107c69141b580ae 0x6d210cc52d154a 0x86410d85b70b8e 0x19bc33586250436))) (q (q (w 0x8340a685b7014a 0xe842ae41b587be 0xd82106cd230bda 0x358438842198a42) (w 0x265c0da85250432 0x16dc337866b0c4a 0x297c10641b587be 0x8362db814d12c6)) (q (w 0x74448280271a45 0x181a013c1cb029a 0x19a4234868b0142 0x10dc0138d270c4a) (w 0xc9c19181cb041a 0x9c41ef81b50632 0x4dc41641b58b6e 0x1eec16582b1094a)))) (q (q (q (w 0xc8c19381cf017e 0x2941918ccd0a7e 0x19bc2e280108397 0x72c0e8c5b71522) (w 0x75a0dac0a5036a 0x86c0348051143e 0x21425e40518b6e 0x14ac0be86c90106)) (q (w 0x14c09584ef0b86 0x10dc0f2898901e2 0x171c3f880511106 0x333405d80b70012) (w 0x2940e888530f56 0x9c44cb81b512ae 0x6d44cb87ab0976 0x9c0f5850880a7))) (q (q (w 0x73c4ab8437052a 0xc9c05285b70976 0x6d419187ab199a 0x9c402981cb10a6) (w 0x1f2409f8818804f 0x19c01540539022 0x4fc3ea80eb0057 0xac6bd4067999a)) (q (w 0x2b0403387cb105e 0x15844ef402b999a 0x21743e9886b0186 0x13bc429802b105a) (w 0x14c439d81d30d12 0x14f44c1854d0e0e 0x1b02015cccd02d6 0x1fc4029802b079a))))))) (q (q (q (q (q (q (w 0x2942db85c50b8e 0xc9c2e182ed1826 0x306a015c0270632 0xac033ce751302) (w 0x2dc5ef402b804e 0x10dc3fe80510107 0xae0138c130056 0x6ba028c59f0849)) (q (w 0x1b4c2db8051169a 0x304c41880270056 0x9e0138067004e 0xc9c2db85250cdd) (w 0xe5c0e6882c8057 0x2d344de8c130b6e 0xac6098ccd004e 0x1cfa028c1af09de))) (q (q (w 0x9c02883f309de 0x6bc0158c13199a 0x11fc4a48dc080a3 0x14424684a90a62) (w 0xac0d784ef0a52 0x16dc6098815199a 0xae1938027014a 0xdc404b40518a2e)) (q (w 0x1fcc24688530022 0xa9c4168eeb08fe 0x13bc29284d70e4a 0xc9c2db80510cde) (w 0x14666680a5004e 0x17b41f9837310d9 0xa5431f891d0b16 0x135c451872500a2)))) (q (q (q (w 0x149427780270a62 0xc9c335860d0cde 0x1ad2028cccd0b6e 0x171421288490022) (w 0xac0288884810b 0x1b8c3b5402b932e 0x1a3c101882c80a3 0x1f144334097999a)) (q (w 0x204c1798a7e8187 0x39f2075c8270f9a 0x2074074876b05e6 0x5ae43087d71062) (w 0x167c322837d1aa5 0x67442986790fea 0x26f41ee87711122 0x183431487f102ba))) (q (q (w 0x19bc33585c709de 0x9c440e88610632 0x2944cb8ccd0b6e 0x20420bec9971062) (w 0x11b415582ed14fe 0x21da0d7c5b71522 0x9c13881af02fa 0x21820bec997199a)) (q (w 0x1a841798a0101d2 0x265c0be8ccd0a56 0x1f5c4cb8831014a 0x3a4433417d8056) (w 0x5f62e1817c835f 0xaca0d7c1af0fb9 0x6d6537847f091a 0x72e0e984ef1dca))))) (q (q (q (q (w 0x265c66680270205 0xb340da886c8207 0x40c0e984ef1dca 0x265c666802704e2) (w 0x7c412441b582fa 0x266c2d3852d1c6a 0x29fa0e6cccd154a 0x20c40e68dcf0556)) (q (w 0x53413885c314de 0x33340158027014a 0x7360da817d132e 0x205418c81cb1031) (w 0x16dc13881b5039a 0x5f44cb8ccd004e 0x40c3a781d2836b 0x1e8a081c17d036a))) (q (q (w 0x20dc43e80850dca 0x21666685310e76 0x162c2f6891d1061 0x14c445180850c7e) (w 0x18346668027014a 0x249c2e185c70fe2 0x19bc335847314be 0x16dc08182ed102a)) (q (w 0x1eaa042c99702fa 0x249c52f808511da 0x11cc0be8815132e 0x40c176866f0cd6) (w 0x265c4f240858b6e 0x16dc08182ed102a 0x25c42941b582fa 0x86c0da85c50022)))) (q (q (q (w 0xef41e88d2303e2 0x11cc0428aa50a5a 0x19bc335881509de 0x265c0be810305da) (w 0x16dc05280270056 0x198a013c14d036e 0xd6434982f90b5e 0xe1c007836f0dfa)) (q (w 0x100c1bc400f82fe 0x24ac01180e48057 0x4a411a88168047 0x302c40c40858956) (w 0x840d48b371c86 0x2961448aa8812f 0x2145bb84971031 0x25c29586d7014a))) (q (q (w 0x84192820f1012 0x149428d88530f76 0x273c04bc5250ffa 0xec50b80b2814b) (w 0x2aa405280f11b46 0x29619280970192 0x12aa072c34102bd 0x40e0d48293046a)) (q (w 0x5bc08180d11011 0x2943dd88311312 0x149a04bc525012e 0x366c41640a5828a) (w 0x234a052c7bb014a 0x4a2081c071191a 0x2942ae848d199a 0x1a44f3414590a6)))))) (q (q (q (q (q (w 0x57c6d588d282bf 0xe8c68881451012 0x289c1da80a5128e 0xed44938775128e) (w 0x147428985211062 0x4a20a2c097014a 0x289c0818853166e 0x251c68883a3091a)) (q (w 0x5140108097124e 0x70a0afc5210a3a 0x5f6074871b01b2 0x83c14d8b370109) (w 0x289c433810310a6 0x344433a83a3091a 0x57c3da8927128e 0x5140108809012e))) (q (q (w 0x21629085130a3a 0x1e5c3e881350f69 0x83c0be878e8207 0x4d4010880910a6) (w 0x5f64fc8d6e82bf 0x514277892702be 0x25c28981030a42 0x144c290817c82bf)) (q (w 0x364094417d924e 0x1f240d482350956 0x57c0be8853041e 0x40c0a280211012) (w 0x1eec04b8513010a 0xd4c14484aa810b 0x3660108809063e 0xa44618d271f19)))) (q (q (q (w 0x6a411a80d902a6 0x20241078b170f92 0xd741ad81390042 0x13bc5528bd9139e) (w 0x51404b80851c96 0x2240ca835682bf 0x8d406c8153043a 0x41401e87c90352)) (q (w 0x32400480690266 0x392c0108809019e 0xa241ab417f8272 0x54c5bb821d036b) (w 0x8d438b80d90dae 0x2c5c3e48d410352 0x1f440bf8853041e 0x202409c815f129a))) (q (q (w 0x51404b8e4b0042 0x3663dd808510da 0x57e3db81350fa5 0x25c04280d90f9d) (w 0x25e05b8008810b 0x5fe52c80a103b5 0x14320d4c60d0ef9 0xb4c4b241c3885e)) (q (w 0x4140d641cb9ea6 0x73e178861c839b 0x1e620e8cd4d107d 0x7ec45b41d796be) (w 0x79615286e483b7 0xd1a101cec510e5 0x10d4530420d852a 0x14ac37683448433))))) (q (q (q (q (w 0xd4c13689168437 0xace27e890c8563 0x345a0d2c1bb0349 0x81c2ee42cb89de) (w 0x28c4e242d3881a 0x1ac46183f0863f 0xc9e525854a80d7 0xd06713849512e5)) (q (w 0x9f21a2c7771665 0x1b5c202894f0682 0x152c295822b0e2a 0x28fc3f88567134e) (w 0xf742c185cd0b92 0xfc21a0c35d10a6 0x27042ae43598aae 0x119c52d436f9276))) (q (q (w 0x28c461f43719272 0x354476855d0ab6 0x12142ae437d8146 0x13741ac438786e2) (w 0x248a1acc3f10aaa 0xd6461f846709ba 0xc03d801f07e2 0xdc4051838706fa)) (q (w 0x25dc59183f086b3 0x157461f85c9090e 0xd6406880cd0146 0xd74565435986e2) (w 0x31e40518afb089e 0x1dc06685c90172 0x279c1ac886d01a2 0xdf66ab840486e3)))) (q (q (q (w 0x2d8a1b8c5c506e1 0xec42274387819e 0x138c099439786be 0xe5c03d83bb0743) (w 0xdc405180d5191a 0x30e06188228763 0xe1c1dec07717f1 0x255c4b543878762)) (q (w 0xe5c1de83ba8763 0xe5e0518387017e 0x28c1c380bb12ee 0xfc41f9873e870f) (w 0xd641ee85830912 0x1cfa1dec4ef070e 0xf742c183270eca 0xd6421583bd10a6))) (q (q (w 0x27141c384eb09de 0x41c5b143bd8146 0x1c541be43bd877a 0x10ac1ee85830a96) (w 0xef406780bb10a6 0x17241bf437d86b2 0x28c1be844f06ba 0x26da1dec01f0912)) (q (w 0xf742c185d31b46 0x184a1e6c86d00ee 0x18ac43989571322 0x9ec13e82890456) (w 0x2014435897310de 0xf46298869b0fe2 0x8ac12e89a71185 0x7fc0da84ab04f6)))))))) (q (q (q (q (q (q (q (w 0x14c434d856703e2 0x1cf20dac3dd0b06 0x160c1f981b51b7a 0x29d435941b587ba) (w 0xf7e2ee87fb0b52 0x7f444a8e4f03d5 0x1d243f881b507be 0xfcc2e984ef09ae)) (q (w 0x21c20dac3dd0b06 0x6f40da889f017e 0x174c2be84ef050a 0x2bec1ee858307a2) (w 0x17141f883f3079a 0xef42e685c900ee 0xd641b8837d070e 0x113c2358340836b))) (q (q (w 0x2d8c06785c5037b 0xd64051842b036a 0x6d61be8afb06e2 0x11541ac83cd139d) (w 0xd7c07d85c51472 0xdf40da845308d2 0x24d41f840fb8146 0xe1c1de80fb07e6)) (q (w 0xdf40da8455019e 0x1dc63c40fb8146 0xdfc1ae844e836b 0x7e0518489003e) (w 0xe5c00f831f07e1 0xc9c429401f8b92 0xc7c1f883630912 0xc7e21583dd0b06)))) (q (q (q (w 0x7c18f83ef0741 0xc7e051872a803f 0xc9e20a8acb1185 0xc9c70f815f03ad) (w 0x214c202848d1a96 0xc7c05d80cf0856 0x160c550854b0e2a 0x17142e4835907ba)) (q (w 0x57e07d801f07da 0x48411484691471 0x11ac21f80c3094a 0x1c7c215810f00d6) (w 0x259c1ee85830a96 0x104419387bb0272 0x2fc067886d1c3e 0x17142e483590146))) (q (q (w 0xfb409983eb07d2 0x57c57d80fb003e 0x10ac22a81bc80d7 0x3c44e740c38b8a) (w 0x57c57d80c300d6 0xdc400f83ed0266 0x1fc200fc0a306b2 0x114c008406b83de)) (q (w 0x14ac19c8c648187 0x97c46e40fb8cf2 0x2db2090c35314de 0x57e1af835b186a) (w 0xa120dec7e907c9 0xa1a0f7c48d09de 0xdda00ec2ad003a 0xbd4106431f803e))))) (q (q (q (q (w 0xa145c784a8841b 0x123431c43279dca 0x740b381528673 0x156c5558428803b) (w 0x29cc5628925164e 0x18345c941678a4a 0xd0653084ab0252 0xdca193c011064d)) (q (w 0x3e6c4e7435987ea 0xdc6252847e86bf 0xdde2d18e6f154d 0x335c4ce84ab1015) (w 0x1e7c0a3833086fb 0xdfe44588331016 0xe1e27984f11599 0x1daa1cbca8b144d))) (q (q (w 0x5044dd43a1826e 0x15f427b8256877b 0x83440f43cd88fe 0x2234419880b1116) (w 0x1c641578a7e841b 0xf4666b84d70dc6 0xf764228a131339 0x78c71383311011)) (q (w 0xf7e0fe854d1262 0x22b44118c411d85 0x103c56288930ce6 0x117c1e443e98676) (w 0x255c0b883fd1a2e 0x2024358829107d2 0xf7c02f80631dde 0x23e42a6899d04aa)))) (q (q (q (w 0xf4426b86e30a96 0x9ea0b8c33b07ba 0x5c440580c5055e 0x5c619d85310d36) (w 0x1fc219dca0d19a9 0x2a046e443c993aa 0xf7c4b489e687bf 0x1634321433b8676)) (q (w 0x79e19d81e687bf 0x152a19dc49507cd 0x79c29543e983ce 0xfb624b811e87d7) (w 0x165c53f43ef87fe 0x2342201c1e71066 0xd0c072441183ce 0x232c7c5812281cb))) (q (q (w 0xef614983bc8687 0xd0a20ac2930741 0x231a1a1c86f0992 0x24ea20fc1e702ba) (w 0x156a212cc951c82 0x10a2217cd6f0a42 0x37ec3108d111272 0xb0c750855d1432)) (q (w 0x79c0f1443f8986 0x7860f381e083c7 0xd221a5c1e70695 0x79c13c434983ce) (w 0x9ee0f3827a84f3 0x9da1a3c1e7068d 0x79c13e427783ce 0x113e0f3847c84fb)))))) (q (q (q (q (q (w 0x2a5a229c1e708fd 0x79c241445583ce 0x11a60f3873288bf 0x1332235c1e70955) (w 0x79c26b446d83ce 0x11f60f384d888e7 0x2d2a23fc1e709b5 0x79c298448383ce)) (q (w 0x12260f3853c890f 0x280a255c1e70a99 0x79c12c44c983ce 0x13360f38c3284b3) (w 0x16ea26bc1e70af9 0x79c2e944d983ce 0x13760f385f289b7 0x922271c1e70c29))) (q (q (w 0x79c33c424983ce 0x13ce0f3853489e3 0x8a21dfc1e7077d 0x79c341422983ce) (w 0x14260f386ce89fb 0x8c228bc1e70db5 0x79c3f6423183ce 0x149e0f386ee8a3b)) (q (w 0x110a294c1e70c25 0x79c572444383ce 0xb760f382dc8a57 0x32296c1e71199) (w 0x79c347400d83ce 0x14d60f389a08a63 0x180229ec1e7160d 0x79c577453f83ce)))) (q (q (q (w 0x15360f389f68a97 0x1e2a2abc1e715e5 0x79c0a4456183ce 0x90e0f382428293) (w 0xcaa2a8c1e70aa1 0x79c53f432b83ce 0x160e0f389a28afb 0x1fe2110c1e70441)) (q (w 0x79c515459783ce 0x16be0f3899c8b4f 0x1a020c5c1e70315 0x79c07b45b783ce) (w 0x16ee0f388a081ef 0x197a2e9c1e70e79 0x79c39145f383ce 0x18060f38a248bef))) (q (q (w 0x15d208bc1e7022d 0x79c520457583ce 0x134e0f384d28c27 0x18ba30ac1e714d1) (w 0x79c394462583ce 0x18b60f388348c57 0x3ea08cc1e70231 0x79c07540fb83ce)) (q (w 0x18be0f38a4681d7 0x4a231cc1e71625 0x79c582412983ce 0x19ae0f3867e8cbf) (w 0x2c3a33cc1e71621 0x79c10d467f83ce 0xd060f383408437 0xf321b8c1e706e1))))) (q (q (q (q (w 0x79c10643cd83ce 0xf760f383dc841b 0x8620b8c1e702e1 0x1b5c13d41e783ce) (w 0x1fc4062821987d6 0x6a423540c59016 0x844ed41a988fa 0x1a0e60987888d03)) (q (w 0xb22061c0c31971 0x8420b42c98042 0xdd60108374882f 0x39d2069c5b301a5) (w 0x53401444d189a2 0x108601084208053 0x1f72059c0070165 0x159c0bf42418482))) (q (q (w 0xd1c1038eee8b67 0x1a2e1f586ed0492 0x1e322b6c8990ad9 0x1a3e4058805118a) (w 0x20c440e83131109 0x1bb4189c8871012 0x1ad622284e88d27 0x24ba132c26502fd)) (q (w 0x88423583e90be2 0x17c413c46cf8536 0x1e922f8c2950c82 0xdc16b46d98dce) (w 0xb64331403785aa 0xa6c3d842d985f2 0x120c44546639092 0xa6c5968ec51712)))) (q (q (q (w 0x92236dc2890286 0xfa208bc303022e 0x60a377c3690e6a 0xd2c4858255071e) (w 0x60e37187250692 0x60a1c7c4ef0885 0x60e2ef85dd0382 0x3b1a37ec15503c5)) (q (w 0x32418e8bfb14de 0x88c210471b8042 0xb22391ce1f0447 0x486391871b0242) (w 0x8ac36d815d04ed 0x3b1c7c38cc70faa 0x159c3f88461047e 0x4e409085c313aa))) (q (q (w 0x8440483eb0dae 0x331c4db82308243 0x2bfc50242318a82 0x3bda13bc0c906f2) (w 0x1e8a36dc0c915fe 0x1b6c13b84a50ea2 0x4e40a181210462 0x13b2090c4730e4a)) (q (w 0x3d455088f5117a 0x217a118c0c9088a 0x8c470f8277819e 0x169a090c1210192) (w 0x295c09987f101ce 0x1f24004868100d2 0x183410e83110192 0x272411081530592))))))) (q (q (q (q (q (q (w 0x33c72583510022 0x4e470f8cc70fba 0xd4609080211012 0x5b430382310185) (w 0x200434082a70c4e 0x3245548b51064a 0x16fa090c12106a2 0x19c41ed805b0e86)) (q (w 0x99c1348ab9025e 0x2aa419288011372 0x88202dc021010a 0x1d443d18a87094a) (w 0x50c010880900b6 0x2ddc3e4405b8242 0x1b5c3068085141e 0x117c1f5847d0fbe))) (q (q (w 0x16c66387dd0536 0x8440481390242 0x2160ae827a80b7 0x17241f587d50dae) (w 0x1f7414d85cd0fe2 0x16c01088090272 0x9f202dc05b06be 0x288c2354121846a)) (q (w 0x3b62118c2350d82 0x16c133cf7f10ae 0x50c3ce81390fae 0x9a636b827c80b7) (w 0x200202dc05b0f75 0x21b20b6caa902da 0x12b41cb405b80b6 0x317c33e4351928e)))) (q (q (q (w 0x44118881c86bf 0x294420e8a270ab2 0x39c082803d1a1e 0x2f6452e83510d0e) (w 0x20244e78d3f1c9e 0x1f2220ec05b0042 0x6a2256c78f026a 0x121425787a3165a)) (q (w 0x6a61188559091a 0x1f8c49c81310ab9 0x4d40d480110b92 0x41c25682310fae) (w 0x8440480e701e2 0x1c340841d0f76 0x3a40d4448580b6 0x202447481d50206))) (q (q (w 0x11403b805b0042 0x12b409a84850266 0x40e3dd841d0222 0x1e5c2578a3d0689) (w 0x11ac0748289165a 0x12b408182350462 0x844048111026a 0x16c20e81d90f76)) (q (w 0x129c58a87d68207 0x7542ac8a730ab6 0x4cc03b80450206 0x2cca03bc05b090a) (w 0x12bc3bb87d51e1e 0xa6c09087dd02ba 0xfac23586d70512 0x20240ec84ad046a))))) (q (q (q (q (w 0x374c13541a98042 0x57414141d5894e 0x27e461a42318a7a 0x15642ae851504d7) (w 0x40c03b81a903aa 0xec02d841d0f76 0x13f203bc4850266 0x4d43ce41038536)) (q (w 0x1eec20e81a98fae 0x1de03b89ce8507 0x1fc0218cf30165 0xc3c546841306a6) (w 0x16c1418c4101e6 0x1de03b841d03b2 0x17ba141c6ad139d 0x19a2160c39b0582))) (q (q (w 0xc3e24682210c1a 0x1fc43dd82830351 0x7140bb41a980ee 0x1c43ab8351138e) (w 0x33c3658e430426 0x1dc3f889d50352 0x13202dc02100b6 0x27346118a650b96)) (q (w 0x1d5c1098421095e 0x1de13483ea809b 0x29220bbc3970ab1 0x15742ac8a6706de) (w 0x3a5c2fa41a98962 0x2fc02d42698532 0xa6650587f080b7 0x20bc3cd814710d5)))) (q (q (q (w 0x20c40a0879c868b 0x21c2ac436f8f76 0x344426340878a2a 0x16c2ac855d0a1e) (w 0x289c6a88008872f 0x21c06480cf072e 0x33c49f80bf01a2 0x104e067893e872f)) (q (w 0x1e4220ec0bf0df1 0x2fc3dd813517b2 0x16c20e87cb0012 0x1c3a09ac0c9019e) (w 0x2fc28a8a73162a 0xe5c21e8413026a 0x2fc5ec88de826b 0x4d609a805b139e))) (q (q (w 0x1b020ccc05b0331 0x6644364397847a 0x64401841998ea2 0x237a018c08b011e) (w 0x23e0cc805b017e 0x32542ac826b0021 0x5044084191944e 0x138c00841998f1e)) (q (w 0x1e9400482f51f36 0x13bc06781410f46 0x9ae02d81990192 0x12c4078805503a9) (w 0x148c064855f0012 0x12c42634055819e 0x16c263441380b6 0x104e209855c883b)))))) (q (q (q (q (q (w 0x15620980551add 0x104e05f85d9151d 0x44160826b1061 0x1eec0ea89330826) (w 0x3e6c6d180bf0076 0x15402d89cf01e2 0x15405f841c80ab 0x20c202ac08f026a)) (q (w 0x1eec02d87d7026e 0x2fc02a89cf1c9e 0x23e25b828480ab 0x1fc209ac7a90f39) (w 0x8ac23541d58416 0x9ae2f9863e8417 0x86c23582ed163d 0xa4c02a80d11012))) (q (q (w 0x1eec41880d11012 0x4cc6738043017e 0x1fc402d810514ba 0x33c004805513aa) (w 0x6446b742c18192 0x10740af874d0323 0x273c0828a5d017e 0x16c54480550582)) (q (w 0x16e47a885e80ab 0x57e05d80b71ca1 0x1ff4369813f0fae 0x21ea09fc5411062) (w 0xb0609f8321063a 0xb041a780571f39 0x2b7c75e441d827e 0x29b40118912887b)))) (q (q (q (w 0x8c44c843c8047 0x54c0588125025e 0x4fc160834f14da 0xae476c4023883a) (w 0x4fc160834f0046 0x2bc07781248047 0x8e160841d0046 0x13bc2e184831101)) (q (w 0x152c43b8099024e 0x355c0778bc91086 0x8c02a88530a82 0x2be56f81328133) (w 0x54c1bc836b1e65 0x85c1a683f30bd2 0x4fc044808b031e 0x3c4004806d0026))) (q (q (w 0x4a41f488f9015e 0x214c04c805b10c2 0x8c2a080551aae 0x22c00980d48163) (w 0x120c1f9884300e6 0x2e24799888106f2 0x26402d80b11552 0xfa447c85411aae)) (q (w 0x15409f80210046 0xfcc1f888428133 0x3ccc44083790906 0x15046ab8aa91712) (w 0x1c543f2836311f2 0xeec02a885307d2 0x1b402c813f00b6 0x1eec04c804f0012))))) (q (q (q (q (w 0x120c00740b18046 0x221c799822d0ade 0x5b440e85091102 0x47407988850e86) (w 0x2c6c235827b0236 0x10b40588289015e 0x15046ab805b10c2 0xfac36b848912a6)) (q (w 0xfa438a8bd50fca 0x84404805510a6 0x15c01187bb027e 0x1b3c33f400f8132) (w 0x2c6c23588850456 0x2be01088090512 0x120c27784e71e65 0x2bc5548b891102))) (q (q (w 0x3bc5e488430772 0x13c02c8057001e 0x1c545ea842b0132 0x8c3dd8d5707d2) (w 0x15409f88530a82 0x8e1a9813e801f 0x2402286bb01f9 0x13bc7998aa111ea)) (q (w 0x87c440840d06f2 0x8c18e832102a6 0xfa447c871510a6 0x1eec05b8aa900aa) (w 0x3c3ce813f0286 0x64c5f186608047 0x2e5c1a98f9705da 0x123424a8545110a)))) (q (q (q (w 0x214c55488870046 0x12244a981430f76 0x4fc007879d00aa 0x13e30b8e608047) (w 0x221c4a588c10ce1 0x16541bc84ef009e 0x1834440840d0b26 0x14240db8321132a)) (q (w 0x22140a984950c82 0xa2416182bf0572 0x1eec47c87610046 0x1e740a183e908e6) (w 0x15409f8853001e 0xac20383ac801f 0x13cc47c845d06f2 0x1fc41f482dd0b0a))) (q (q (w 0x220424188430b9a 0xcc432886109ee 0x1eec37b888705f6 0x4fc09e879d0272) (w 0x2074453800f0fae 0x4cc073803d020a 0x4f43ce813f00d2 0x3c3eb81390f76)) (q (w 0x4e43dd80bb012e 0xaf2011c00f0fae 0x174c0a9858b04da 0x7c410b83531102) (w 0xb0c5cb8f7f1712 0x12342a48495110a 0x4e43ce87bb0046 0x4fc00787d7027a))))))))) (q (q (q (q (q (q (q (q (w 0x136c007c05510a6 0x118a011c86109ee 0x221c1fe82d90e8a 0x13dc01986f7075a) (w 0x218423a881d01d2 0xefc22c809710ca 0x1c7c36e8ad31af6 0x11cc1f484890ede)) (q (w 0x2ec00780230712 0x218423a881d01d2 0x114c0af87d710ca 0x21840af87d709ee) (w 0x1caa015c00f10ca 0x2ec4838f33016e 0xffc20688431102 0x1e7400784d708a6))) (q (q (w 0x25545cb402b8056 0x2fc42940578586 0x123402b8885092a 0xe0c08f402b8056) (w 0x140c1088b090732 0x1664ea817e80af 0xe9c13e8571112d 0x41c21584eb0bf2)) (q (w 0x207411a89cf0766 0x1d4c1f4870913aa 0x13bc1f586d70912 0x1641fe800f09b6) (w 0x294c43b88811086 0x20242e585c70b9a 0xac2a08d570042 0x149c2e3888080b3)))) (q (q (q (w 0x1664218059001e 0x16204cc3fd1251 0x3bb426b40598b9a 0x3c2e385cd1102) (w 0x1a343708d32815f 0x19ac3eb8887064a 0x3c42183fd0046 0x171c440888510c2)) (q (w 0x123401587bb094a 0x1662e68059015e 0x122c14483631019 0x12346ab801f04f6) (w 0x1a0c725885a815f 0x1cec05784810f3a 0x5741f586d7090e 0xac43b80590fe2))) (q (q (w 0x220400785411012 0x172423987250b8a 0x99c3eb40b18042 0x1e7405888870c72) (w 0x1b5c39d80af0902 0x11cc1f584870e4a 0xac3dd800f0a82 0x21dc0ae85c51102)) (q (w 0x202402c87f10b92 0x170c44040af8042 0x355c2a5852710ee 0xac007854110a6) (w 0xe52058c0af1086 0x3be25481b306ba 0x13ac35a86830091 0x345c30984ef110e))))) (q (q (q (q (w 0x170c06788810012 0x1f5c08484730e4a 0x210c010878508c2 0x2c402c800f015e) (w 0xffc13b879c8093 0x173c2e88f430a9a 0x1e1423087d70092 0x2bc4218635001e)) (q (w 0x482024c0b100b2 0x159c43b817f02ba 0x207405880211012 0x1fc41f586d70092) (w 0x7d430e40fd80b2 0x162c45485d31662 0xa2414b828d0ca6 0x41c35a823516ee))) (q (q (w 0x13bc06480cf0012 0x345c246849f0946 0x170c440890b07fa 0x1d4c36b80fd0ad6) (w 0x12241f587250e92 0x84404800f08e6 0x210c31a802b0f76 0x2c402c87f1015e)) (q (w 0x1e72024c049103a 0x3c405940fd8b6a 0x3e4c07e40f1965e 0x3c43eb802307fe) (w 0x210c0158049029a 0x161c44040f1815e 0x3c2298d17091a 0x2bc23987251086)))) (q (q (q (w 0x13dc55487d681fb 0x2c6c0a980fd1e66 0x3c6024886101e2 0x127c7a18b3f0cb9) (w 0x114c68b8389091a 0x215c3eb84f70046 0x1dbc39286350576 0x1eec024886108e6)) (q (w 0x3c05788430056 0x8c07889ce8047 0x11a444340238162 0x2214252800f1002) (w 0x1f5c01587bb0046 0x1ad407c80d48093 0x48c36f84ef0c1e 0x221c23987250ec2))) (q (q (w 0x218407a88f51002 0x84404800f0092 0x1eec0118885094a 0x1aba024c7d70056) (w 0x67c056846b012a 0x1a5402786590d4a 0xf0c23281850a1a 0x48c36f8643071a)) (q (w 0x1d8406d80dd07ce 0x129414d86a70e4a 0x1fc400784cf08e6 0x1eec011888500b2) (w 0x93c01088090056 0x8d4235404f8092 0x1b7c3218391070e 0x1d8406e88db0246)))))) (q (q (q (q (q (w 0x218423986a70e4a 0x202414d800f009e 0x8c44284a50042 0x124127802b0f76) (w 0x1da430780de809f 0x2d4407988871e66 0x84404829b001e 0x1eec0118885094a)) (q (w 0x207402487d70056 0x12410580fe8093 0x221414d804f103a 0x202401587bb0046) (w 0x11aa024c7d70042 0x1bd43ad861b04a6 0x47c35480dc809f 0x1424027838b0722))) (q (q (w 0x8c44284a50536 0x84404802b0f76 0x141c2828501001e 0x221425282210092) (w 0x202401587bb0046 0x221425284530042 0x3c01587bb0046 0x8c1b88884809f)) (q (w 0x166007802b0f76 0x36c08981151401 0x1b5436886ab0dba 0xc44316409596ee) (w 0x141c4438095103a 0x1294024804f00b2 0x1eec01188850536 0x3c01088090056)))) (q (q (q (w 0xae30583548047 0x12614288211315 0x219a027c2f50821 0xe3c22940599a82) (w 0x25242f88404812b 0x121a056c8a30d36 0x4a438940af9292 0xaa058c4871292)) (q (w 0xcf40dc402b8646 0x600086cc81b7 0x22c44a480ad00b1 0x36c37340599292) (w 0x1b7423986e3065e 0x36e33980ad8912 0xfaa06ec1f10491 0x1fcc42440df8d26))) (q (q (w 0xa941d040f19a2e 0x3f655587c281f3 0x123424a831f10a5 0x1b0419f846a81ff) (w 0x140c1b94113846a 0x1dfc385411587ea 0x45414e86990237 0x1fcc078888a823b)) (q (w 0x14446b9839481e3 0x28d420541258a1e 0x49e289854708de 0x102a097c673110d) (w 0x8e4436413991d6 0x3bfc1ac413d90c2 0xbf40a586990dea 0x2a8c24e81be827f))))) (q (q (q (q (w 0x50e1fe85271a2e 0x34642ef81c10789 0x163414f82a3067a 0x1d9c2ef8880829b) (w 0x52c248859082db 0x7a415185ab0b5a 0x18fc23f84cd0556 0x11cc2c686e30ec2)) (q (w 0x183c40d881f09ba 0x61645a88268297 0x536359814d0b5d 0x1d5c6888a731441) (w 0x2b720dcc525158a 0x110a0dfc6990eba 0x124424c41c1891a 0x21f44c988668423))) (q (q (w 0xa7c30b826a8473 0x1eb4562882484a7 0x8141a542678f1e 0x23e008808e84d7) (w 0x9aa01ac3850069 0x12cc5d2426b8522 0x9de4ee804884db 0xd6c1ae84b30729)) (q (w 0xa5e5848452851b 0x180a14ec2b50bb5 0x27744c6429f8ace 0x17aa151c4451dca) (w 0x1acc14482ed1e0a 0x2b444342ab8b5e 0x1d240c18248815b 0x2994518418388e6)))) (q (q (q (w 0x25b407742b98ab2 0x236c12b40ef888a 0x8c436411f823e 0x95e3108ae08047) (w 0xaee161871d087d 0x21b215ec9f31091 0x28c464f400f801e 0xd8c57342bf9412)) (q (w 0x273217ec58b0583 0x10a218ec2b91d0a 0xf7a18fc55b14e6 0x21044248663057a) (w 0x264c4094321908a 0x2bc192c81b102e 0x204c35b878e815f 0x40c411433d9036))) (q (q (w 0x40e40d881f0f5a 0x12f2000c0011e5d 0x1a02118c05f0462 0x2a64bc86030152) (w 0x4cc00f809f1559 0x159c010853d00be 0xda41e0433f8fe2 0x124c24783fd1a2e)) (q (w 0x47c293888c8697 0x3c41fd8203092a 0x1ce40b18b7681e3 0x134c2fa82f90ac6) (w 0x1b5c11a856b0c1e 0x47e243875507d6 0x336a0b1c5670151 0x3b940b1857b0056))))))) (q (q (q (q (q (q (w 0x7bc26d402b8152 0x2e4433040a98a4e 0x1dbc28382fb0a2e 0x1cdc301416388e6) (w 0x1c9c3ee41ef92f2 0x207c562833c8407 0xd3e24d86ce869b 0x48209cc1270271)) (q (w 0xd661f586d71c72 0xd64081848d123d 0x40e2e687f1124a 0x156c217866713fd) (w 0x19ec49288eb0592 0x159c09c8103111e 0x4e61ac833c8207 0x72c3f883590699))) (q (q (w 0xcf608180bf10a6 0xc3e1e9830f1109 0x1eec0818559063e 0x5f42178351067a) (w 0xd361ac881c82fb 0x24cc27786790fad 0x10142468c0f0ab2 0x5f44298861086a)) (q (w 0xfa438a8127067a 0x132c0e585ce82fb 0x144c0bf855914e6 0xcf644780210ace) (w 0x156c3dd830f144d 0xcf400880bf0ab2 0x14f20bec10302fa 0xc3e1f586c913ea)))) (q (q (q (w 0x2b140e587f11c72 0x221452187ba8397 0xa40a9433d86d2 0xc8419e88768053) (w 0x40c0be88530396 0xfa423987150ec2 0x17bc3a041038046 0x278425783510ab2)) (q (w 0x130c017855882fb 0x72e073852c805f 0x15641b1c48d0161 0x16fc1ce8c1886d7) (w 0x252c1b58521124e 0x183444081390fe2 0x214c192823501ee 0xac09387150cea))) (q (q (w 0xfa460d81c702fa 0x132081c0230206 0x12342ae4139817e 0xa6c2ef850907e6) (w 0x5f623987490b1a 0x208c449854f10cd 0xdae744893a864b 0x2214440817d0f75)) (q (w 0x10840f8887702fb 0xdae4cf8a0906d6 0x8c4531868115b5 0x159c21285ff0352) (w 0x17343f883eb0d92 0x7d42ba42318042 0x5f444288810ece 0xd34118887702ba))))) (q (q (q (q (w 0x5f61b585cd0fe2 0xc3a0facdbf17bd 0xdae3f8823182ba 0x130443b80b703ea) (w 0x36fc4fd41f582fa 0x5fc064834d0fe2 0x1fc21b8c0210ace 0xcf419043798426)) (q (w 0xfa438a837110a6 0x7d40be84730ec2 0xf404441f590ee 0x84c05b80e1021e) (w 0x1b2c1d780711cb2 0x221c471886081c3 0x43e429881d110a 0xda431b82110ae5))) (q (q (w 0x1e7442183f70802 0x221444088870ece 0x1cec23980e10e92 0x38605f8853090e) (w 0x1fc43b38d8f1085 0x1d5439d810f01c2 0x2fc42981f5090e 0x1572070c87702fa)) (q (w 0x1234108ca190852 0x1f5c192829b0452 0x1eec09c82831a1e 0xfac35083e90e3e) (w 0x1fc408784730ede 0x5f42438755069a 0x5b2087c0e103ea 0x1d24141842103e2)))) (q (q (q (w 0x156c1f980e108e6 0x5f40fa810f0022 0x43c008817706d6 0x43e43b817d03ea) (w 0xc841f487150679 0x5f4070810f10a6 0x8c43b84730ec2 0x18c30040e18206)) (q (w 0x19f209cc0e7021f 0x15620b6c42300e2 0x5f625789e10bde 0x130c16182b10ca9) (w 0x12bc008855883eb 0x282425f82be8427 0x21e01080868453 0x156c25c88bf09c9))) (q (q (w 0xe6c74942838ab2 0x5f41418a310a22 0x4ca141c31d0452 0x19242ac80a71cd2) (w 0x1a0455686050562 0x840bf85cf1a16 0x8a404382830ace 0x2072053c31d005e)) (q (w 0x1b5c364833f0242 0x1fc471c85cd07d6 0x29c50e85cd0bfe 0x5b40268c8c8453) (w 0x85c2d3404d8042 0x1f5c0a9886101d2 0x1343f8835901da 0x343c2d281f5103a)))))) (q (q (q (q (q (w 0x5b605384231efe 0x7d629c88571a69 0x221c3eb874710c1 0x8d43f881f5042f) (w 0x20741f586a106b2 0x85413d4283814e 0x54c0a48061036e 0x186440879d042e)) (q (w 0x6de0998b0b082d 0x3b448b828900c1 0x7d468788430b4a 0x214c11887f10a72) (w 0x5b440e82830426 0x29c1f586a10dae 0x384030c8770452 0x1eea053c0230206))) (q (q (w 0x241c070c885083e 0x171c3f883eb0dae 0x9ea076c0a710ee 0x3ec25e81dd088e) (w 0x1fc4210822303e2 0x1b2451b85c7010e 0x842e283eb0dae 0x5b602f81328207)) (q (w 0x118c16c83a91d99 0x21840748585060e 0x163c40e88870fae 0x221405f88531b1e) (w 0x13bc2e388430fe2 0x1c7c2e887831556 0x1dbc1f586a107d2 0x1714243873b08e6)))) (q (q (q (w 0x18442ec41038206 0xfac36b80e083bb 0x8c43b81031b32 0x1d62070c0ed014e) (w 0x8b43798661085a 0x85c2b282fb060e 0x277c44387d710c2 0x210c40e887706b2)) (q (w 0x214c350876f0e76 0x11cc243871f0fe2 0xfa42e387db07d6 0x171451e84ef1a1a) (w 0x304c31a84d11cea 0x8c05380e101db 0x1fe0ec807e814f 0x1fc2070c1d90361))) (q (q (w 0x7b43f8407180e2 0x6c610487f08207 0x8920bac1d902e9 0x76452741ed83b2) (w 0x82652987f083eb 0x23ca0d6c1ad0fe1 0x7645e9421583b2 0x8960ec8ac68447)) (q (w 0x932114c1d9157d 0x376c3f8422d83b2 0x93615087f08463 0x1fc2141c1d91601) (w 0x23c43f8429b92d2 0xac60ec89d88543 0x1fc215fc1d90a5d 0x76408642c3875e))))) (q (q (q (q (w 0xb660ec87be821b 0x1dca03ec07d0fe1 0x7640bc432183b2 0xcf60ec878482f3) (w 0x42a00dc1d90035 0x7642a8410b83b2 0x62e0ec818a867f 0x2321acc6ad0fe1)) (q (w 0x7640cb408d83b2 0x89e0ec8226832f 0x1fc21b5ca070fe1 0x69c3f841cd839a) (w 0x3160ec80c4834f 0x1fc20ecc1d904d9 0x1e043f8426d853a 0xdc66df87f0853b))) (q (q (w 0x1fc2026c04d0fe1 0x15442943838a72 0xd0621a8340870b 0xe0c42b824d02a5) (w 0x67c17c82d4849b 0x1a843aa828f04d2 0xfac243845f0dae 0x1db4099419f846a)) (q (w 0x1724053426980aa 0xbe602f860085ab 0xa66888a290051 0x39c1e98a750fd5) (w 0x26d4472831f061e 0x49c289840b03f2 0x207401180a705aa 0xe1e0fc80a6863f)))) (q (q (q (w 0x4d40ff82fd1505 0x1b3c42941358f3a 0x2b141a8848d0f76 0x22144408135128e) (w 0x5541c382db1086 0x11cc3a482d50242 0xfac36b83e90e12 0xbf640e8023014e)) (q (w 0x1f5c3ce80e9021d 0x2b14087c84310c2 0x7e418f881d05aa 0xe2601180a70afe) (w 0xb2419183510051 0x223c2bf8389021e 0xc7c17e81f90cf6 0x29c01182d5103a))) (q (q (w 0x1562014c0a70b86 0x117c087c4ef091a 0x11ec0cf42fd8a7e 0x1e743d489e90c1e) (w 0x210c4428881110e 0x130442981f905b6 0x1d541f48709017e 0x67e11a856b090e)) (q (w 0x116c31f80ab11f9 0x1eec223862f05fa 0x12240cf80870fae 0x27a444084730ec2) (w 0x183c2438755046a 0x2182055c885110e 0x221444380ab023e 0x8c053802905aa)))))))) (q (q (q (q (q (q (w 0x68423540ab903a 0x18c48b81e10512 0xc3c3ce81f503fe 0xb5442183eb0d92) (w 0x10ca08fc0291102 0x11f423183810b2a 0x111c2778a310a12 0xae426089b5091a)) (q (w 0x220444387d7023e 0xa4239876f110a 0x29c0fc899f103a 0x198208fc0ab0046) (w 0x11cc3b782dd05a2 0x196c26a87ea833f 0x164c1d58433033e 0x174c0f083e30bba))) (q (q (w 0x55c0ff80630802 0x1d24187879d02b6 0x1b241f4870908e6 0x220416a884307d6) (w 0x57c48d87d682af 0x207405f885302ae 0x218444283870156 0x55e0148887023e)) (q (w 0x1834202842b0c0d 0x142c2368a330456 0x1c54239876110a6 0x1faa0afc7bb07d2) (w 0x65c20982ed01ce 0x6443ab83d5061e 0x442ad8387103a 0x22140ab844702be)))) (q (q (q (w 0x8c08f82d50156 0x2c8421984628323 0x6442c985950fae 0x156424685090442) (w 0x1eec223815f0022 0x2204430888702ae 0x11cc3b782d5110a 0x2ac40e80290046)) (q (w 0x442ec4029823e 0x29c2e180288157 0x8d41a088608053 0x49c0be8853103a) (w 0x8c16a86750056 0x89c0fc402b8052 0xbc0be86c101ce 0x39c3f5830e814f))) (q (q (w 0x29c0fc80ef044e 0xb5444387d705f6 0x21c40e802b00c2 0x8c014831d005e) (w 0x5542118134810f 0x1a8416d8121042e 0x7e43a487090dae 0x248411a83e907d6)) (q (w 0x8c014802b00c2 0x220416a8843103a 0x3a417c40a7810e 0x13421187d7036e) (w 0x18415d8861103a 0xa405382130056 0x136011808705aa 0x8cc02f842d0379))))) (q (q (q (q (w 0x2c8410b81b7060e 0x218416a88430fae 0xfa438f870910a6 0x89a074c3eb0d42) (w 0x1004074824d0272 0xaec109804d0f3a 0xb544218881014e 0x8c014802b00c2)) (q (w 0x3b2015c087103a 0xa4011802b0b86 0x6fa014c0211012 0x1d84102820105de) (w 0xa5423983310afa 0x9c435880c48057 0x1d443cd404d852a 0x21e0ae821880c3))) (q (q (w 0x100428e40a7852a 0x24cc29281c081d3 0x163410380e881db 0x206c40f88130f1e) (w 0xa9c68887a281d3 0x1f74176820716ae 0x1b8c3b5857d0a62 0x2df46a940ef88e6)) (q (w 0x2b5a08fc6530c9e 0xb0a090c4ef05da 0x51c05d878f122a 0x2064408816f00a6) (w 0x13bc0e540538052 0x1c14335882a826b 0xce423441399072 0x11cc3b786e309ea)))) (q (q (q (w 0xbc40ac8698828f 0xa4c2088a551906 0x1b5c23986e30b76 0x8f4208415787d6) (w 0x5be37286d882b3 0x20a0c8c4950251 0x81c298408386b2 0xb0c646835e833f)) (q (w 0x1e920d0c055076a 0x9f20dbc7df0276 0x4e4416415b82b6 0x9ac14581ce8273) (w 0x1bea0dec5af0d66 0x20c201ac701006a 0x55416041bf8052 0x2b605681be8383))) (q (q (w 0x2214421814310ed 0x1d24392886d1102 0x50e2bc865708e6 0x1dac4e5805b0fad) (w 0x32408f82890a62 0x242c246834b10a6 0x21b4440884310ee 0x1c2423987250dc6)) (q (w 0x133c243875507d2 0x8d401488310286 0x1f5a02dc81d0af2 0x55c12887bb0106) (w 0x2204421887710c2 0x15e402d883110da 0xe5a02dc81d0052 0x55e01480e701ea)))))) (q (q (q (q (q (w 0x16e40e805b0159 0xa645508bdf0149 0x44a0e5c3711a16 0x1d7a0e7c13301ce) (w 0x73c02f80710ad2 0xfa438488311086 0x14c2bc81cb00aa 0x1f5a029c02900b6)) (q (w 0x1ee202dc7bb082a 0x49c02941cb8526 0x9ca0fac81d015a 0x15f40b589cb05da) (w 0x9c401489e50b2e 0x5aa102c4730dc6 0x12bc08f89330512 0x264c429411f8052))) (q (q (w 0x21dc4308205023e 0x8d41f487151086 0xa441884870eaa 0x14c0fa881d0af2) (w 0x2b640e80ad1102 0x17c038884d0a75 0x1c2408fc861039e 0x210c02a81bf07d2)) (q (w 0x49c4408579103a 0x1e72029c0ad00a6 0x220442188770292 0x55c0e782c300be) (w 0x14c40e85791062 0x14e01480ad070a 0x14c440811f1085 0x15440e85791062)))) (q (q (q (w 0xfa43848029015a 0x351c3dd4053869a 0x47e0fc8052815b 0x52644081fd0b2d) (w 0x55e23986e304e2 0x11cc37181bd1101 0x18d42438755046a 0x6fc32b856b02ae)) (q (w 0x207408f80530052 0x220406d888682af 0x36e40e8157037e 0x1d5443080010225) (w 0x3c0938385090e 0xfac36b823502b6 0x14c2b581bf103a 0x36a000c0db023e))) (q (q (w 0xa4c0564053801e 0x38f41448ed3015b 0x423986e30052 0x394029881d037e) (w 0x1a8406d81bf103a 0x608f83eb0dae 0x25e40f7826115a9 0x2562029c00104e2)) (q (w 0x1bac2d488f90596 0x1cb206dc71912b6 0x2b5c40a84ef0b52 0xaa06dc0db05da) (w 0xac44240e58b1a 0x3943cd41138ece 0x20c208fc331040e 0x195c40e80010226))))) (q (q (q (q (w 0x13444541138052 0xa40a181131066 0x6fa026c1f9001e 0x44e23986e30292) (w 0x3c0148271009a 0x209c38280a8809b 0x50e10480528153 0x17242b34157809a)) (q (w 0x20b20adc04d00a6 0x1340ad88330152 0x1f4a054c0290002 0xbb417980db1e0a) (w 0x16bc35982ab0512 0xa40ad80a91102 0x55c0268001103a 0x367c015404d801e))) (q (q (w 0x476988850dce 0x9c423986e3041a 0x37a015c029103a 0x3c014804d04e2) (w 0x36e02688868153 0x21dc0b083670aed 0x239c30f8b310baa 0x16dc100861909fe)) (q (w 0x121c39d83eb0d42 0xa4414582f5065e 0x37e23986e30dce 0x1ce443b82751d0d) (w 0x18645f580370baa 0x1cec1f586a101be 0xa2c17a832f090e 0x220423986e30dce)))) (q (q (w 0x18d440e800101b6 0x210a01bc1bf0152 0x175c26b85c9006a 0x2fac27f84f50a06) (w 0xcbc31a85b70c32 0xa2c44083e90e12 0xdc05480010afa 0x6fc40e80db05ea)) (w 0x3590da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,131953878523959),(6,6125540257300004097690147737665578),(7,1835041),(8,995415378846400626),(10,109962371203209),(13,833264348562579503),(14,1121499123834781831),(15,1728719),(16,1581239),(17,1835201),(18,5030634340138847922045896944132233),(19,139104395567159),(20,1581242),(21,623996742056120851111814291488),(22,136901748514995),(23,1121520015226642576),(24,62871522002217068389302406),(26,8855446063955388514336),(31,1035928528602734689),(36,9335174024612539990130),(38,1139542662153977911),(39,4611978784842451255321),(40,15200409883151800991773),(41,9335174029560811831351),(42,1761313),(43,1010265470147132341388369911840),(44,8539508527291192037313336746631223),(45,11806618852283229102135),(46,1139547609419292786),(48,1035946122332127248),(51,139104932995297),(53,792727004046802990),(55,1139534413333717165),(56,9731956782),(58,9597706286),(59,3691397158),(60,9597673518),(62,13892796462),(63,7600707155339020124207),(65,10537345070),(66,1396172513092231215),(67,56628607377455),(70,62870452059533946307805231),(71,76473745551076932749303922),(74,76469022639588679740751904),(75,10268786822),(76,34155733468828175105048608),(77,66498742345067553988214924),(82,1008911880117485601),(83,544992184123187247),(85,8892344073305359761522),(86,9187491959782947364919),(87,69521278336101100448047162),(88,8486484171882576412759),(89,6936786505969716887691),(90,995394484165582994),(92,9150666050926625734753),(97,8154442781860782784658),(98,8855473083357954768943),(101,100953792421997822817730574),(105,8080520683831348519046),(107,1117019163707097185),(108,9335047880387297435681),(110,97311141625888),(112,94569476735023),(114,2515318406800869481680074292256800),(116,39881505337843832620707737712552509472),(117,62266764097633004798017568),(118,76472859832590130911576096),(119,42041865961388959754224191081290334240),(120,58491143595847221928563082456961048608),(123,981848498159411250),(124,11806461178467112427545),(125,69520835506133846121111594),(126,9298244504365405536280),(127,1040445321497026649),(129,11476787246),(133,9335038892432046579759),(134,8080637769174517440559),(135,15100256345),(137,74962256118055784667275296),(138,12987070831176561827872),(139,4612122903327518466074),(140,9150404799259365212192),(141,1010265462141119302712112185369),(142,58488567355921001171205125268318715929),(143,38218225852844961141709743396521173024),(144,1139547602573566013),(145,1585320401323098144),(146,8523409193480704680050),(147,139103322202227),(148,63228026224727),(151,9297667955645594591264),(152,995414828620832923),(154,995380737518297175),(156,623994323614131779302869958688),(158,12766155825180777791547),(159,479133691218048271657400916156215307010077),(161,9335174029558126403630),(162,9335047902377999753249),(163,75260244393928289509924896),(164,792356587398761429513231786016),(165,337599989490874137266487351415016740306976),(166,911161350079068965054986969120),(172,623979815102064553449186656281),(175,7895891077219152756791),(177,75262421235833074935398429),(178,871585958027008451779867836448),(179,1139534413333504153),(182,1261583),(183,792357792782234157216927440928),(184,614090803521155609590000640032),(185,139100771729565),(186,1035920284480225327),(187,123709823836305),(188,1035927981061693487),(189,1558296054712582170),(190,75264487721594174194188403),(191,8338914727845095194738),(193,2434168957718266375670546225823776),(194,7600923328669211566144),(196,623984649108152517628323569711),(197,8855085709464812511264),(198,623997044287575753677314777203),(200,544998783340732503),(203,74962256122560481793802287),(204,7084387473003888517145),(207,508942495779127313),(208,539798078894355368052034748449),(210,1342132616232787978),(211,139101174456366),(212,123709487784050),(214,6899902023371278147630),(215,9150566931048664883227),(216,106114751766574),(217,75264155635162102235725938),(218,14698537099),(219,9297861653864643043361),(220,9335169517713907490961),(223,1523776),(224,1044962114861064231),(225,2515303545172688881864884403896348),(227,139104932864207),(229,8486186877129209618487),(230,842273195205484590),(232,8265105228602035347534),(233,1139547609687761010),(234,98967925956654),(235,8264825971336050040848),(236,75264192600716640523984943),(237,292766414526455825),(238,132506252402845),(239,11142342363015744405542),(240,1360113478899417102),(241,1360113478899384334),(242,4464404825654161514513),(243,522480784801194034),(244,9150422813657874776121),(245,8043645193034236928064),(246,7084382987553854324783),(247,76473745587089785239273586),(252,1892398),(257,931005868699490840600908587036),(260,1859630),(261,12012945463),(263,16980123835),(264,8855450584057825001616),(265,9187491978484712587378),(266,9334894772294222168111),(268,3758546982),(269,35738154893360),(271,132504104542361),(273,9187564044321865908271),(274,8486331036855090610223),(275,64685132277220429861617711),(276,1098981123281535023),(278,569508639911113083534466506799),(279,93696215650149293718151206),(280,465521978879489530048764035118),(284,846825948758500339643409162319),(286,1135012671697158205),(287,132503701987442),(288,1116978479695863836),(289,792357796324581029851909455904),(290,100617327632498),(291,102816350888050),(292,35738154827808),(293,819754100241612915),(297,7708246677015855167253122675867701),(299,1121513417552896114),(300,114859759342597481028821024),(302,8486322008206566809616),(306,8338914727844826472562),(307,8301872570873602572304),(308,819739804778512417),(310,9187316318854703898670),(315,9335174024612539981938),(316,170428060852274),(317,170428060852262),(319,9298280541962477576307),(320,1139547610023633080),(321,94569476775983),(322,1139547609688113266),(323,1121499123901980838),(326,9187519000632232583282),(331,15052980063894223028256),(332,9799065646),(333,10335903790),(334,106113409425454),(335,1139547610359152754),(336,6936818045460759494702),(337,76473745654661923806494834),(340,9335174018562608398450),(343,9150666030035837517881),(344,842270997189050415),(345,104576695600647841765367834),(350,9150512885652033036366),(351,6899775913785283199023),(353,10335952942),(356,1116998823077904536),(361,13577312604388260847633),(363,1414163272303001626),(364,9334894775043001311279),(366,50583642456090),(379,74961887183172657987985472),(383,1842040971433844776),(386,9298194926832661831741),(388,37478951172067865624117276),(393,96723363845181756778397728),(398,136904298946705),(400,846779546229637167),(402,63145348291008883589319002928257589277),(403,76473745654661374050680946),(404,76473561092630749182853276),(405,508942496047562769),(406,76169411027718040785748122),(407,562985691509030944),(408,544971292731113504),(409,34155991687204313848209440),(410,8265006121920630620221),(411,911161652310523858267926855728),(413,12987052816778589241376),(414,986401580642361391),(415,8855085709465080946720),(417,871582331471207838678326116464),(418,8486511185785705512993),(419,1441187618913452064),(420,1441187618913386528),(422,1035930176594567215),(423,544998782669348889),(424,139103322169489),(428,10537230382),(433,8486484177935997493335),(437,12550496302),(438,931005870987166365753912754266),(439,105563317993505),(440,14697979950),(441,1585320401323032608),(442,76473745587108477003858034),(443,626472923775778646273631125618),(444,106114751537198),(445,614090803336724210853124178064),(446,594269254011231641747702800416),(447,614090802119094952709451423792),(449,136902151053358),(450,704545),(463,1121520014421336178),(466,128103306305670),(472,5030592236878368720418231051214880),(473,120960977617035),(474,702645114417717281),(475,103372308143979643743690822),(478,11806208971389616201745),(483,136343267500057),(484,14429937710),(485,6862891440529069260833),(486,72543592885088743304986653),(487,9335151511563413455051),(488,614090802119094909275252056096),(494,5030631855191235327246594361122848),(496,1581110),(497,1504246261309063182),(498,1504246261309030414),(500,428),(501,432),(502,12986944724889504055321),(503,106389051186294267465375761),(513,72542633564357355064721440),(514,188022394642514),(517,139103322202320),(519,1116998272919207993),(520,292766964819165209),(523,963876433331077254),(527,11437526317883374034969),(529,136904298438801),(536,34759974995184208725999622),(537,37783396502006285545832488),(539,1008911880117420065),(541,8486466157489234174016),(544,120410819158130),(546,120410953375858),(548,12618036865563303231567),(549,120410684416114),(550,7017941531336978980200174116356102),(551,562985690770702365),(552,28724166703),(553,53332488683552),(554,11806479192865420607517),(560,12953542813),(565,3758546994),(569,413),(571,12550856818),(574,66528238829624),(579,420),(580,416),(597,424),(602,12618694466434170249307),(605,139104395993241),(611,864776900563828769),(612,4243215057748501389391),(616,136905372737693),(619,53332220182560),(620,436899747295928345),(621,53332488618016),(624,100059920670745),(626,8117553800061971415155),(632,26391433527334),(644,66527433523256),(651,563003285641101341),(655,1139534415481421978),(659,508960090113040416),(660,544997684231667760),(661,96723215973969593341706272),(662,517964540790104090),(664,35737886392352),(666,792349332072929274772731658272),(667,100949106403997718168330257),(673,12282208401),(677,56630755123279),(679,940939013525403965817992208413),(681,124258908258418),(683,8080367511959618904096),(688,8486466123397394456592),(692,1080987069696835665),(694,8080651302515938771098),(700,1695790),(702,35738154893344),(704,1121523315305283751),(705,34156139261156903793066016),(716,103371644061172647422779471),(721,5132066192176010650078611258933362),(727,508942495779250208),(728,8486466127797655748697),(729,8486488680434771607666),(732,8892375591353576726673),(734,8855504620655008465011),(736,436884901674221593),(745,62129386946608),(750,1657386792527724592),(754,9298086840439994327101),(755,7084094707692833464345),(757,7600923335263932358715),(763,4543789635498434097596882393235481),(765,8080637785666051260531),(766,134705409581170),(767,9298172442926432616593),(769,1139547610090717298),(771,134154512908402),(772,9187564036076602826866),(777,4612194978516896579613),(778,74960485185570012391538712),(784,136905641074802),(785,7969934802677914607764),(786,544988887064903712),(789,11806425149670160793647),(792,13893066891),(797,36574175444396339576037408),(798,103371644007129452095668311),(801,1693419987324829752),(803,32989308665882),(808,76171477238713925323776114),(815,67707889516590669651984416),(816,1711436585662906428),(818,626472924403049029917168238768),(825,4612194960923368480800),(826,139104932864145),(827,1121528812863414441),(834,1139547609016713330),(835,123708951314577),(836,76473745632143375913828466),(837,74960116079530312219459616),(839,871582331471045670604538036256),(840,12282052742),(843,213308745809960),(844,224853617901608),(846,3023169),(847,463901001410535438),(848,3547451),(849,255041945181199821217651351566),(855,32989308600346),(857,508942496047685664),(858,990912328974418034),(860,5756032738067560767504),(862,3186987),(863,8265069192107898028065),(865,842266599142613106),(866,9335174029561080242357),(867,7140032177226632345236223594078240),(868,3547439),(875,3547447),(878,3416379),(882,292764765259038737),(883,11806479192865622130720),(884,594278926599015239825683587153),(886,3547457),(887,463918595677175822),(888,3099395317538511470598),(892,85772108046369),(894,1360178899908419598),(895,626472924403049032116258603184),(897,3383631),(899,3481935),(900,3514703),(902,3383639),(904,105563586494497),(906,3514711),(911,3514715),(912,126457662332999),(919,1139543211977154769),(933,11476877451),(936,14429692049),(939,123709487816849),(945,123709018439833),(949,11806208973589243494429),(954,8043483061248158343201),(955,136903694753961),(956,1121530462734590009),(957,120960977576075),(976,13577668391508072071215),(980,12322933991431280402446),(995,6490965339399272257797387993866272),(1005,75264524637605818315497672),(1008,869297544567799922),(1011,7626800098753644282063944331755574),(1015,8855364976076176875535),(1017,12987052816778924843040),(1019,136902151200949),(1027,9335174024612942643314),(1034,1139547610761625714),(1059,76473745564587181741637746),(1061,828762946549137454),(1064,1017931725567844466),(1084,8043645190834743615543),(1089,9150449851753615007760),(1092,14698381499),(1095,1139542662221308018),(1101,1017933924591100018),(1102,9187564034978970435768),(1103,9150666047626010296409),(1105,3449209),(1106,3383599),(1109,123709756645515),(1110,96718677764131256539545629),(1111,100615851221126),(1112,103371201321342812893675584),(1113,9150593986731289845789),(1116,8080642291464701821042),(1117,8154397743114857177230),(1121,116562259992721),(1122,12987016787981905428497),(1124,11806425149669892284448),(1125,8855419025868775497821),(1127,9150287688076867641403),(1130,842271545871089778),(1133,12987070831177367224352),(1135,1008911879848984609),(1136,139104596893867),(1140,986406529451376754),(1143,842267148361449518),(1146,14698127495),(1147,1103499570611110003),(1148,3514721),(1149,279803768576604373966018437152),(1153,1499200),(1156,1139513522344231051),(1157,12987016787981637378080),(1158,12765664863547799822362),(1159,9187564039927108395208),(1160,120408805351558),(1162,10537361542),(1164,29319735037954830299922472),(1167,139103322177743),(1170,139103322103961),(1171,139103322218696),(1173,106115288629401),(1174,12617998493),(1175,235851150450770),(1176,3481903),(1177,139103322177693),(1179,626465670036393533157133615219),(1180,123709286916303),(1182,120406926311558),(1184,9335169526510873321587),(1185,123709823811729),(1186,9298280537014675341427),(1187,139103322177681),(1190,139103053766856),(1193,3416445),(1195,9150593972441799458873),(1198,13577312604387119996975),(1199,792356585258722879859044245536),(1200,508942495980429329),(1203,12550627462),(1207,792357796324418850233786949664),(1208,986403780940742794),(1209,8486511180284925698087),(1212,1139547610090455154),(1213,842273747645841542),(1214,19647258394225192422604814),(1215,2892111),(1217,3416411),(1218,1139547611030315221),(1219,9335174030110500782264),(1220,16980074653),(1221,1139547610493419634),(1225,12618090917005437362255),(1228,14698340497),(1229,124259646742642),(1231,15101288605),(1234,123709823869115),(1235,124259109585010),(1236,75264487699076176057335889),(1237,292764765258981393),(1238,8486340029205837258813),(1239,138548934615101),(1240,1099002568590942322),(1241,3481969),(1243,1135030266030686301),(1245,11806208971939372072977),(1247,6936818044912748806259),(1253,105562780868657),(1255,1761418),(1259,1121520566459342962),(1264,136904298914000),(1266,136352327213111),(1267,1499274),(1269,83567246254135),(1270,53198934853679317580349574),(1271,80273946525742),(1272,164380478373928),(1276,981902930294153331),(1277,14429601930),(1278,76473745654661923538010226),(1279,9003029041347177382002),(1288,136355885326525),(1290,136902151209131),(1292,15101264077),(1293,9335169523761758806131),(1294,136904298848413),(1296,9150598488137800417432),(1300,1117016417008984216),(1302,124259378307186),(1303,12617998490),(1304,123709890977992),(1307,132506252435609),(1308,1139544862251253964),(1309,136903694032953),(1310,136905372737755),(1313,1540297598853234713),(1314,1139534415481356442),(1318,1499222),(1326,10335953035),(1327,132506252378321),(1331,8302030246898474532978),(1333,869297544030929050),(1335,1974499),(1337,15101296841),(1339,1017933926738862194),(1340,1121520564580032626),(1341,11806208973588706598929),(1342,9298280537015010918515),(1345,13577312602188029493265),(1346,120410617782426),(1354,76473708756653131980701811),(1356,120409141239986),(1357,9298280536463375671411),(1358,123709622419609),(1359,1017928976990388338),(1360,14698127502),(1363,1139547610493157490),(1365,132506251927705),(1367,26297235985448724523532298),(1368,8117274541695735775366),(1369,950359589014364275),(1370,986406527370879090),(1371,1049459124130234482),(1372,120956816359563),(1374,8486475169637500305608),(1377,1121520017039089872),(1378,139103321661585),(1380,1135041810835865715),(1383,9335169517714377220211),(1384,1121520564311597170),(1386,1139547611030061237),(1387,1139547609687883890),(1388,1139534962821079154),(1389,8338910223695174844530),(1396,66196584758190690435940467),(1397,76473745587107379573063794),(1398,15101239504),(1400,1139544861982859464),(1402,96718234826095207838384153),(1403,9298280537012527595635),(1404,6899902032168378056819),(1405,14631510227),(1406,11437819058456290058278),(1409,279803768724178326555694850080),(1414,14429905034),(1419,7895909108658951888924),(1420,1139531666031222972),(1421,136902151184556),(1422,75264118786712700137881800),(1424,138548934844507),(1426,84672194420870),(1436,132504104689837),(1437,9335174029560409325768),(1443,12617998483),(1446,139103053611165),(1447,132503232192657),(1450,1540279456911450119),(1451,139103322112157),(1458,14698340507),(1462,132506252443860),(1463,96718677800186443045756969),(1467,1396179110363332663),(1482,136903761952921),(1491,100949106403997718168084494),(1492,6863017558368784269427),(1508,13892796561),(1511,9335174029561080512725),(1518,1121530463204868153),(1519,10268852362),(1522,14020088512500852293692),(1528,121510599155912),(1535,123709823770769),(1538,1121523315305160857),(1543,9150548933144977547322),(1547,1121520016770400409),(1549,139104932864208),(1553,123709555335313),(1562,123709890822301),(1565,102816485294234),(1567,981904030141407378),(1568,12550643854),(1569,986401578427768970),(1574,106115490029721),(1588,842273747042099354),(1589,12013617286),(1603,96718677547955175890878481),(1606,117659959230603),(1607,1040432681274458250),(1618,1859699),(1621,13577312602188029632529),(1623,120409074057386),(1628,995415378779332754),(1632,102815948431406),(1640,1013422628717961364),(1644,120409141239978),(1648,5111736710019457214804648511569964),(1651,1080969473349263407),(1662,53199082445646305766228104),(1669,14698528915),(1670,1135028616763613340),(1671,1135030815786868892),(1672,123709286916241),(1674,9187577558973266985127),(1675,12987016787981905813536),(1682,1085491220020134100),(1692,12282118282),(1694,1117015863091470423),(1695,13624287371),(1699,136904298659993),(1700,1080981022584717456),(1701,1117015867252736089),(1706,123155503587415),(1707,123159664853081),(1723,9150688559029829476539),(1730,120406858768467),(1739,9298194954321929101383),(1740,1974318),(1745,10537255051),(1750,114358941212808),(1758,136354877808745),(1760,103371422700298190545748056),(1774,100615851229329),(1775,842273747646120104),(1781,6899906541816393212043),(1788,12618117945200271351833),(1789,136903225057464),(1806,136905372475561),(1822,11807051219837286547504),(1827,9150688561780017922200),(1831,10537279627),(1843,123709555376273),(1865,136904298856652),(1866,136904298856605),(1869,132506252443793),(1889,9150404801458388541468),(1897,136343804387383),(1902,75264635291046463315312792),(1903,6715299469142836846608),(1906,139104933027954),(1913,7600923328665922953231),(1921,85766269542459),(1923,79169199677487),(1941,1121530463137374361),(1944,131956832059439),(1945,138553095626845),(1965,106115422855313),(1968,626472924513693461712236642456),(1983,136902151053457),(1985,8043708236831480209423),(1997,13892821131),(2001,7896044216647773003834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207401bc12f1101 0x3c01a81bf009a 0x2a741ea8ab0806b 0xd644998b570a4a) (w 0x1a2a026c0350176 0x2a6138811f119e 0x2b1405482af0805 0x6fc0fc8657009a)) (q (w 0xd40148271103a 0x3bc445404d8002 0x100c07289ac8153 0x103c2be80a901da) (w 0x207401481f9009a 0x9c40008657037e 0x24bc1f4404d806a 0x1360a1804c8153))) (q (q (w 0x1340df81f90055 0x36e02787ba8057 0x8f42be8289182d 0x37e01484c30106) (w 0x108c149819f0f49 0x1f0c0ac888d0f86 0x207401480df01b6 0xac02681bf006a)) (q (w 0x9c401481128057 0xcfc418404d8056 0x2b5c4a180db85da 0x159c40384bf124e) (w 0x4014888f00a6 0x136015804d006a 0x6fa06fc2571ccd 0x20740268037806e)))) (q (q (q (w 0x102c0d0402b8056 0x13656281b91a22 0x3963ce813b0fad 0x149453940ef8106) (w 0x44e02a83b506f6 0x6fc447804d01de 0x401a85790286 0x68a026c2710056)) (q (w 0x39c00486af0066 0x1a5c16186bd016e 0x2dbc10089cb04a6 0x1b8c4438e3d05ea) (w 0x2ec239876f0ec2 0x221440e80291da6 0x250a077c04d037e 0x269c2a98adb09be))) (q (q (w 0x27c235822b0412 0x15401a80010586 0x5043e1409f8056 0x3bc0af411f8f4a) (w 0x221476980550002 0x3be440802b037e 0x16c06fc4c301bd 0x4211809f0512)) (q (w 0x1b8c0df80ef006a 0x38f204fc81d08e6 0x20c0db412f9396 0x4bc30687788107) (w 0x13bc04182f50cc2 0x1dbc37184c30ab2 0x11cc371812e8107 0xa404f808313d6))))) (q (q (q (q (w 0x6fc0778035103a 0x2204026802b08e6 0x2b140dc805a809b 0x20e44784730dc6) (w 0x24cc1768b191539 0x18ac0af852516ae 0x1544f2888501ca 0x207404184730dc6)) (q (w 0xac01a80290002 0x2bc2015c04d037e 0x201c4ae84bf0b52 0x3b9460d856707e6) (w 0x6fc000802b00a6 0x13401a84730e92 0x1ef409b87d88003 0x600088808057))) (q (q (w 0x207401481fd1c79 0x13400084730dc6 0x3b4c4408001837e 0xa24056404d837e) (w 0x1340df80350002 0x1443eb40019102 0x1366cc8000806b 0x206c184815d045d)) (q (w 0xa542be865716ee 0x7dc0f983eb0dae 0x4440df804d0662 0x2bf2028c0010b86) (w 0xa542be89ad02ba 0x1f22029c3eb0dae 0x170c0294083827e 0x6fc026800100a2)))) (q (q (q (w 0x14e2e2800080a3 0x25204fc7510f39 0x214c43680ad892a 0xa5402686e5013e) (w 0x4f4041409f837e 0x16cc54f80eb0856 0x1c7c2be856700a6 0x7dc0f9845111f2)) (q (w 0x128424e804d0662 0x14d40568853012a 0x11cc3718029013e 0x14413881bf052a) (w 0x3ac781808280a3 0x1274250805101fe 0x7dc04f8535012a 0x15f447c86e303e6))) (q (q (w 0xa422884730662 0x22140df8295009a 0xd444294051801e 0x206c20f826680a7) (w 0x20e028804d0cae 0x20c3b580ed0fad 0x11cc37182950dca 0x13402883eb0dae)) (q (w 0x221400085c3037e 0x2562f186688107 0x24cc246847d0c1a 0x27e14a852516ae) (w 0x27c0728ac500b5 0x1b8c0df8083103a 0x146000805108e6 0x2212041c1990f59)))))) (q (q (q (q (q (w 0xa8c193405180a2 0x3ae1a6804c813f 0x97c40a85e1154d 0x3ac4bc81ef04c2) (w 0x14400082710ace 0x261a028c0010b86 0xa418940ed895e 0x14423986e304e2)) (q (w 0x3fe26880e481df 0x2182028c051110d 0x15c14b412f828e 0x21b44218699022a) (w 0x7cc1f487150e4a 0x1b9c145832f03ee 0x214c2e284730dc6 0x42b3827102fe))) (q (q (w 0x2074028804d01d6 0x4bc4364057837e 0x3bc0288057025f 0x1eea02bc1bf103a) (w 0xa2409bc79d01be 0x14402786e7190e 0x1340df805701de 0x11cc37180eb103a)) (q (w 0x2212028c00f009f 0x1340df8877014e 0x21c14480de80af 0x134443b80ff00b6) (w 0x1b8c0758001103a 0x13402b81bf08e6 0x42e1804f00a2 0x1e740a087ba8003)))) (q (q (q (w 0x13e0008808809b 0x14644389cb065d 0x53202bc0d710d9 0x207444088770ce6) (w 0x6fc44284730e92 0x34fc343405b8af2 0x2f4063804d0012 0x24541e5408790da)) (q (w 0x16c05c8086814f 0x13c06681bf009e 0x1a4202dc5c90b8a 0x2f405240d79f36) (w 0x6fa06bc0cd01ae 0x35c2a080cd010e 0x35e5168bce810f 0x37e61f8cb90509))) (q (q (w 0x24122844b0d09 0x15e2075c0cd036a 0x35c5754037806e 0x4bc44340d781d6) (w 0x3340da869081d7 0x3dc52640ef809e 0x34540ef860d059e 0x1acc1448ba902aa)) (q (w 0x1b2402786c50b5e 0x3bc02d857907d6 0x3be40e81bf1102 0x3bc01bc0371039) (w 0x16c06880d681df 0x3bc2b3804f006e 0x351a01bc5c50b92 0x21c404405b856e))))) (q (q (q (q (w 0xde01480370002 0x21e0f181c107c9 0x13a06bc59b03b1 0xdc42140ef81a2) (w 0x149c05e8d5681ff 0x220402780ef01fe 0x18ec0c1412f90da 0xaa209dc3fd03fa)) (q (w 0x3cc209ec3771dba 0x2b3c0f4413f806e 0x208c0a580e9104a 0x3a601b812f0052) (w 0x6fc074812700a1 0xb0a074c12f0052 0x13c074814396ca 0x20f415e863c81d3))) (q (q (w 0x8e42d88598828f 0x52e1db814706d2 0x1c540778853017a 0x13c01b80e907d2) (w 0x22ac4f340e99102 0x14401b8985126e 0x207402781bf0286 0x3a4077812f0052)) (q (w 0x209c4c9882a8287 0x221a0a6c0370052 0x7c40ea832f0d8a 0x534004803d13da) (w 0x31c0688853015e 0xb0c03880bd019a 0x9b401b83e90e2a 0x28ec29840af81d2)))) (q (q (q (w 0x13241038cab091a 0x204440988170f1e 0x11cc3a480370052 0x31c1ac8008829b) (w 0x1e4c2f5832a82af 0x1e5a0acc0370052 0x5644c987d112c2 0x5340df80cd02ae)) (q (w 0x13c05780d110a6 0x50c07483e90e2a 0xdd2057c88110ee 0x3e43dd40e98a26) (w 0x50e4478aea81f3 0x53616180cd1279 0x272c655869d14f5 0x1e7442187d71b7a))) (q (q (w 0x220abc0370052 0x20720acc37111ea 0x5340abc1bf02ae 0x13c2b3889b02b2) (w 0x272a0a6c881015e 0xa2442581070586 0x8f40df82490afa 0x226c014899f01d2)) (q (w 0x53402788810412 0x34e2074c0af025e 0x190a083c0c706b2 0x2f40688c0f03d2) (w 0x536411881b0b1a 0x754048c3a30121 0x2b644a38d1106c2 0x2b6a0acc071111e))))))) (q (q (q (q (q (q (w 0x8f4323815b8456 0x3440738a2902b2 0xa416180bd018e 0x1420afc12f020e) (w 0x57c0ab40518052 0x6fc0a681070ace 0x3a405784730ec2 0x30a0abc881009e)) (q (w 0x223c1ba814310a2 0x1aa061c567053e 0x11c6878089002a 0x1d416180bd007a) (w 0x81c028878e802b 0x31c42580151102 0x9242be81f10512 0x41c0618831047a))) (q (q (w 0x3a4057812f0052 0x560ab8037009e 0x23d4275804500fd 0x11e28a80f51542) (w 0x90200ac13f0029 0x14635985af05e6 0xa2460d82811a21 0xa435985af047a)) (q (w 0x9bc326406b8846 0x162c66883d50136 0x37ec2e98361186a 0x3a546a383f31a92) (w 0x26e0fc80148113 0xec0958525110d 0x31c6478da30082 0x2f40f4867300a2)))) (q (q (q (w 0x1acc2d782ed0512 0x6fc0278015025e 0x1aca00ac8810136 0x1ac044881d1e06) (w 0x1acc2d782ed0512 0x5409781bf03fa 0x5644080370136 0x16640a3403b801e)) (q (w 0xe144a38127091a 0x1dd42a788868083 0x1040df814d0fae 0x1c7c45186dd12a6) (w 0xfa424384890e2a 0x266408380bd006e 0xec00080151012 0x2f451481588083))) (q (q (w 0x8f40ad82d680a3 0x122405386dd00a2 0x41c4cc8041037e 0x2f406380e70ace) (w 0xec02a80290586 0x400a8809019a 0x1eec1528e3c8083 0x3cc40204051910a)) (q (w 0x2f40264041806e 0x544048041037e 0x391c51c40418002 0x251c06c8a2914e6) (w 0x2f41e5805100aa 0x11cc37181bf03fa 0x7e406688af0052 0x5440480410076))))) (q (q (q (q (w 0x2f4404406b8002 0x36b434840898002 0x223c68884cb0746 0x14204dc0cd128e) (w 0x26c028c4730dc6 0x2240df81fd0796 0x22bc01d81f900d6 0x10402a8029019a)) (q (w 0x1ae00080151012 0x44c01480511039 0x7e46738089037e 0xa4020806b0076) (w 0xee4408015006e 0x10605e85430149 0x104028c0bd11bd 0x440480290083))) (q (q (w 0x26e277855880d7 0x29e094810f0a59 0x22a015c02b1065 0x193c1d284b91a22) (w 0x343c018408b8c9a 0x22c3108ee51a22 0x240348a5d007a 0x2f4211831d018e)) (q (w 0x19247334031819a 0x39c053403d8c42 0x2f4388408b94ba 0x440480290846) (w 0x2be00a803b00d6 0x16c026c04d037d 0x54404803b00d6 0x20a00ac0af0002)))) (q (q (q (w 0x45408d403b8052 0x2be6cc80148107 0x1892061c60f0bed 0x2214421879d07fe) (w 0x3e43eb40e990a6 0x43e0df80f9903a 0x44e44280cd007d 0x46e3ce81db0fad)) (q (w 0x13c089c11310d9 0x4ae00a85c3024f 0x3e2097c5c30029 0x11cc37181bf158a) (w 0x7c401287c2827f 0x9245f28189054a 0x8f41eb83d90afa 0xa409f85331a1e))) (q (q (w 0x1dbc57684ef1b32 0x26640df84730a86 0x5421388091d36 0xc92012c12b0002) (w 0x6bc3ee890d00a6 0x150c012882310ce 0xfa43b786a10e3e 0x2664277847307d6)) (q (w 0x5474d80011012 0x1142b640258256 0x2db42ac88f50012 0x3d40638aa10ab6) (w 0x3e4022c0150a2a 0x5451b81bf009e 0x221423986e30256 0x1e3c0f489ba80a7)))))) (q (q (q (q (q (w 0x11cc371816e81f3 0x3f46438786827f 0x11cc371813f054a 0x4fe08d881c81fb) (w 0x5364158df90f5d 0x24cc5b684711571 0x3e407e852502af 0x31c4298009029a)) (q (w 0x540148aab03ba 0x11cc37180af004a 0x13c06683e90e2a 0x3e20acc12b00a6) (w 0x6fc0afc11b017a 0x9423986e302b2 0x96442804f015e 0x150c014804500a1))) (q (q (w 0x1420acc0011012 0xa400088090a86 0x144555814c80a3 0x20dc228871502b2) (w 0x2bc1c280150052 0x377446f4051804a 0x20240638029017a 0x16c20a6c001004a)) (q (w 0x51c1db859906d2 0x13e455787b0828f 0x19846fc823709f6 0x183c17a836d03ce) (w 0x5661db80370052 0x2aac014814502ad 0x1dbc0ac4145802a 0x114423987150ec2)))) (q (q (q (w 0xcc0a2811f0052 0x33445780090076 0x144063838500aa 0x53402280151556) (w 0x2bc00080251012 0x5046ee87a28067 0x53455580330f82 0x202400a80c700a2)) (q (w 0x92019c001004a 0x2444687403b801e 0x3a6c21380d91442 0x54000880900aa) (w 0x940148089098e 0x2022012c03b0066 0x94019c001019a 0xee083804e804b))) (q (q (w 0x20b43d783ef0f21 0x11601b8029104e 0x1ec43c38ba70f71 0x1ed44c987b880a3) (w 0xf0c0e140898f62 0x18f42028409190e 0x7443c9845309ae 0xfa438a86e31026)) (q (w 0xdc2398725008a 0x75c2b0404590a6 0xffc1f6805081b3 0x393c02280d900c6) (w 0x11cc39281110012 0x214c01b84ab0e0e 0x170c06880c710da 0x54268806b017a))))) (q (q (q (q (w 0x33401d804f004a 0x58c3eb403b809e 0x9451e8014808b 0xd6239803480a3) (w 0x193c11282630459 0x1bc206cc0150cee 0x1bbc21c845b00ca 0xe9c5aa88770892)) (q (w 0x13bc1e183f909ca 0xfa438a845309ae 0x364436848d10a6 0x3fc40e80350512) (w 0x2bc02780ef037e 0x362032c0250076 0x14d2077c03706c6 0xadc01a865f1f46))) (q (q (w 0x11cc37180290512 0x194068885301de 0x94057803b037e 0x1460288065809e) (w 0x12fc4938e9b027d 0x2bc00a81bf00ca 0x2072032c0250076 0x19406c8289006a)) (q (w 0xec057804f037e 0xa240774035804a 0x6fc01a823d0afa 0xa402880d110a6) (w 0x13c01280af0076 0x1dd40458008806b 0x31c01981bf076a 0xe14035805b147a)))) (q (q (q (w 0x54012804f006a 0x9600a85c30076 0x2212019c55710a5 0x267c23986e3021e) (w 0xd600a8127146e 0x3f45ab872f1265 0x150c0df888501f2 0x11cc3718aab020e)) (q (w 0xee0278015024e 0x249c0348b4f0121 0x3a6c21389470012 0x9456c8015019a) (w 0x11cc371815e80a3 0x343405e84ca80b7 0x31c2ae8aed00a2 0x16c74d84270022))) (q (q (w 0xd401d81bf015e 0x13c0938567006e 0xd60978015004a 0x4ac55585430099) (w 0x5400080351012 0x13605e83b48077 0x6fc53780c700a2 0xd4404812b0076)) (q (w 0x2882028c0150002 0x202402a8427017a 0xec0288d0f0002 0x540958053006a) (w 0x202401d81bf009a 0x48a000c001006a 0x112201ac3470242 0x3e8c40d84d91b0a)))))))) (q (q (q (q (q (q (q (w 0xdc40c88130f5a 0xee1f4871510a6 0x146c15482b50b45 0x321c3ce405195a2) (w 0x36640358ddd110e 0xec23986e31136 0x3d405e8051037e 0x5453785c301a2)) (q (w 0x1460128001009e 0x137c42382b70075 0x6fc1ba86030a32 0x542e18a6f01a2) (w 0x1440128001009e 0x7cc12c89188077 0x141c28b81150302 0x8f4412857d0492))) (q (q (w 0x206440987c90076 0x36640df806b0052 0x1b8c01b80d110a6 0x13c239876f0e4a) (w 0x114a01dc051002a 0xadc29a876b162e 0x13bc28c88470512 0x6fc035802906ea)) (q (w 0x11cc3718a6f01a2 0x400a8025009e 0x21b2029c03b00a2 0x15f41448887008a) (w 0x14401d8053047a 0x40df806b0052 0x1ac04f80ea8077 0xdc00a803b037e)))) (q (q (q (w 0x180a022c001004a 0x114075805181be 0x6fc0358567103a 0x31c01280010076) (w 0xee00a85c3009e 0xca4537899b15d5 0xdc014809f1dca 0x5400080250c12)) (q (w 0x28f401d4037809e 0xc2022c0150002 0x14e2be811b0512 0xc4576803d13fd) (w 0x14c02a804d084e 0x13c0df8567103a 0xdc11e8025015e 0x401d84d1008a))) (q (q (w 0x542e18029002a 0x25c200ac2cd0003 0x30ec17581ad1566 0x196c16940258002) (w 0x272c3ce8249118a 0x20c423987490e4a 0xc611d80008053 0x201bc30b0001)) (q (w 0x2354000403b862a 0x1160848000807b 0x2026c1050001 0x3cc000404f85be) (w 0x16e080800080a7 0x2032c2e50001 0xb9c000406985d2 0x22e18d800080d7))))) (q (q (q (q (w 0x2048c2eb0001 0x330400040af85c6 0x37e188800081b3 0x2075c30d0001) (w 0x6ac00040ef848e 0x3d618c800081e7 0x207cc3170001 0x259c00040fd85c2)) (q (w 0x40659c800081ff 0x2082cc410001 0x29e400041078d86 0x43e10a80008213) (w 0x2088ccd90001 0x29ac0004115945e 0x47e6bb80008237 0x2090cddf0001))) (q (q (w 0x37ac00041238452 0x4ae1188000824f 0x2097cf5b0001 0x24b4000413f8542) (w 0x51619680008283 0x20a6c4610001 0xafc00041578562 0x57e4df800082b3)) (q (w 0x20b0c2d90001 0x222400041639212 0x5be190800082d7 0x20bfc33d0001) (w 0x8fc0004181968e 0x6662de80008313 0x20cfc4770001 0xb400041a1850e)))) (q (q (q (w 0x68e57c8000805b 0x20b9c1730001 0x269400041ab9532 0x42e0858000835b) (w 0x2037c06f0001 0x83c00041af8fc2 0x6e63fb8000836f 0x20dec9890001)) (q (w 0x34c00041bf995e 0x706477800081a7 0x200ac0150349 0xdac00041a58792) (w 0x7360e680008387 0x20e7c6310001 0x25ec00041a7834e 0x7600e800083a3))) (q (q (w 0x20b3c1670001 0x184c421400198d2 0x1f620eac8870fae 0x20cc437888d022e) (w 0x9943288008822f 0x266c1d941d7888a 0x26c422281d70c66 0xcd443a41d794ee)) (q (w 0xf3429387cc83b3 0x77e115806a83b7 0x79e06c801d0381 0x15e44b880a315d1) (w 0x7a60d281cd008a 0x21820f7c4f70a59 0x279405641f58a5a 0xa62056c8851062)))))) (q (q (q (q (q (w 0x80603e81331a16 0x2b44294205808a 0x21b40d381a51012 0x214c6cc80f0815b) (w 0x69405684730e4a 0x3c43682050af2 0x20f40f787cc815b 0x13402d8d3881e3)) (q (w 0x2b608980ac83df 0x940e68c430381 0x4ca012c579008a 0x7040df4113808a) (w 0x1d44b8803d0896 0x15e402280250226 0x220424b8098804b 0x366439088430f76))) (q (q (w 0x214c2bc80250176 0x2c2012c86d034a 0x7040d14075892e 0x214c03a8089016e) (w 0x15e40d283e90e2a 0x70c01e4099804a 0x44e0d280b715b6 0x35407780a30aa5)) (q (w 0x159c0d280990226 0x1d40444099804a 0x59416185688227 0x2ec0898d9900a2) (w 0x2643928715000a 0x15e42b3847307d2 0x940d28853015a 0x59627781f48133)))) (q (q (q (w 0x3fc38a80bb0225 0x9404c857907d2 0x1ba20e6c1a510a6 0xf426d84530176) (w 0x36640288adb136e 0x6940568567039a 0x16c0268053004a 0x9643685790132)) (q (w 0x9204cc38302a5 0x79c0004025801e 0x15f414480c70342 0x4fc06c801c8003) (w 0x20c400082ed00d2 0x601280ad0042 0x4aa09fc0c71095 0x14c417681f113de))) (q (q (w 0x13401088310afa 0x4fc0f3828900b6 0x94000804d00b6 0x940108041015a) (w 0x143c22084e88003 0x10601b8c4c804b 0x26606c81b90131 0x54a056c2ed03bd)) (q (w 0xa740a340d98236 0xb0c21488851a1e 0x157450c81a7034a 0x101208dc559026a) (w 0x218421a811b091a 0xfa438a88530af2 0x25c0a3411b834a 0xa6c099888500f2))))) (q (q (q (q (w 0x1c542bc8853034a 0x4ae0f481a507d2 0x4ac073809b0a59 0x7a443088530002) (w 0x164404409b834a 0x121c08d809b091a 0x6940f488530002 0x1e406a40599b32)) (q (w 0x24204dc1a50266 0xdec01e80b70382 0x4cc0a68d0f00f2 0xb0c0d281a70386) (w 0x2dc14c8132807b 0x29cc508860680f3 0x26c1bd80ef0146 0x45616181a5022a))) (q (q (w 0x290a08dc7e71015 0xd1c30a88370876 0x9e4115806b05da 0x1d8403c840f0236) (w 0x11cc38a86ed0dae 0x69442983e907d6 0x81402c8001007a 0x3fa01ecd990af2)) (q (w 0x4c20b412b8176 0x1c4097837919fa 0x6940d38d0f06f6 0x4d60ad846a80e3) (w 0x11cc3b0840f0236 0x40958071034a 0x15e42b3820500b2 0xf402d804d00a6)))) (q (q (q (w 0x366408a403d9b32 0x1e41348d0b028e 0x1f444283e90e2a 0xf40d288530002) (w 0x4d202cc12b007b 0x14c0008071081e 0x1c54404814b0ace 0x15e4026805b07d2)) (q (w 0x214c02c803d008a 0x36201ecd99034a 0x1660dc83830132 0xa4c20880ad08d5) (w 0x214c40488310112 0x69410083e90e2a 0x1e401e805900fa 0x20c44f5846a80e3))) (q (q (w 0x22603c809a80fb 0x41c0a281030209 0x50c02c808901de 0x69400080710212) (w 0x366401e85670402 0x1c64d7841080b3 0x54c07581b106a9 0x22601e81b90706)) (q (w 0x156204ccb210a59 0x39c058848d02ca 0x214c02c8579008a 0x115204dc001034a) (w 0x26443487d110f2 0x1eea056c3eb0dda 0x50c418812b00e2 0x224000809b1b32))))))) (q (q (q (q (q (q (w 0x114029803d0ace 0x16640481a500b2 0x12342ae83f30195 0xfa438488530162) (w 0x284051805f0aa6 0x69403c813304d2 0x8142bc80590002 0x12d42ac405f8ace)) (q (w 0x20c43ba852d09de 0x39c0d288530256 0x8ac03e407180a6 0x224038812b15b6) (w 0x2024000805f00b6 0x8141f4871500b2 0x60d2803d0ace 0xb741c084311075))) (q (q (w 0x13bc493890d02f6 0x214a01ec3e90e3e 0x202cc8610132 0x40f7829b13ce) (w 0x20e4159882a8003 0x60fc800080bf 0x1932038c2890415 0x27c400a40799592)) (q (w 0x57427840158376 0x12ac49881e080fb 0x229438180868113 0x232419986e30b16) (w 0x37e43e1408783fa 0x68204dc8691126 0x682051c2b502d2 0x21c24682890b02)))) (q (q (q (w 0x682065c3fd1216 0x1cc414486c90dfa 0x21e0fe80cb010e 0xd1a01dc03b15a9) (w 0x7cc0fb811d05fe 0x53c0c640838106 0x16bc14481a102ea 0x53c57b40cb8002)) (q (w 0x3660d0822302ea 0x40da81d102ad 0xbb40c080088207 0x2a5208ac0010d66) (w 0xc6037816f0062 0x21cc43388db1125 0x8417b882c8237 0x4cc00c807e823b))) (q (q (w 0x4fe07f8b24826b 0x43a0a1c0c9019e 0x51e000814598d6 0x209c41681eb1a2d) (w 0x92c03582ed0d66 0xfa447c8147000e 0x214a0a3c03b0002 0x27ec57441438286)) (q (w 0x42e00080450216 0x76c3db8af51059 0x20a7c3eb0dda 0x1dec1b0415b9e62) (w 0x5fc4c2894d0012 0x51c44041658002 0x465280d702ca 0x92c087414790a6))))) (q (q (q (q (w 0x51c0b2c003000a 0x3fa0a3c03b0002 0xf6c3374169819e 0x92c04e812d1676) (w 0x51c0b9808b169a 0x442980d702d2 0x21a045c03b194a 0x20a4427879500c6)) (q (w 0x2c342b4883b10aa 0x404580a302c6 0x512043c15b0286 0x5940008b25000e) (w 0x35540a7408b8002 0x202407f80bb0686 0x40de808b008a 0x22e1f488f908f2))) (q (q (w 0xbb4044833f1de5 0x92c0d1806b033a 0x14635409d99ce 0x404e8007021e) (w 0x1fbc0c180f081af 0x57c0ce808910da 0x14c418833f05da 0x15a406b80e7008a)) (q (w 0x22e000808b19ce 0x3c6000802d021d 0x30414488c90685 0x16c07f8831191e) (w 0x40de810b01e2 0x22c051816308f2 0xfa41f588f90dda 0x21c31a856b0076)))) (q (q (q (w 0x22e01d80d6810f 0x21e00080871e61 0x3060008c6b02ad 0x54407040d794ba) (w 0x55c0d1824b01e3 0x297406b80050217 0x1d2c0d140d78002 0x272060c0c1000e)) (q (w 0xc00281a301e2 0x27600080d70182 0x3ea060c06d0265 0x345c0ec40f1833a) (w 0x45c47c86b30bca 0x14c4db813907d2 0x274087c0e7008a 0x20b204ec0870002))) (q (q (w 0xa641988390052 0x1a403580f30241 0x339c014834905da 0x1a61f586ed14ba) (w 0x27404380a30012 0x27406380cd0002 0x5543f781e280d7 0x339c01481a10196)) (q (w 0x240348a5d056a 0x1ac1f580c70d92 0x3340008087013a 0x4043810f013a) (w 0x1a60e780088053 0xbb40c0406b8052 0x2760fe80878492 0x1f0c3de88ad0f4d)))))) (q (q (q (q (q (w 0x203a065c96f0526 0x20c2087c0cb0f8e 0x1ac4408001013a 0x1ac03d813280d7) (w 0x7ac296409d8052 0x22ea090c82d1056 0x230c337808d002e 0x5bc0af86290392)) (q (w 0x16bc17682891ec2 0x405d83430d66 0x33c03d8053009a 0x16c01d824b008a) (w 0x3dc13a868e802f 0x19bc30684f109de 0x57c0e488e1033a 0xcfc0c582ed02de))) (q (q (w 0x23e4090801719ce 0x39c01d824b07d2 0x33c429805b00a6 0x274022800101fe) (w 0xc0c3e840178052 0x48429686b310d2 0x214c00b89b7022e 0x11402980e7019e)) (q (w 0x5e000809d01fe 0x21bc465852d10c5 0x5c066806a8053 0x4ec4ab4017801e) (w 0x5c42b583dd0b5e 0x4035c8811062 0x2dc08c407b802e 0x73c004888103fa)))) (q (q (q (w 0x1ec00b80011062 0x20b42ab88b080f7 0x6aa046c3e90e2a 0xdf417688630456) (w 0x4a404683d10b5e 0x2ec4298d3d081e 0x5c000807b019e 0xdcc31d88b280f7)) (q (w 0x23e42d789571d86 0x232c1b9408d87d2 0xfa447c808d10de 0x7f405d8118811b) (w 0x114c05f889e813b 0x21bc01488cb10a6 0x14c07f8831013a 0x403d80e7008a))) (q (q (w 0x1ee4818029802e 0x1acc17680d30229 0x2204014807b0002 0x20f40c8883a813b) (w 0x2e42b5813b1092 0x5c00080d110da 0x220404e807b0052 0x37042e480b880f7)) (q (w 0x1c5406880bd1a96 0x1ec081801707d2 0x7bc01480cd0052 0x3ea00bc00f0052) (w 0x6740d140299e0e 0x29742e188310052 0xa600b80010012 0x44a03dc00102fe))))) (q (q (q (q (w 0x170c43683e90e2a 0x2dc064885300f6 0x5a014c0170052 0x42c000407b8b86) (w 0xa4001c0050006 0xfc2ab88588053 0x15f41528872807f 0x352c08e803f0f6e)) (q (w 0x4340df80bd005a 0x34c17680f501a2 0x170c000817f0012 0xfe0148017019a) (w 0x21cc43a80c30f6d 0xb46a58033105a 0x12c17681bf017a 0x34457485fb01a6))) (q (q (w 0x401f80cd02fe 0x2c442940338052 0x58c33b803f891a 0x2406880570b86) (w 0x3342e1800102c2 0x276068802880af 0x279c0a980f30121 0x36415682b5005a)) (q (w 0xcc02b80010b86 0x1b1a058c0170052 0x352c0048dc114ba 0x23e438a80bd018e) (w 0x15c04e80b107d2 0x33400b80290066 0xa600b85c50052 0x21b403a80bb0f75)))) (q (q (q (w 0x3fc03d816910a6 0x15f2014c029008a 0x17140144033935e 0x10c0d14017802e) (w 0x5e00780168053 0x64039809711bd 0x5a02bc1cf0266 0x4bc0a940178046)) (q (w 0xa408540739efe 0x7b43328d248053 0x3b41ae89f90b3e 0x4257808b121e) (w 0x22203ac01706a2 0x9ea03dc1191de6 0x20c41de808b84ba 0x1ec67385c31012))) (q (q (w 0x103c1f586ed0dae 0x3cc0258a4500ea 0x241a881a3033a 0x12e00b87bb0002) (w 0x29f44a28d491585 0x6143d04075895e 0x1bb43a482430196 0x339c1f584731012)) (q (w 0x5c00080750b16 0x15f435c87a480eb 0x20c4144807b8dca 0x2af420d889d013b) (w 0x1d42e1827f163a 0x2c940008017095e 0x1ec41840758096 0x45928075081e))))))))) (q (q (q (q (q (q (q (w 0x1d5c3cf404b8096 0x20c414986e50b5e 0x1eec025880903ba 0x72a025c001002e) (w 0x3b7c0fd88090d3e 0x20c203ac83100f6 0x12c06a40b1821e 0x28605081568097)) (q (w 0x12e0258001000e 0x16840c38a5f0dfd 0x3cc40d08281130e 0x28e00080a3056a) (w 0x1552018c0db0061 0x24dc47b8467012a 0x1eca04ac51f0a26 0x2e642c879503ca))) (q (q (w 0x170c41880950296 0xfa438a80311282 0x297400081630146 0xb40574031802e) (w 0x6840aa84f1033a 0xcfc29882ed0512 0x362016cce71062 0xb426885c3013a)) (q (w 0x49a016c001002e 0x1f5c00680b3033a 0xbb4138844f0602 0x15ac0a5400d84aa) (w 0xbb40698887001a 0x20c419f85310172 0xfa438a8a5d19ce 0x3606883eb0d92)))) (q (q (q (w 0x7ec3c382a50f45 0x1d84101807b089e 0x365c2f3409588e6 0x11c04a87c31126) (w 0x2e42e1814b0172 0xfa438a800d1062 0x2452e8031005a 0x400b804b01a2)) (q (w 0x2c2004c04b018e 0x22006c3eb0dda 0x21c418402d80d2 0x45e485c519ce) (w 0xc004c02d0012 0xa2001c009019a 0x405e8133016e 0xd3c43340038006))) (q (q (w 0xa2004c8030f6a 0x401081330192 0x35464680a0805b 0x640108001005a) (w 0x84014402d8266 0x4099802d016e 0x29744f380d6805b 0xb4001836f0063)) (q (w 0xc05e80288007 0x64000807f000e 0xa003c0310266 0x6400381cf012e) (w 0x1e07f80038266 0x43a014c05f0f95 0x32016c3eb0dda 0x2643ba400d80a6))))) (q (q (q (q (w 0x2b44044031870a 0x3a6c2e187db10a6 0x39c4188031001a 0x34e402980451a1e) (w 0x13400b80010cea 0x3e0a006c00300b6 0x22433780cf007a 0x5bc032819d0392)) (q (w 0x92c418833f05da 0x339c07f803b0016 0x131c00b805b01ce 0xc0228053001a) (w 0xa4c045403d8002 0x170c40487bb077a 0x1b5c376800d007a 0xf6000883107d6))) (q (q (w 0x3b7c40483bd0f75 0x1bb4418803d00f6 0x34263800107d6 0x3fa006c00300a6) (w 0xc00b806f003a 0x34402c401d801a 0x74029804501ce 0x286a006c003001a)) (q (w 0x14b42778e9b0332 0x7651488530012 0x39c1a8894703de 0x5c0068003008a) (w 0x20c40188032807b 0x11402980e7081e 0x16c026803d1a72 0x1e72018c00d0006)))) (q (q (q (w 0x420788310dca 0x14c01884c7001a 0x334003400d8006 0x20a2006c00d0063) (w 0x1bb40a440298052 0x4ac001403387d6 0xf60db800d801a 0x343c0be803f0421)) (q (w 0x11e0808152807f 0x6e4039404b9c3a 0x3ac50a815e80b3 0x14c01f8a9b02a6) (w 0xf401080590372 0x3400b8003008a 0xf600681b90096 0x2201fc2b30135))) (q (q (w 0x39c0108853014e 0x114006803d002e 0xc07f80cf0006 0x71c006c0030256) (w 0x1714006403d802e 0x308c1a8801c8097 0x34001804501ce 0x14ac418401d802e)) (q (w 0x1bb400e84c719ce 0xf4029800107d6 0x6dc02580310006 0x43c0678028803b) (w 0x11441f5871f0dda 0x17fc26380e701fe 0x40f78053008a 0xc00b800d003a)))))) (q (q (q (q (q (w 0x2852006c00d0b8a 0x1e43bb401781fa 0x54c1ab81930372 0x840af80eb1636) (w 0x3400180170372 0xfc0044029803a 0x1c5438f80cf10a6 0x843eb800707d2)) (q (w 0x39c00e8029001a 0x4ac001804500a6 0xa4c3ff40038006 0x20c43f40078f62) (w 0x36772813c8013 0x56200ec00304ed 0x14c52e8269000a 0xc00080a511be))) (q (q (w 0x114222851e800b 0x6540c780928053 0x160c2ce89a9154e 0xbb40a983db07a6) (w 0x16a433681d31472 0xec00e86890022 0x22040fe80551dca 0x2c0a00ec0010006)) (q (w 0x13bc5f8862117ba 0x1ad455b8a8506c2 0x11422288e9051a 0xc602a80030002) (w 0xf602a8f331605 0xc401e84e10f75 0x21b400e88810002 0x479888431062)))) (q (q (q (w 0x125c27088fa803b 0x220443688430f76 0x214c0008831000a 0x16bc440401d803a) (w 0x7420780050063 0xc1200ec8310002 0x26ac208808500c2 0x1b5c02a80010526)) (q (w 0x202401ec7bb07d6 0xfe001809f0b86 0x20144b982930431 0xd2025c0010f6e) (w 0x1c5c38686ed0e4a 0x10ac02e848d080a 0x343018289058e 0x1c94004400d90a6))) (q (q (w 0x11cc2e0854b0dc6 0x202400087bb092e 0x214c0c48a6f001a 0x170c418803f000a) (w 0x21b4421801d0006 0x44455a88b88013 0x170c00e400d808a 0xfe105816e806b)) (q (w 0xf402ec001004e 0x202402a857d05da 0x103c00e8831006a 0x96c67040358012) (w 0x7cc1e184650cb2 0x189423e85090fe6 0x46c2be85310096 0xf600084730e4a))))) (q (q (q (q (w 0x142be82ed02d5 0x12e4188009081e 0x9c2be82ed007d 0x170c01e40278002) (w 0x140258809004e 0x103c01a88531a96 0x16418801d0012 0x19a2004c0c101a9)) (q (w 0x3b942898a45079e 0x9a4418802d0006 0x267c022800102fe 0x27ac03d401d800a) (w 0x9a4418801d00ce 0xc74022800102fe 0x764048005133e 0x9a4013c0331061))) (q (q (w 0x74022800102fe 0xc09286b4805b 0xd6c64683b8806b 0x144c5228d250996) (w 0xc02280250052 0x75c004807a804b 0x170c4cf8567004a 0x9a400e840f005a)) (q (w 0x20c4001804502fe 0xcfa004c001000a 0x249c56b894305da 0x3cc44478807097e) (w 0x84a00ec0030002 0x9600480050006 0x108c014cc8d0269 0x11cc37180cb00a6)))) (q (q (q (w 0x14418801d004a 0x6f4263401d8002 0xa4c09b40258cea 0x7f44d7821b0512) (w 0xc04084230056 0x7400280251062 0x14c01440258002 0x7402a8025098e)) (q (w 0x17b200ec8090002 0x27fc1eb86450b72 0x2ac4cd8e930aba 0x6245378e9b084e) (w 0x18c76f40258006 0x131c03a807b000e 0x13442e18067004a 0x144188001003a))) (q (q (w 0xcc00040078012 0x1c014c831003b 0x20c40de86f88057 0x26ba015c02b005b) (w 0x18ac019c2ed0282 0x220400084730dc6 0x1c20788310056 0xbb402e88088057)) (q (w 0xac20788310afa 0xcc2be403d800e 0x1c2078831007a 0x2882016c02d0067) (w 0x1541da8d0f084e 0x9a41418106807b 0x14c082814101f2 0xac019802d007a))))))) (q (q (q (q (q (q (w 0x40028009000e 0x4ca002c8310006 0x6fc0d581c50506 0xc0cf4007808a) (w 0x262e28005800a 0x1eec00082930061 0x20c4001819f1012 0x14c05240098012)) (q (w 0x1064098402b80ae 0x247c1da8bc917fe 0x240158831037a 0xc742ff402d800a) (w 0xac4188a1d076a 0xc601680050012 0x11400380ef04d1 0x24001819f0002))) (q (q (w 0x5042ff83b48067 0x14004802b1062 0x2202004c033005a 0x24176862b0b8a) (w 0xc420784730dc6 0x4002819f1062 0x2601180058006 0xa342228a850365)) (q (w 0x75a015c0450006 0x84001800d01be 0x17240158212801b 0xc74113402b8006) (w 0xac2e48001008a 0x640ac402d800a 0xc0008133191a 0x2a200cc0050042)))) (q (q (q (w 0x2c8403187a9089a 0x210c43088810f3a 0x12ac38384891306 0xd4c03880648063) (w 0x84424680308067 0x39c07f800b00b2 0x214c0168d0f0032 0x170c2e4802b036e)) (q (w 0x2e002814d0002 0x275c2ac893914cd 0xae00184af13c2 0x5c56d804f0065) (w 0xac00c804500b6 0x14001800b0ace 0x5e02280348017 0x181c11583c708d5))) (q (q (w 0x442ac87bb15f6 0x5dc2538197023e 0x172400b80110ab2 0x1400180010b86) (w 0x3405540118016 0x159c00180011e62 0x340e789ce801b 0x3600580050022)) (q (w 0x4c0a9821d19f9 0x4bc03680e1035e 0x11407f8d0f06f6 0x170c2e48019009a) (w 0x6dc001814d0002 0xcdc43f4011800a 0xa2403e80c510fa 0xdc0d78353033a))))) (q (q (q (q (w 0x7c410e8153049e 0x4bc036801319fa 0x6dc001814d06f6 0x115c51083f30042) (w 0x1d240028a2906c2 0x34008800108e6 0x7c407840138016 0x41648355035e)) (q (w 0x5e00280210006 0x5c015c04f15b5 0x159c07f8013084e 0x288402d804d0022) (w 0x53400c80451a1e 0x1400681b70006 0xac0cb40138016 0x16c00985c50bfe))) (q (q (w 0x442b38019008a 0x24005800d036e 0x14001814d0002 0x1600280211012) (w 0x2e5479585190551 0xc01d80491dca 0x167c4c54009800a 0xc30189fd098a)) (q (w 0x7c047400b800a 0x25e430180ef00a2 0x201a006c0050006 0x4600280030986) (w 0x262a009c1670009 0x20542bd83d7172a 0x23c0e980f500a2 0x3cac09185c902a6)))) (q (q (q (w 0x40048ee50076 0x562004c003000a 0x4fa00bc1b50176 0x6600280b70176) (w 0x1acc0ea82ed0281 0x24418886d0002 0x7e0e78bde8013 0x220400280b70012)) (q (w 0x11400b40098052 0x5e00280030002 0x15a004c5c30011 0x3c00440218256) (w 0x3cc400b800c8013 0x3600480010ace 0x14a2007c00100d6 0x20dc4198791081a))) (q (q (w 0xa6673882d105e 0x255c441840d06fd 0x5c014818b011a 0x6f400c8ce7001e) (w 0x360048001001a 0x50400089af067d 0x34418833f05da 0x5b2006c0010032)) (q (w 0x1afc2b486a300a6 0x641a28ce7086e 0x341c288090042 0x3600480050002) (w 0x48c001800b00a1 0xc000809f1dca 0x26bc0fd897c8017 0x20243ce815d00c6)))))) (q (q (q (q (q (w 0x441888771086 0x2400685670016 0x3740cd400b8032 0x168432980e31062) (w 0x3e40bc8153058a 0x14c0a0813305da 0x1400181090016 0x242b38001001a)) (q (w 0x3e05f80048017 0xffc29b897f0675 0x20bc3c88827106e 0x3a41d84017905a) (w 0x640078853002e 0x1714004800b0002 0x8ac03b400b801a 0x4d409980430122))) (q (q (w 0x2024010805302ba 0x640058345086e 0x2600280010012 0x400880671e61) (w 0x42e180268017 0x2400289250016 0x20c425d8170801b 0x4492800b001a)) (q (w 0x14c2005c0050012 0xa24418801919ce 0x140048d470b86 0x170c418801d0002) (w 0x9404e400d82b6 0x28dc55580011a8e 0x26bc4af400f800a 0x1bb400788310032)))) (q (q (q (w 0x40068aab07d6 0x7c00580050012 0x20c2005c005016e 0x2b14005800d81ca) (w 0x3e00480050026 0x4cc2fe801b0b11 0xc0008045000e 0x14cc07c8140800f)) (q (w 0xe4c325800702a6 0x15742148d490b36 0x351c2ac8c051432 0xc00284c3073e) (w 0xbb44f2821a800f 0x339c00380e50282 0x3c00588090032 0x3cc400488310002))) (q (q (w 0x2aac00640078002 0x140048019000e 0x1405b801f0016 0x8c003c005017a) (w 0x2e1f080068013 0x188a006c21f008d 0x3ac4958763153a 0x5ac2888a31016a)) (q (w 0x1c0a68041035a 0x3e0028009016e 0x11f2008c0190f39 0xe42198015051e) (w 0x2241b28595110e 0x2a0c2ee83e3110a 0x6dc20080630f52 0x26cc1f4870910a6))))) (q (q (w 0xbc00181a90956 0x1c00280090032 0x1234421800103fe 0x5340db8d0f0422) (w 0x240038019001e 0x34440800b0022 0x7c00380050082 0x5016e)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h59 h61 h75 h79 h80 h95 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4039,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1197,Z2021,Z2958⟩,⟨⟨Z353,(R (R Z4158 u53 53) u117 117),Z353,Z353⟩,(R u75 Z1370 75),(R (R Z2195 u11 11) u59 59),(R u63 Z3268 63)⟩,⟨(R u79 Z656 79),Z1515,Z2342,Z3670⟩,⟨(R u18 Z981 18),Z1799,(R u119 Z2627 119),Z3884⟩⟩,⟨⟨⟨Z158,Z4062,Z158,Z158⟩,Z1227,Z2054,Z2994⟩,⟨(R u75 (R u65 Z446 65) 75),Z1410,Z2240,Z3339⟩,⟨Z716,Z1540,Z2369,Z3745⟩,⟨Z1037,(R u98 Z1839 98),Z2691,Z3915⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4108,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,Z2096,(R Z3094 u59 59)⟩,⟨(R u75 Z546 75),Z1438,Z2267,Z3538⟩,⟨Z794,Z1620,Z2435,Z3800⟩,⟨(R u18 Z1094 18),(R u34 Z1910 34),(R (R Z2804 u114 114) u117 117),Z3938⟩⟩,⟨⟨⟨Z304,(R (R Z4128 u53 53) u117 117),Z304,Z304⟩,(R u82 Z1319 82),(R u34 Z2131 34),(R Z3200 u61 61)⟩,⟨(R u75 Z599 75),Z1481,Z2311,Z3602⟩,⟨Z937,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2488,Z3858⟩,⟨(R Z1153 u55 55),(R Z1979 u55 55),(R u119 Z2886 119),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4045 u53 53) u117 117),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1210,Z2029,(R Z2962 u123 123)⟩,⟨⟨(R Z400 u80 80),Z4162,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1394,(R u75 Z2211 75),(R u63 Z3272 63)⟩,⟨(R u79 Z660 79),Z1525,Z2348,Z3686⟩,⟨(R u82 Z998 82),(R u34 Z1810 34),(R Z2644 u123 123),Z3896⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,Z1231,Z2060,Z3003⟩,⟨(R u65 Z452 65),Z1415,Z2252,Z3434⟩,⟨(R Z720 u80 80),Z1547,Z2375,Z3760⟩,⟨Z1052,Z1854,Z2753,Z3922⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4112,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1282 u81 81),Z2106,Z3113⟩,⟨(R u79 (R u75 Z551 75) 79),Z1444,Z2271,Z3543⟩,⟨(R u18 Z894 18),Z1630,Z2453,Z3826⟩,⟨(R u82 Z1109 82),(R u34 Z1922 34),(R u127 (R u119 Z2849 119) 127),Z3945⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4132,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1329 82),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨Z628,(R (R Z1497 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3617⟩,⟨Z952,Z1763,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3863⟩,⟨(R u119 Z1162 119),(R u119 Z1987 119),Z2901,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4050,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1214,Z2041,Z2968⟩,⟨⟨(R Z404 u80 80),Z4166,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1399,Z2226,Z3318⟩,⟨Z671,Z1530,Z2357,Z3719⟩,⟨(R u82 Z1008 82),(R u34 Z1815 34),Z2656,Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4074 u53 53) u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1242,Z2070,(R Z3016 u114 114)⟩,⟨Z497,Z1426,Z2256,Z3489⟩,⟨(R u79 (R u75 Z761 75) 79),(R u63 Z1560 63),Z2379,Z3764⟩,⟨(R (R Z1072 u81 81) u117 117),Z1880,(R (R Z2776 u50 50) u53 53),Z3928⟩⟩,⟨⟨⟨Z276,Z4118,Z276,Z276⟩,(R u18 Z1290 18),(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨(R u79 (R u75 Z557 75) 79),Z1455,Z2281,Z3574⟩,⟨(R u82 Z910 82),(R (R Z1654 u95 95) u128 128),Z2460,Z3833⟩,⟨(R u82 Z1119 82),(R u98 Z1942 98),Z2859,Z3951⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4138,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1341,(R u98 Z2158 98),(R Z3229 u128 128)⟩,⟨(R u79 Z646 79),Z1502,Z2330,Z3632⟩,⟨Z963,Z1777,Z2610,Z3874⟩,⟨Z1182,(R Z2006 u111 111),Z2922,(R (R Z4029 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4056,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1223,Z2046,(R Z2989 u50 50)⟩,⟨(R u75 (R u65 Z434 65) 75),Z1403,Z2231,Z3328⟩,⟨Z695,Z1535,Z2363,Z3733⟩,⟨(R u82 Z1012 82),(R u98 Z1829 98),Z2678,Z3909⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4078,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1256 u17 17),Z2080,Z3087⟩,⟨(R u75 Z541 75),Z1432,Z2261,Z3496⟩,⟨Z790,(R u63 Z1571 63),(R u63 Z2390 63),Z3774⟩,⟨(R u18 Z1077 18),(R (R Z1901 u97 97) u117 117),Z2795,Z3934⟩⟩,⟨⟨⟨Z288,Z4122,Z288,Z288⟩,(R u18 Z1303 18),(R u34 Z2119 34),Z3196⟩,⟨Z584,(R Z1471 u61 61),(R Z2299 u61 61),Z3586⟩,⟨Z926,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3847⟩,⟨Z1129,(R u98 Z1949 98),(R Z2880 u55 55),Z3957⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4154,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1364 u11 11) u59 59),Z2170,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z651,Z1509,Z2335,Z3639⟩,⟨(R Z969 u81 81),Z1792,(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z1189,Z2016,(R (R Z2938 u59 59) u61 61),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4040,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1199,Z2025,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z362,(R (R Z4159 u53 53) u117 117),Z362,Z362⟩,(R u75 Z1375 75),(R (R Z2196 u11 11) u59 59),(R u63 Z3269 63)⟩,⟨(R u79 Z657 79),Z1516,Z2343,Z3680⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),Z2630,Z3885⟩⟩,⟨⟨⟨Z172,Z4063,Z172,Z172⟩,Z1228,Z2055,Z2995⟩,⟨(R u75 (R u65 Z447 65) 75),Z1412,Z2241,Z3341⟩,⟨Z717,Z1541,Z2370,Z3756⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z1840 98),Z2693,Z3916⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4109 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,Z2097,(R Z3096 u59 59)⟩,⟨(R u75 Z547 75),Z1439,Z2268,Z3539⟩,⟨Z795,Z1623,Z2446,Z3813⟩,⟨(R u82 Z1103 82),(R u34 Z1916 34),(R u127 (R u119 Z2837 119) 127),Z3939⟩⟩,⟨⟨⟨Z310,Z4129,Z310,Z310⟩,(R u82 Z1323 82),(R u34 Z2132 34),(R Z3201 u61 61)⟩,⟨(R u75 Z600 75),(R Z1494 u95 95),Z2320,Z3614⟩,⟨(R Z941 u17 17),Z1746,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3859⟩,⟨(R Z1154 u55 55),(R Z1982 u55 55),(R u119 Z2888 119),Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1211,Z2030,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z401 u80 80),Z4163,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1395,(R (R Z2217 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨Z663,Z1527,Z2349,Z3688⟩,⟨(R u82 Z999 82),(R u34 Z1811 34),Z2647,Z3900⟩⟩,⟨⟨⟨Z187,Z4069,Z187,Z187⟩,Z1235,Z2064,Z3004⟩,⟨Z471,Z1421,Z2253,Z3437⟩,⟨(R Z721 u80 80),Z1551,Z2376,Z3761⟩,⟨Z1057,Z1867,Z2767,Z3923⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4113,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1285 u81 81),Z2109,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u75 Z554 75),Z1446,Z2273,Z3553⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1631,Z2456,Z3829⟩,⟨(R u82 Z1113 82),(R u98 Z1932 98),(R u127 (R u119 Z2850 119) 127),Z3946⟩⟩,⟨⟨⟨Z330,Z4135,Z330,Z330⟩,(R u82 Z1331 82),(R u98 Z2151 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z637,(R (R Z1499 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3618⟩,⟨Z953,Z1764,Z2594,Z3866⟩,⟨(R u119 Z1168 119),(R u119 Z1990 119),Z2904,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4053,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1216,Z2042,Z2969⟩,⟨⟨(R Z405 u80 80),Z4167,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1400,Z2228,Z3320⟩,⟨Z678,Z1532,Z2358,Z3721⟩,⟨(R u82 Z1009 82),(R u98 Z1826 98),Z2664,Z3906⟩⟩,⟨⟨⟨Z194,Z4075,Z194,Z194⟩,Z1247,Z2074,(R Z3017 u114 114)⟩,⟨(R Z509 u66 66),Z1427,Z2257,Z3491⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u63 Z1562 63),Z2380,Z3765⟩,⟨(R (R Z1074 u81 81) u117 117),Z1887,(R (R Z2778 u50 50) u53 53),Z3929⟩⟩,⟨⟨⟨Z281,(R (R Z4119 u53 53) u117 117),Z281,Z281⟩,(R u18 Z1297 18),(R Z2115 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u75 Z558 75),Z1464,Z2283,Z3575⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2472,Z3835⟩,⟨(R u82 Z1120 82),(R u98 Z1943 98),Z2871,Z3952⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4139,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1342,(R u98 Z2160 98),(R u63 Z3235 63)⟩,⟨(R u79 Z647 79),Z1503,Z2331,Z3633⟩,⟨(R Z964 u81 81),Z1780,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z1184,Z2011,(R (R Z2933 u59 59) u61 61),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2051,(R Z2990 u50 50)⟩,⟨(R u65 Z437 65),Z1404,Z2233,Z3333⟩,⟨Z705,Z1536,Z2365,Z3735⟩,⟨Z1021,(R u98 Z1836 98),Z2681,Z3912⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4103,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1262,Z2083,Z3091⟩,⟨(R u79 (R u75 Z543 75) 79),Z1433,Z2262,Z3498⟩,⟨Z791,Z1606,(R u63 Z2394 63),Z3787⟩,⟨(R u18 Z1083 18),(R (R Z1903 u97 97) u117 117),Z2799,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4123,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1306 18),(R u34 Z2122 34),Z3197⟩,⟨(R Z588 u11 11),(R Z1473 u61 61),(R Z2300 u61 61),Z3589⟩,⟨Z934,(R u98 Z1735 98),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3848⟩,⟨Z1130,(R u98 Z1950 98),(R Z2881 u55 55),Z3958⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4155,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1366 u11 11) u59 59),Z2172,(R u63 Z3265 63)⟩,⟨Z652,Z1510,Z2337,Z3641⟩,⟨Z970,(R Z1794 u97 97),(R u119 Z2621 119),Z3881⟩,⟨Z1190,Z2017,Z2946,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1200,Z2027,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z373,(R (R Z4160 u53 53) u117 117),Z373,Z373⟩,(R u75 Z1381 75),(R u75 Z2200 75),(R u63 Z3270 63)⟩,⟨(R u79 Z658 79),Z1519,Z2344,Z3683⟩,⟨(R u18 Z986 18),(R u34 Z1801 34),(R u119 Z2632 119),Z3886⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,Z1229,Z2056,Z2997⟩,⟨(R u65 Z449 65),Z1413,Z2242,Z3417⟩,⟨(R Z718 u80 80),Z1542,Z2371,Z3758⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1841 98),(R Z2696 u114 114),Z3917⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4110,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,Z2102,Z3111⟩,⟨(R u75 Z548 75),Z1440,Z2269,Z3540⟩,⟨Z796,Z1628,Z2448,Z3816⟩,⟨(R u82 Z1107 82),(R u34 Z1917 34),(R u127 (R u119 Z2840 119) 127),Z3943⟩⟩,⟨⟨⟨Z316,Z4130,Z316,Z316⟩,(R u82 Z1325 82),(R u34 Z2134 34),Z3220⟩,⟨(R Z617 u80 80),(R (R Z1495 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z948,Z1751,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3860⟩,⟨Z1156,(R Z1983 u55 55),(R u119 Z2889 119),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1212,Z2031,Z2965⟩,⟨⟨Z402,Z4164,Z402,Z402⟩,Z1397,Z2223,(R u63 Z3274 63)⟩,⟨Z664,Z1528,Z2354,Z3716⟩,⟨(R u82 Z1000 82),(R u34 Z1812 34),Z2652,Z3901⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4070,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1236,Z2065,(R Z3013 u114 114)⟩,⟨(R Z484 u2 2),Z1424,Z2254,Z3456⟩,⟨Z722,Z1552,Z2377,Z3762⟩,⟨Z1063,(R (R Z1875 u33 33) u53 53),Z2768,Z3924⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,(R Z1286 u81 81),(R Z2111 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 (R u75 Z555 75) 79),Z1447,Z2275,Z3564⟩,⟨(R u82 Z906 82),Z1643,Z2458,Z3830⟩,⟨(R u82 Z1114 82),(R u98 Z1936 98),(R u127 (R u119 Z2852 119) 127),Z3949⟩⟩,⟨⟨⟨(R u79 Z331 79),(R (R Z4136 u53 53) u117 117),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1332 82),(R u98 Z2154 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z638,Z1500,(R (R Z2328 u111 111) u125 125),Z3619⟩,⟨Z960,Z1766,Z2597,Z3868⟩,⟨(R u119 Z1171 119),(R u119 Z1994 119),(R Z2911 u128 128),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1217,Z2044,Z2977⟩,⟨(R u1 Z423 1),Z1401,Z2229,Z3324⟩,⟨Z690,Z1533,Z2359,Z3722⟩,⟨(R u82 Z1010 82),(R u98 Z1827 98),Z2665,Z3907⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4076,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1248,Z2076,Z3071⟩,⟨(R Z510 u66 66),Z1429,Z2258,Z3493⟩,⟨Z788,(R u63 Z1566 63),(R u63 Z2385 63),Z3771⟩,⟨(R (R Z1075 u81 81) u117 117),Z1893,Z2793,Z3930⟩⟩,⟨⟨⟨Z282,Z4120,Z282,Z282⟩,(R u18 Z1299 18),(R Z2116 u97 97),(R Z3123 u128 128)⟩,⟨(R u75 Z562 75),(R Z1469 u61 61),Z2285,Z3578⟩,⟨Z917,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2482 u111 111) u128 128),Z3837⟩,⟨(R u82 Z1121 82),(R u98 Z1944 98),Z2872,Z3955⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4140,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1343,(R u98 Z2161 98),(R u63 Z3236 63)⟩,⟨(R u79 Z648 79),Z1504,Z2332,Z3635⟩,⟨(R Z966 u81 81),Z1782,(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨Z1186,Z2013,(R (R Z2934 u59 59) u61 61),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z4060 u53 53) u117 117),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1225,Z2052,(R Z2991 u50 50)⟩,⟨(R u65 Z440 65),Z1406,Z2235,Z3335⟩,⟨Z706,Z1538,Z2367,Z3737⟩,⟨Z1023,(R u98 Z1837 98),Z2682,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1265,Z2091,(R Z3092 u59 59)⟩,⟨(R u79 (R u75 Z544 75) 79),Z1436,Z2265,Z3517⟩,⟨Z792,Z1617,(R u63 Z2396 63),Z3789⟩,⟨(R u18 Z1088 18),Z1905,(R (R Z2800 u114 114) u117 117),Z3936⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4124,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1311,(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨(R Z590 u11 11),Z1478,Z2307,Z3591⟩,⟨Z935,(R u98 Z1736 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3849⟩,⟨Z1141,Z1958,(R Z2883 u55 55),Z3959⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4156,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1367 u11 11) u59 59),(R Z2191 u59 59),(R u63 Z3266 63)⟩,⟨Z653,Z1512,Z2339,Z3644⟩,⟨(R u18 Z972 18),(R Z1795 u97 97),Z2623,Z3882⟩,⟨Z1191,Z2019,Z2947,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4044,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1202,Z2028,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z383,(R (R Z4161 u53 53) u117 117),Z383,Z383⟩,(R (R Z1389 u95 95) u123 123),(R u75 Z2205 75),(R u63 Z3271 63)⟩,⟨(R u79 Z659 79),Z1520,Z2345,Z3684⟩,⟨(R u82 Z997 82),(R u34 Z1802 34),(R u119 Z2633 119),Z3895⟩⟩,⟨⟨⟨Z185,Z4067,Z185,Z185⟩,Z1230,Z2057,Z2998⟩,⟨(R u65 Z450 65),Z1414,Z2250,Z3432⟩,⟨(R Z719 u80 80),Z1546,Z2374,Z3759⟩,⟨Z1051,Z1852,(R Z2697 u114 114),Z3918⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4111,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,Z2103,Z3112⟩,⟨(R u79 (R u75 Z550 75) 79),Z1441,Z2270,Z3542⟩,⟨Z797,Z1629,Z2450,Z3823⟩,⟨(R u82 Z1108 82),(R u34 Z1918 34),(R u127 (R u119 Z2841 119) 127),Z3944⟩⟩,⟨⟨⟨Z319,Z4131,Z319,Z319⟩,(R u82 Z1328 82),(R u98 Z2145 98),Z3222⟩,⟨Z618,(R (R Z1496 u95 95) u125 125),(R Z2324 u111 111),Z3616⟩,⟨Z951,Z1756,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3861⟩,⟨(R u119 Z1159 119),(R Z1984 u55 55),(R u119 Z2891 119),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,Z2039,Z2966⟩,⟨⟨(R Z403 u80 80),Z4165,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1398,Z2224,Z3317⟩,⟨Z669,Z1529,Z2356,Z3718⟩,⟨(R u82 Z1007 82),(R u34 Z1813 34),Z2655,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4073,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1239,Z2067,(R Z3015 u114 114)⟩,⟨Z486,Z1425,Z2255,Z3488⟩,⟨(R Z723 u80 80),(R u63 Z1557 63),Z2378,Z3763⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R Z1877 u33 33) u53 53),Z2773,Z3925⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,Z1288,(R Z2112 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 (R u75 Z556 75) 79),Z1452,Z2276,Z3572⟩,⟨(R u82 Z907 82),(R (R Z1653 u80 80) u95 95),Z2459,Z3831⟩,⟨(R u82 Z1115 82),(R u98 Z1937 98),(R u119 (R Z2855 u117 117) 119),Z3950⟩⟩,⟨⟨⟨Z332,Z4137,Z332,Z332⟩,(R u82 Z1334 82),(R u98 Z2157 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z645 79),Z1501,Z2329,Z3620⟩,⟨Z961,(R Z1769 u33 33),Z2604,Z3873⟩,⟨(R Z1176 u95 95),(R u119 Z2000 119),Z2912,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z2045,Z2978⟩,⟨(R u1 Z424 1),Z1402,Z2230,Z3325⟩,⟨Z694,Z1534,Z2361,Z3724⟩,⟨(R u82 Z1011 82),(R u98 Z1828 98),(R Z2671 u50 50),Z3908⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4077,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1254,Z2077,Z3086⟩,⟨(R u79 (R u75 Z539 75) 79),Z1430,Z2259,Z3495⟩,⟨Z789,(R u63 Z1568 63),(R u63 Z2388 63),Z3773⟩,⟨Z1076,(R (R Z1899 u97 97) u117 117),Z2794,Z3931⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,(R u18 Z1302 18),Z2117,Z3177⟩,⟨Z565,(R Z1470 u61 61),(R Z2297 u61 61),Z3579⟩,⟨Z922,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2483 u80 80) u111 111),Z3840⟩,⟨Z1126,(R u98 Z1948 98),Z2875,(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z4153 u53 53) u117 117),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1363 u59 59),(R u98 Z2163 98),(R u63 Z3246 63)⟩,⟨Z650,Z1506,Z2333,Z3637⟩,⟨(R Z967 u81 81),Z1789,(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨Z1187,Z2014,(R (R Z2935 u59 59) u61 61),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4061,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1226,Z2053,Z2992⟩,⟨(R u75 (R u65 Z443 65) 75),Z1407,Z2236,Z3337⟩,⟨Z707,Z1539,Z2368,Z3739⟩,⟨Z1025,(R u98 Z1838 98),Z2690,Z3914⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4105,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1268,Z2093,(R Z3093 u59 59)⟩,⟨(R u79 (R u75 Z545 75) 79),Z1437,Z2266,Z3536⟩,⟨Z793,Z1618,(R u63 Z2399 63),Z3799⟩,⟨(R u18 Z1089 18),(R u34 Z1906 34),(R (R Z2802 u114 114) u117 117),Z3937⟩⟩,⟨⟨⟨Z300,Z4127,Z300,Z300⟩,(R u82 Z1316 82),(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨(R u75 Z594 75),Z1479,Z2309,Z3596⟩,⟨Z936,(R u98 Z1739 98),(R (R Z2487 u80 80) u128 128),Z3854⟩,⟨(R Z1151 u55 55),Z1962,(R Z2884 u55 55),Z3960⟩⟩,⟨⟨⟨Z349,Z4157,Z349,Z349⟩,Z1369,(R (R Z2193 u11 11) u59 59),(R u63 Z3267 63)⟩,⟨Z654,Z1513,Z2341,Z3661⟩,⟨(R u18 Z974 18),(R Z1796 u97 97),(R u119 Z2626 119),Z3883⟩,⟨Z1192,Z2020,Z2948,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
