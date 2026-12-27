import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 16443187381) (lf 860263) (lf 155655)) (node (lf 945853788618653843) (lf 178126521466952) (lf 3309861) (lf 945853788618653843)) (node (lf 8117414157133615890572) (lf 114363102478534) (lf 3219847) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 5973286937) (lf 119861129461846) (lf 102816082649227))) (node (node (lf 110510650499207) (lf 3825655833) (lf 133605898215603) (lf 110510650499207)) (node (lf 119309428072601) (lf 127008023109831) (lf 3522875) (lf 119309428072601)) (node (lf 2214846489) (lf 941365585509941392) (lf 102264245534736) (lf 2214846489)) (node (lf 1433647) (lf 121510733439179) (lf 1433647) (lf 1433647))) (node (node (lf 112710479126669) (lf 103916399583387) (lf 7852466233) (lf 112710479126669)) (node (lf 50031738740763) (lf 15638077641) (lf 3244369) (lf 50031738740763)) (node (lf 12081004712) (lf 981902380739747986) (lf 133051108442136) (lf 12081004712)) (node (lf 401453) (lf 121510733389981) (lf 401453) (lf 401453))) (node (node (lf 936845490254913676) (lf 103915929829532) (lf 3260675) (lf 936845490254913676)) (node (lf 8043492070650799079562) (lf 7315529805) (lf 3359079) (lf 8043492070650799079562)) (node (lf 1384489) (lf 48934106587207) (lf 102266795671606) (lf 1384489)) (node (lf 133602810945683) (lf 1859683) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 1204363) (lf 11437260579666835947542) (lf 892973) (lf 1204363)) (node (lf 117108525703317) (lf 14228750536) (lf 3359023) (lf 117108525703317)) (node (lf 18144022421519) (lf 13893189830) (lf 3359103) (lf 18144022421519)) (node (lf 3288703019) (lf 14564384921) (lf 133055537627226) (lf 3288703019))) (node (node (lf 110511187435657) (lf 101717107974297) (lf 133605831098546) (lf 110511187435657)) (node (lf 972878685320454292) (lf 963883583378350214) (lf 3440961) (lf 972878685320454292)) (node (lf 2214797329) (lf 50033618214931) (lf 126453501706256) (lf 2214797329)) (node (lf 11142112670088899641358) (lf 120960977551514) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 43433863553039) (lf 103366643761306) (lf 206715971371064) (lf 43433863553039)) (node (lf 102814874558611) (lf 1663051) (lf 3424599) (lf 102814874558611)) (node (lf 10847144907794660253702) (lf 6241853525) (lf 113260167282716) (lf 10847144907794660253702)) (node (lf 97318524493969) (lf 6376087639) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1812127763) (lf 516127) (lf 3350935) (lf 1812127763)) (node (lf 8043618172539877081226) (lf 13758980237) (lf 3375473) (lf 8043618172539877081226)) (node (lf 12416524455) (lf 12617996333166656798742) (lf 126456051843126) (lf 12416524455)) (node (lf 133603213598867) (lf 1982691) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 4764852231) (lf 101167352135846) (lf 202317388120144) (lf 4764852231)) (node (lf 47830836387863) (lf 56630687948871) (lf 3277107) (lf 47830836387863)) (node (lf 86441664369572614550765582) (lf 5436465169) (lf 3473791) (lf 86441664369572614550765582)) (node (lf 7315365933) (lf 977398781112287384) (lf 7315365933) (lf 7315365933))) (node (node (lf 2885902347) (lf 101716906541208) (lf 7852679253) (lf 2885902347)) (node (lf 1269787) (lf 5973286983) (lf 3178821) (lf 1269787)) (node (lf 88521223381137) (lf 133605092925651) (lf 86871619387416) (lf 88521223381137)) (node (lf 11812593834) (lf 6241869901) (lf 11812593834) (lf 11812593834))) (node (node (lf 43432789794823) (lf 4094124061) (lf 208914994790492) (lf 43432789794823)) (node (lf 120409073885339) (lf 113813212455051) (lf 3490139) (lf 120409073885339)) (node (lf 100616656707719) (lf 14295916693) (lf 1277980) (lf 100616656707719)) (node (lf 32439284441139) (lf 6376054815) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 5570256915) (lf 4228243487) (lf 3547567) (lf 5570256915)) (node (lf 103914386186381) (lf 8707854109071898132620) (lf 3391859) (lf 103914386186381)) (node (lf 11879653513) (lf 14497276114) (lf 126456320278586) (lf 11879653513)) (node (lf 4094074931) (lf 127008828350631) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 1990771) (lf 13356032135)) (node (lf 47830836371463) (lf 127007486189767) (lf 3424567) (lf 47830836371463)) (node (lf 1310879) (lf 14027448521) (lf 85771570872336) (lf 1310879)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 12685025453) (lf 12685025453))) (node (node (lf 11476885643) (lf 11584834534455804051482) (lf 16443654324) (lf 11476885643)) (node (lf 32437673615379) (lf 14564270279) (lf 3342661) (lf 32437673615379)) (node (lf 160532187676712) (lf 133605361377491) (lf 117657945423896) (lf 160532187676712)) (node (lf 3288719405) (lf 14832853205) (lf 3288719405) (lf 3288719405))) (node (node (lf 114910844690577) (lf 499757) (lf 778303) (lf 114910844690577)) (node (lf 120407194820747) (lf 119860459298954) (lf 3514795) (lf 120407194820747)) (node (lf 127005338427527) (lf 14832803989) (lf 119857371365406) (lf 127005338427527)) (node (lf 102816619602099) (lf 1810593) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 14161191059) (lf 1441185969646010416) (lf 3490079) (lf 14161191059)) (node (lf 6936696433977169445004) (lf 12322848423588720623630) (lf 3424633) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 5973401685) (lf 119860592590926) (lf 15637749897)) (node (lf 12148170901) (lf 1044962122311188646) (lf 12148170901) (lf 12148170901))))) (node (node (node (node (lf 141838208024582) (lf 12685058197) (lf 860233) (lf 141838208024582)) (node (lf 86321931657363) (lf 1679561) (lf 3326245) (lf 86321931657363)) (node (lf 1302559) (lf 114363102478534) (lf 3375485) (lf 1302559)) (node (lf 95669055742090) (lf 14564384981) (lf 1753174) (lf 95669055742090))) (node (node (lf 92919001325703) (lf 466997) (lf 134156727894226) (lf 92919001325703)) (node (lf 119309428007049) (lf 118211393151111) (lf 3350935) (lf 119309428007049)) (node (lf 2214846481) (lf 1728595) (lf 113259361976336) (lf 2214846481)) (node (lf 26941189349391) (lf 121510733373595) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 918828892453707914) (lf 102816351084699) (lf 7047159865) (lf 918828892453707914)) (node (lf 87421711769747) (lf 15638143177) (lf 3162451) (lf 87421711769747)) (node (lf 1368103) (lf 1089988771796639890) (lf 86871887822876) (lf 1368103)) (node (lf 401449) (lf 14832803997) (lf 401449) (lf 401449))) (node (node (lf 936845490254913672) (lf 516155) (lf 3285391) (lf 936845490254913672)) (node (lf 8043618172539944263826) (lf 7315628109) (lf 3424615) (lf 8043618172539944263826)) (node (lf 3825541159) (lf 48934106587159) (lf 113261912113206) (lf 3825541159)) (node (lf 102816619585683) (lf 23757373539) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 9799024774) (lf 11437260579666835849238) (lf 1941708) (lf 9799024774)) (node (lf 954862087250813074) (lf 1630279) (lf 3457327) (lf 954862087250813074)) (node (lf 17044242358287) (lf 1712209) (lf 3383707) (lf 17044242358287)) (node (lf 4094009387) (lf 119311441666201) (lf 1884262) (lf 4094009387))) (node (node (lf 900812294115631238) (lf 101717107875993) (lf 2007157) (lf 900812294115631238)) (node (lf 972878684850651272) (lf 1035941177416278150) (lf 3473729) (lf 972878684850651272)) (node (lf 10805829789) (lf 12470404365078758055954) (lf 1179664) (lf 10805829789)) (node (lf 11142112669538808283150) (lf 120410617757850) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 25840603750411) (lf 846779546229620890) (lf 206715166064696) (lf 25840603750411)) (node (lf 120407060603027) (lf 50033081294923) (lf 3490135) (lf 120407060603027)) (node (lf 100617059377319) (lf 14564368595) (lf 117658213859356) (lf 100617059377319)) (node (lf 97318457409704) (lf 6376087631) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 3422740499) (lf 4228341791) (lf 3449251) (lf 3422740499)) (node (lf 51129505521691) (lf 14832771277) (lf 3457393) (lf 51129505521691)) (node (lf 11342766217) (lf 12617996332616565440534) (lf 1490998) (lf 11342766217)) (node (lf 837769598330101906) (lf 1892455) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 2617434119) (lf 12349530290) (lf 202317388120112) (lf 2617434119)) (node (lf 47832447000599) (lf 47834057990151) (lf 3309875) (lf 47832447000599)) (node (lf 86441664369572064459407374) (lf 12396576851988690042896) (lf 3506559) (lf 86441664369572064459407374)) (node (lf 11879686315) (lf 1794139) (lf 11879686315) (lf 11879686315))) (node (node (lf 10403029131) (lf 1531963) (lf 958549) (lf 10403029131)) (node (lf 32437673631771) (lf 5973352521) (lf 3195205) (lf 32437673631771)) (node (lf 10805813401) (lf 118211795902611) (lf 100065759117336) (lf 10805813401)) (node (lf 11812593830) (lf 6241869853) (lf 11812593830) (lf 11812593830))) (node (node (lf 43433863667727) (lf 499771) (lf 208914994790460) (lf 43433863667727)) (node (lf 102815008776339) (lf 120410282221707) (lf 3539291) (lf 102815008776339)) (node (lf 127005875314855) (lf 14832836821) (lf 95668115193886) (lf 127005875314855)) (node (lf 63225878470707) (lf 6375989279) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 5570453523) (lf 4094107697) (lf 3383707) (lf 5570453523)) (node (lf 121506572230797) (lf 1695823) (lf 3424627) (lf 121506572230797)) (node (lf 15637815465) (lf 14497276102) (lf 1523770) (lf 15637815465)) (node (lf 4094107701) (lf 127558852821190) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 108862792335495) (lf 3825655833) (lf 1666395641519816786) (lf 108862792335495)) (node (lf 47832447049751) (lf 113812943986823) (lf 3506487) (lf 47832447049751)) (node (lf 1302682) (lf 14027448465) (lf 86871082516496) (lf 1302682)) (node (lf 11879686285) (lf 12765570287955625000986) (lf 11879686285) (lf 11879686285))) (node (node (lf 13624369291) (lf 11584834534455803985946) (lf 16443408564) (lf 13624369291)) (node (lf 50029859659795) (lf 15638012103) (lf 3211591) (lf 50029859659795)) (node (lf 1417385) (lf 120410953375891) (lf 119856968712216) (lf 1417385)) (node (lf 3288719401) (lf 14832853197) (lf 3288719401) (lf 3288719401))) (node (node (lf 792721505079361672) (lf 499741) (lf 25636356158) (lf 792721505079361672)) (node (lf 120409073901723) (lf 119860593516682) (lf 3162467) (lf 120409073901723)) (node (lf 127005875298439) (lf 16443416725) (lf 126454441230366) (lf 127005875298439)) (node (lf 100617462112403) (lf 1777825) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 12013756563) (lf 1441185969646010400) (lf 3522847) (lf 12013756563)) (node (lf 8117288054694580748428) (lf 12322848423588720590862) (lf 3449251) (lf 8117288054694580748428)) (node (lf 1400875) (lf 5973401673) (lf 126457662455886) (lf 1400875)) (node (lf 16443154611) (lf 127558852591782) (lf 16443154611) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 16443220149) (lf 15638003880) (lf 1138823)) (node (lf 99516071190675) (lf 1745097) (lf 3162407) (lf 99516071190675)) (node (lf 18144022454295) (lf 13960339658) (lf 3391869) (lf 18144022454295)) (node (lf 102266125508746) (lf 119311441764505) (lf 126458467762266) (lf 102266125508746))) (node (node (lf 110511187370119) (lf 466985) (lf 134156727894194) (lf 110511187370119)) (node (lf 828750302635262088) (lf 127007486173319) (lf 3375425) (lf 828750302635262088)) (node (lf 2214830105) (lf 50033618231379) (lf 117657408552976) (lf 2214830105)) (node (lf 26941189316623) (lf 120960977617098) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 25840603766799) (lf 103366643826858) (lf 206715971502168) (lf 25840603766799)) (node (lf 87421711769739) (lf 15638012041) (lf 3342675) (lf 87421711769739)) (node (lf 56628540153895) (lf 1089990970819895442) (lf 100066027552796) (lf 56628540153895)) (node (lf 401425) (lf 14832738461) (lf 401425) (lf 401425))) (node (node (lf 7674638256168252833928) (lf 516151) (lf 3293443) (lf 7674638256168252833928)) (node (lf 8043618172539944263818) (lf 14027432139) (lf 3457383) (lf 8043618172539944263818)) (node (lf 3825606697) (lf 12617996333166656897094) (lf 117659958689846) (lf 3825606697)) (node (lf 133603213631667) (lf 23757471843) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 1105927) (lf 11437260579116744491030) (lf 1941676) (lf 1105927)) (node (lf 954862087519248530) (lf 47834058006599) (lf 3522863) (lf 954862087519248530)) (node (lf 86441664369572614550798358) (lf 5436465229) (lf 3408255) (lf 86441664369572614550798358)) (node (lf 7315234859) (lf 14564368537) (lf 133056342933606) (lf 7315234859))) (node (node (lf 900812294652502150) (lf 833265998702641304) (lf 958579) (lf 900812294652502150)) (node (lf 972878685320454280) (lf 1035945575462789254) (lf 3522881) (lf 972878685320454280)) (node (lf 10805829785) (lf 12470512453668838203410) (lf 133050571571216) (lf 10805829785)) (node (lf 96768768688294) (lf 1810525) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 43432789794827) (lf 102816283967642) (lf 7852630109) (lf 43432789794827)) (node (lf 102814874558603) (lf 50033081278475) (lf 3539287) (lf 102814874558603)) (node (lf 96218610196615) (lf 14832804051) (lf 119857237147676) (lf 96218610196615)) (node (lf 97318323159184) (lf 6376087583) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 5570224147) (lf 4228309039) (lf 3482023) (lf 5570224147)) (node (lf 103914654638235) (lf 15906513101) (lf 3482023) (lf 103914654638235)) (node (lf 15637749927) (lf 119311441748167) (lf 113262180548666) (lf 15637749927)) (node (lf 1089973376486105234) (lf 1612345848116297798) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 11208302727) (lf 12349530278) (lf 202317387923504) (lf 11208302727)) (node (lf 47830836371475) (lf 12027736546106405347334) (lf 3359031) (lf 47830836371475)) (node (lf 10738720922) (lf 14027448525) (lf 3539327) (lf 10738720922)) (node (lf 12684992683) (lf 51133398278219) (lf 12684992683) (lf 12684992683))) (node (node (lf 11476770955) (lf 33539064422427) (lf 958517) (lf 11476770955)) (node (lf 50029859676187) (lf 7047094345) (lf 3227973) (lf 50029859676187)) (node (lf 10805813393) (lf 133605361361107) (lf 102264782405656) (lf 10805813393)) (node (lf 11745444006) (lf 6241820701) (lf 11745444006) (lf 11745444006))) (node (node (lf 1187857) (lf 4094124077) (lf 208914994659388) (lf 1187857)) (node (lf 120407194820755) (lf 120410416439435) (lf 3244381) (lf 120407194820755)) (node (lf 100617059360903) (lf 16443449557) (lf 100066161770526) (lf 100617059360903)) (node (lf 11289920813158069854226) (lf 1810649) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 10403094675) (lf 4094107681) (lf 3359007) (lf 10403094675)) (node (lf 121508719763613) (lf 43435743043599) (lf 3252619) (lf 121508719763613)) (node (lf 12416524425) (lf 14430126278) (lf 133053390143546) (lf 12416524425)) (node (lf 12416622771) (lf 127558852821158) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 84122371432583) (lf 466999) (lf 1666395641519816754) (lf 84122371432583)) (node (lf 48932092911641) (lf 127008023060679) (lf 3522871) (lf 48932092911641)) (node (lf 1318945) (lf 14027432081) (lf 95667175669776) (lf 1318945)) (node (lf 15906250925) (lf 12765570287955624935450) (lf 15906250925) (lf 15906250925))) (node (node (lf 13624500363) (lf 103916399648939) (lf 7852597337) (lf 13624500363)) (node (lf 32437673615371) (lf 13490512009) (lf 3457359) (lf 32437673615371)) (node (lf 1482921) (lf 133605092909203) (lf 126454038577176) (lf 1482921)) (node (lf 3288719377) (lf 14832853149) (lf 3288719377) (lf 3288719377))) (node (node (lf 936836693155217544) (lf 103916399665309) (lf 3162371) (lf 936836693155217544)) (node (lf 120409073868947) (lf 6241755211) (lf 3309923) (lf 120409073868947)) (node (lf 1035923583082487942) (lf 9003002018649834406036) (lf 1294366) (lf 1035923583082487942)) (node (lf 102816485367955) (lf 1712289) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 14161240211) (lf 1441185969645944864) (lf 3178789) (lf 14161240211)) (node (lf 8117414157133615939732) (lf 12322848423038629232654) (lf 3539321) (lf 8117414157133615939732)) (node (lf 1342097980676988938) (lf 5973401625) (lf 1687630) (lf 1342097980676988938)) (node (lf 12685090997) (lf 127008761233574) (lf 12685090997) (lf 12685090997))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 893005) (lf 1204359)) (node (lf 99516339658901) (lf 1745101) (lf 3162411) (lf 99516339658901)) (node (lf 18144022454287) (lf 13960339654) (lf 3416479) (lf 18144022454287)) (node (lf 102266259726474) (lf 14564384969) (lf 1785946) (lf 102266259726474))) (node (node (lf 92919001391241) (lf 466969) (lf 134156727763122) (lf 92919001391241)) (node (lf 972865490711117960) (lf 127008023044231) (lf 3408193) (lf 972865490711117960)) (node (lf 2214830097) (lf 63228026216531) (lf 119856431841296) (lf 2214830097)) (node (lf 11142112670088899674126) (lf 120960977617050) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 43432789811215) (lf 103366643826842) (lf 206715971502136) (lf 43432789811215)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 3408215) (lf 102815008792731)) (node (lf 56628540203047) (lf 5973385299) (lf 102265050841116) (lf 56628540203047)) (node (lf 97318524526737) (lf 995415378645057692) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 1204243) (lf 516143) (lf 3326211) (lf 1204243)) (node (lf 8043618171440365453450) (lf 14832738507) (lf 3285391) (lf 8043618171440365453450)) (node (lf 11879653543) (lf 12617996333166656897046) (lf 119858981978166) (lf 11879653543)) (node (lf 133602945163411) (lf 1884387) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 2617368583) (lf 101167352135846) (lf 7315726385) (lf 2617368583)) (node (lf 30238650343447) (lf 56630687899719) (lf 3162419) (lf 30238650343447)) (node (lf 86441664369572614550798350) (lf 5436465225) (lf 3441023) (lf 86441664369572614550798350)) (node (lf 4094042157) (lf 14564270233) (lf 1982578) (lf 4094042157))) (node (node (lf 1812062219) (lf 101717040857256) (lf 7852679253) (lf 1812062219)) (node (lf 7969822190145161560200) (lf 1646665) (lf 3547567) (lf 7969822190145161560200)) (node (lf 10805829777) (lf 120410953392339) (lf 85772107743256) (lf 10805829777)) (node (lf 96768768688294) (lf 6241869909) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 25840603750407) (lf 1548349) (lf 7852630077) (lf 25840603750407)) (node (lf 120407060603019) (lf 120410416455883) (lf 3391835) (lf 120407060603019)) (node (lf 127005338443943) (lf 16443416787) (lf 126454307012636) (lf 127005338443943)) (node (lf 1466419) (lf 6376054863) (lf 1466419) (lf 1466419))) (node (node (lf 3422773267) (lf 4228309023) (lf 3514795) (lf 3422773267)) (node (lf 103914386186389) (lf 14027432077) (lf 3359091) (lf 103914386186389)) (node (lf 12416589993) (lf 118761685926086) (lf 119859250413626) (lf 12416589993)) (node (lf 3825639475) (lf 1612345848116068390) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 13355786375) (lf 12282380454) (lf 202317119488048) (lf 13355786375)) (node (lf 30238650327047) (lf 118211393167559) (lf 3408183) (lf 30238650327047)) (node (lf 10738720922) (lf 114912858316945) (lf 83572547584016) (lf 10738720922)) (node (lf 11611234445) (lf 50033349713947) (lf 11611234445) (lf 11611234445))) (node (node (lf 13624254603) (lf 11584834534455804051498) (lf 16443654356) (lf 13624254603)) (node (lf 50031738724379) (lf 14027399367) (lf 3293509) (lf 50031738724379)) (node (lf 10805780625) (lf 120410819158163) (lf 113259898847256) (lf 10805780625)) (node (lf 1450033) (lf 12839352759550854397980) (lf 1450033) (lf 1450033))) (node (node (lf 114908697043081) (lf 499765) (lf 208914457788476) (lf 114908697043081)) (node (lf 102815008776331) (lf 113263389532298) (lf 3318163) (lf 102815008776331)) (node (lf 127005875364007) (lf 16443482325) (lf 113260301500446) (lf 127005875364007)) (node (lf 11289920815357093109778) (lf 1810641) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 12013707411) (lf 3825606689) (lf 3440927) (lf 12013707411)) (node (lf 121506572181645) (lf 12322848423588720623686) (lf 3375481) (lf 121506572181645)) (node (lf 15637881001) (lf 1777753) (lf 117661569302606) (lf 15637881001)) (node (lf 12685058227) (lf 1044962122311188646) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 92918464454791) (lf 3825655849) (lf 1666395641519685682) (lf 92918464454791)) (node (lf 119307280490633) (lf 118210990497927) (lf 3359035) (lf 119307280490633)) (node (lf 2214846493) (lf 14027399313) (lf 100065222246416) (lf 2214846493)) (node (lf 15906218125) (lf 12765570287405265141786) (lf 15906218125) (lf 15906218125))) (node (node (lf 86321394720907) (lf 103916399648923) (lf 7852597305) (lf 86321394720907)) (node (lf 50029859659787) (lf 14564335817) (lf 3490127) (lf 50029859659787)) (node (lf 1482925) (lf 133605361344659) (lf 1245208) (lf 1482925)) (node (lf 401455) (lf 121510733455517) (lf 401455) (lf 401455))) (node (node (lf 936845489248239752) (lf 103916399599773) (lf 3187075) (lf 936845489248239752)) (node (lf 120409073868939) (lf 6241787981) (lf 3342691) (lf 120409073868939)) (node (lf 1035927981128999046) (lf 1761367) (lf 1425454) (lf 1035927981128999046)) (node (lf 133603213615283) (lf 120960776274080) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 14161436819) (lf 1441185969377509408) (lf 3260709) (lf 14161436819)) (node (lf 8117414157133615939724) (lf 114912858300615) (lf 3187075) (lf 8117414157133615939724)) (node (lf 102816082665643) (lf 5973385241) (lf 133054732320846) (lf 102816082665643)) (node (lf 12416622741) (lf 1908841) (lf 12416622741) (lf 12416622741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14760e281bf0a39 0xc122c8c2bf0511 0x13822c9c309056e 0x142c23a44e18a16) (w 0x12922cac4a508eb 0xc5c18245978a16 0x12b623884ac8b33 0x12a427cc4fb09f1)) (q (w 0x16761c582888b37 0x15c22cfc4010889 0x116a2d0c5850182 0x1422239c4730a12) (w 0x138427b45a38a16 0x127e285849e8b4b 0x13da272c46d09c9 0x165c24445a38b46))) (q (q (w 0x169e10c82128913 0x10122d4c2c10809 0x11cc27b45ab82da 0xc1c17285908b5b) (w 0x16be17283068b23 0x105c284850b09d1 0x84a2d8c40108b6 0x4642ae45b383ce)) (q (w 0x16de238847a8b6b 0x116a2dcc1bf04fd 0x11c428a45bb8a26 0xc1a23dc47b08b6) (w 0x9442a645bd8516 0x3541d3425184f6 0x1706060810e8b7f 0xfea2c8c5910611)))) (q (q (q (w 0x7a400545c382b2 0x171e09781188b8b 0x75423e84ff091d 0xd5421141d58272) (w 0x9e2247c33106e2 0x80421d45c984a6 0x5600a802c8b97 0x173615b82bf06e5)) (q (w 0x12d224fc49f0949 0xa0426a84b589ea 0x55c1fa43b7876e 0x117c243817c89ab) (w 0x121e0c0800a82fb 0x13d6123824903c6 0x9f2052c22b0149 0x13b425e45cf84c6))) (q (q (w 0x12fe26c84be897b 0x129a235c46b0931 0x2a24cc5050a0e 0x2a2e8c0cb019e) (w 0x15ba2e9c0c9019a 0x11f22e8c5d30ba2 0x12e20bec13902fa 0x1756241828108d2)) (q (w 0x175e1dd83190511 0x1672287c50f08b5 0xce41b7459d870a 0xf2c1e785808bb3) (w 0x1776236848a8bb7 0x38e072800901c5 0x2a072c3150511 0x12522efc0d501b2))))) (q (q (q (q (w 0x166c22444958a16 0x82c24a84a48bc3 0x17960e782388bc7 0x11e4105846f0935) (w 0x11dc27d84c88937 0x11da2f3c3690993 0x13b4288447788d6 0x122e0d4845b0916)) (q (w 0x85a246c4710919 0x141c28244ed82ae 0x11be23784788bd3 0x2a23cc0d7022d) (w 0x12422f5c11701ae 0x118e23f81d708c6 0x120a23fc4b10501 0x2a234c13908d2))) (q (q (w 0x17b606b848381a6 0x15522f7c2d50751 0x34c08a45f184ca 0x91c01c82448be7) (w 0x17de06d811a8beb 0xb5a2fcc33b06e1 0x35c08d45fb85ce 0x17fe2f6811a8bfb)) (q (w 0x2a300c07b0015 0x78c005460385aa 0x181e06a81148c0b 0x131c267c507099d) (w 0x182e14b83068c13 0x6d2306c2d50749 0x165c284460f82ae 0x96c284c45b04fa)))) (q (q (q (w 0x184612d85508b2f 0x154e13482670aa5 0x232309c40107dd 0x6040d841f983f2) (w 0x185e19983708c2b 0x13642894619870a 0x11ee23d81108a27 0x13aa30dc1e30425)) (q (w 0xa94183461d88da 0x18860de827e8c3f 0xb62279c4fb09e5 0x142c277462385ca) (w 0xeaa285c4a509df 0x9ea2fdc3a70bf6 0x13dc22544998932 0x7d40fe82468c4b))) (q (q (w 0x127e24f82388c4f 0x5bc0a0462984f6 0x18ae0d981b502fe 0x91c12681950305) (w 0x18be27f845c8c5b 0x18c609c800308fa 0x9f2278c50709e1 0x83a244c1a70912)) (q (w 0xa319c143039e 0xab222ec45f08ba 0x10b420f445f856e 0xc2422f83048c6b) (w 0x6cc0c9818488bf 0x11c42504637836a 0x128610e827e88e3 0x12aa31cc4010895)))))) (q (q (q (q (q (w 0x6c2236c4eb08da 0x6c2275c1950332 0x6c42af416782ce 0x130e27f84c28c77) (w 0xa222ebc3b90bad 0xdd41b882970706 0xdc415c82aa8c7b 0xa5c1b9463f86ea)) (q (w 0x13ec2714641870e 0xa5e14b828889c7 0xdd227dc3bb0511 0xd4c14446438032) (w 0x191e16782888c8b 0xa22324c2e505ad 0xdd2325c383070e 0x4ec118464d8546))) (q (q (w 0x19461a682888c9f 0x112227dc3b909f5 0xf6408b465386fa 0x195e17f836e8cab) (w 0x195432cc03b0609 0x39618c80e48cab 0x84c0aec16902b9 0x161a32ec2170cb7)) (q (w 0x12c232fc57d0796 0x12c614080030c5e 0x14ea317c2050875 0x85a330c5370796) (w 0xf242bb466383ca 0x161a2edc5db0af2 0x79412646658792 0x19a61e7857c8ccf)))) (q (q (q (w 0x160a2eac5d50271 0x4bc08b46698cd2 0x19b619c83708cd7 0x108a337c59d06e5) (w 0xcd41d3867186ae 0x127e24f85ce8ce7 0x1472231c4630271 0xe9a33ac1b70362)) (q (w 0x43233bc3ab05ce 0x10a2048c3d10122 0x76c109467983ca 0x116c2d1844883b7) (w 0x14322d1c42d0893 0xb34258467b899e 0xec16b467d8596 0x9ea33fc3a7074a))) (q (q (w 0x178413d468184b6 0x5c15e802c8bc3 0x304135810c8d07 0xa0425a84c08d0b) (w 0xc9425843138626 0xe3414443258652 0x59c0da438d871e 0x12d60ba802a82cf)) (q (w 0x1092260c2cf0b31 0x11dc104459983ca 0x26c2f3810c8d0f 0x144c26545e784de) (w 0x1a261b4851388b6 0x852345c50d08b5 0x1432346c1510456 0x141622d85050a0e))))) (q (q (q (q (w 0x132a25cc4b90501 0x9bc34444cb89b2 0x11c428a45078136 0x1276257849c8a1b) (w 0x12be22d82090a2a 0xfd2344c09b0219 0xa941fe415382a6 0xfcc2d583fc8d1f)) (q (w 0x1a46060839c8b57 0x10ea25bc4b70501 0x1a4e211842903f6 0x116a268c4d909a1) (w 0x26c10444d98a1a 0xd76044835c8a1b 0xe6a26cc4d90471 0xdba33dc45b0cf6))) (q (q (w 0x5ac00a46958542 0x7e603b81f8802b 0x1a1234bc3570c5d 0x98c2e44685879a) (w 0x1a2613786888b93 0xa232c4650005 0x1184001446788ce 0x118623e81388007)) (q (w 0xa0209cc4810271 0x145422d42818966 0x116e288845a88fb 0x1212240c4ff09b5) (w 0x1404140448589fe 0xe27380028503 0x12da232c4d708c9 0x128c23344b389ae)))) (q (q (q (w 0x128e1e8868888cf 0x12ca25bc3d10a0d 0x111a259c37b06f2 0x13dc209845304e6) (w 0x1a2c239861d0bd2 0xacc2ea427388b6 0x135e003865c8567 0x136e004807d0c59)) (q (w 0x124a273c4730949 0x70c09c449388ca 0x1406167830489ff 0x10a2283c34d0ce1) (w 0x12c21a7c425069e 0x45a288c293051a 0x11b42e740c5818a 0x187420a451584a6))) (q (q (w 0x1976273827e882b 0x166e13f859b0895 0x109a338c4670989 0x50c1fd46898646) (w 0xe9234cc28b07fe 0xa9c1ba469b85ca 0x16ec237810c8d3b 0x1a86256827a8d3f)) (q (w 0x84a351c4e704f5 0xa3433e46a5839e 0x462354c2930d4f 0x101c2ea46ab825a) (w 0xc8c1b845d58812 0x9fc23684168d5b 0x135e03f84d688db 0x40407f80750115))))))) (q (q (q (q (q (q (w 0xb7c16e82f680eb 0x106c039832a8d5f 0xa2c1b94073883a 0x1ac60fc80aa8657) (w 0x1ace1fe82bb07e9 0xdca35ac5cb0425 0xa7c14446b7854e 0x1aee0b481408d73)) (q (w 0x92235ec4a504fd 0x1f41a146bf819a 0x2c42f246c18752 0x17222f2c3a7084e) (w 0x173a361c1c3044a 0x19f2362c25309ce 0xa441b246c78132 0x136e03f84da8d93))) (q (q (w 0x70c13c46cb8686 0x10d421985d5044a 0x1042366c45708aa 0xdca186c30d080e) (w 0xb5c1d4429d853a 0x1b460fe86ba8d9f 0xefe1e083bf0511 0x85c10a81f503d9)) (q (w 0xf0636083a483db 0xe9a360c25304f5 0x94c2e740cb8196 0x143c279841a8b9f) (w 0x1b560f182168da7 0x1b2228ac515082d 0x1152289c513064e 0xcfc21446c98932)))) (q (q (q (w 0x1b6617582888daf 0x84a36dc1e5048d 0xb3c1e046dd83ca 0x1b861f483fc8dbf) (w 0x1b7a371c2a3060d 0x81412346e5850e 0x1ba621684548dcf 0x11a2140c2810975)) (q (w 0x442234c1c10386 0xb9c32244bb8136 0x1bb619e83708dd7 0x1942377c2a1060d) (w 0xcdc1d3465185ce 0x1bce0ad868e8de3 0xfea37ac33f0195 0xd2c1a246f7854a))) (q (q (w 0xfcc16185aa8df3 0xa6e14d830687e7 0xd9237dc32706cd 0x10b42f046fd864e) (w 0x1c062e282468dff 0x1c0e1cc860906d5 0x1752382c4710475 0x60a219c4350866)) (q (w 0x5641f347078326 0xa8c1b947098366 0x1c361c483728e17 0xa8c1b9834b0b21) (w 0x9740a0470f8c9a 0x9ea389c25f0e23 0x118238ac22304ae 0x119238bc1b90376))))) (q (q (q (q (w 0xa2238cc0bb017e 0x4e238dc3c50786 0x9320dcc1b90376 0x6d20ddc24903ee) (w 0xe920afc16702be 0x45a38ec3a900fa 0xd9238fc0c70256 0x91a390c39f0c12)) (q (w 0x5c4341472383d2 0x166a392c05d00c2 0x1c9e0df859b8802 0x9122d2c5a507dd) (w 0x46a394c24900f6 0x178c13f472b81aa 0x1be637c83728bc7 0xeac1d4834d0db1))) (q (q (w 0x108c0fd81ea8db3 0x188c183472d8852 0xce421446238612 0x108c0fd84288e5f) (w 0x62c31841fb8672 0x7ec0f584288317 0x55431b41eb8672 0x1cc60ab82148c63)) (q (w 0x57a36cc2b70db1 0xc1c18282a1007a 0x178e10d85e28e67 0xa8c326834b06e5) (w 0x1cde16183fa8e6b 0x1b6618486d90609 0x107a39cc0d9022d 0xddc195441f89e2)))) (q (q (q (w 0x13c621684468657 0x1b6239dc34d0685 0x24c2f146d985aa 0x1cda2f1c12908b2) (w 0xf74183473d8532 0x1d0616c83088e7f 0xb622c4c42d0b11 0x10641f4474385ce)) (q (w 0x89c1be859a8e8b 0x14c28d459b88b2 0x11429140498092 0xbea024c0490aae) (w 0xc4420b47478522 0x1d2e029847a8e93 0x5023a6c09b06cd 0x9a42f8474f82fe))) (q (q (w 0x1d46134855c8be3 0x172a3a9c155042d 0x46a3aac425069e 0x1acc154475781a6) (w 0x1d660fe82448553 0x1d6e0b78169035d 0x85a012c025014d 0x46c3a8475d80f6)) (q (w 0x1d8613185728ebf 0x1d8e0bf84eb0491 0x1d623b2c2650ad5 0x5540da475983ea) (w 0x15ca3b4c7650ecf 0x34c2b9476b81ae 0x98c3b4876b0016 0x157a3afc7510ebe)))))) (q (q (q (q (q (w 0x1d7e3af876984ce 0x99c3b5c17f0abd 0x8a4115875f0282 0x1d7e13185730eca) (w 0x1be2061c0c30229 0x1d9237cc6430032 0x90c0c084830ea6 0x8b2241c7610236)) (q (w 0x1d84241875b0eb2 0x1d9c005422d8ebe 0x1d8424185fd045a 0x8b43ab8760845b) (w 0x120e1998288845b 0x15fa116c22d0ed1 0x10b42c74757885a 0x14b6216852c8eb3))) (q (q (w 0x5022f5c5f30bd5 0xc920c9c16f0326 0x1572165c2cd0596 0x4642f8475f84de) (w 0x1aee31386ba8ecf 0x1a223b6c0c7022d 0xa141e346898856 0x5640d943c78506)) (q (w 0x1dc60a681b28edf 0x5360e4814d0359 0x6b618e831f0511 0x5940f982df0565) (w 0x114c2288411031e 0x1004209418f8826 0x29a228c1bf0567 0x3441d347738052)))) (q (q (q (w 0xdcc00382aa8eeb 0xb0c2024777868a 0xc6c182477982ee 0x1c0e19387028ef7) (w 0xc823bec37d0a65 0x6ca3bfc285050e 0x164a0b6c17302da 0xaa2c9c28305b2)) (q (w 0x16b42cf402b857a 0x1e0617480fe8b5b 0x1a4232ac3d70ca9 0xf443a64691879a) (w 0x1bee1e486fa8e9b 0x12ea2e0c3cd0b81 0xf2c28944bb87a2 0x1cce00287328a27))) (q (q (w 0x1222390c3c90e41 0x98c362448984ce 0x1c9e13387268d8b 0x1bf2135c26b0b81) (w 0x9bc25d45c18792 0x1bf61e487028977 0x1c0e01d83a305b1 0x1e0e1a7843b0849)) (q (w 0x46a1f2c4df07c9 0xaac1b944df8bbe 0x188c2c982ac8bbf 0x1e1601e845e855b) (w 0x10123c3c0390361 0x15f2359c3f50d66 0x55400547898522 0x196408d478b842a))))) (q (q (q (q (w 0x1e3e200858a8f1b 0xff23c8c155041d 0x8b410942a98552 0x1e560a581b28f27) (w 0x1d523cbc0c90015 0xf14325479983ca 0x1e760ec81408f37 0x1ca4124803b01c1)) (q (w 0x15963be85648f3f 0x108a3bec401088d 0x3441d447a18672 0x92412f879c8f47) (w 0x79412247a5849a 0x5443ce82128f4f 0xdd415c864482a3 0xe8c3cf464586e2))) (q (q (w 0x1ea627582448f3f 0x1152282c5050dd1 0x140c344c39b0d12 0x1eae2dd847309a2) (w 0x5023d6c1d30411 0x1b9c2cc475b8eb6 0x16ec25f82fc8dcf 0xdbc1d083008f5f)) (q (w 0xe860bf872886df 0x1ca606080b30a99 0x1ec605b80c10a85 0x1ece1e583cd0aad) (w 0xce433b8645074d 0xaec16185d88c8b 0xadc15f85d88577 0xb0e04d820a857f)))) (q (q (q (w 0x9f226cc26309b1 0x54410a45d9837e 0xbec148858a82a3 0x1740b881ca8cef) (w 0x4842ad47b580c2 0x87432e47b78a7a 0x1ee60f284268cbb 0x193a3ddc07f06e1)) (q (w 0x674030464f827e 0x59c2af419d833e 0x67e0ad821482cf 0x91a3dec1570365) (w 0x1ef23dfc0c903ba 0x13540ab86b302e6 0xfd40b686b289ab 0x1ea60c087a88f83))) (q (q (w 0x10fe209843f08a5 0x113e223844f0825 0x6ca3e1c79d0421 0x2f422e47c582aa) (w 0x1c16382847c817b 0xd023a4c1c50e91 0x1a223e3c429069e 0x1402344c5e9099e)) (q (w 0xeec36f47c9862a 0xa438d46df850e 0x1f360c4817c8f97 0x118405cc0b90179) (w 0x13c0258464817b 0x1f463aa82128f9f 0x8420a9c17702a5 0x1b123e9c1f703fa)))))))) (q (q (q (q (q (q (q (w 0x14c13547d5837e 0x124e24981d68faf 0x1afa3ecc7830b1d 0x8742b546bf8302) (w 0x9340ca82608fb7 0x7942c747dd848e 0x1f863a9855e8fbf 0x6943f1c1b30abd)) (q (w 0x124a0d2c1b70286 0x26c2b5449380de 0x6be0d7855e8fcb 0x1a1e04d86870945) (w 0x157a140c2810529 0x121c2af42958c2a 0x18563b1855e890f 0x1a3a3b1c0530af9))) (q (q (w 0x12ec2b5468f87d2 0x71c0d847e788de 0x89c29941b182fe 0x7243ca4533843a) (w 0x1fa60df85088f2b 0x147a245c1470915 0x73c26c47eb843a 0x11bc0d1826a8fdb)) (q (w 0x94c2dd86c50e0a 0x2e438b41a38182 0x50c10c821484d7 0x1fc60d4827f0fdf) (w 0x159e2c0809b0acd 0x2a3f9c0b50aa1 0x1c07047f582b6 0x1c07447f7800a)))) (q (q (q (w 0x10407d47f9800a 0x5ae0b582148ff7 0x68a3fec1bf0cb9 0x5bc11741a384d2) (w 0x1fd63fa83e68fff 0x2b2400c21d0ac5 0x162a0b5c22b02d6 0x1df42b848038efa)) (q (w 0x1ac63588212900b 0xc1a247c48f0d25 0xfcc1b945a98b52 0x20261f488078542) (w 0x1892405c2a106e5 0x2036200862588e6 0xdc4054835103f1 0x67c00541f98426))) (q (q (w 0x102c176819c833f 0x10841fc419d881a 0xfe6303800a85db 0x1efa205c2e70e05) (w 0x98c11c440d84ba 0x8ee131823a8473 0x1d1a11bc263046d 0x76437343cf879e)) (q (w 0x188613386208dcf 0x179a343c26f0d0d 0x9b424545e787a2 0x9b613687fc8917) (w 0x19721e4c3c90ced 0xf4c3a5426584ca 0x19de13187048cbb 0x1eba381c79f0491))))) (q (q (q (q (w 0x98c2f247058796 0xb0e13782c28bcb 0x16e23a3c2630f59 0x9bc28645b984ce) (w 0x9c6138865c84df 0xd0c1a682870d9d 0x1be42ff450d8bf6 0xdf429f465d81b6)) (q (w 0x1484188856c8d9f 0x1b3e36785828df3 0x111a3a5c7bd0abd 0x5542ff479f8eb2) (w 0x63a116c22d042a 0xbb410b418f8baa 0xe6c2c342ed8ef2 0x1fcc2c345ff899e))) (q (q (w 0x1c9e11387268ef3 0x7941f386e70f05 0x79432d86628dcf 0x1b9e06b86e68cb7) (w 0x1f1a3c1c11d0231 0x1fc0f647ad87ce 0x93c24447af842e 0x1226126824702f6)) (q (w 0x16d23d6c1e50f59 0x6dc0d945b5823a 0x1efe014805c8f7b 0x188236bc1e70dad) (w 0x177a273c26709ce 0x177e1a282850696 0x1d42310c03d0609 0x177c31f422d845a)))) (q (q (q (w 0x1ff603f82128bbf 0x2ae15c82bd0155 0x117a0c4c18903a9 0x1f4214445f8076) (w 0xf442c1480f80f6 0x127e22c849e87a3 0x160a1e8c3d10ab9 0x4ac08c48118cca)) (q (w 0x1c00280e70ff2 0x15641e9857881cf 0x166c29f47b38f66 0x1aac33a87f98b16) (w 0x171c00281870b06 0x46c06d8119023a 0x36c0028630830f 0xf7430f46318236))) (q (q (w 0x19a408c8631030e 0x18c628e87f8830f 0xa220c3c18707a1 0xd2c1a147f98536) (w 0x20563cc86dc9027 0x7ec3d083830875 0x1ae20fdc1870cda 0x192c1b88373065e)) (q (w 0xf4e1e9857c8d73 0x15743d0c1230a55 0xf4e1e9855c902f 0x192c18a82cf0605) (w 0xf4c0c382a306e6 0x20661ed81188607 0x206e40c801906e5 0x1c18185f703da)))))) (q (q (q (q (q (w 0x7b61f381fb030e 0x1b820fdc25b0dfd 0x56c34e82a70672 0x127a0c3c18703da) (w 0x61c40841ed84a6 0x15741e685868607 0x39a24fc187079b 0x1b860c3811b102a)) (q (w 0x39e0c380e70235 0x1bfe2c283cb0af5 0x1b8624f83e70dc1 0x1c39a83450c99) (w 0x1d243ab84468c9b 0x13e430e852b0802 0x89c13f84a90956 0x1aac08c8661023a))) (q (q (w 0xc0c32686ff08b2 0x127c2e3851d030e 0x764121875a8a3b 0x14743c587530c9e) (w 0x1b8408d86ab01ce 0x39e24f8007000a 0xf2e3ab83cb0b11 0x67a24fc50b0c69)) (q (w 0xa9c0ad800505da 0x61c35b8383068a 0xc0c073869d000e 0x61e06c811a81cf) (w 0x61c0cfc0e70015 0x61e1f386d707a2 0x180c1d283b90d25 0x18fc19c86d701ce)))) (q (q (q (w 0x61c1f3833901ce 0xbb61708312830f 0x1164200822708d9 0x11b6090855c8607) (w 0x10a2285c1870799 0x2a28ec1e7067a 0x61c408851d0f1a 0x4641ee850b01ce)) (q (w 0xc0a285c3e70a16 0x198433a81ed0df2 0x171c0588039023a 0x1ecc08d81190d56) (w 0x1bfc3e886e7039e 0x204431f833d0016 0x61c28587b301ce 0x120c31e418787ce))) (q (q (w 0x195c1d241ed8c82 0x7b2241c0e5065e 0xeec325450b859e 0x17e431f850b0e3a) (w 0xf44073819f0676 0x394182419f879a 0xb541e8860d065e 0x1904144419f833e)) (q (w 0xf440cf83bb0772 0xb4e16983a4833f 0x29a0cfc19f07a5 0x67c1e6450b86a2) (w 0x35606a86f0833f 0x137a28ec0d90bdd 0x17be0cf858981ce 0x20641b845f99022))))) (q (q (q (q (w 0x39c005811b00fa 0xc122fcc5f9033e 0x46431ec03b07ba 0x17e60cf85f90236) (w 0x100414585a5088d 0x176c1ed83730796 0xfbc19586388797 0x13e425284e10802)) (q (w 0x50c1e5432b8952 0x1f410b8219022a 0x18fc2ef807f0ffa 0x17bc2fc85db0dfe) (w 0x61e0738187033e 0x67e16a86590751 0xf2e0cf871d0015 0x39c28e872b0015))) (q (q (w 0xf641fc43ef87a2 0xf441f780e70caa 0x61a073c6691022 0xf4c073c0e70dde) (w 0xfe611385b887df 0xfba169c2d30cfd 0x39e073865f0b12 0xf440c3880907a5)) (q (w 0x192c198869487df 0xc540c384e181ca 0xf441f780e707a6 0xf7407341878232) (w 0x126422940e7830e 0x1a6c33f418788b2 0x74c24f85c887df 0xb3c32541d3843a)))) (q (q (q (w 0x23e047853e8933 0xc061d2836d0601 0x2a0e9c1c503a5 0x1b8c1e582cf03da) (w 0x67e1e883d3033e 0xdb618a864b0905 0xf341e883d3033e 0xf5414b836e833f)) (q (w 0x67c1e983b90776 0x67c2eb83d2852f 0x14fa0cfc3d1052e 0x67c1e64297871a) (w 0x16340fd854e833f 0xc440e2841483f7 0x9ec3ab852d0956 0x145a1b7c4590bc2))) (q (q (w 0x4640cf43bb824e 0x1f6a1e8c3db079b 0x1d642f043d381ce 0x105608e845904b6) (w 0x130c1f180730b1d 0x10f4200847f0902 0x10f40c3840700e7 0x12a427784f90f3e)) (q (w 0x1164340825b094a 0xdfc1c0839306be 0x4b429f811d082a 0x4ac2a8866d033e) (w 0xf441e9819f07be 0x1d24296437f89f6 0xdbc0c3843d0eae 0x61e0cf812f023a))))))) (q (q (q (q (q (q (w 0x19fa1b7c37f0cbd 0x166a1bfc287066a 0xdbc3344381838a 0x494094851886df) (w 0x4b4299868087a3 0x67c0738459023a 0x1d6430886c887a7 0x1ccc005443d88b2)) (q (w 0x16e223fc0e70abe 0x39c2b581470656 0x15ac10e811d0b16 0x1bb423f86ef01ce) (w 0x51e1b783db0dc6 0x15442c383b30879 0x474095821d028e 0x51e073819f0ad6))) (q (q (w 0x67c08b840b0609 0xeee1dd852e8657 0x2a0a3c1470799 0x191c1e543cd8dda) (w 0x51c27d8371065e 0xc021e5c36f0dc6 0x51c27d83cb0932 0x187c005414786de)) (q (w 0x36c31b86308603 0x2c18380190236 0xb3c14480d50602 0x474096812f060a) (w 0x160c33284fb0a3a 0x51e0cf836f028e 0x4621b7c33f0b7d 0x197a0a3c19f028e)))) (q (q (q (w 0x19942c181470c16 0xc0e0e283028797 0x67c14186b909bd 0x19a41edc1470796) (w 0x12060cd804288ff 0x153a241c05d00c6 0x47412d854b0702 0x96c28c819f0256)) (q (w 0x12660cf812f0256 0x51c1b7829b0015 0x11fc1e583d90a3a 0xa64183429b833e) (w 0x14b21b7c47f028e 0x12642f081fb0702 0x4ac08e845906fa 0x4b429f819f025e))) (q (q (w 0x160c14d836f033e 0x67c096853307b6 0xcac23f412f81ce 0xae42c841fb825e) (w 0x11fc0a3828507be 0xc0a097c1fb025e 0x51e2c5812f0616 0x10f20fdc3d7025d)) (q (w 0x138214dc53307a2 0x4ba181c12f062a 0x35c396432b87ba 0x67c0738117079a) (w 0x7b4198870b0656 0x4bc18a80e50c96 0x7b632f830307ce 0x14ac0a3c129028d))))) (q (q (q (q (w 0x7b41f488070636 0x1aac29f812f0cbe 0x71429541ed833e 0x19940f685828607) (w 0xc560c0815e83db 0xafc19c84fb07dd 0x67a15fc1ed025e 0xed4039432b8e72)) (q (w 0x61c3748403080e 0x7b41c9879f082a 0x67c095855104b6 0x17a425284ef0b1e) (w 0x187425484f9094e 0x14cc2a883d30956 0x67c096812b01ce 0xa6c29f407386be))) (q (q (w 0x13ec0d682b70cde 0xeb417583b9077a 0xafc0f6812f01ce 0x14ac0e985728257) (w 0x19220c3c0e70ad6 0x7b409783a90656 0x74c06d818683a7 0xc8c19781ad0b1e)) (q (w 0x4bc0cf812b07de 0x1ce15f807303da 0x4ba095c5d7025d 0x7b4039812b06da) (w 0x1bda095c66900e7 0x178c00583ff0286 0x51c09480d50a2a 0x15cc29f80e5038a)))) (q (q (q (w 0x4bc18d830b0a56 0x7b40cf812b0a3a 0x15ac039858303f6 0x1aac0cf407381ce) (w 0x1cfc08b407380e6 0x1cc06d83a905fe 0x4ac0fd81ed033e 0x7fc0464073825e)) (q (w 0xeea06ac0a7015a 0x1cc2ff40e787a2 0x48c08f85188257 0x162c029848a825f) (w 0x51e039855d0ad6 0x4aa0c3c2630d81 0x4942a8412b8d5a 0x47c2a6419f8a7e))) (q (q (w 0x47c2a841d38ab2 0x14ba0fdc55d03db 0x1fb43d5429b8242 0x1b1215bc07304c6) (w 0x94c15b42bf80e6 0x1c6c15786cc856f 0x17a405b855104a6 0x11f434582b7095a)) (q (w 0x161c0398263075a 0x87c0a2820a816f 0x87e08f829a828b 0xa6e2ab81230a45) (w 0x43215bc29f0cdd 0x29a175c0730936 0x6fc13c42ff8106 0x16640f286b48657)))))) (q (q (q (q (q (w 0x1cc29986a286bf 0x1574029848886db 0x129c344857d0162 0xdbe03981bf04fa) (w 0x46429881250a85 0x1fcc1cd4125843e 0x17c42ae868b099e 0x1adc2f5421f80e6)) (q (w 0x1d9c308836c8703 0x1ea43e9826086db 0xdba130c5f502ae 0x93c130855f0aa6) (w 0x1adc0f2800b0bea 0x15cc1c0836d0dda 0xf541ec83ad016e 0xf9c40a836c84c3))) (q (q (w 0xf6405b857304c2 0x1a2a092c3d9024a 0x15743f980730256 0x1f42095c3ad0ece) (w 0x79410b837307e2 0x4ae35583890256 0xc8c10f879903f1 0xf6409583e706e2)) (q (w 0x15cc09286ab0712 0x1762092c3ad016e 0x4942c3412b84ce 0x7e60ef874e824b) (w 0x91a10fc6bf0e01 0x1c6a0fcc24903f2 0x87a130c3d5053a 0x49210fc6bf0f2e)))) (q (q (q (w 0xa9c2e1429d84c2 0xa9c0ac83fc86db 0x96412b84fe86df 0xe6c366844f0e32) (w 0x13dc200821d055e 0x133c2f484a509d2 0x11cc2c5856b0e36 0x1c7c2f8855d0d16)) (q (w 0xeb410f800d102a 0x141c34983230ae6 0x2dc092829d07ce 0x10cc22a438180e6) (w 0x17a4157816108ae 0x1d9c345871b0282 0x97c07a86970b32 0xf9c1d6824f04ba))) (q (q (w 0x6fc0a340f580e6 0xe041af855f0afa 0x141c2b980f50e3e 0x49405b829d07ce) (w 0x48c2ad40b78b0e 0xd4c1b840f58a52 0x49c28d4125869a 0x1cc33d41278a86)) (q (w 0x1b6c01c87a6828f 0x49e0978126853b 0x2dc1b881250eed 0x8640e78628825f) (w 0xabe0ab8731042e 0x442086c0730219 0x1cc1b2411180e6 0x43e039810e869b))))) (q (q (q (q (w 0xe72089c0730225 0x1cc1cc435380e6 0xd96039836886bf 0xd9a1b4c07306d5) (w 0x1cc1cf436780e6 0xbe603982f886d7 0xbda17dc07305f5 0x1cc17e42f780e6)) (q (w 0xe06039847a85fb 0x168a1ccc0730b2d 0x1cc257439b80e6 0xe7e0398472873b) (w 0x9ca1dac0730891 0x1cc23e427380e6 0xf2e039850e8777 0x16ea1e6c0730d15))) (q (q (w 0x1cc22d43d180e6 0xf66039869e87a7 0x1b4a1edc0730d5d 0x1cc2d643dd80e6) (w 0xfbe039850487d3 0x1eaa1fec07309b1 0x1cc13243ff80e6 0x105603987d484cb)) (q (w 0x1a22219c0730a11 0x1cc33b443d80e6 0x68e03981a28893 0x1fa2136c07304d9) (w 0x1cc406445980e6 0x11ce039862488b7 0x16c223dc07309cd 0x13ec097407380e6)))) (q (q (q (w 0x11f62658364825f 0x85223fc7890b15 0x50c3f144898032 0x126626483688917) (w 0x16021e4c3c90b05 0xf261e48585079e 0x1d2a24dc03f01f5 0x4ae13e812b036e)) (q (w 0xbea24fc15b0d1d 0x58c0c544a780a6 0x69c03480310026 0x1234088810f0352) (w 0x9fc13e81f30b6e 0x12343f84013895a 0x16dc1dd4069895a 0x140c36641638226))) (q (q (w 0x94c1dd839f095a 0x27c032418b84c6 0xf7c1c6804101f6 0x60e0cb818280cb) (w 0x18120cbc26708b1 0x7ce10a821302aa 0x116626384cf06bd 0x1b6c10981950da1)) (q (w 0x12a60f286630cce 0x852255c42d0ca5 0x12be06986dd0cba 0xbda261c327028d) (w 0xb6418242f78616 0x143c244c78c42 0x63411d4185830a 0x11c295418d8322))))))))) (q (q (q (q (q (q (q (q (w 0x8ee1cf86bc8323 0x13262ba86fd0add 0x9ba26cc32706d1 0x71413244df839e) (w 0x246090809089c3 0xf32273c4cb06d1 0x13be193841f883e 0xda227cc0530225)) (q (w 0xbd61b5811305ea 0x1fea27fc6a10775 0x8c05243c5878a 0x2963b8855e8047) (w 0x6b2086c5950219 0x4fc0e545058112 0x7c42314507827a 0x14260ac81b483e3))) (q (q (w 0x15a2287c4bf07a1 0x11f41e845158c72 0xae4375447d8522 0x9ea182c305060e) (w 0x1d441e6410d821a 0x14b608f83988a3b 0xe341ef87730e35 0xc6c0a08087078a)) (q (w 0xb54021805c8a97 0x10e17383c70052 0x134c25685c90ae5 0x163c0e9832706be) (w 0x7d439984270b06 0x2a410c86270452 0xd5c1ac814105b2 0x10c27d86510512)))) (q (q (q (w 0xb241d682e7060a 0x152c08b831b0ef6 0x17041938458860b 0xd7c304834c88b3) (w 0x163c0f080810646 0x3ac2a8445988b2 0x7842c740eb8e42 0x3ac19183270102)) (q (w 0x5c04f800b08b2 0xba40a081d300ba 0xe342c184c105a2 0xc141ef83770712) (w 0x1dec16481170a96 0x3ae18d83070516 0xf7a08bc3b30aa1 0xe8c16781e1871a))) (q (q (w 0xd942b38558860b 0x87416143a38b82 0x133424e855d0ad6 0x50c213858f0746) (w 0x2c0ed863700fa 0x28c0fb820504ba 0x10402e8101002e 0xf541c4838d0b06)) (q (w 0x1964183828b06ee 0x21c18d877b060a 0x8163df871a83ef 0x5040fb83df01e6) (w 0xc6c075811903f6 0x1dec20583de81d7 0x179c2ae40f38636 0x2c0ed856b03ef))))) (q (q (q (q (w 0x160c00b80a30282 0xe241c682e900ba 0x2c432c80f306ee 0xc6c183828b0ef6) (w 0x1de42ae40f381d6 0x76c1e2856b03ee 0x28c04f81410016 0xba402e8583002e)) (q (w 0xddc1c4838d05a2 0xc6c183828b0ef6 0xbaa0fbc0f301d6 0x15ac04d84c90e52) (w 0x1ccc2c184270aba 0x864313822903ea 0xa241ab83590152 0x50c014871b0ca2))) (q (q (w 0x131c01b81b500ba 0xc1c14582c905b2 0xeb4079875101d6 0x1dec18d83df05ce) (w 0x71c0db81f70282 0x10c27d40eb8392 0xb3c1c683df077a 0x46407540438636)) (q (w 0x10e3bd81c70086 0x1512075c2650ad5 0xddc25b80eb023e 0x14b42e0854c81e7) (w 0x16cc1e884cb0b1e 0x27c080855d01e6 0x5c0cc800b0146 0xc1c3da805d0516)))) (q (q (q (w 0xc6c2c18377036e 0x1bac17487510712 0x464021838f071a 0x153434885468147) (w 0x74c12840f38a86 0xf7a0e9c7510ade 0x28e18d80a30e86 0x74c07980b506a5)) (q (w 0xeec1e684ad099e 0x2a42ae82190ea2 0xd643da81990e06 0xf7c38d8289075a) (w 0xb4402e838d0052 0x464051803d006e 0x10e16480430636 0xef427d84810f7d))) (q (q (w 0xb3c16a838d07be 0x10e3bd831b0086 0xd941b483470659 0x3ce0da855e8147) (w 0x1f8a0e9c05305f9 0x12ea0fbc1b7037e 0x1362128c09b0932 0x60c02f42cf8522)) (q (w 0x60e13383d080bf 0x157a168c25b0a31 0x1d7c0b142d5838e 0x24c1b241638206) (w 0xb9e121821685b3 0x1e4a174c60109d9 0x46c03dc00b00f6 0x7340b7879085d7)))))) (q (q (q (q (q (w 0x6cc31b817f0486 0xbac08d8155036a 0x1d9408d81190c7a 0x117a0e6c7690aba) (w 0x1962175c0390c1e 0x1ea182c78700b2 0x1d74005407b82aa 0x6d4173818486af)) (q (w 0xd5c151811b00f6 0xba20c2c11b00f6 0x16418381850c3e 0x46c08c8305038e) (w 0x16403d81b280b3 0x73408d8119060a 0x15f43b287690aba 0x1ee0ab855e80b3))) (q (q (w 0x16602c81030ea1 0xff20c2c5af0611 0x1aec10b41c78d4a 0x199c0ca81e50b66) (w 0x1ee40e6c07d0db6 0xb9e00c86628547 0x56c36e83e70f31 0x49a174c1e5042e)) (q (w 0x65435d43058636 0x1ea40ae41958cce 0xc243cc83f10282 0x5a40fe81950076) (w 0x79414e82170426 0x196c1f8874082bb 0x5a4100814109d6 0xa1c10b819501ba)))) (q (q (q (w 0x84c00582a30b96 0x188a0cac15d03ca 0xe8406e865b07e2 0x8040a081950db6) (w 0x5a40ae800b0546 0x1e640f282170426 0xba42be81e50426 0x5a60aa855e82bb)) (q (w 0xf12048c2690121 0x18341694195826a 0xa7614182b68403 0xaba021c1370085) (w 0x9a4009426384c6 0x1a613380688027 0x18ea133c00505d5 0x5cc2d44269836e))) (q (q (w 0x5ce15285c30ede 0xb0a151c21d0aa9 0xb2417b41a5834a 0xade1938634855f) (w 0x4020a5c14b0abd 0xce07480e30066 0x155c2bc80c10ad9 0x3a6129857281c7)) (q (w 0x40619e81e90851 0x1582169c1ef0925 0x1df42ad42e9843a 0xbde237810e85d7) (w 0x61a1aac3550875 0x167417f4357843a 0xce01980fc86b3 0xeaa1d0c2910699))))) (q (q (q (q (w 0x156a1d1c3a90e76 0x1f321d9c5690136 0xc611c82370062 0x145211bc2e3076d) (w 0x1431142e38aca 0xf36250856a878b 0x7fe05681ff014d 0x15bc05a87b10a8d)) (q (w 0x128c2ae440b8e52 0xf2222cc56b0b06 0x48c29343c98a1e 0x5b60b6855e88bf) (w 0x15dc2bc84ef0afd 0x28e14980a28903 0x145a249c2270a5d 0x126628d8121071a))) (q (q (w 0xdc20a9c1530d65 0xf121c2c331070a 0x57e0da815f0032 0x85a17ec4bf05f9) (w 0xc641ef43c58f3a 0xefc065438f871e 0x80c07f4337866e 0x2401f808b0407)) (q (w 0x246048853e8117 0x9fc2ae84a508ea 0x8a405880d1024e 0x6dc10c862b0c4e) (w 0x5fc0a842298366 0x1641148155036a 0x160c17981550bee 0x6f4022801282a3)))) (q (q (q (w 0xeec295855d0246 0x1640a8855f0bee 0x764118404585e6 0x85c10a801d02ea) (w 0xd2c05341518036 0xf7c40983a682ff 0x4740688229877a 0x17dc0fd82f302ba)) (q (w 0xc1a118c0450636 0x2442ae43bf802e 0x1c1c02f40918b06 0x924058809080bf) (w 0xf442378197049e 0x157c02f82f300b2 0x17e1df8483026e 0x6dc11d82190f85))) (q (q (w 0x5540d981b10392 0x17e179805900be 0x17c06881350451 0xbcc0ae85f70dbe) (w 0x11611880450636 0x11202fc25b0a9d 0x1072022c007000a 0x57424f4091885a)) (q (w 0xadc293422985e6 0x1424486228463 0x76410b42b7808a 0x15621dfc1550c56) (w 0x10b4175441d88be 0x14a4200844e85d7 0x9e408c82eb0246 0x13a427b811d0b1e))))))) (q (q (q (q (q (q (w 0xeec1cf823b095a 0x157c1798059037e 0x57415b8219077e 0x1eb2114c22905e6) (w 0x14f215bc045000e 0x12b439382eb87f2 0xefe17980590776 0xa3c170842f0625)) (q (w 0x6fc03984510b3e 0x14e42a082e18b82 0x132c02a83bf0a76 0xe7c27b84e90306) (w 0xeec25682eb0452 0xefe1798059008a 0x6fc03982ed08a1 0x16429c837b06f2))) (q (q (w 0xbac1df83f905db 0x13a41dd84ad00aa 0x8a41798059073e 0xdf4113845a85d7) (w 0x14ec17682e0877f 0x160c2c787b7077e 0x13a427b85c705d6 0x1540c1839f0996)) (q (w 0xbcc02c855f0452 0xf42022c045056e 0x10c03140558996 0x7402cc31b026e) (w 0x54200ec229008a 0x8a400e82a502b6 0x5543ca83c4803b 0x7600e82290362)))) (q (q (q (w 0x1160c385950d09 0x1f1a031c35102fd 0x5460f28679039a 0x18ea0bfc0050629) (w 0x8ea0d8c1b7037e 0x5643e041cd837e 0x56c0a9821483cb 0xfd40bb86b282a7)) (q (w 0xb140bc840482ef 0x9fc0d284ba82f3 0x69625685b7093a 0x1e43ee86270151) (w 0x2143ee422980fa 0x114a040c2290102 0x63a042c279081e 0x63e11182250886))) (q (q (w 0x46c10b82430369 0x12ac297415582aa 0xf8c1ee42298926 0x119433e84dd0862) (w 0x4b408a42b7859a 0x1d841168764822b 0x884105412d8ed2 0x8b61be82d88417)) (q (w 0xb16194809505e9 0x188a0fac1f509d9 0xafa01ec309007a 0x105a16cc1c50246) (w 0xdc2170c44704ee 0x10439242eb868a 0x163a0c2c317030a 0x11c2b142ed8e5e))))) (q (q (q (q (w 0x10a42c742f58a3e 0x2dc15d84fa862b 0xbde17b83d08577 0x10941a7862f0e45) (w 0x11ca18bc1e9101e 0x100c187841704ee 0x10fa187c39f09d2 0x9e411182250baa)) (q (w 0x28a1a2c4b908d2 0x14c17b40018002 0xbde09185288147 0x1d21bec4a30ad5) (w 0x145a0cdc19b0332 0x14c21dfc51b0242 0x4a61df81290246 0x8e606082530471))) (q (q (w 0x2fe05f82cd06d5 0xbe205dc0bb0589 0xce42c742c58d52 0x77e0ef858e8673) (w 0x163a1dfc4250b1d 0x109c2c743c58846 0xf8e20c843687bb 0x163a1fac5c50b1d)) (q (w 0xcc42c743f98842 0xcd619a858e8663 0x163a1a1c4190685 0xcf42c7433f867e) (w 0x103e20c8438867b 0x163a0f4c1e90b1d 0x19cc2c741e783ce 0x108e349858e8843)))) (q (q (q (w 0x163a212c6630b1d 0x17942c7434f869e 0xf0620c83c0884f 0x163a214c6f50b1d) (w 0x1d542c741eb83d6 0x10c6336858e885f 0x163a21bc6dd0b1d 0xffc2c744398f4e)) (q (w 0x110e322858e87ff 0x163a227c7c70b1d 0x10643d7443d887a 0x119620c85de88a3) (w 0x163a241c8150b1d 0x2dc2c74489901e 0x87e10f858e816f 0x163a1bfc37f0b1d))) (q (q (w 0x10643ab41f983f2 0x127e20c86ca8927 0x1432250c6670b1d 0x106437244ab8832) (w 0x5760ae858e8973 0x163a254c4a90b1d 0x10641d142e785ce 0x120620c84808747)) (q (w 0x163a080c1010b1d 0x123c2c74385870a 0x5460a8858e891f 0x163a175c41905d5) (w 0xc5c2c742bb8576 0x6cc0db8264862f 0x46408e856b1036 0x55608d85ed02aa)))))) (q (q (q (q (q (w 0x9961d2834b0781 0xf7a02ac0550df5 0x7f411743c1835a 0x22404f83c083fb) (w 0x78204fc0290e36 0xa438d804100ae 0x10c02c831b00c2 0x10e15c87368053)) (q (w 0x15e0f584890885 0x16615a828f07d9 0x13520f0c22708f5 0x87413d41eb8e8a) (w 0xeec2568278845f 0xae61de8774856b 0xde01b803b01f5 0x126a1e0c4e707a1))) (q (q (w 0x4dc1ef41318262 0x50c07941378636 0x106631783dc87db 0xcb2105c0930415) (w 0xf041a380710ce2 0xbc028829108fa 0x91a196c38107b2 0x9d6127827509be)) (q (w 0x9fa162c2c505f5 0x164213fc4ad0f7a 0xd1e150880b0706 0x10ea0f3c1e70015) (w 0x1c440fc443b827a 0x1840cc81ca8937 0x66409d87b48333 0x4ee09a80410342)))) (q (q (q (w 0x4ec03a850700c1 0x10414381a1026a 0x16c09484fe80eb 0x864115816f02ea) (w 0x97412f84370282 0x10e412780ed01e2 0x14fa02dc0c70ea2 0xef41ef40ed8242)) (q (w 0xcbc09283a681e3 0xb0c01782d2824b 0x127425184bb041a 0x22c0ca41358b6e) (w 0xa8425b85828277 0xfe41ba416f8516 0x66635b82a707e6 0x12c20aac1550abd))) (q (q (w 0xd7c1b5802f07b6 0xdec1bc867d0e0a 0xeea017c12d064e 0x12fc0c141cb825a) (w 0x5d4054422b894e 0x20c1c4813305fe 0x6a609681a882eb 0x6aa0d3c12d034d)) (q (w 0x4b413e41ab825a 0x9e6096827884fb 0x43a088c12d0221 0x4b4089410f825a) (w 0x82609682088227 0x83213dc12d04f5 0x4b41c0420d825a 0xa860968398850f))))) (q (q (q (q (w 0xe72169c12d0735 0x4b41cf4381825a 0xe6e09683b48733 0xf2a139c12d04e5) (w 0x4b41e8439d825a 0xed609683d2873f 0x144a1ddc12d07b1 0x4b438a43cb825a)) (q (w 0xf4e09683e887a3 0xffa1ecc12d07dd 0x4b421943db825a 0xfbe096845a87d3) (w 0x1ca1fcc12d08e5 0x4b40a34073825a 0x5160968144828f 0x4aa1ffc12d0985))) (q (q (w 0x4b411d412b825a 0x10ce096847c8477 0xf2220fc12d083d 0x4b427f43c9825a) (w 0x10e60968480886f 0x7321e6c12d0799 0x4b404241cd825a 0xade09682b6810b)) (q (w 0x28a0d2c12d0349 0x4b41a240a3825a 0x2ee09680ba868b 0xc3a195c12d0655) (w 0x4b4117430f825a 0xf0609683c0845f 0xad222dc12d09f1 0x4b410542b5825a)))) (q (q (q (w 0xcb6096832c8417 0x43213fc12d04fd 0x4b409a410d825a 0x1560968054826b) (w 0x102a02dc05b0941 0x4fc0cd412d8206 0x9f411a81a6827f 0x12b4246810f0337)) (q (w 0x60e0c181cb08de 0x1e1c11ac1b707d1 0x9f40cb855e84fb 0x1b6406c81fb01d2) (w 0x36406786d881b3 0x36406f86d881b3 0x15e1f3805681b3 0xd4403184b50151))) (q (q (w 0x11dc106427d8696 0x102e3f2855c8697 0x12b42b583570ae5 0x11de3f3839e88e7) (w 0xeea23ec7e50775 0x18dc2af44818136 0x9641128460894f 0x12941e883e90476)) (q (w 0x63422b423b8732 0x73c21e425584aa 0x115e1d683fe887b 0xbf614882fd073d) (w 0x157a0fac1f50e61 0x884169417382e6 0x12c608b83d88443 0x35606a850b06e1)))))))) (q (q (q (q (q (q (q (w 0x108a012c38b0049 0x1d4253438b87ce 0x141c4864b0252 0x7ec3ba86430862) (w 0x10c43cd83390f06 0x7ea03ac78303f6 0x172218c783077a 0x7ec094864b0082)) (q (w 0x47421883df0712 0x80c0ca44a78f06 0x8842b542038082 0x344341837508a2) (w 0x18409f81410406 0x104253801f002a 0xe1c32581fb0252 0xddc1c4853f0706))) (q (q (w 0x1d43c1811d07be 0xa7438d40158862 0x17200fc11d07be 0x4a41ef871b0042) (w 0x7e3c1811d003e 0xb1c37182eb0575 0xf0c38d829f0042 0x1c08e812907be)) (q (w 0x92010c0150f06 0x841ef871b01ee 0x1e0c0fd811d003e 0xbc2010c389003f) (w 0x10437182db033a 0x7ec094864b0f36 0x47400a801f0042 0x4a200ac783000a)))) (q (q (q (w 0x7e00b87830e1a 0x7c0d6838306e5 0x11b200fc015002e 0x6d2010c53f0f06) (w 0xed2012c1b30326 0x157c02482fb097a 0x1c341458019004a 0xa6c0ff80ad0616)) (q (w 0x29c04481ad01ca 0x5400f811d0712 0xe2406a87830042 0x7c003811d0042) (w 0xc8200fc00b002b 0xcbc17281ad0b9a 0xe241ef82010752 0x3641de811d019e))) (q (q (w 0xd441004049803e 0x4a401f80fb0116 0xef400f80cf0092 0x32a024c1fb023a) (w 0x12419d81fb077a 0x474303801e8093 0x47439c401f8092 0xb200fc049003e)) (q (w 0xb602e806102e2 0x54005811d0185 0x39a024c11d018a 0x1262e380490d56) (w 0x157c2ae822b0af9 0xdcc14582ab0c1e 0x7f202ec049002a 0x17405480a7004e))))) (q (q (q (q (w 0x22401981310072 0x12400f811d0786 0x6b4004831f0616 0x7ec010831d0c96) (w 0x185c00540218092 0xc7400a81ad0c96 0x8602488170042 0x1574010831b0f41)) (q (w 0x190438d40218092 0x49c1c4802787be 0x7ea019c11d0252 0x4741ef86410e36) (w 0xe61c480490042 0x7ec0c2864b004d 0x12408e80330072 0x89c16940278042))) (q (q (w 0xcc04e88028067 0xce216839909ee 0xe1c32580410059 0xcc05b83df005b) (w 0x8429f801f002a 0x9c09481fb023a 0xd6423240338092 0xa0c1e38373057a)) (q (w 0x4741c483df025e 0x9c010801f002a 0xe241ef40398066 0x9c0198039016e) (w 0x7e010801f023a 0x4741ef826103f5 0x7e00f80210092 0xb400f40278712)))) (q (q (q (w 0x8401381fb0252 0x7e00a811d0092 0x86043825d01f1 0xf7c05387cb0101) (w 0x6b403e807f00f2 0x7c08e861906e2 0x9e00a800b0712 0xbfc0ba802b0e19)) (q (w 0xe2401381270016 0xf62013c015023a 0x6b41ef802b875a 0xb61b8833d0666) (w 0xb2019c085088d 0x3243dd8247049e 0x7ec094811d003e 0x89c1cd402d804e))) (q (q (w 0x1e41ee842d06ee 0x65403b840d06aa 0x7c064802d0c96 0x7ec29f80150016) (w 0xf7a013c0270252 0x812016c1310a0a 0x33401f802d07ae 0xe24013801f023a)) (q (w 0x19d403980f4805b 0x4a404480fb006a 0xf7c185831b01ca 0x19040fd811d0e36) (w 0x4a201ac0271016 0xf5432581fb0276 0x47401a83890706 0xc1432c4035804e)))))) (q (q (q (q (q (w 0x9c00f8035019a 0x1fac09182a2806b 0xe418182b48073 0x93c12f814102d6) (w 0xa24177802101fe 0x4741eb877f0b9a 0x9c00f80cd006a 0x1192010c1290712)) (q (w 0x3c41ef80b704c2 0x47409483890042 0x9c01a8009002a 0xb4236853e8013) (w 0x11e2004c1fb0012 0x2c00f8009023a 0x2408e85f3002a 0x4c0e54009803e))) (q (q (w 0x18c1a04013837e 0x10da00ac009023a 0x7942af401f8432 0x126c12f81f88043) (w 0x119c1f28058804f 0xb642b7402d8596 0xf7a01ac5590a4e 0xf041bb810508ae)) (q (w 0xe7c265811d0b82 0x94398403f864e 0x26c1a584a28083 0x16623981ca8093) (w 0x1060ab81f50081 0x176060825304c5 0x157a030c1a30abe 0x7ac2af40638082)))) (q (q (q (w 0x1d6185803e80e7 0xac400883790501 0x116c1e080550226 0xdac16e81cb0b6e) (w 0xffc193839f09a2 0x148401485348023 0x17602e857280ef 0x1742af81bf0b9d)) (q (w 0x1762b98475094a 0x15cc02e87d700c5 0x17602c85870afa 0x1862c380610ae5) (w 0x1f6c2b5809b0089 0x1742b983470b06 0x183a022c58700c2 0x304129844902f6))) (q (q (w 0x1fbc2e4405d8ae6 0x1862be80530352 0x123402e855f037e 0x161c2b981cb095a) (w 0x50c0fb85c880bb 0x242c1821d0586 0x1274256856b0ae6 0x176022805d0396)) (q (w 0x1e8403cc0290a7d 0x48408181fb023a 0x1c5a022c05d008a 0x10dc04c80b90446) (w 0x14c13880a30306 0x1fe058844280bb 0x522040c0970221 0x131424280010656))))) (q (q (q (q (w 0x7040e1846908c2 0x132c1cc84a5056a 0x9ac0cd4001873e 0x12940304085821e) (w 0x6fc0e5848d0732 0x106020855f0ae6 0x180c14c83370721 0xf7c1f98265071a)) (q (w 0xef440384b90de6 0x157c074819680c3 0x182043c74509aa 0xc6c2954061823a) (w 0x7b409180610113 0x10402280870e8a 0xe64252812a80c3 0x224180408781d2))) (q (q (w 0x48c06c83bd0852 0x104030808703da 0x18602c8041808a 0x17a425284f70065) (w 0x125c24a842d04a6 0x26c10e85730e8e 0x1042b580090b06 0x94c000408780c2)) (q (w 0x600485830536 0xfec1ee843b0809 0x12dc3a6828b0646 0x6b407883770086) (w 0x50c2b981d10002 0x132c23581cf0586 0xdfc1cf839d0702 0x87404d839307d6)))) (q (q (q (w 0x21c08181fb077a 0x47400485830ad6 0x6020804500c2 0x7ec1de808907bd) (w 0x184091811d0206 0xd52021c0450002 0xc8c20283dd027a 0x1cf40b7874d07f6)) (q (w 0x11ac0e782c30286 0xe7c1ce83810996 0x402183770136 0x160c2b58087043a) (w 0x602080610012 0x18d2020c78f082d 0xa2c19186130c66 0x12cc2c1837306e2))) (q (q (w 0x89420384090272 0x9cc1e8821905d2 0x13dc27184f3088e 0xe742008377094a) (w 0x10b42b883d30732 0xc635280308087 0x72c238856b082a 0x88c10e821902ca)) (q (w 0x10c15f8253086e 0x8640e340438002 0xa401a4045886e 0x27c01a40618266) (w 0xe2409980a9015a 0x89c29d812d0206 0x94c06084370432 0xd62b98253008a))))))) (q (q (q (q (q (q (w 0xcb404c81c10179 0xf442c282bf02ca 0x3041cc84a5030e 0x21c03080e2810f) (w 0x4b406082270a76 0xe6425281870206 0x160c2b98253008a 0x1640218001006a)) (q (w 0x1161f3848e806b 0x1f3c22e81b90475 0xe6425283d10096 0x11c40b280308097) (w 0x17421b82190396 0x94c21b8223057e 0x148c0d680648063 0x4cc1d3833505b2))) (q (q (w 0x1662a48537077a 0x1104229823708a9 0xf041b382b106f2 0xf9c21084230646) (w 0x140c1cf84cb0726 0x79c109405d8732 0x264042855f0f8a 0x16406c805d0216)) (q (w 0x86411182270062 0x6dc252846f091a 0xe641cf81cb086e 0x2cc03f8583057e) (w 0xd402180010162 0x112018c57304a6 0x7bc0c440458672 0xff42248165012a)))) (q (q (q (w 0x160c15f84370776 0x15cc1298031008a 0xd40218001040e 0xd400080568063) (w 0x7c201ac0310086 0x11ac12c806f028a 0x26c1ce84370702 0x15c402180350b06)) (q (w 0xc417485610002 0xd424085828087 0xd601885610086 0xe6425283570ad5) (w 0xba018c031006a 0xa4405d82cf0132 0x132c25f846f0796 0x162a017c39f09a2))) (q (q (w 0xde40c740358002 0xf4c3be837b0087 0x160c01a842d008b 0xe6428184f709d2) (w 0x148202bc0310012 0xdec19240598ef6 0x424028804d0866 0x242c1836b05fa)) (q (w 0xf041bd86c680bb 0xebc02e83950742 0x11bc26580bb0762 0x160c148839f09a2) (w 0x3c309405d8012 0xdec1b08113064a 0x9dc159400f86c6 0x1862cf83ef089a))))) (q (q (q (q (w 0x242c1837b061d 0x88c21a803280cb 0x9dc22684128067 0xdec20183f9088a) (w 0xec41d78033068a 0x94c11c81cf07b6 0x13a427b850308e2 0x16841cc81cb094a)) (q (w 0x242c185710b0a 0x1fe01880570002 0xa4417e839706d1 0x21403b80e2810b) (w 0x47408281070182 0x7ec09081230b06 0xe7c265807f0206 0xf3a03bc0310012))) (q (q (w 0xb340848099005a 0x138c1cf84bf0866 0x242c18329073a 0x94c21e8238805b) (w 0xb34007802c810b 0x13a40048583061a 0x138c200846f0732 0x13441a98147073a)) (q (w 0x2142b6400f873e 0x11c4081851d001e 0x15c03f80770396 0xcc1a2400f8062) (w 0x1842b6837b04a6 0x3c1d883af00ba 0x13dc27484a50b06 0x1fc03b83990a06)))) (q (q (q (w 0x752007c0310012 0xcc147837b096e 0x1b0c11c818b04aa 0xca4164805904a6) (w 0x13dc252814706a6 0xe7c26883990a06 0xb82016c1cb08e2 0xdec1898411089a)) (q (w 0xb41d883af00c2 0x13dc27481230b06 0x100417980090732 0x1fc02b8077001e) (w 0xd24030400f8062 0x194186818b076e 0x10041cc84f709d2 0xb40148578805b))) (q (q (w 0x3c2b7841d0a76 0x7ec090811f023a 0x3e03f80310206 0x2014032804307a5) (w 0xe6428184f709d2 0xe4c01680090b06 0x40078031023e 0x1752016c035085a)) (q (w 0x9cc111837b06f2 0x1b0c200877d07a6 0x10b401a802d0ada 0xe6427b84a50b06) (w 0x3c2016c0310012 0xcd41b381ad06ee 0x2c408283a70646 0xef40048583023a)))))) (q (q (q (q (q (w 0x10fc0c6817c806b 0x116c02681b10b92 0xe7c23784e90226 0xcc36181cb08e2) (w 0xe6425284f70a06 0x10e129844902f6 0x75410c81c10b91 0xecc04d80950426)) (q (w 0xd41fe81cf0086 0x15ec12986c30066 0x12942c1857105ee 0x132c1cc850309ee) (w 0x15440008009073e 0x3c0168031023e 0xabc1d2402d8206 0xda41bb832301e2))) (q (q (w 0xe8201ac3bd06ca 0x3c41d283770646 0xf3c17e830b0592 0x47414880350212) (w 0x132c25f80090b06 0xb42be83bd073e 0x3c018811f0aa2 0x4dc280838c805b)) (q (w 0xef417b87b70636 0xd6081811f0aa2 0xc6c07883770b3d 0x13dc08e842d0a56) (w 0x109a021c5510732 0xc2c19a82e10856 0x100412980f10512 0x4a42908499071e)))) (q (q (q (w 0xe6427b84e9023a 0x15e1de81cb08e2 0x15c18d829701e1 0xb401a80430f92) (w 0x408e81030aa2 0xc4090811f0246 0x1440404001801e 0xb61c4808e801f)) (q (w 0x157a018c22d0a7d 0x6042af403582b2 0x1460a7855e8087 0x136a02bc1c90abd) (w 0x68426b40598342 0x186384855e80bb 0x157a03bc14d0abd 0x87c2af407f89ea))) (q (q (w 0x2160fc855e8103 0x157a043c1a10c59 0xdb42af408986de 0x2560d0849e8117) (w 0x157a04bc1f30abd 0x99c2af409d8a12 0x29e0af855e813f 0x157a054c17f0abd)) (q (w 0x9fc2af40ad8f82 0x9e013855e8167 0x160a012c0250abd 0x1a6410540b78012) (w 0x27604e800a8173 0x832059c21b0165 0x42ae40bd87da 0x600085b48183))))) (q (q (q (q (w 0x14fc01880b90895 0x14fa018c5830d9e 0x3a421b82270d56 0x8d431d40b98182) (w 0x600080b88183 0x2e62d58319060d 0x852061c1cf089d 0x1741d140c582d2)) (q (w 0x8cc00040cb8756 0x1e3c10e84f0819f 0x3561cc84f70ad6 0x2071c1d90001) (w 0x77c00040e983ba 0x3de12e800081eb 0x207cc3f50001 0x37400040df81be))) (q (q (w 0x346068800081bb 0x206dc0db0001 0x90c00040d781ae 0x3fe11f800081f7) (w 0x2066c0cd0001 0x34c00040c7818e 0x326064800081a7 0x2081c2450001)) (q (w 0x92c000410b8492 0x4461238000821f 0x75a089c24d0001 0x1f7c0004123819e) (w 0x4ae3b58000824f 0x2021c0430001 0x78c000412d83d2 0x4c611e8000825f)))) (q (q (q (w 0x209bc25f0001 0x33c2e841398482 0x4f630d80008277 0x209fc2950001) (w 0x1640004145884a 0x52636a800080b3 0x20a6c6150001 0x1e74000414f8c4e)) (q (w 0x5663d2800082af 0x20afc40d0001 0x1c4c00041658ba6 0x5be241800082d7) (w 0x203fc07f0001 0x20400041758bfa 0x21604280008103 0x20bec7dd0001))) (q (q (w 0x21c000417f8eda 0x25604a8000810f 0x20c0c7a30001 0x25c00041838942) (w 0x6162578000812f 0x20aec15d0001 0x12a400041878d76 0x62e06784628313)) (q (w 0x20c6c2e70001 0x2a400041018202 0x5460a880008153 0x200ec01d0001) (w 0x6ec000418f862e 0x65624380008327 0x20cbc2b90001 0x9d4000415582aa)))))))))) (q (q (q (q (q (w 0x67630280008337 0x2013c0270001 0x17dc000405b80b6 0x33e06781348003) (w 0x64c0a681670281 0x3e419f8314826b 0x15c052414d832a 0x64e19c848e82cf)) (q (w 0x3ca0d0c70f0039 0x52c10a41a382d2 0x93c117856a835b 0x6ce1cc84a50363) (w 0x61c09e41b58222 0x93c1f4413d8292 0x6ee3f081948373 0x188a0e1c24f0205))) (q (q (w 0xab20e3c7e30032 0x6520e4c1950202 0x2120e8c1010e1e 0xcec2fd4085814a) (w 0x3943fc40a5832a 0xee419a83a683ab 0x5343e481d483af 0x75c06c813507ce)) (q (w 0x75c19c838a83ab 0x4d4021814c83b3 0xf320a6c0d507ce 0x18bc1df41dd836e) (w 0xf9c0eb811103bf 0x64412841e381aa 0x15742be847f0ad6 0x78c07a814102ce)))) (q (q (q (w 0x1409585fb0646 0x7540ec8583029a 0x442002c13501aa 0x11dc2c1414d8362) (w 0x10c06a81c88323 0x3aa0d8c00507ce 0x10c0d881c7036e 0x3c4004005800a)) (q (w 0x26c24e82c3019e 0x160c2b5800f8916 0x77a067c1950202 0xcc404280eb8262) (w 0x11bc00280cf091e 0x3541f381cb073e 0xe7c237800e810b 0x2142b585830396))) (q (q (w 0x15740ee800501aa 0x42a002c399094a 0x3ca002c0050366 0x2c41be400f8032) (w 0xbb422c40198b06 0xe7c23783e70162 0x21600280d501f6 0x11bc1f381d10031)) (q (w 0x1406a855d073e 0x1574024856a8033 0x40c0e780f30286 0x18ec2c181b70372) (w 0x35400280b10326 0x64053801907ce 0x12613481b88033 0x73c2b5821d0d0d))))) (q (q (q (q (w 0x160c05880490206 0x3541f38193010a 0x1f62024c55d000a 0x1c34099801703fe) (w 0x15741dd808f0712 0x40407081950ad6 0x5e07d80430162 0x2162ae847d0b05)) (q (w 0x1241f380d5002e 0x40a00bc0050162 0x3c04040cf83be 0x2ac3ff863a801f) (w 0x3c3fb808d0556 0xe1406780f501fe 0xeec2b5808f0e1a 0x12400b80050162))) (q (q (w 0x3541f381010032 0x1405880850aba 0xf141ad8422800b 0x1c6c094801501fa) (w 0x5042c9817100ae 0x2c07a8131038e 0x4ac0fd818f089e 0x2408e813503aa)) (q (w 0x35400280a907ce 0x113c07d80a6801f 0x3c0fd80d10192 0xf9c002800901aa) (w 0x3ac3c082d6801f 0xef40c081350086 0x7ec1f3811d03ae 0x3e00280d5001e)))) (q (w 0x4ac0ca81670281 0x5e10e826e802b 0x15740c7844f039e 0x2400781cb093a) (w 0xf9c002856b016e 0xf81aa 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1794207),(1,220453289410566),(2,1035927980456919072),(4,1761313),(7,1035927980457803822),(8,284757040001736896694077046806),(9,25840670990350),(10,810741950969946158),(11,1396163716932059167),(14,117661637206151),(15,12415631392),(16,127008760717358),(17,6752269527285920596103),(18,101716906524718),(19,756691059396722734),(20,932333094333259921),(21,14832001084),(22,977399320330625047),(23,4243215057748434214943),(24,931034284138204792390368559159),(25,1711574588062138421),(26,127004801294382),(27,8117481711128026448011),(28,819742003264167969),(30,119860660584619),(31,62868385780973069826007071),(32,202325575204912),(33,11476754478),(34,14021219051797075517527),(37,1734138075160412020742),(40,127004935774254),(42,517963990832963606),(43,97318121644078),(44,14161174575),(45,100616723734642),(46,1035943925054070831),(47,126454307012669),(48,124806382018606),(49,15503646766),(50,5302198305),(52,15975704552955713945614),(57,127005874872366),(58,34759975013199706411245599),(59,765704855117422638),(60,932333094333194264),(61,127005875298350),(63,846777345595457582),(64,846763050601955374),(66,963870386418876442),(67,97866870767663),(68,1040455773166034990),(69,1044962121572474926),(71,83566574952471),(72,203417369460786),(74,963886882650742831),(75,101167351808046),(78,1040424982209970222),(79,7896138809286270738478),(81,355810211233259546),(82,542282724570629605300229947438),(86,127008760971310),(89,15975627995610272235545),(91,704545),(92,127008761307334),(93,856757880895007686586643243027),(94,11437746967876500570134),(95,12765556771658379026443),(96,93462515269664),(97,8338910223693027098675),(98,101167351783470),(99,10671595675),(100,10537361555),(101,569518614656015118688978886703),(102,10537361547),(103,1017930075965046898),(104,14698127515),(105,10671579283),(106,15436529779),(107,10671579275),(108,14698537099),(109,14698143899),(110,14698111123),(111,14698111115),(113,12282405043),(114,14228791503),(115,85772108693537),(116,12148170899),(118,10200817695),(120,986407079609893021),(121,11409866798),(122,12148170866),(123,12685058205),(124,98415552807026),(125,12013887643),(129,12617924778),(133,12617859226),(134,2213861508018545573910),(135,103366039781530),(136,12617924762),(137,11946770586),(138,10671571097),(139,10469744731),(145,1378164161628233746),(146,120410953392282),(147,12282388594),(148,86871620321313),(149,11611234350),(150,12013690994),(151,12282388627),(154,11409768494),(155,12684992669),(156,12684976283),(157,86322065752154),(158,100616857927827),(159,11812298798),(162,12282282098),(163,50583642456090),(164,12282282131),(165,100616656707630),(166,1441251948263325728),(167,12416622746),(168,1017933376915955826),(169,127008761110663),(170,14429708334),(171,100617327837352),(172,824252201572737178),(174,12281856078),(175,12147990675),(177,247715023680618510),(178,10537361542),(180,100616522227758),(181,12684951709),(182,15637749806),(183,15168102514),(185,127007485648942),(186,1302667),(187,127008761127078),(188,1908873),(190,98967993155738),(191,10738720925),(192,120960977551517),(193,100616723710066),(194,968375087236636827),(195,101716369662106),(196,12282183794),(197,4206091864026900660242),(198,109413688991858),(200,963870377963151374),(202,94018043166766),(203,14698561693),(204,1040449723436163186),(205,93697433009155169958764575),(206,100617327558790),(207,10470228001),(208,13893034119),(209,100616723554350),(210,15975272211790069760031),(211,1360113478899417102),(212,1360113478899384334),(213,1360112928808026126),(214,101167352061998),(215,96768433111086),(218,100067504767008),(221,824256599820484654),(225,11946770493),(229,432),(230,3758481440),(233,12322780866295170981919),(235,120410818691186),(236,1035948325248122994),(237,101167352160403),(238,175934075707424),(240,25840670941201),(246,10469253151),(253,10604478497),(260,1396146674501828630),(276,13872654188542054555676),(280,111833681743350910123655184),(310,3691372576),(311,11437373169657520209951),(312,355810211233259542),(316,175925887434800),(317,175925887434784),(318,64383085321286005657043078),(323,17594266599438),(333,927828394321231905),(336,3221487645),(340,8523413693231168536710),(342,8486484176286797348998),(346,4026990640),(347,2332729671694044334416522490560518),(353,11437373169657520111647),(354,826971452515142071626267508750),(360,85771571142672),(362,97318390079534),(369,113647513509919434832543798),(378,7600878292668978028559),(380,1504246261309063182),(405,175925887434799),(414,118211661160562),(415,120410684416114),(417,963886882650996851),(422,1540279456911474758),(423,124259109585010),(430,73752592536779443454320793),(431,1558296054712647754),(434,1540279456911376406),(435,1540279456911474710),(437,1558295504352788506),(448,30790016974870),(460,413),(462,420),(463,428),(474,424),(477,17594266632214),(480,47834259308566),(484,8486484176278274039822),(486,175934074650656),(497,16443408499),(500,4026925088),(505,127008761389254),(511,517964540790104090),(517,100066162040855),(519,16443146355),(524,954878582408495218),(527,63779392602162),(535,124257230536818),(539,4026990624),(540,65894353303266140340469810),(551,8338910223695174844530),(556,10552501480548282400794),(557,10551893420373029634070),(559,981863889644036127),(562,69521278376644494291419251),(565,3449143),(567,3514655),(573,30789479956497),(580,124255217016946),(582,3547439),(585,113257550340174),(586,3383607),(590,3547447),(597,66196584758190690435940467),(598,3547457),(600,85769625231420),(607,3514703),(613,3514711),(616,3514715),(624,3691249681),(626,3481959),(633,3449203),(648,26297235985448724523532298),(665,12215058489),(723,12282380345),(725,127008761249990),(734,13960339527),(739,1302673),(750,3481903),(765,986403780940742794),(777,196819494158374),(783,127007553347719),(794,203417369329714),(797,11812552750),(821,10671571089),(838,100616656593031),(851,225331384385924658206408327174),(853,1302681),(856,65289816507440175504367752),(902,14430027929),(909,14832697501),(930,1859699),(945,113252852031503),(961,1302561),(1008,100617260425262),(1009,11812519982),(1018,1022417731935420554),(1022,116010826260627),(1029,127008090284239),(1035,10604380193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x113c0e780fb0179 0x72c24e855d0136 0x3c0fd80d10192 0x2dc2b583e701aa) (w 0x145a002c0050012 0xb8c007c09309c2 0x661cc84f70b06 0x9ea000c0010009)) (q (w 0x8240e78111049e 0x454299801905c6 0xe64256849d09ee 0x1433581550396) (w 0x12635580048033 0x160c00780c30411 0x14cc17181cb093a 0x1242e3839909ee))) (q (q (w 0xf9c00080d502aa 0x1e0c002801901a6 0x45c1ff4001800a 0x52c00f820e800b) (w 0x67403f824f02d6 0x3e00081a101b2 0x53c3fe802b074d 0x65403f824f02fa)) (q (w 0x68406c819d0226 0x3c00082f302ba 0x5ac0a58148801f 0x654007855d03da) (w 0x36403f819d0226 0x502007c0010342 0x4dc21b8219035a 0x68403f824f01ee)))) (q (q (q (w 0x76c0ca40198002 0x4fc0ce811302fa 0x10dc1f48219036e 0x40d0807f049e) (w 0x169c21b40198032 0xae087824f003f 0x240d080430559 0x40078019026a)) (q (w 0x73c216841e801f 0x2942fd87e10646 0x6600081d90086 0x52c15e816b0d61) (w 0xe2438682150556 0x864113853f018a 0x64085824f086e 0x660008009024a))) (q (q (w 0x6743fe8187042d 0x17ec0958001032a 0x5ba024c00f0086 0x10c02480070956) (w 0x3c00c83e70002 0x9404b4019826a 0x40b487e101c6 0x12409e81948093)) (q (w 0x12600080430256 0xf2203fc2310a49 0x2a023c0470622 0x314232408d82d2) (w 0x93c08540938432 0xac0978093086e 0x55a015c1830012 0x67202bc05705aa))))) (q (q (q (q (w 0x15c09f81af02d2 0x73c2be804700fe 0x13cc015855d0226 0x640248183073a) (w 0x6ea007c001001e 0x400780fb01ba 0x154412d84b08033 0xac06481ba8057)) (q (w 0x3c07d80190b0e 0xf9c000816f0002 0xa2c309805e8033 0x2c01d80cd0612) (w 0xae0a180010342 0x400c81c3003d 0x1dc0118128803f 0x3dc09b81410016))) (q (q (w 0x32408e800101de 0x1544081800f019a 0x6400f855d023e 0x27c00480c0803f) (w 0x684079819d0056 0xed42728019001e 0x8e000801f025e 0x11942c380050b05)) (q (w 0x68c0ce80df019a 0x3c09780190162 0x16000801f0046 0x14093834f019d) (w 0x1600c83e70002 0x3ec10b400f8236 0x3c06b80d3011a 0x2340798001000a)))) (q (q (q (w 0x400780d701a6 0x2d40864001800a 0x50402880ac800b 0x4ac0fd815f001f) (w 0x660da80010e8a 0xfdc160816d0809 0x65401a82a5060e 0x6600087450032)) (q (w 0x7e0eb833f0831 0x202c19e83830831 0x4cc1bb80ae8047 0x5c401883650106) (w 0x1f8c01284950516 0x129426684fd007a 0x102c10e814d034a 0x9c0af80510aba))) (q (q (w 0x44401185830ad6 0x161c10e8004804b 0x15442b5855d0816 0x8c2c1824f004a) (w 0x1e440b40058222 0x4740fd855d0242 0x5cc0ca801f000a 0x1600080190222)) (q (w 0x1d1400080210329 0xb0c0a182a88033 0x1d14000855d043a 0x2dc00481cb093a) (w 0x6400381b50ad6 0xcc0c54005800a 0x157400a826f00ce 0xad40e081c50a56)))))) (q (q (q (q (q (w 0x15ac05b824f043a 0x13dc0e5849d095a 0x5040b083990a06 0x4ac08881fb01ee) (w 0x160898005036a 0x400c80e9001d 0x1e00287450256 0x64424e801705e9)) (q (w 0x3e2c1855d0396 0x157401c809b0701 0x6642c1800f0ad6 0x3d40968173002a) (w 0x4021800701f2 0x1609a8005039e 0x15ac2ae802d0775 0x2240ca807d06e2))) (q (q (w 0x1d1400280b10002 0x2c41cf846f08b2 0x50c0564007800a 0x12742ae821d0586) (w 0x1c05b856b0396 0x6a003c7450002 0xd404582a702f2 0x72c059856a801f)) (q (w 0xdd41f883890a7e 0x654244807d06e2 0x1c0008005001e 0x3e00280b1010a) (w 0x40b9808103f5 0x5e06881fa802b 0x82413c82570245 0x2ec001821d0922)))) (q (q (q (w 0x6dc2be804d0b0e 0x204227800d00c2 0x11bc00481390192 0x12b41cf84d10996) (w 0x26c0b181cb093a 0x157405880fb016e 0x5c2b58139002a 0x1c00781fb000a)) (q (w 0x324066809c8007 0x12b40ee863a800f 0x7ea006c0030396 0x4002800d000e) (w 0x403980038006 0x4001807b028a 0xf32002c11b0007 0x1840db8119023a))) (q (q (w 0x2c1cc84a50042 0x400280d701a6 0x600080630006 0xe1da85dd034d) (w 0x162b5826d0001 0x6fc02980690395 0x1c40378634800f 0xeec143804f0096)) (q (w 0x107a006c39d09e6 0x21a007c06b00da 0x5600080d9033a 0x12a009c0130001) (w 0x13c216800d001e 0x362ae80010026 0xad2007c0110af1 0x40df821d0336))))) (q (q (q (q (w 0x460e5849d016e 0xe7c237845b0162 0x15f405b809b0002 0xd7a009c00d0ad6) (w 0x144435382c505be 0x3442a840178526 0x106c1f085aa8033 0x6e14d8493063e)) (q (w 0xc2c00d805305f1 0xd9c145837701e2 0x65c191811d0782 0x12fc1de81810592) (w 0xe74279839f0996 0x1d141f9401b816e 0xbe4145830b07be 0x7e164811d03a6))) (q (q (w 0x107c0bd81cf0225 0x7c0df84930006 0xe7c25f801b0212 0x65c1de83230302) (w 0x3408f80190aa2 0x7b400640198002 0xaa41f080908037 0x564089868d039e)) (q (w 0x73c048401f8012 0x4ec0a9821707c2 0x6a40bd8143003e 0x72c24681bf0006) (w 0xd7a001c39d09e6 0xa4c00b82b70692 0x12fc02a83c10562 0x5e193839f09a2)))) (q (q (q (w 0xebc14680750589 0x2641b58147056e 0x2ec05f8017020a 0xfac0768003064e) (w 0x134426584bf08de 0x400d80b7073e 0x842001c00d0026 0x50c0e783e102ee)) (q (w 0x6a419384390836 0xc0df85790926 0x13cc0e5848d0012 0x400c80b7073a) (w 0x3a001c00d0026 0xc0298109020e 0x3405b80010032 0xdc255400387d6))) (q (q (w 0x32c02e834306a2 0x6c0688197077a 0x4c0068009023a 0xdaa007c0010006) (w 0x1940828099056e 0x2ec05f802f002e 0x11bc0298587064e 0x2dc1cf84d10996)) (q (w 0x3e000800d001e 0x3c2bd84930089 0xe6427484f70a06 0xe001800d016e) (w 0xa1400582a50b55 0x65c3a2809500b2 0x3400480010036 0x52007c00301b2))))))) (q (q (q (q (q (w 0x6c06880d5003a 0xc0068009001e 0x4430f813a801f 0x2e2008c45f0636) (w 0xc9c1e0828b0e8a 0x2dc2b5809b0022 0x6c0068003001e 0x4a413e835c8023)) (q (w 0x1c6c1bb831b01ca 0xa2c14c834d007e 0xe7c2658003023a 0x4e00680b7064e) (w 0x103c1ad80f701f9 0xa64009871b07c6 0x5940068003023a 0x3c3a285870172))) (q (q (w 0x24001801d0036 0xfa004c011001a 0x6fc020830b0b7a 0xe6427480030b0e) (w 0x3405b80010012 0x46c001c55d001e 0x11ec16884368013 0x14e2007c533001b)) (q (w 0x145a008c52503c2 0x3415081bd044e 0x4e1cc84f70452 0x3a00ac5c70005) (w 0x4c008400f81ce 0x39c0068219030a 0x400a80c7001e 0xc35580030012)))) (q (q (q (w 0x15f404782708007 0x157407680010ad6 0x57400380008013 0xc0c440078006) (w 0x5740518000801b 0x3405880ed0006 0x2004c55d0012 0x5fc0cf400d839a)) (q (w 0x1408e8009001f 0x34c3fa842e8023 0x5d404381450426 0x2400181270002) (w 0x14cc00640098022 0xc00482f302ba 0x362ae80ed0013 0x34004811d001d))) (q (q (w 0x6ac0a181448013 0x17740bd80030002 0x874195400d876a 0x15ac0008399094a) (w 0x11ac0b180b10336 0x15ac05b809b073a 0xa40008763000a 0x24002811d03f6)) (q (w 0x3e2ae8005102e 0x340074007800e 0x14c00381fb00b6 0xc007815d0002) (w 0x1e0c00240018aba 0xf9c0a840058002 0x56c08c80a106e6 0x36c069800b031a))))) (w 0x5140c4821301ae 0xc0008005024e 0x12 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h32 h53 h55 h59 h61 h71 h75 h95 h112 h117 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u56 := (R (R (R Z4158 u53 53) u117 117) u120 120)
  have u60 := (R (R (R Z4160 u53 53) u117 117) u124 124)
  have u62 := (R (R (R Z4161 u53 53) u117 117) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1329 82),(R u60 (R u56 Z2652 56) 60),(R u1 Z9 1)⟩,⟨(R Z455 u75 75),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3495,(R Z455 u75 75)⟩,⟨Z723,(R (R Z2005 u111 111) u119 119),Z3868,Z723⟩,⟨Z1063,(R u60 Z2243 60),Z4114,Z1063⟩⟩,⟨⟨Z174,(R u60 Z1404 60),Z2958,Z174⟩,⟨Z610,Z1789,Z3596,Z610⟩,⟨(R u32 Z783 32),(R Z2060 u120 120),Z3902,(R u32 Z783 32)⟩,⟨Z1129,Z2307,Z1129,Z1129⟩⟩,⟨⟨Z288,Z1481,(R u60 Z3087 60),Z288⟩,⟨Z634,(R u98 Z1837 98),Z3691,Z634⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2112 u97 97),Z3937,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2364,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1552 u96 96) u126 126),Z3323,(R Z403 u71 71)⟩,⟨Z666,(R u34 Z1917 34),Z3784,Z666⟩,⟨Z970,Z2172,Z4034,Z970⟩,⟨Z1271,Z2488,Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1364 u59 59),(R u62 (R u56 Z2768 56) 62),(R u65 Z28 65)⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3536,Z498⟩,⟨Z729,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3880,Z729⟩,⟨(R u18 Z1077 18),(R u112 Z2256 112),Z4130,(R u18 Z1077 18)⟩⟩,⟨⟨Z185,Z1423,(R (R Z2964 u123 123) u125 125),Z185⟩,⟨(R Z614 u75 75),(R Z1794 u97 97),Z3616,(R Z614 u75 75)⟩,⟨(R u32 Z794 32),Z2077,Z3912,(R u32 Z794 32)⟩,⟨(R Z1154 u55 55),(R (R Z2326 u111 111) u125 125),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z310,(R (R Z1497 u95 95) u125 125),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z310⟩,⟨Z650,Z1852,Z3719,Z650⟩,⟨(R Z940 u17 17),(R u34 Z2128 34),Z3949,(R Z940 u17 17)⟩,⟨Z1214,(R u63 Z2394 63),Z1214,Z1214⟩⟩,⟨⟨(R u1 Z417 1),(R u63 (R u32 Z1563 32) 63),Z3328,(R u1 Z417 1)⟩,⟨Z670,(R u98 Z1938 98),Z3826,Z670⟩,⟨(R u82 Z998 82),(R Z2195 u59 59),Z4044,(R u82 Z998 82)⟩,⟨Z1280,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1389 u95 95) u123 123),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u1 Z101 1)⟩,⟨Z519,Z1763,Z3559,Z519⟩,⟨Z749,(R u56 Z2021 56),Z3884,Z749⟩,⟨(R u18 Z1094 18),(R Z2273 u124 124),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1446 u96 96) u124 124),(R u62 Z2971 62),(R u1 Z211 1)⟩,⟨Z618,(R u34 Z1801 34),Z3632,Z618⟩,⟨Z814,Z2093,Z3919,Z814⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u62 Z2337 62),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z318,(R u32 Z1503 32),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z318⟩,⟨Z654,Z1882,Z3739,Z654⟩,⟨Z951,(R u98 Z2152 98),(R (R Z3956 u53 53) u117 117),Z951⟩,⟨Z1236,(R u63 Z2401 63),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1573 63),Z3339,(R u1 Z424 1)⟩,⟨Z705,Z1955,Z3835,Z705⟩,⟨(R u82 Z1008 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z4059,(R u82 Z1008 82)⟩,⟨(R u18 Z1293 18),Z2636,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,Z2912,(R u65 Z130 65)⟩,⟨Z530,Z1778,Z3575,Z530⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),(R u112 Z2042 112),Z3896,(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R Z2297 u61 61),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1470 u61 61),(R (R (R Z3013 u114 114) u124 124) u126 126),(R u65 Z237 65)⟩,⟨Z630,(R u98 Z1827 98),Z3641,Z630⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2102,Z3929,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1184 32),(R u112 Z2356 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨Z399,(R u62 (R u32 Z1515 32) 62),(R u63 Z3246 63),Z399⟩,⟨Z659,(R (R Z1903 u97 97) u117 117),Z3763,Z659⟩,⟨Z962,(R u98 Z2161 98),Z3971,Z962⟩,⟨Z1262,(R u128 (R u112 Z2477 112) 128),Z1262,Z1262⟩⟩,⟨⟨(R u65 Z441 65),(R (R u32 Z1628 32) u64 64),Z3465,(R u65 Z441 65)⟩,⟨Z718,(R Z1982 u55 55),Z3860,Z718⟩,⟨(R u82 Z1012 82),(R u60 Z2226 60),Z4104,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R Z2644 u123 123),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1331 82),(R u60 (R u56 Z2664 56) 60),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z486,(R u98 Z1735 98),Z3496,Z486⟩,⟨Z724,(R (R Z2006 u71 71) u111 111),Z3873,Z724⟩,⟨(R (R Z1072 u81 81) u117 117),(R u112 Z2250 112),(R (R Z4119 u53 53) u117 117),(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z175,(R u60 (R u32 Z1407 32) 60),(R (R Z2959 u123 123) u125 125),Z175⟩,⟨Z611,Z1790,Z3613,Z611⟩,⟨(R u32 Z785 32),Z2064,Z3906,(R u32 Z785 32)⟩,⟨Z1132,Z2311,Z1132,Z1132⟩⟩,⟨⟨(R Z298 u66 66),Z1490,(R u60 Z3091 60),(R Z298 u66 66)⟩,⟨Z645,(R u98 Z1839 98),Z3697,Z645⟩,⟨Z917,(R Z2114 u97 97),Z3940,Z917⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u112 Z2368 112),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z404 u71 71),(R u63 (R u32 Z1557 32) 63),Z3324,(R Z404 u71 71)⟩,⟨Z667,(R u34 Z1922 34),Z3787,Z667⟩,⟨(R u18 Z972 18),Z2174,Z4038,(R u18 Z972 18)⟩,⟨Z1273,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1366 u59 59),(R (R (R (R Z2800 u114 114) u117 117) u120 120) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z509 u66 66),Z1746,Z3540,(R Z509 u66 66)⟩,⟨Z735,Z2011,Z3881,Z735⟩,⟨(R u18 Z1081 18),Z2258,(R (R Z4153 u53 53) u117 117),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1428,Z2965,(R Z190 u66 66)⟩,⟨(R Z615 u75 75),(R Z1795 u97 97),Z3617,(R Z615 u75 75)⟩,⟨(R u112 Z807 112),(R Z2086 u33 33),(R (R Z3913 u53 53) u117 117),(R u112 Z807 112)⟩,⟨(R Z1155 u55 55),(R (R Z2328 u111 111) u125 125),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z314,(R Z1498 u125 125),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z314⟩,⟨Z651,Z1854,Z3722,Z651⟩,⟨Z948,(R u98 Z2145 98),Z3950,Z948⟩,⟨(R (R Z1230 u96 96) u120 120),(R u63 Z2396 63),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1569 63),Z3333,(R u1 Z420 1)⟩,⟨Z675,(R u98 Z1942 98),Z3829,Z675⟩,⟨(R u82 Z999 82),(R Z2196 u59 59),(R (R Z4045 u53 53) u117 117),(R u82 Z999 82)⟩,⟨(R Z1282 u81 81),Z2594,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1390 u75 75) u95 95) u123 123),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u1 Z102 1)⟩,⟨Z522,Z1764,Z3560,Z522⟩,⟨Z750,(R Z2033 u48 48),Z3885,Z750⟩,⟨(R u82 Z1103 82),Z2276,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1447,(R u62 (R u60 Z2977 60) 62),(R u65 Z225 65)⟩,⟨Z621,(R u34 Z1810 34),Z3633,Z621⟩,⟨(R u112 Z816 112),Z2094,Z3923,(R u112 Z816 112)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u62 Z2339 62),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u62 (R u32 Z1504 32) 62),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z320⟩,⟨Z656,Z1887,Z3741,Z656⟩,⟨Z952,(R u98 Z2154 98),Z3963,Z952⟩,⟨Z1248,(R u63 Z2402 63),Z1248,Z1248⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1617 32),Z3341,(R u1 Z426 1)⟩,⟨Z706,Z1958,Z3837,Z706⟩,⟨(R u82 Z1009 82),(R (R (R Z2221 u75 75) u111 111) u123 123),(R (R Z4060 u53 53) u117 117),(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R u32 Z1400 32),(R (R Z2933 u59 59) u61 61),(R (R Z139 u71 71) u75 75)⟩,⟨Z531,Z1779,Z3578,Z531⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),(R u112 Z2046 112),Z3897,(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),(R Z2299 u61 61),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1471 u61 61),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u65 Z238 65)⟩,⟨Z631,(R u98 Z1828 98),Z3644,Z631⟩,⟨(R u82 Z906 82),Z2103,Z3930,(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),(R u112 Z2357 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R Z400 u71 71),(R u62 (R u32 Z1516 32) 62),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z400 u71 71)⟩,⟨Z660,(R (R Z1904 u97 97) u117 117),Z3765,Z660⟩,⟨Z963,(R u98 Z2163 98),Z3975,Z963⟩,⟨Z1264,(R u128 (R u112 Z2480 112) 128),Z1264,Z1264⟩⟩,⟨⟨(R u65 Z449 65),(R (R u32 Z1629 32) u64 64),Z3467,(R u65 Z449 65)⟩,⟨Z719,(R Z1983 u55 55),Z3861,Z719⟩,⟨Z1023,(R u60 Z2231 60),Z4108,Z1023⟩,⟨(R u82 Z1323 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1332 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u65 Z24 65)⟩,⟨Z488,(R u98 Z1736 98),Z3498,Z488⟩,⟨Z725,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3874,Z725⟩,⟨(R (R Z1074 u81 81) u117 117),Z2253,Z4127,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z176,(R u60 (R u32 Z1412 32) 60),(R (R Z2960 u123 123) u125 125),Z176⟩,⟨(R Z612 u75 75),Z1791,Z3614,(R Z612 u75 75)⟩,⟨(R u32 Z789 32),Z2065,Z3907,(R u32 Z789 32)⟩,⟨Z1135,(R (R Z2323 u111 111) u125 125),Z1135,Z1135⟩⟩,⟨⟨Z308,(R (R Z1495 u95 95) u125 125),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z308⟩,⟨Z646,(R u98 Z1841 98),Z3706,Z646⟩,⟨Z926,(R Z2115 u97 97),Z3944,Z926⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u112 Z2370 112),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z405,(R u63 (R u32 Z1560 32) 63),Z3325,Z405⟩,⟨Z668,(R u98 Z1932 98),Z3789,Z668⟩,⟨(R u18 Z981 18),(R Z2191 u59 59),Z4039,(R u18 Z981 18)⟩,⟨Z1274,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z1274,Z1274⟩⟩⟩,⟨⟨⟨Z88,(R Z1367 u59 59),(R (R (R (R Z2801 u114 114) u117 117) u120 120) u126 126),Z88⟩,⟨(R Z510 u66 66),Z1751,Z3543,(R Z510 u66 66)⟩,⟨Z747,(R u56 Z2014 56),Z3882,Z747⟩,⟨(R u18 Z1083 18),(R u112 Z2262 112),Z4155,(R u18 Z1083 18)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1441 u96 96),(R u62 (R u60 Z2966 60) 62),(R Z191 u66 66)⟩,⟨(R Z616 u75 75),(R Z1796 u97 97),Z3619,(R Z616 u75 75)⟩,⟨(R u112 Z810 112),(R Z2089 u33 33),Z3915,(R u112 Z810 112)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2329,(R (R Z1176 u71 71) u95 95),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨Z315,(R (R Z1499 u95 95) u125 125),(R u62 Z3194 62),Z315⟩,⟨Z652,Z1867,Z3724,Z652⟩,⟨Z949,(R u98 Z2148 98),Z3951,Z949⟩,⟨(R (R Z1234 u96 96) u120 120),(R u63 Z2398 63),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1571 63),Z3335,(R u1 Z421 1)⟩,⟨Z700,(R u98 Z1943 98),Z3830,Z700⟩,⟨(R u82 Z1000 82),Z2198,Z4053,(R u82 Z1000 82)⟩,⟨(R Z1286 u81 81),(R (R Z2615 u55 55) u59 59),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u65 Z117 65)⟩,⟨Z525,(R Z1769 u33 33),Z3572,Z525⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),(R u112 Z2039 112),Z3886,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2281,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1455,(R u62 (R u60 Z2978 60) 62),(R u65 Z226 65)⟩,⟨Z622,(R u34 Z1811 34),Z3635,Z622⟩,⟨(R u112 Z818 112),Z2096,Z3924,(R u112 Z818 112)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u62 Z2348 62),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z353,(R u62 Z1509 62),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z353⟩,⟨Z657,Z1893,Z3745,Z657⟩,⟨Z960,(R u98 Z2157 98),Z3964,Z960⟩,⟨(R Z1259 u17 17),(R u128 (R u112 Z2473 112) 128),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z437 65),(R u32 Z1618 32),Z3460,(R u65 Z437 65)⟩,⟨Z713,Z1971,Z3854,Z713⟩,⟨(R u82 Z1010 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z4062,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z172,(R u60 (R u32 Z1401 32) 60),(R (R Z2934 u59 59) u61 61),Z172⟩,⟨Z584,Z1780,Z3579,Z584⟩,⟨Z777,(R u112 Z2052 112),Z3900,Z777⟩,⟨(R u82 Z1115 82),(R Z2300 u61 61),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1478,(R u60 Z3085 60),(R u65 Z239 65)⟩,⟨Z632,(R u98 Z1829 98),Z3684,Z632⟩,⟨(R u82 Z907 82),Z2106,Z3934,(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),(R u112 Z2359 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R Z401 u71 71),Z1532,Z3317,(R Z401 u71 71)⟩,⟨Z663,(R u34 Z1910 34),Z3773,Z663⟩,⟨(R Z966 u81 81),Z2166,(R (R Z3976 u53 53) u117 117),(R Z966 u81 81)⟩,⟨Z1267,(R u128 (R u112 Z2481 112) 128),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z450 65),(R (R u32 Z1630 32) u64 64),Z3488,(R u65 Z450 65)⟩,⟨Z720,(R Z1984 u55 55),Z3864,Z720⟩,⟨(R (R Z1046 u17 17) u53 53),(R u60 Z2233 60),(R (R Z4109 u53 53) u117 117),(R (R Z1046 u17 17) u53 53)⟩,⟨(R u82 Z1325 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R u62 (R u56 Z2767 56) 62),(R u65 Z25 65)⟩,⟨Z497,(R u98 Z1739 98),Z3517,Z497⟩,⟨Z726,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3875,Z726⟩,⟨(R (R Z1075 u81 81) u117 117),(R u112 Z2254 112),(R (R Z4128 u53 53) u117 117),(R (R Z1075 u81 81) u117 117)⟩⟩,⟨⟨Z184,(R u60 (R u32 Z1413 32) 60),(R (R Z2961 u123 123) u125 125),Z184⟩,⟨(R Z613 u75 75),Z1792,Z3615,(R Z613 u75 75)⟩,⟨(R u32 Z791 32),Z2076,Z3908,(R u32 Z791 32)⟩,⟨(R Z1153 u55 55),(R (R Z2325 u111 111) u125 125),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z309,(R (R Z1496 u95 95) u125 125),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z309⟩,⟨Z647,Z1850,Z3718,Z647⟩,⟨Z935,(R u34 Z2119 34),Z3945,Z935⟩,⟨Z1211,(R Z2380 u126 126),Z1211,Z1211⟩⟩,⟨⟨Z406,(R u63 (R u32 Z1562 32) 63),Z3327,Z406⟩,⟨Z669,(R u98 Z1936 98),Z3823,Z669⟩,⟨(R u82 Z997 82),(R Z2193 u59 59),Z4040,(R u82 Z997 82)⟩,⟨Z1277,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1388 u75 75) u95 95),(R u56 Z2872 56),(R u1 Z100 1)⟩,⟨Z518,Z1754,Z3553,Z518⟩,⟨Z748,(R u56 Z2017 56),Z3883,Z748⟩,⟨(R u18 Z1087 18),(R u112 Z2267 112),(R (R Z4159 u53 53) u117 117),(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1442 u96 96) u124 124),(R u60 Z2968 60),(R u1 Z205 1)⟩,⟨Z617,Z1799,Z3620,Z617⟩,⟨(R u112 Z812 112),Z2091,Z3918,(R u112 Z812 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2335 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z317,Z1500,(R u62 Z3195 62),Z317⟩,⟨Z653,Z1880,Z3735,Z653⟩,⟨Z950,(R u98 Z2151 98),Z3955,Z950⟩,⟨Z1235,(R u63 Z2399 63),Z1235,Z1235⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1572 63),Z3337,(R u1 Z423 1)⟩,⟨Z703,(R u98 Z1944 98),Z3833,Z703⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z4055,(R u82 Z1007 82)⟩,⟨(R u18 Z1290 18),(R (R Z2619 u55 55) u59 59),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u65 Z118 65)⟩,⟨Z529,Z1777,Z3574,Z529⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z2041,Z3895,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u82 Z1108 82),Z2294,(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1469 u61 61),(R (R (R Z3012 u114 114) u124 124) u126 126),(R u65 Z227 65)⟩,⟨Z628,(R u98 Z1826 98),Z3639,Z628⟩,⟨(R u112 Z821 112),Z2097,Z3928,(R u112 Z821 112)⟩,⟨Z1182,(R Z2351 u48 48),Z1182,Z1182⟩⟩,⟨⟨Z392,(R u62 (R u32 Z1513 32) 62),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z392⟩,⟨Z658,(R (R Z1901 u97 97) u117 117),Z3756,Z658⟩,⟨Z961,(R u98 Z2160 98),Z3969,Z961⟩,⟨(R Z1260 u17 17),(R u128 (R u112 Z2475 112) 128),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1623 32),Z3463,(R u65 Z440 65)⟩,⟨Z715,(R Z1979 u55 55),Z3858,Z715⟩,⟨(R u82 Z1011 82),Z2223,Z4103,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R Z2643 u119 119),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z173,(R u60 Z1403 60),(R (R Z2935 u59 59) u61 61),Z173⟩,⟨Z606,Z1781,Z3589,Z606⟩,⟨(R u32 Z780 32),(R u112 Z2055 112),Z3901,(R u32 Z780 32)⟩,⟨(R u82 Z1121 82),(R Z2302 u61 61),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z275,Z1479,(R u60 Z3086 60),Z275⟩,⟨Z633,(R u98 Z1836 98),Z3686,Z633⟩,⟨(R u82 Z910 82),Z2109,(R (R Z3935 u53 53) u117 117),(R u82 Z910 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2362,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R Z402 u71 71),Z1534,Z3318,(R Z402 u71 71)⟩,⟨Z664,(R u34 Z1916 34),Z3774,Z664⟩,⟨(R Z967 u81 81),Z2170,(R (R Z4029 u53 53) u117 117),(R Z967 u81 81)⟩,⟨Z1268,(R u112 (R Z2483 u111 111) 112),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z452 65),(R (R u32 Z1631 32) u64 64),Z3493,(R u65 Z452 65)⟩,⟨Z721,Z1985,Z3866,Z721⟩,⟨Z1051,(R u60 Z2239 60),Z4111,Z1051⟩,⟨(R u82 Z1328 82),Z2647,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
