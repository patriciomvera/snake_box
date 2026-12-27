import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2577046 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1966192) (lf 141838208024582) (lf 141838208024582)) (lf 133053390684339) (lf 12765570287955625001034) (lf 8658034801)) (node (lf 1253401) (lf 106115288604825) (lf 123709958095064) (lf 3326265)) (node (lf 160532187676712) (lf 11806492703664571351072) (lf 132507057873069) (lf 3441003)) (node (lf 25841409253391) (lf 50033618231379) (lf 139104664576181) (lf 126454038577176))) (node (node (node (lf 9887797121271134814221) (lf 133055537627226) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16443220149) (lf 53332555816989) (lf 3482023)) (node (lf 50029725442067) (lf 103916399648923) (lf 130857454854310) (lf 3195205)) (node (lf 100617059377319) (lf 6912794631) (lf 62129722695761) (lf 3424627)) (node (lf 35737416622121) (lf 7852499029) (lf 136904835801273) (lf 133051376877596))) (node (node (node (lf 44533509398537) (lf 136355146301546) (lf 44533509398537) (lf 44533509398537)) (lf 101167352135846) (lf 139103322218653) (lf 3277089)) (node (lf 103914386186389) (lf 68723570860061) (lf 132506789404841) (lf 3424599)) (node (lf 12416589993) (lf 7315497035) (lf 1085498367919587536) (lf 3416479)) (node (lf 132503030849705) (lf 122060287959190) (lf 16846119099) (lf 126456051843126))) (node (node (lf 12080873621) (lf 66524816023593) (lf 14967070935) (lf 3440943)) (node (lf 18143888220177) (lf 139100906021021) (lf 137454927315179) (lf 3473761)) (node (lf 1417261) (lf 6510223433) (lf 137455330025650) (lf 119856431841296)) (node (lf 32439284441139) (lf 66526963769369) (lf 139104664395965) (lf 138550948364346)))) (node (node (node (node (lf 2617434119) (lf 119861129461846) (lf 2617434119) (lf 2617434119)) (lf 4094107701) (lf 12765570287405265141786) (lf 8657969217)) (node (lf 48932092911641) (lf 7084382990303170461848) (lf 194620672491619) (lf 3473723)) (node (lf 12081004712) (lf 106115490054320) (lf 131957302050988) (lf 3178861)) (node (lf 1360112928808026126) (lf 63228026216531) (lf 138555110105268) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 128657893703776) (lf 1171471) (lf 1171471)) (lf 31339772796951) (lf 68725987057749) (lf 3490059)) (node (lf 50031738707987) (lf 137451571470514) (lf 1908841) (lf 3162443)) (node (lf 100067236446375) (lf 7047028807) (lf 62129454063665) (lf 3309941)) (node (lf 62126769446959) (lf 48934106587159) (lf 1121530463204868280) (lf 1425454))) (node (node (node (lf 97316511015049) (lf 138554572243056) (lf 97316511015049) (lf 97316511015049)) (lf 1515577) (lf 138553499295900) (lf 3227941)) (node (lf 990895282651873420) (lf 68723839311917) (lf 136355080093864) (lf 3178841)) (node (lf 15637749897) (lf 5436432455) (lf 1085497268139327664) (lf 3441023)) (node (lf 106114751766673) (lf 66526426882133) (lf 68727329366109) (lf 136351656640566))) (node (node (lf 30238247673863) (lf 106115288719541) (lf 53332555800657) (lf 3211569)) (node (lf 53328528777233) (lf 139101174472877) (lf 1941613) (lf 3162467)) (node (lf 4094042157) (lf 6510223377) (lf 68727597867123) (lf 131951059927056)) (node (lf 32439284424723) (lf 123709622509721) (lf 1139548160517701820) (lf 123158187999296)))) (node (node (node (node (lf 11275534473) (lf 131955757547606) (lf 11275534473) (lf 11275534473)) (lf 12416622771) (lf 122060556427418) (lf 3195139)) (node (lf 119309428007063) (lf 1531963) (lf 57731273482279) (lf 3350935)) (node (lf 30239321546759) (lf 12953518256) (lf 16175194343) (lf 3285391)) (node (lf 96768768655502) (lf 12470404365078758055954) (lf 66527500640313) (lf 105563585773596))) (node (node (node (lf 3154239499) (lf 138553498501216) (lf 3154239499) (lf 3154239499)) (lf 1396146674501828630) (lf 68725987057693) (lf 3375385)) (node (lf 12550643867) (lf 1548349) (lf 66527500755017) (lf 3457359)) (node (lf 3825541159) (lf 6107537483) (lf 13577380161131920359472) (lf 3408249)) (node (lf 62126769446953) (lf 12617996333166656897046) (lf 16980599019) (lf 136351119769646))) (node (node (lf 936845489248239752) (lf 35737953558553) (lf 6510338135) (lf 3162407)) (node (lf 14966546575) (lf 106115557187765) (lf 59930565173291) (lf 3440987)) (node (lf 58827831877675) (lf 1504253957957566534) (lf 64329148424243) (lf 83572547584016)) (node (lf 132504104607913) (lf 53332287348761) (lf 14020102025498824769596) (lf 117660227125306))) (node (node (lf 47832446984199) (lf 106115288719513) (lf 53332287299617) (lf 3326259)) (node (lf 53330676293657) (lf 9298010295745849426076) (lf 68726792478797) (lf 3408231)) (node (lf 12685025453) (lf 62128917192777) (lf 68727329415221) (lf 85772107743256)) (node (lf 11289920813158069854226) (lf 123159866687640) (lf 2056431) (lf 133053792796736)))) (node (node (node (node (lf 2885902347) (lf 123159932829786) (lf 2885902347) (lf 2885902347)) (lf 12685090997) (lf 1810525) (lf 3293443)) (node (lf 972878684850667656) (lf 1414163272303001642) (lf 1612345848116068390) (lf 3506497)) (node (lf 56628003266567) (lf 5839069255) (lf 16040911023) (lf 3482023)) (node (lf 130853629116558) (lf 6241820755) (lf 13872528070709319761976) (lf 123155772080156))) (node (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 105181121531399715324264476) (lf 3293467)) (node (lf 119859250954395) (lf 68723839311931) (lf 13282160193960348811304) (lf 3293523)) (node (lf 11879653543) (lf 7181262859) (lf 132507057856721) (lf 3187075)) (node (lf 97318524526737) (lf 14899937495) (lf 16846315739) (lf 1490998))) (node (node (lf 3422773267) (lf 35737953542169) (lf 778327) (lf 3244331)) (node (lf 14899429526) (lf 103916399665309) (lf 1630362445917470762) (lf 3318163)) (node (lf 58827831861259) (lf 1712209) (lf 1666395641519685682) (lf 102264245534736)) (node (lf 8855301943827497320592) (lf 66526963769429) (lf 139105067180221) (lf 128655343566906))) (node (node (lf 14429659287) (lf 136901614297241) (lf 106390194929471083827036192) (lf 3473719)) (node (lf 10625756967207516209168) (lf 35738222010401) (lf 13429734148749316948012) (lf 3211625)) (node (lf 15906349229) (lf 132506252353681) (lf 13724936101522781667380) (lf 1245208)) (node (lf 133603213615283) (lf 1794139) (lf 8658067577) (lf 1785946))))) (node (node (node (node (node (lf 1543626759) (lf 1982578) (lf 1543626759) (lf 1543626759)) (lf 1482805) (lf 104575551798932480008470554) (lf 8658034785)) (node (lf 31338296188951) (lf 136902151184553) (lf 123709958095056) (lf 3359035)) (node (lf 1417385) (lf 11806492703664571285536) (lf 139104127639725) (lf 3457387)) (node (lf 1360113478899417126) (lf 63227757764691) (lf 139104933028021) (lf 128653061865496))) (node (node (node (lf 95118293082253) (lf 136354072559706) (lf 95118293082253) (lf 95118293082253)) (lf 16443154581) (lf 68725718605909) (lf 3514795)) (node (lf 32437539397643) (lf 138001394393267) (lf 15571148966) (lf 3227973)) (node (lf 127005338443943) (lf 56630687883271) (lf 62129722695729) (lf 3506547)) (node (lf 26941189333009) (lf 7852433429) (lf 136905574121688) (lf 136349911810076))) (node (node (node (lf 44533509529617) (lf 138554169589866) (lf 44533509529617) (lf 44533509529617)) (lf 101167352135830) (lf 138553499295962) (lf 3326241)) (node (lf 121508719730837) (lf 35738221977629) (lf 136904835915945) (lf 3473751)) (node (lf 11879653513) (lf 6241787981) (lf 1085498367919587504) (lf 3359103)) (node (lf 106114751783057) (lf 14899929238) (lf 9298289549712696230074) (lf 128655075131446))) (node (node (lf 1237015) (lf 66524816023577) (lf 1827035) (lf 3457327)) (node (lf 35736342732825) (lf 106115557138589) (lf 15973843179) (lf 3490145)) (node (lf 3288703019) (lf 7583965257) (lf 16376553650) (lf 123154966773776)) (node (lf 63225610018867) (lf 103972048106303450790821912) (lf 1139548161054703836) (lf 1572928)))) (node (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 7852204085) (lf 122610379350171) (lf 8657838145)) (node (lf 48932092846089) (lf 9150449853405433594024) (lf 194621209362531) (lf 3506491)) (node (lf 1368103) (lf 106115490054320) (lf 138554371817644) (lf 3244397)) (node (lf 97318524477583) (lf 50033618214931) (lf 2039929) (lf 138548666662936))) (node (node (node (lf 1140973579) (lf 131956428636256) (lf 1140973579) (lf 1140973579)) (lf 31339772698647) (lf 53332555767837) (lf 3326221)) (node (lf 50031738707979) (lf 1126003273486450842) (lf 66528037642343) (lf 3342667)) (node (lf 126455515512999) (lf 5973352521) (lf 13577380161132188991568) (lf 3342709)) (node (lf 62125695688721) (lf 48934106488855) (lf 136904768684216) (lf 117659421818926))) (node (node (node (lf 114910844559503) (lf 136355683172466) (lf 114910844559503) (lf 114910844559503)) (lf 35737953558581) (lf 1826911) (lf 3260709)) (node (lf 990895282651824268) (lf 68723839311901) (lf 136355549880488) (lf 3211609)) (node (lf 8560118009301034123400) (lf 5436432399) (lf 1990771) (lf 3473791)) (node (lf 132504104607917) (lf 48934106603545) (lf 68727329235005) (lf 138550679928886))) (node (node (lf 47830433718279) (lf 101717107974297) (lf 53332555800609) (lf 3162419)) (node (lf 53330676293661) (lf 139101174472861) (lf 68727060930667) (lf 3309923)) (node (lf 7315267629) (lf 7583965201) (lf 66528306159701) (lf 133050571571216)) (node (lf 63225878470707) (lf 136903762043033) (lf 1139544861982818492) (lf 126456722931776)))) (node (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 12685058227) (lf 1126021967399051418) (lf 3227907)) (node (lf 828746454143238280) (lf 33539064487979) (lf 56631493189671) (lf 3375425)) (node (lf 56628540153895) (lf 630857) (lf 16175194287) (lf 3375473)) (node (lf 130853696299174) (lf 12470512451469814947858) (lf 13872528070710125199448) (lf 1277980))) (node (node (node (lf 3154239495) (lf 128658296356966) (lf 3154239495) (lf 3154239495)) (lf 1396146674501730326) (lf 68725718556701) (lf 3162395)) (node (lf 14698127515) (lf 35738222026805) (lf 66527500754985) (lf 3490127)) (node (lf 3825606697) (lf 7181279307) (lf 132507192074449) (lf 3424633)) (node (lf 62126769446929) (lf 12617996333166656798742) (lf 16980599003) (lf 138550143057966))) (node (node (lf 1812127763) (lf 66524816023607) (lf 794719) (lf 3309863)) (node (lf 14966513807) (lf 106115557187757) (lf 59930564976683) (lf 3473755)) (node (lf 32438747488267) (lf 1504253957957566478) (lf 63228563054643) (lf 85771570872336)) (node (lf 132503030800529) (lf 66526426882121) (lf 14020102025498287898684) (lf 119859250413626))) (node (node (lf 10256632912558071889926) (lf 136902151184567) (lf 106390194929471084095537232) (lf 3359031)) (node (lf 53330676293649) (lf 9298023808193998979228) (lf 68726792478765) (lf 3424615)) (node (lf 11879686285) (lf 62127843385361) (lf 68727597867093) (lf 100065759117336)) (node (lf 11289920815357093109778) (lf 1117015867454570648) (lf 2056415) (lf 136352327729216)))) (node (node (node (node (lf 5033385995) (lf 126458467762266) (lf 5033385995) (lf 5033385995)) (lf 12416622741) (lf 53332555817045) (lf 3326211)) (node (lf 972878684850651272) (lf 1414163272303001626) (lf 1612345298024710182) (lf 3522881)) (node (lf 56628540137479) (lf 6912811079) (lf 1080995317913796782) (lf 3506545)) (node (lf 1450033) (lf 7852433491) (lf 136905641238745) (lf 126454307012636))) (node (node (node (lf 26940249612303) (lf 138553901154406) (lf 26940249612303) (lf 26940249612303)) (lf 101717107859607) (lf 139103322218715) (lf 3391773)) (node (lf 1286173) (lf 68723570860085) (lf 13282196222757367775272) (lf 3342675)) (node (lf 12416524455) (lf 12175328519691929477130) (lf 132507057856689) (lf 3219847)) (node (lf 132503030849709) (lf 122060287959190) (lf 16846315707) (lf 117659958689846))) (node (node (lf 5570256915) (lf 66524816023605) (lf 15101321435) (lf 3309867)) (node (lf 14899429518) (lf 139100906021045) (lf 1630362445917274154) (lf 3375457)) (node (lf 10994520702001000833034) (lf 6510223437) (lf 1666395090623021106) (lf 105562780467216)) (node (lf 8855301943827497287824) (lf 53332287332377) (lf 139105067049149) (lf 131953878499386))) (node (node (lf 118209782161559) (lf 106115288703129) (lf 123710025179345) (lf 3506487)) (node (lf 10625756967207516176400) (lf 35738221944865) (lf 13429788191944845393964) (lf 3309929)) (node (lf 1433647) (lf 16107962577) (lf 13724936103172250435636) (lf 117657945423896)) (node (lf 133603213631667) (lf 51133398278219) (lf 8658067569) (lf 1835104))))) (node (node (node (node (node (lf 2617368583) (lf 2031736) (lf 2617368583) (lf 2617368583)) (lf 4094074931) (lf 12765570287955625000986) (lf 8658034753)) (node (lf 48930482233367) (lf 136902151184537) (lf 123709958062288) (lf 3391803)) (node (lf 1482921) (lf 11806492703664302850080) (lf 139104396091565) (lf 3506539)) (node (lf 1360113478899417102) (lf 63228026200147) (lf 136355885498548) (lf 131951596797976))) (node (node (node (lf 11543904397) (lf 138553095848026) (lf 11543904397) (lf 11543904397)) (lf 1499191) (lf 51133398229021) (lf 3547567)) (node (lf 50029725442059) (lf 138001394393243) (lf 130857454854310) (lf 3293509)) (node (lf 127005875314855) (lf 5436416071) (lf 62129722499121) (lf 3178869)) (node (lf 62125695688745) (lf 1761367) (lf 136905574121656) (lf 138548935098396))) (node (node (node (lf 82209907429036952849072136) (lf 133057014022256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101167352037526) (lf 123160135155868) (lf 3178789)) (node (lf 846763051944411276) (lf 68723839311925) (lf 136905372803241) (lf 3490135)) (node (lf 15637815465) (lf 7315529805) (lf 1085498367919390896) (lf 3383707)) (node (lf 132504104607919) (lf 1777753) (lf 2072701) (lf 131953610063926))) (node (node (lf 30238247673875) (lf 66524279021593) (lf 1827031) (lf 3506479)) (node (lf 53328528777241) (lf 139101174472885) (lf 16779149547) (lf 3514795)) (node (lf 4094009387) (lf 5436416017) (lf 16779206834) (lf 126453501706256)) (node (lf 63225878454323) (lf 103972048137830297449857048) (lf 1139548161054703804) (lf 117660629778496)))) (node (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 4094074901) (lf 138003542139035) (lf 3162371)) (node (lf 84628054252200188107210772) (lf 9150418326558640242840) (lf 194621209395299) (lf 3522875)) (node (lf 30239724216359) (lf 12953551032) (lf 138554573168812) (lf 3309933)) (node (lf 131403519221927) (lf 63227757748243) (lf 66528306077753) (lf 100066027552796))) (node (node (node (lf 1140973575) (lf 133055940280416) (lf 1140973575) (lf 1140973575)) (lf 30239992635415) (lf 68725987057741) (lf 3490065)) (node (lf 10404224881745549475850) (lf 137451571470490) (lf 62129454243913) (lf 3359055)) (node (lf 126456052383911) (lf 7047094345) (lf 13577380161132188991536) (lf 3252619)) (node (lf 62126769446957) (lf 47834326425623) (lf 1121530463204868280) (lf 123156980039726))) (node (node (node (lf 936845489248256140) (lf 138554706460786) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524279136309) (lf 6510338139) (lf 3309861)) (node (lf 10403111055) (lf 95509714816837451367415836) (lf 1925227) (lf 3359067)) (node (lf 32438747504683) (lf 5436399631) (lf 64329148555347) (lf 3506559)) (node (lf 132503030833297) (lf 53332287348809) (lf 14020102025498824900700) (lf 105565599039546))) (node (node (lf 47832447000599) (lf 136901614297269) (lf 53332555735073) (lf 3277107)) (node (lf 35736342700049) (lf 139100905971869) (lf 62129722712141) (lf 3342691)) (node (lf 4094009357) (lf 62128917192781) (lf 66528306159669) (lf 136349106503696)) (node (lf 63225610002451) (lf 136904298930329) (lf 1056863) (lf 128655746220096)))) (node (node (node (node (lf 2885804043) (lf 136353804124246) (lf 2885804043) (lf 2885804043)) (lf 12148170901) (lf 1126021967399051418) (lf 3260675)) (node (lf 972861642219094152) (lf 33539064422427) (lf 1612345848116297798) (lf 3440961)) (node (lf 30239724199943) (lf 696393) (lf 16040943847) (lf 3441009)) (node (lf 130853696299150) (lf 12470512453668838203410) (lf 13872528070710125199416) (lf 117658213859356))) (node (node (node (lf 11745239183) (lf 131956831289446) (lf 11745239183) (lf 11745239183)) (lf 1396146124410372118) (lf 68725718491165) (lf 3244315)) (node (lf 120409073885339) (lf 35738222026797) (lf 66528037642313) (lf 3244369)) (node (lf 7046832169) (lf 7181393995) (lf 132507192074417) (lf 3449251)) (node (lf 91882494582086001678942224) (lf 12617996332616565440534) (lf 16980598971) (lf 102266795671606))) (node (node (lf 3422740499) (lf 66524279136297) (lf 6376087639) (lf 3326247)) (node (lf 10335993998) (lf 106115557187741) (lf 58830516477995) (lf 3490139)) (node (lf 58827831894059) (lf 1504253957957533710) (lf 1666395641519816786) (lf 95667175669776)) (node (lf 132504104607889) (lf 48934106505241) (lf 139105067245789) (lf 123157785346106))) (node (node (lf 10256777027746147745798) (lf 101717107875993) (lf 106390194929471084095537184) (lf 3408183)) (node (lf 10625612834976674545680) (lf 1581121) (lf 68727060930637) (lf 3457383)) (node (lf 15906250925) (lf 62128917192721) (lf 68727597867061) (lf 102264782405656)) (node (lf 102816619602099) (lf 136354006220952) (lf 1958111) (lf 138551351017536)))) (node (node (node (node (lf 5033517067) (lf 128657491050586) (lf 5033517067) (lf 5033517067)) (lf 16443187381) (lf 53332555817037) (lf 3350935)) (node (lf 1269787) (lf 1414163272302936090) (lf 131407277777063) (lf 3547567)) (node (lf 10847144907794660253702) (lf 6912925767) (lf 1974385) (lf 3359091)) (node (lf 35737416622125) (lf 6241853525) (lf 136905641238713) (lf 128653330300956))) (node (node (node (lf 44532435656719) (lf 131957099724906) (lf 44532435656719) (lf 44532435656719)) (lf 100617327796375) (lf 123709890977949) (lf 3178785)) (node (lf 33537319477275) (lf 33539064438813) (lf 13282196226605859799080) (lf 3359063)) (node (lf 11342766217) (lf 5436448843) (lf 132507057660081) (lf 3375485)) (node (lf 106114751783081) (lf 122060287959190) (lf 16846250203) (lf 119858981978166))) (node (node (lf 99516339658901) (lf 66524279119897) (lf 15101321431) (lf 3359023)) (node (lf 14899396750) (lf 103916399599773) (lf 1630361895557480490) (lf 3408225)) (node (lf 10994736874783114616842) (lf 7583965261) (lf 16779215091) (lf 1179664)) (node (lf 8855301943827363070096) (lf 66526963769417) (lf 139104664527069) (lf 133053390143546))) (node (node (lf 14429905047) (lf 136902151184565) (lf 123709890961617) (lf 3522871)) (node (lf 368681) (lf 35737953509409) (lf 13429788193594314162220) (lf 3342697)) (node (lf 26941189349415) (lf 15034097808) (lf 139104933028083) (lf 119856968712216)) (node (lf 102266796671155) (lf 51133398278171) (lf 8658067553) (lf 1884262))))) (node (node (node (node (node (lf 4764852231) (lf 2064508) (lf 4764852231) (lf 4764852231)) (lf 7852171315) (lf 12765570287955624935450) (lf 8657969249)) (node (lf 48932092846103) (lf 136901614182553) (lf 63229100089443) (lf 3440955)) (node (lf 1482925) (lf 106115557171377) (lf 138554573168874) (lf 3539307)) (node (lf 1360113478899384334) (lf 63227623530515) (lf 138554908754100) (lf 133051108442136))) (node (node (node (lf 11544002701) (lf 126458870415456) (lf 11544002701) (lf 11544002701)) (lf 31339772796967) (lf 68725718605853) (lf 3383707)) (node (lf 50031738724379) (lf 103366643826842) (lf 15973802150) (lf 3342661)) (node (lf 127005875364007) (lf 5973286983) (lf 70926084153393) (lf 3277173)) (node (lf 35737416622097) (lf 48934106587207) (lf 136905573990584) (lf 105564793733166))) (node (node (node (lf 97316511015053) (lf 136355548954736) (lf 97316511015053) (lf 97316511015053)) (lf 100617260679318) (lf 138553297944732) (lf 3195173)) (node (lf 990895282651873428) (lf 35738221912093) (lf 131957033582760) (lf 3539287)) (node (lf 15637881001) (lf 7315628109) (lf 1085498367650955440) (lf 3408255)) (node (lf 132503030849681) (lf 53332287348821) (lf 70926889558125) (lf 133053121708086))) (node (node (lf 47830433718291) (lf 94300641405253634983526424) (lf 1843297) (lf 3522863)) (node (lf 35736342732817) (lf 106115557073053) (lf 16779165931) (lf 3539297)) (node (lf 7315234859) (lf 7584096337) (lf 2007157) (lf 128652524994576)) (node (lf 63225475784723) (lf 136904298930391) (lf 1139548161054572732) (lf 119859653066816)))) (node (node (node (node (lf 11275468937) (lf 128657222615126) (lf 11275468937) (lf 11275468937)) (lf 7852236853) (lf 137453853442267) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 9150449853405299277976) (lf 1892455) (lf 3277117)) (node (lf 56628003282983) (lf 12953551024) (lf 16175194347) (lf 3342701)) (node (lf 131403519221903) (lf 63228026183699) (lf 66528305946681) (lf 102265050841116))) (node (node (node (lf 3154255887) (lf 136354475212896) (lf 3154255887) (lf 3154255887)) (lf 1396146674501828646) (lf 53332555702301) (lf 3162391)) (node (lf 10404368996933625331722) (lf 137451504287898) (lf 62129454243881) (lf 3440975)) (node (lf 3288670247) (lf 7047159881) (lf 13577380161132188794928) (lf 3375481)) (node (lf 35737416572945) (lf 12617996333166656897094) (lf 16980599027) (lf 131953073193006))) (node (node (node (lf 936845489248256136) (lf 138555109113976) (lf 936845489248256136) (lf 936845489248256136)) (lf 35737953558569) (lf 6510338139) (lf 3326245)) (node (lf 14966546583) (lf 95509714830349899516968988) (lf 59930565173323) (lf 3391835)) (node (lf 58827026571307) (lf 5033746447) (lf 64329148555315) (lf 3539327)) (node (lf 106114751733905) (lf 66526963769431) (lf 14020102025498824900668) (lf 1523770))) (node (node (lf 47832446984211) (lf 106115288719529) (lf 70925010280529) (lf 3309875)) (node (lf 53328528744465) (lf 139100905906333) (lf 62129722712109) (lf 3359079)) (node (lf 7315365933) (lf 62127843418129) (lf 68727329415253) (lf 138548129792016)) (node (lf 11289668611578937106450) (lf 136354476007638) (lf 25636634718) (lf 131954281152576)))) (node (node (node (node (lf 5033287691) (lf 138552827412566) (lf 5033287691) (lf 5033287691)) (lf 16443154611) (lf 137453853434010) (lf 3285391)) (node (lf 972878684850667668) (lf 32439015923739) (lf 1612345848116297766) (lf 3473729)) (node (lf 56628540203047) (lf 178126521466952) (lf 16040943791) (lf 3457393)) (node (lf 1071953480082833550) (lf 5973385299) (lf 13872528070710125068344) (lf 119857237147676))) (node (node (node (lf 11678122127) (lf 133056342933606) (lf 11678122127) (lf 11678122127)) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3277083)) (node (lf 14698373275) (lf 35738222026781) (lf 66528037642281) (lf 3162451)) (node (lf 7046897705) (lf 6107521035) (lf 132507191877809) (lf 3473785)) (node (lf 106114751783085) (lf 122610110881943) (lf 16846315755) (lf 105565330604086))) (node (node (lf 5570224147) (lf 66524279136281) (lf 778331) (lf 3162411)) (node (lf 122056126677134) (lf 139101174472891) (lf 1630362445917470794) (lf 3244381)) (node (lf 58827026554891) (lf 1504253957554880526) (lf 1666395641519816754) (lf 100065222246416)) (node (lf 8855234388183685070992) (lf 66526426882073) (lf 139105067180253) (lf 126456320278586))) (node (node (lf 12282175639) (lf 136901614297257) (lf 106390194929471084095471648) (lf 3424567)) (node (lf 10625756950164750401552) (lf 35738222010417) (lf 68727060930605) (lf 3506535)) (node (lf 12684992653) (lf 101553901350691461164236816) (lf 13724918087124272185396) (lf 105563317338136)) (node (lf 133602945179827) (lf 136354476007576) (lf 16779165918) (lf 1753174)))) (node (node (node (node (lf 80396297311661228071944203) (lf 131956025983066) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12685058197) (lf 68725987057755) (lf 3449251)) (node (lf 32437539397651) (lf 1414162721943142426) (lf 15973810407) (lf 3178821)) (node (lf 10847144912192706764806) (lf 5839052807) (lf 70926084186217) (lf 3391859)) (node (lf 62125695688749) (lf 7852466261) (lf 136905641107641) (lf 131951865233436))) (node (node (node (lf 44533509398543) (lf 133056611369066) (lf 44533509398543) (lf 44533509398543)) (lf 828762948696850582) (lf 139103053766813) (lf 3211553)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 136905372803303) (lf 3408215)) (node (lf 15637749927) (lf 6241755211) (lf 132506789224625) (lf 3391869)) (node (lf 97318524493969) (lf 14497276054) (lf 16846250171) (lf 123157516910646))) (node (node (lf 12080840853) (lf 35737953443865) (lf 1843423) (lf 3408175)) (node (lf 122056126677134) (lf 139100906021037) (lf 137454927315179) (lf 3440993)) (node (lf 10994736881380184383498) (lf 5436448785) (lf 137455330025650) (lf 117657408552976)) (node (lf 1466419) (lf 53332287234073) (lf 139104664527037) (lf 136351925076026))) (node (node (lf 117659959230615) (lf 136901614280857) (lf 1013431976714764496) (lf 3211577)) (node (lf 434217) (lf 11806492703664571351088) (lf 139104396091627) (lf 3391851)) (node (lf 26941189316623) (lf 16107839632) (lf 136905641320629) (lf 123155503644696)) (node (lf 133053122248883) (lf 50033349713947) (lf 8658067521) (lf 1917034))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21460d581b30f4d 0x21443aa81a90eb5 0x11341b383508eab 0x1136423882f1046) (w 0x21461b3845306a1 0x1982377c7450ddd 0x215637988538e6a 0x215e41384ab105d)) (q (w 0x1e1242cc7450d25 0x216e423882b07c2 0x1cca34dc6250d35 0x217e34a885d8e6a) (w 0x1c5639987350e29 0x1b7a32ec7450cb9 0x12ac2c947338e6a 0x189c3a185ee90c3))) (q (q (w 0x21963a2872e90c7 0x1d0a433c7450db5 0x17bc36d88698e8a 0x1cba436c47910d7) (w 0x1d1434146ef8dde 0x20d41ba87648d07 0x21c631086f490df 0x21a439748738936)) (q (w 0x19ca43ac5ef10d3 0x924121486590ca 0x21e609f84ca90ef 0x1d0c43dc7450e25) (w 0x21fe396870a90fb 0x1a8a440c4fb0c92 0x13ee18b84fb10fe 0x60a316c6e50c59)))) (q (q (q (w 0x274156487f822e 0x22160d483049107 0x221e40f84210f3d 0x1e7a444c74d0bdd) (w 0x3bc23c488b856e 0x5540c2488d86ea 0x16462c88530911f 0x1b6c389830508f2)) (q (w 0x1ce433548918d26 0x19ae08081f10c8a 0xbfa449c253045d 0x8742c448958572) (w 0x15d415d85ce912f 0x12dc29648998bf2 0x1c54296489b834a 0x17e427584ab0b32))) (q (q (w 0x227610881fc8e2b 0x1a8a44fc45f01b9 0x228618b86d70e5a 0x1582451c3eb0b55) (w 0x13fc26f48a58afa 0x22a613d8108914f 0x22ae39f87410db9 0x1eea456c07901b9)) (q (w 0x22be06c807700f2 0x1b8a313c6270e79 0x22ce34c88b18dca 0x16b2358c7190d61) (w 0x74418845ad87da 0x1ace37286b2916b 0x187c33b46658cca 0x1b363a286cc8c3f))))) (q (q (q (q (w 0x188c34548b78db6 0x22e63a086848d17 0x1cf2345c68b0da9 0x5c417846cd8d9a) (w 0x22f618683111177 0xc5c45fc61d0d4d 0x1d242f748c18c9e 0x230e0ba830e8e93)) (q (w 0x22a2462c2e90bd2 0x49c0c948a98502 0x23263108662918f 0x19ca465c4590fed) (w 0x217c2cb46738e8a 0x2336339869290bf 0x19ea467c1df0535 0x1cd436048d18c46))) (q (q (w 0x1af63a286bc91a7 0x17bc33187190e95 0x24a3a2c1870cc7 0x199a46ac27100ee) (w 0x235e0c386678c4a 0x234c35748d98d8e 0x23760db830e91b7 0x94c40a48df85d2)) (q (w 0x91a470c7e50f76 0xf3c3e448e3824e 0x1b6a472c7bf0f76 0x1d0439f48e78d7a) (w 0x23ae09f810891d3 0x20ba476c1450b49 0x23be3df87e904a6 0x40433f873b0c8d)))) (q (q (q (w 0x188c37184768cff 0x23c60de81088c47 0x1ecc479c1b70211 0x7cc30b866c91eb) (w 0x6f43d941f38c96 0x1a7c18b461791ea 0x1ece22f85f68cdb 0x193a47ac2e9061d)) (q (w 0x169a30ec1010c3a 0x6f4479464f8afa 0x23de16982a891e7 0x169c2d5857f11d5) (w 0x23e6459830291d7 0xc2a47dc0b70ff1 0x220408048fd838a 0x23fe45c86749103))) (q (q (w 0x1b3a480c5b30bed 0x241635f89038e82 0x241e41d84bf1091 0x20ba484c3890809) (w 0x20ba485c5fd0bf2 0x1292486c6010c0e 0x2446091890f8982 0x244e3df86030f91)) (q (w 0x23d608488f311e9 0xc3a33bc8530ced 0x245617488538396 0x30e10f80c300c1) (w 0x1aba48bc2130481 0x245c47949198e6a 0x3040304917824e 0x1dc46a80d9043e)))))) (q (q (q (q (q (w 0x306138830d08be 0x206a46ac1270331 0x247641b891b8712 0x247e15c82b70f49) (w 0x17bc18188590e85 0x1e6a490c2cb10b3 0x1fc2491c7d7056e 0x210a492c7e70712)) (q (w 0x1262493c79d0596 0x19fc13349298956 0x24ae24388288cff 0x20e2496c21500c1) (w 0x150a497c8270c06 0x1b943a649318992 0x20ac30188468e9b 0x7d41544933921a))) (q (q (w 0x188438b493585a2 0x20c42138818926f 0x55414e49398f32 0x41c146493b8582) (w 0x69c182493d8206 0x250639a8720927f 0x150a4a1c3070551 0x1e406c49458a16)) (q (w 0x1ef408b881a928f 0x252e3a086749293 0x189c38e494d8e3e 0x105c05984488c4f) (w 0x864178471d881e 0x25463978598929f 0xaaa4a9c6830e5d 0x1cc24aac2110432)))) (q (q (q (w 0x114c3fd495791d2 0x256e33b818892b3 0x19144aec7390c19 0x55c4afc1010002) (w 0x15ac2cb4961829e 0x258e3a0871e8ad7 0x165a4a6c94d0461 0x6224b2c23110ca)) (q (w 0x1d04378496782aa 0x156c24d89698e3e 0x183c306800092d7 0x183e45c86f08c1b) (w 0x16624b6c5690ab1 0x197a432c23310ca 0x1a16342896f8e82 0x25c612882530f11))) (q (q (w 0x7444b9c2f10615 0x25de081810512eb 0x1ec63ef81550f61 0x126a312c6250d19) (w 0x188433c468d822e 0x7ac15787d492f3 0xdf42a2497b83be 0x25f6129830486fb)) (q (w 0x1a5a356c87b0d59 0x42c0cc46218c42 0x1886310871690f7 0x1c5e2b382b10bcd) (w 0x1f8c4bfc2531009 0x233646682309303 0x179a38fc96f0e3d 0x1c0a4b7c4190ace))))) (q (q (q (q (w 0x1c6634487038e32 0x6524c1c1710329 0x4e409649858272 0x1bd24c3c1950332) (w 0x8842c246f592f2 0xa6a4bcc5e90bc6 0x55426d498983d6 0x136c38c829c9317)) (q (w 0x1bfe3a086fe8e33 0x14f4284498d8cea 0x263e27485e88a7b 0x135c39087350e01) (w 0x189414c47218aaa 0x1ade39c86b69323 0x159c2cb49938d3e 0x1aa639c86a8932b))) (q (q (w 0x151c4cbc4a90b31 0x1ebc0d387689333 0x266e0bd81a90f5f 0x8ca3aac7550f5d) (w 0x13ac2e947af8216 0x267e12b87f2933b 0x1bca4d0c4eb0a5d 0xb043c847358e6a)) (q (w 0x269608381dc9347 0x15042a281450991 0x1b3e4a586ce934f 0x161a4a5c1df048d) (w 0x26a62d185ab043a 0x7624d5c3d70b2d 0xaba0ecc1db0206 0x121c3f641db83be)))) (q (q (q (w 0x1bd411949ad8fd6 0x12a42d546f58932 0x169c0a384c6935f 0x5142d549b18b46) (w 0x26d638184da9367 0x230a4dbc4910a59 0x4aa461c50d02f2 0x26e612382430276)) (q (w 0x1fe24ddc19b0621 0x86418749bd88ae 0x257434f49bf8622 0xc3234fc3170002) (w 0x257644e81fd0426 0x27060f081e912bd 0x17844e1c2210b11 0x271e0a08108938b))) (q (q (w 0xc3c186893d043a 0xf9c1e049c9938a 0xc340a0828c9397 0xf9c1dc49cd861e) (w 0x165c4a9829a939f 0xb04401856903d6 0x1f3c4ae82570ac2 0x2dc3dc87791392)) (q (w 0x1f403c83c5013a 0x1e4c40383b9082e 0x10f421d83c3100a 0x26f44e785f10bda) (w 0x112c4de840f0896 0x12a42d249538be2 0x27460fd82ae9393 0xab24e9c12b0481))))))) (q (q (q (q (q (q (w 0x230408049d585a6 0xc440b8830c9183 0x276621d840e93af 0x1e524a9c9531195) (w 0x11d24edc809014e 0xdd423c48f991f2 0x1c6e372871a93bb 0x277e2d181470b4d)) (q (w 0x15920f9c1f30201 0x278e2dd89e183f6 0x165a4f2c127094d 0x15a4434c5ef10d2) (w 0x27a6435847493cf 0x10044f5c9030e8d 0x17f420f89ed8bde 0x1b3c11849ef889e))) (q (q (w 0x1b3e1c481eb080a 0x27c619883370d3d 0xc024f9c1790bc5 0xc024fac5ff0596) (w 0xaaa42fc60510be 0xe243dd49f7816e 0x27e623184650f7a 0x135a4fdc1d10a85)) (q (w 0x12fc2a349fd89d6 0xe2c1c0869e93ff 0x66c25485469403 0x280e13183050b32) (w 0x151c2a081750a15 0x85c11082a8940b 0x28262dd85f6940f 0x142505c5af0bc5)))) (q (q (q (w 0x107c20340118022 0x101445b8474941b 0x15543728722941f 0x1c6c3714a118daa) (w 0x1c6e17d85d28dc7 0x284e25683710a55 0x1b1250ac0b301b5 0x1ccc23a48d191a2)) (q (w 0xd9c29546c18d82 0x243e092890e8e67 0xc4250bc36108f1 0xbac1864a19839e) (w 0x17bc3a686c49437 0x28763a385ee8e9b 0x27a250fc43113d1 0xb541864a21883e))) (q (q (w 0x1cfc3a087469447 0x1d1e2e6873f8bde 0x173a353c6a7062d 0x219c2394a258e7a) (w 0x1b9436247438e86 0x219e312874e8d8b 0x27d2513c5ef053e 0x19f24fac6e70d36)) (q (w 0x8c43a7867d8d3a 0x3c44f4469d8bde 0x28ae160829a9453 0x14ba516c2490621) (w 0x4140954a2f86ce 0x21f42f74a318482 0x28ce255849490fb 0x16aa51ac26f0481))))) (q (q (q (q (w 0x130c2508a378276 0x15fc0fb855e9473 0x1a8e35183169477 0x21e624f8879094d) (w 0x282a51ec4bf0b45 0x4fc2634a0b8afa 0x29062b385d0947f 0xee41e1807b07ed)) (q (w 0x1a9635283169487 0x15742b282170b11 0xc5c45f8654948b 0x291e0b584fa917f) (w 0xc5a3a1c7430bdd 0x1b9436a49939326 0x219e43385ee8dab 0x11d2524c4a90929))) (q (q (w 0x219c14d49f593ea 0x1bce48c86f290cf 0x101248cc063077d 0xaaa4f5c5ef13d6) (w 0xd42525c0b105aa 0xc744284a4d863a 0x294625f8540949f 0x169a529c2510609)) (q (w 0xbd43aa4a5584e6 0x218630088608eab 0x2232506c44f1419 0x180444d488d8c0e) (w 0x277630389dc9137 0x23e248bc307122d 0x113c51048f98c16 0x283e2278a0e94af)))) (q (q (q (w 0x224252cc5ff1241 0x186400048918c0a 0x186e30d80008c33 0x2308c6110001) (w 0x185400046138c26 0x7e314801e8003 0x40230ac6450201 0x192408046298c8e)) (q (w 0x191e32581008c8b 0xc5a080c64d0201 0x1d3c2f743178d42 0x17be3a585ee8c93) (w 0x7a31dc7410c75 0x1ce4374401f8dca 0x18be39c862e8c97 0x1942319c7390c65))) (q (q (w 0x1ce432b464d8e72 0x184639d86108ca3 0xc5a314c73b0c51 0x1cb430943178e76) (w 0x191639686448c27 0x232bc72d0d45 0x1c4432340018e22 0x18e636c86388c8f)) (q (w 0x1862350c6d90d71 0x1b6435246198db2 0x18ae348862a8d47 0x1952321c6910c85) (w 0x1a4433846558d22 0x1a0634886808ce3 0x225230dc6910c35 0x17f452b46918bfe)))))) (q (q (q (q (q (w 0x1ae622a86ce8d4b 0x1b3e1e983c90d45 0x151a36cc3351499 0x142c0ba81030992) (w 0x29c51546e5934e 0x173c17b85948dd3 0x24dc474872f0a5a 0x1c462f78a1d10c6)) (q (w 0x2302396c2b70601 0x1a4a39cc4b10966 0x21f4297473b90c6 0x1d2e46d83568e83) (w 0x17ba3a7c5110bed 0x5e428448958e06 0x2c41554a2b8bce 0x295e164861c949b))) (q (q (w 0x29c2e986cd080d 0xc3a366c2c1084e 0x240c50e4a5b85ce 0x297e2c4856094bb) (w 0xc12530c61b0dd9 0x5444604a638e76 0x21de0ef887694cb 0xef23a0c4eb0e81)) (q (w 0x2742094a6780f6 0x66c158830e94d3 0x29b647485d094d7 0x1abe2aa89410d5d) (w 0x29be016832106a9 0xc02538c38f13e1 0x1cf42e84a738d36 0x29de124830c94eb)))) (q (q (q (w 0x100453cc6d50ded 0x29ee19a831d092a 0x1732516c19b1459 0x23a42008555099e) (w 0x1ba42a88404899f 0x18c1e04a7d8ba2 0x29fe03683b08783 0x1bea540c31913e1)) (q (w 0x1c5c2cb46fb8d46 0x1af434d872f0602 0x1a8c38646bd8d8e 0x1c360b784f90d8f) (w 0x12e631486f90971 0x1b0a37cca610911 0x121c1d784d70e06 0x2a0e1c48335063a))) (q (q (w 0x2302542c3590905 0x75a543c4f709ea 0x2a26188830d02e2 0x2a2e0e582d3061d) (w 0x14aa546c53f0621 0x13ac2954a8f90fa 0x28ae51585e29523 0x29f621380a714f9)) (q (w 0x1002549c9410da1 0x50c0eb4a119422 0x9c4186831102e2 0x12a42a04a958182) (w 0x2a661148558952f 0x27b21c9c9930725 0xd9c3a149ed866a 0x119403c83bc9537))))) (q (q (q (q (w 0x2a7630e870e877b 0x173254fc0f10601 0x1c2c27c4aa189d6 0x2a8e0ea830e89f3) (w 0x151a552c515093d 0xc1ab4aa783aa 0x15e2554c31f0766 0x2aae2c985990416)) (q (w 0xd42556c5810abd 0x186a557c343067e 0xd541a880170006 0xecc02b83949563) (w 0x2cc20a4395875e 0x195c36b84369567 0x1b5e3758488886f 0xd541a880170675))) (q (q (w 0x14c41a38a46956b 0x135a523c4ab0a56 0x1bf255bc347067e 0x15a45504ab98c3a) (w 0x2aee28a84e69543 0xab255ec5670abd 0x2a5c24a4abf85ae 0x2a9e2548aa6952f)) (q (w 0xabc156821303fd 0x2b0e0fc855e9583 0x127a562c6930609 0x2744674ac78952) (w 0x104e2dc84130ac2 0x2aea467c2b910b1 0xc741d74abb8b6e 0x2b2e2c785d09593)))) (q (q (q (w 0x26a566c31d0765 0x14aa061c30d0186 0x2b461ae8acf89ea 0x902569c56710d1) (w 0x18404d4ad583f6 0x21a438b830095af 0x2b6e0ea831095b3 0x576322865902b9)) (q (w 0x1aa655a86a90cd9 0x12ea56ec6231111 0x118c5594adf8df6 0x2b86139830a9567) (w 0x802571c02901b5 0x2b9612382450422 0x924573c3c50b4d 0x2bae18089e915d3))) (q (q (w 0x11ca576c5150bed 0x17da577c429078e 0xa141884af18a1e 0x2bd614285aa95e7) (w 0x169257bc2b90601 0x179a57cc58304da 0xaa257dc58305b6 0x19440ad4afd83fe)) (q (w 0x25042aa4aff8c2a 0x121c5244b018e92 0xb640fa82aa9493 0x2c1611085869607) (w 0x16aa177c2ef0bd1 0x4142c34b0784ee 0xd643114b09898e 0x29c61c28a708c47)))))))) (q (q (q (q (q (q (q (w 0x151a585c5bf0bed 0x27406a4b0d86b2 0x2b261c48ac8961f 0x22cc23c474d8e9a) (w 0x2c4e0bc85e69623 0xaaa58ac2790b4d 0xd9c5484b1783f6 0x2b0e2bf8ac29523)) (q (w 0xc2a58cc5050bc9 0x7ec4e94b1b85a6 0x29f61608a7c963b 0xc3258fc145098d) (w 0x18a43344b21960a 0x12fc09541b5836a 0x81c2bd4629898a 0x1792334c5550ab6))) (q (q (w 0xf4453f4b238a06 0x159c12485a894ff 0x2c96371852e8b53 0x2c9e2b881e30aad) (w 0x1872594c5690ba1 0x125a595c1ad0362 0xc32596c4b30226 0x1ca42bb4b2f84e6)) (q (w 0x1b542034b318d46 0xe7c5984b339112 0x2cd62e985cd041e 0x7f259bc0590c19) (w 0x5e41874b398426 0x2cf625f849e9677 0x1a8c3944b3f8bea 0x265612489949683)))) (q (q (q (w 0x12525a1c3cf08f1 0x4c59b4b45865a 0x2d1e0ac84dc966f 0x16aa5a4c6c50e45) (w 0xc125a5c4c3050e 0x1a4c23c85990a52 0x1d2443188b110ba 0x1b8c2984b4d9112)) (q (w 0x2d461ba89dd169f 0xeba5a9c3890761 0x1a2c14e4b558712 0x2d5e0ef82408d17) (w 0x7be0f786710d4d 0x1ae2338c5830b4d 0x179a5acc06d014e 0x189414e4b5b8b02))) (q (q (w 0x1ae603686b896bb 0x169a5afc2830b55 0x8742f24b219642 0x2d8e2c385a496c3) (w 0x27761ba8b2513b9 0x372592c2010481 0x8842af4b6580ee 0x16dc5764b678426)) (q (w 0x2dae1b3853096d3 0x2a1a5b6c5bb0551 0x2a225b7c5750ae6 0x26406e81430092) (w 0x2dce053840496e3 0x14c25bac36708ed 0x23bc2ca4b778952 0x1854328815e96f3))))) (q (q (q (q (w 0x1f2c170878c8ca3 0xda5bdc41f0842 0x10c44fa4b7d82f6 0x2dfe13187c893eb) (w 0x174a5c0c1c3032d 0x12dc5434b838582 0x1643354b85896a 0x96c1628300970f)) (q (w 0xc0410585d09713 0x68430a4b8b858a 0x16ec3a74b8d833a 0x2e461a284fc971f) (w 0x2e4e15982590601 0x2e560ce81a10201 0xaba5cbc0b7082d 0x64a5ccc2ad0426))) (q (q (w 0x10845074b9b838a 0x2e7e0dd8194973b 0x36a5d0c2130bcd 0x2b225d1c45f0162) (w 0xaa23a5c31d0e96 0x2d045554ba583f2 0x2e9e14083109557 0x9ec1864ba9839e)) (q (w 0x296a5d6c2e31757 0xb8c1864a5b8392 0x16643778498975f 0x1440a480108ddf) (w 0x2ece09f812c9763 0x24ea5dac1230325 0xcd42034bb7814e 0x2eee02c89609773)))) (q (q (q (w 0x94447783eb0efd 0x2a5e4388a96977b 0x26c25dfc10b094d 0x1552584c9a91612) (w 0x13a4297455592d2 0x12a4085886492d3 0x24c2432c49f094e 0x14c25e0c1030376)) (q (w 0x27f44184bc38e26 0x157410b81fc978b 0x13cc2e741fd8aca 0x2f260b2895e978f) (w 0x4a25e5c1270489 0x2f3624f84a7027e 0x20a25e7c0f10ef9 0x39c1814bd182aa))) (q (q (w 0x2ef43df4bd3856e 0x2f465e887d4977b 0xab415782d103fd 0x131c2d24bd58b82) (w 0x2f6608b87fc97af 0x90a5edc5b903f9 0x4ac082813b0402 0x16bc2fb4ae595ca)) (q (w 0x464087895e97bb 0x4660f58558821f 0x2f7e2b383c50b45 0x60a5f0c9630ab1) (w 0x7ac1174be38cce 0x294e0d48a5297cb 0x2c125f3c50f09cd 0x17041564be98bc2)))))) (q (q (q (q (q (w 0x2fb621f841497d7 0x14225f7c5b30166 0x2d5a5f8c5e502ea 0x18940c182990216) (w 0x255c2e74b578cce 0x2fce08b882692af 0x25ca2b0c5611059 0x4ac08281030272)) (q (w 0xaec14c49738482 0x5145444bf583c2 0x2fe6243855697ef 0x15725fdc5b50551) (w 0xdac2984bfd8afa 0x2fce5f987be97ff 0x362600c2cb0f31 0x10c423a4c038162))) (q (q (w 0x301e1b38352980b 0x1922399c6070e65 0x302615c89919322 0x56c32dc6190cb5) (w 0x2dc2e082ae9817 0x64428c812c981b 0x9c43dc4c0f832a 0x304e2df84e69823)) (q (w 0xab415385bb03fd 0x305e2c285e4982b 0x157a4abc9570b29 0x144c0c94c19912e) (w 0x1fac18e87e49837 0x307e10c82a8983b 0x30860a0813b0325 0xb7c28185b1182d)))) (q (q (q (w 0x308e16f8afc982f 0x2f0628285131781 0xab2612c50309c1 0x1dc3dc4c279306) (w 0x307e1088c1e9853 0x30ae0a0813b0321 0x30b620f84210f49 0x1dc2617c5171825)) (q (w 0x1df2618c7a307c2 0x1262619c82307c2 0x1f41e14c3590e2 0x1e3a61cc465186f) (w 0x1e3261dc7d50842 0x30e43dc4c3d8842 0x310627f8542987f 0x310e0c9813b0259))) (q (q (w 0x311630e86ed0915 0x303a623c33506a1 0xd43ae4c2b9856 0x312e1b484789893) (w 0x283a626c2d30211 0x2dc5f54c4f883e 0x31462e0841697d7 0x31562328c53816e)) (q (w 0x30b43cb84311049 0x1dbc2b4876a98af 0x316622384808ed7 0x179262dc211054d) (w 0x1b045a94c5d8afa 0x317e23184168d83 0x2802630c2d10619 0x422198c3370662))))) (q (q (q (q (w 0x30bc3ff4c6385a2 0x319e27387fe98cb 0x662634c5f30559 0x307c1864c6b8a2e) (w 0x17d42f98c6698db 0x31be610810898cf 0xc4249ccc571271 0x14242f24c718506)) (q (w 0x10641e2848098e7 0xb442da8c6c98eb 0x31de51f85a498db 0x5d40c94c798b0e) (w 0x12ac2964c7b8bea 0x150a63fc1a918fb 0x320e25f8c818a22 0xcd444486b306a5))) (q (q (w 0x25042ad4c8588ae 0x17ac10c85a4990f 0x155424a4c898b06 0x17ec2758a8e8aab) (w 0x47c07f81f0951f 0x16430c86530cde 0x61414c829d000a 0x1a4c32e86830306)) (q (w 0xa7207fc15505fe 0x197434181850026 0x55417f80ff0d26 0x7c60aa84d881ff) (w 0x2c6a329c665030d 0x180c427465d84e6 0x2292337c90b1062 0x94453146838b5e)))) (q (q (q (w 0x17ba452c0f10c16 0x2cca439c48710e6 0xf5c3ba490b814e 0xf5c4024b338fbe) (w 0x5e44984c8b8ef2 0x323e13985aa991b 0x1dfa648c1710211 0x20ba649c3cf07ae)) (q (w 0x3256649878907a2 0x325e40583e10ef5 0x6f464cc26f0621 0x325464b88149937) (w 0x327e19a8842993b 0x14aa650c3c30fed 0xc7424c4ca38e26 0x329e20c8410994b))) (q (q (w 0x32a641483d10f05 0x32ae0db82e90615 0x24c2656c35908fd 0x40c0bc8193024e) (w 0x32c661b8c9c995f 0x32a04dc00f0135 0xa8c1204cb3804a 0x2d242ad4cb5964a)) (q (w 0x65a65bc38916a6 0x251265cc145027e 0xa141864cbb898a 0x31762d78c5c997b) (w 0x32fe1e285ab1939 0x1002660c1f50211 0x14642fb4cc388d2 0x2b7e18c8ade998b))))))) (q (q (q (q (q (q (w 0x29b2663c2851445 0x1a9450e886905f2 0x21d44304a6d883e 0x10644c7852e90eb) (w 0xd9c4318a9b0e26 0x332e1b387c49993 0x14f2666c421080d 0x254c4ac453d82ea)) (q (w 0x2bee2da8afa92a7 0x1fda528c51114a1 0x118c5f74ccf80fa 0x324e6498c9697df) (w 0x2852488c5111221 0x17ec4d04a1588c6 0x2b0e2dd8ac29343 0x2ca264bc5af17f9))) (q (q (w 0x17ec4ce4b298bf2 0x2d4e22a8b5299a3 0x31025dac5191769 0x115c36c4c418a1e) (w 0x2bbe2288aee8db3 0x2e22564c4571591 0xbd45de4b898bf2 0x334e2fa83c2977b)) (q (w 0x2dd266ac5f30785 0x41c60b4b758c0e 0x31fe3008c7e982f 0x2a4254fc60b153d) (w 0x115c3a64a918c0e 0x335e28987a88e9b 0x139a66cc5111679 0x40c65d4cdb8b6e)))) (q (q (q (w 0x2b7e18e8ade9977 0x279a43ac60110e9 0x116455449e78bf2 0x2a6e3038a9a9553) (w 0x2e2a4eec60713b9 0x182c5144b8b8bfe 0x29ee22c8a7a9453 0x1af2388c5f90e21)) (q (w 0x181450146bd8c0a 0x33262298cc89407 0x284a55fc5b5157d 0x17f45774a138c0e) (w 0x2b462fd8ad095df 0x2d5253fc45114fd 0x114c6034b5588aa 0x2dd62298b74980f))) (q (q (w 0x294a550c6011541 0x114c54d4a538c12 0x27b622b89ec9537 0x1d2a66ec1c50f51) (w 0x17fc467474b88b2 0x30262ff8c08919f 0x291a541c4591505 0x181c6644a478c02)) (q (w 0x337e15b88589993 0xc741b4802f06a9 0x146446a445188a2 0x33861bf848291ab) (w 0x27c25b0cb610619 0x8840844ce38702 0x339e243849699cb 0x1dba674c1210325))))) (q (q (q (q (w 0xda43a94ceb86d2 0x33be134830a99db 0x9a40844cf18212 0x1b3267ac26f19e7) (w 0x48408446cd866a 0x33e619a874a99ef 0x20ea67dc2130401 0x84c1214cfd863a)) (q (w 0x32be2898cae99ff 0x144c09381211261 0x340e10985629a03 0x422682c12718ed) (w 0x11242074d0785d2 0x342603e83f08893 0x1e42685c4650785 0x132c2504d0d81ca))) (q (q (w 0x344628c84a69a1f 0x2a12689c45f01b1 0x12ac4274a858832 0xb9c0844d159076) (w 0x1fea68cc2e31a2f 0xfd42424d1b88be 0x200268fc37f1a3b 0xdac3b14d2186ce)) (q (w 0x349621087609a47 0x349e23185b90bed 0x12ea694c07701b1 0x4e465a44bb9572) (w 0x34b609c8b249a57 0x1692697c1f70ac5 0xd406e4d318442 0x169410b82429a67)))) (q (q (q (w 0x34de28c89e49a6b 0x138269cc2c11651 0x12b45434d3b8a1a 0x20dc255884a9a7b) (w 0x277627589dc9a7f 0x35063fb8ccf1a15 0x350e40c8b531015 0xcd42044d45905a)) (q (w 0x204c2b488169a8f 0x200c2b488069a93 0x353619a84dc9a97 0x1b626a7c5af1559) (w 0x107c3fa4d5186b2 0x355628589309aa7 0x19726abc2d318c5 0xedc1f8465d8396))) (q (q (w 0x137e28784de876f 0x103a6acc1fb1831 0x10642074d5b88b6 0x357e2c28b189abb) (w 0x2d8a6b0c93514bd 0x41409c814515aa 0xdce1b98a8695ab 0x9cc6b1c5bb1ab1)) (q (w 0x352e6a588049acb 0x15626b3c1b71635 0x15a442246278c4e 0x109c4114d699092) (w 0x59457f4d6b8f46 0x35be323868e9adb 0xa0c6b8c1bd0615 0x35d628b84e69ae7)))))) (q (q (q (q (q (w 0x18da6bbc4ab0b29 0x18c1e146378002 0x35ee49b85309af3 0x6526beca410b4d) (w 0x73c6604d7f838e 0x7ec5b64d818392 0x360e2da85e496db 0x2db460b4d858b0a)) (q (w 0xf5c5a94d8785a6 0x362e2848d849b13 0x35d46c6c5091b05 0x36465a485589b1f) (w 0x364e0fd81f50b0d 0x36566c581751b09 0x365e69d817509c1 0x33026ccc38914f5))) (q (q (w 0x366e1218245024a 0x2ca26cec125094d 0x17426cfc5f90e7e 0x2af6431873d157a) (w 0x22ae23a88ab1651 0x2ed26d0c4c516c5 0x218c53a4da3837a 0x12040a180c294eb)) (q (w 0x17c459e40c38622 0x369e0f582309b4b 0x36a62da82db0555 0x36ae44486b306ad) (w 0x179a6d6c5b70bed 0x27ce2d989f30b66 0x36be13a81210489 0x150a6d8c27314bd)))) (q (q (q (w 0x4226d9c5a50bbe 0x121c6cc4db58a0a 0x36de2d888a69b33 0x1c7e2ab871f0305) (w 0xc346dcc2e51a0d 0x36f62be85a49b77 0x1f5c3e98cf90fa1 0x1c6267cc7d90fba)) (q (w 0xcd440c471982aa 0x37060e88c709b7f 0x26341174dc39b76 0x7ac243811703e2) (w 0x3716288849e931b 0x1bea5fdc2d717f5 0x4d425e83410736 0x13742ad85570652))) (q (q (w 0x26340c184970936 0x21c4464848702aa 0x19d44b186790e06 0x19d608b81eb045e) (w 0x42237dc50f1b6d 0x372613e8dc78506 0xb5c6c14dcb9b86 0x373e08581929b9b)) (q (w 0x1bd26e5c9151b95 0x8742c246f5822e 0x37462d78dcb0bd6 0x22526e9c60315b9) (w 0x25644c681f11226 0xf844f44895890e 0x22543fe498d8c06 0x37143ff87cf1006))))) (q (q (q (q (w 0x1fea44ac7a90492 0x22541388779131a 0x1fe244ac959100a 0x26363c987fb0842) (w 0x37563c980e90eb9 0x375e07480e50ea1 0x263444a8dd50ff5 0x32cc10d8108912b)) (q (w 0x71429e8483112a 0x2256274814103aa 0xc3a6ecc60310d9 0x372c6e88505112a) (w 0x16cc2da85b10be6 0x17642a148958b5e 0x376e2f883071ba3 0x37761f0860308e5))) (q (q (w 0x150c0e589fb19e5 0x17c46ed88950bae 0x378608b8be49bbf 0x1dd43c387730f02) (w 0x222433e88b11bba 0x1ea440286030c92 0x3776124846712b2 0x45c0c1867717c9)) (q (w 0x1f54414882702aa 0x1f3a33bc82d0f7e 0x1fe440187f716b2 0x1ee43bc87930772) (w 0x16d42f9847d0882 0x378e20c85af0b66 0x37746f186770f59 0x377c24f810904f6)))) (q (q (q (w 0x66c0e281cb06b2 0x175c4fd85430a82 0x9246ed88950832 0x16c42da85f11b96) (w 0x374418545d78b5e 0x125a33bc5d70be2 0x1cd42ab8be50b1a 0x197c33089630c3e)) (q (w 0x7ac24381170306 0x1ef4411881b02aa 0x225640e88210fa6 0x1f3a4fdc2e50619) (w 0x19941a94dd182aa 0x2e406d4665830a 0xd6419a86650052 0x17643e7854102aa))) (q (q (w 0x17c42f9830d05d6 0x66c0e285b30f52 0x1ffc2da85d70cee 0x37143d4889508ae) (w 0x16c42d985b51b96 0x19dc0e2819b0b5e 0x274c67d830c8bb3 0x19dc0e881c50b5e)) (q (w 0x17c424f85b50bae 0xac418645d78bb2 0x19de5f186488bb3 0x22563e481171071) (w 0x17ba5f1c4610785 0x545e44cfb8bf6 0x353a5e4c1870306 0x6a41814d4f83f2))))))))) (q (q (q (q (q (q (q (q (w 0x37760f482349bb7 0x31a6efc2730481 0x1b146a24de38886 0x4661c481189a8b) (w 0x20ca6f2c56715cd 0xd541a9831d066a 0x37a608b88329bcf 0x37ae0c3888f0f86)) (q (w 0x298a6f6c4eb03e1 0x70c1874a6384a6 0xaa411b81929bdf 0x37c64a985f6846f) (w 0xc3a6bfc0351afd 0xc741aa4df38392 0x17ec1b587409beb 0x1a2e34584069bef))) (q (q (w 0x32263dc12718f5 0x117c06d4df98832 0x28c65188a5e9bf7 0x2a7a6fec4290d45) (w 0xb1452b4a9f84c6 0x2b3e1b68ace94af 0x33426ffcb2b0e55 0x10a43534e0188da)) (q (w 0x37fc2bb4e03885a 0xf7450b4dff8416 0x37f62168dfc942f 0x3112702c54b1649) (w 0x12ea703c5690aea 0x1408f4e09826e 0x2682705c183030a 0x1a5e34b893706ce)))) (q (q (q (w 0x187208ec0090239 0x2daa706c255049a 0x1a5c1814e0f8e26 0x14b42c685ce8d2f) (w 0x18543268e0a9c23 0x385601a80da9c27 0x136227dc34709f5 0x10c43ca4e178e06)) (q (w 0x1cf456589e89c33 0x285c30e8e0310c6 0x218c36d8b890602 0x1692565c8630d26) (w 0xfb42d34e1b897e 0x13e632284f89c3b 0x1922322c3790a89 0x6ec0844b5d96ba))) (q (q (w 0x6cc5ff4e1f8382 0x10c41b48adc9c43 0x134c2034e238f2a 0xe8c59844d38ba6) (w 0x2fc2e883450656 0x10c423a85d308ee 0xe8e4c1894e817f 0x38962bf827d0b4d)) (q (w 0x202c1ba843115b9 0x2fa713c5fb12b2 0x84408440bf9716 0x87c00780929717) (w 0x42c60d4e298432 0x15ee1cd857a9c57 0x352326c64d0c29 0x32744344e2d80c6))))) (q (q (q (q (w 0x15f42f34e2f92b2 0x86c6594e318b5e 0x17ac2d8853c9c67 0x308271ac4830bce) (w 0x14640c94c218a26 0x38e63008d769c6f 0x2bae324869b15d5 0x125c24d83290979)) (q (w 0x38f60d486909c77 0x8ba5d8cbb10a91 0x257a71fc255021a 0x4344e04e41821a) (w 0x390e0a68153022a 0xc32722c3dd08e5 0x352723c10904fa 0x5544c84e498052))) (q (q (w 0x8d40148e2c9323 0xa40c34e4b830e 0x15ec2ad4e4d913e 0x1cac244857b8aae) (w 0x192e30a861d0c96 0x1862727c14d0305 0x1a3c16780a3013e 0x1512167c1010c8e)) (q (w 0x120a347c4ff0a1e 0xa1470e4e5186f2 0x39562d9840e9ca7 0x22ba72bc4631011) (w 0x10c440487950166 0x22be20f8e57083e 0x395e13682770211 0xc5e18b86cb07c5)))) (q (q (q (w 0x182c15c81a90d2d 0x1a5e0aa829887c7 0xd42365ca4115d5 0x1a9c19d831b06c2) (w 0x85c63c433b8d56 0xa45874a4198ee 0x2c3e243855a95d7 0x2b7258fcb1f1b79)) (q (w 0x131c57c4e598832 0x396e017835295f3 0x16542cc839f0af1 0x2a7654e84fc9cbb) (w 0x15ea72fc34109f9 0x252c14f4e618e56 0xa408580d5013a 0x18940aa888f0306))) (q (q (w 0x1bf471d494b8cce 0x8641204e638c3a 0x31d443a4e658426 0x6a44674e679b3e) (w 0x39ae19a898a9cd3 0xa72736c1211649 0x1a160aa888f0d0a 0x274a714c1051c51)) (q (w 0x39be13984bf038a 0x39c63fa86a50fcd 0xbca739c2530f19 0x107c41142f382e2) (w 0x69c4be4e75909e 0x39e60ca87a89cef 0x201273dc41f0ff1 0xda423b4e7d879e)))))) (q (q (q (q (q (w 0x3a062f982ae9cff 0x2912741cb75108d 0x5e41564e858be6 0xc7443988409d0f) (w 0xe243138b289d13 0x1cfc36546278ad2 0x3a2e0cb87a88d97 0x66c014810b02fe)) (q (w 0x3a3616e82ac82ff 0xaa2747c5f30ac9 0x64c3d44e918be6 0x3a3e0fc8e8e9d27) (w 0x2122166cd6f0599 0xc743464d6f86ea 0x22c434d80be9d2b 0x2224324863b11d2))) (q (q (w 0x1ea205fc2cb143a 0x118c3cb463b984e 0x3a6661684311d2f 0x3a6e0bc81711905) (w 0x156274ec5f309cd 0x25041d88e9f9bca 0x22243a482490d8a 0xf3c3b64ea18d3a)) (q (w 0x2d0a73fce7f08ea 0x2d0a751c7a319da 0x3a8c218884f19d6 0x368c6ab4b439cfe) (w 0x3a8e2738cba9cff 0x3a961b483670ed1 0x422753c4c30211 0x17cc4ea4ea9898a)))) (q (q (q (w 0x3ab649a81089d57 0x3abe09081bd0325 0x169a758c1c51835 0x17ec4154eb397d2) (w 0x3ade1e887769d6b 0x169a4c2c9850331 0x107c53a4eb987e2 0x3aee0dc819494eb)) (q (w 0x1dca75ec129094d 0x1dda3b9c97116fe 0x386a4b8c971133e 0xda43b0499f9b26) (w 0x6fc090819696ff 0x3b060d488589d7f 0x14c2761c4451c61 0x45c3a2487d90fa))) (q (q (w 0x165c4b784748e8b 0x1a5434c885d1162 0x9d413581089d8b 0x17cc16f82a89d8f) (w 0x3b1e76382429d93 0xb7c4f9840b0559 0x41c0ff49f38be6 0x3b3618e88729d97)) (q (w 0x1ee43fe8ecf822e 0x3b463ff8bcd1006 0x150a5fec5f317f9 0x3b4e2fa84c503a6) (w 0x3b562fa85f309c1 0x1f8a76bc38913d9 0x39da76cc7fb0c16 0x1d841e783691622))))) (q (q (q (q (w 0x17a2588c8230f7a 0x25bc4f44e77888a 0x2c3276dc5f310d2 0x74c23c8b0d8952) (w 0x3b7e2f9855c9dbb 0x1ffa517c1a9145d 0x3b3640187fd1d9a 0x3a264258e891071)) (q (w 0x2dd2770c2df0211 0x2dd2371ca2f0dc6 0x3a725a7c367169e 0x107c3b04e9d8bea) (w 0x17cc7464ee38ede 0x3a1e2f98e869d1b 0x2122772c73b127d 0x2212773c79f0596))) (q (q (w 0x2e52774cb751166 0x11da775c35b0d46 0xc0c34c88b1131a 0x1a9a776c3670352) (w 0xefa215c42f0856 0x3bbe031842f878a 0x11da778c35b1181 0x1ec1df4ef38832)) (q (w 0x3bd67648ec680f7 0x37d277bccc11d8d 0x219a329c1170ca6 0x18a46204ef983be) (w 0x3bee0928b249883 0x3b6a77ec3250729 0x17cc4534eff85ee 0x9241224f018bea)))) (q (q (q (w 0x3c0e0c383050216 0x3c1620e841b0d45 0x2782783c4bf0b55 0xd1438649e18be6) (w 0x4222e6c5cd0ba2 0x3a42386ce911d96 0x33044e94f0983f2 0x2c0e2f98b029e17)) (q (w 0x422049c92d0125 0x131441a4e8d9d1a 0x42c08b814b0986 0x17cc75188008297) (w 0x7fc7484ea38bea 0x3c3e27f84e49e1b 0x422770c2db1dc1 0x2cf43fe4f11842e))) (q (q (w 0x13142d54f138bea 0x139c0fe8ed09e2b 0x3b463d485f50be6 0x16ac327813f1649) (w 0x3c6609e82449e2f 0x182c2f98ec50609 0x1ec63d888409d8b 0x77c080814d0531)) (q (w 0x92412d82610486 0x3c7608b8f129e37 0x2d4a78fc32d1661 0x6a45314f21878a) (w 0x2e142984f238c0a 0x15644b784049e4b 0x3b024b7c5f30712 0x17d46ce4ec18c12))))))) (q (q (q (q (q (q (w 0x51c09d84a09b3b 0x7ac4334f278bea 0x3cae6df88289e53 0x93c125806f12c1) (w 0x3cbe1b387409e5b 0x315c3cb80eb017d 0x2094305809d0162 0x3cc623187f8817f)) (q (w 0x3cb2799c0d10559 0x77c11a822f00e2 0x19f42f986770552 0x3ac4904f2d8c92) (w 0x18d405649218c16 0x220c50640ad8c26 0x77c5df8e4a8c27 0x17d42f980b10556))) (q (q (w 0x338c1e684728c6b 0x1014506838b0696 0xcc4418ce3883e 0x17cc44486d51162) (w 0x16c0564f358c16 0x24844f686d5141a 0xcd420f860b1112 0x3cd679a87f69e6f)) (q (w 0x42c08b84a71075 0x3cb630585f51e5a 0x205c7968e9d1085 0x2c41564f2d9e6a) (w 0x35279cc5f31e6b 0x1e32614c0b11852 0x1f2c614cc291242 0x1ea43e780291e5a)))) (q (q (q (w 0xcd43ce4f2d9e62 0x3cee04e80b1141a 0xd6c1a58a010805 0x100e23a8477079a) (w 0x248436a8f3b0559 0x3cee30585f31112 0x10141c48cdb0f41 0x18d43ca82ad013a)) (q (w 0x1b54333867d0ffa 0x17cc44486491242 0x182c3a2841f0bea 0x3ccc61446359e76) (w 0x3cc43d485f30c6a 0x3cda31ac8071e5a 0x336c3ee4c2982ae 0x3cce20f84050712))) (q (q (w 0x1f7279dc5f5094d 0xf3c66d87df1d42 0xe2c03780590762 0x1f647998019015a) (w 0x6140c381151852 0x192436286d50cce 0x1ed43f089211112 0x3cc479686350fee)) (q (w 0xe2e3d4860b0bea 0x1ef231ac0eb1d89 0x10842014cdb88c6 0x100e305879d01d6) (w 0x3c34058844515f5 0x2bee5fe85f3055a 0x298a750cf3107f2 0x94c4344ec581d6))))) (q (q (q (q (w 0x179c3d18567079e 0xcd420384190842 0x22c436a85f30806 0x1e52201c60b1112) (w 0xcc20188151d8a 0x18d2201c60b0062 0x21043ce83cf04a6 0x298c3d14635901e)) (q (w 0xd4c203846d0842 0x100c35986d5066a 0x27405886351112 0x3a742f982ad0c16) (w 0x100e75087a91e62 0x2740588c3d080d 0x222436a8635855a 0x1f0a61ec5f3066a))) (q (q (w 0x100c61e8ea19d3a 0x1fda201c60b1e62 0xe2c2018c3d9da2 0x24243fb438b8c16) (w 0x2c462b88fb1006 0x222436a82ad013a 0x182c2f9846313c2 0x25bc0ef8ef48807)) (q (w 0x333619a8ccc9213 0x1fe4484883f0f42 0x1d244a088890daa 0x33343ca4ec58c16) (w 0x2c47628809101e 0x222436a8c69013a 0x118c03b89e10c16 0x61a201ce9d0806)))) (q (q (q (w 0x19dc3338c290066 0x1f3a634c60b0c92 0x6121c5c38b0806 0x30a479b8a0d0026) (w 0x192408a86d50cce 0xcd43058c691112 0x11ac56985e68807 0x3912569c5f30832)) (q (w 0x29c42024c2986c2 0x11941c54a71880e 0x166458684728717 0x3b6c458872f15a6) (w 0x2b4e2fa888910c6 0x169a634c2871e29 0x184a13fc27f0afe 0x207c19a88890daa))) (q (q (w 0x182c2f98849107a 0x2fc1564ccd8352 0x2b7205fc4630be6 0x150c1ac84e90e36) (w 0x1cf40cd85f50a8e 0x329238dc60b10c6 0x39167898ca5822e 0x2fc20f871b0952)) (q (w 0x152c2f788710b16 0x2c3436c40bf8c16 0x20ea762c5f5194a 0x20944218ec5167a) (w 0x21c435985f5017e 0x118c30588890bde 0x3b2c15440bf8336 0x3b2e2fa85f3128a)))))) (q (q (q (q (q (w 0x24744f6841f1075 0x12a465288331036 0x17d405f8b3d1d96 0x118c30585ef10e2) (w 0xcd431a40bf8336 0x17cc05f8cdb0f86 0x2fe30588890daa 0x107c19a8883080d)) (q (w 0x2fc404880f102e 0x182c2f988890daa 0x118c57d8463199a 0x12fc3eb40bf8f52) (w 0xe2c05f87ce8c6b 0xf3c4cb871a817f 0x210c420841f04a6 0x182c431872f103a))) (q (q (w 0x37f418c839495f7 0x2e5438d86a11deb 0x16642ba85730952 0x208c12983cf10d2) (w 0x1cbc44486c5104a 0x184a789c60b10c6 0x182c44486d50be6 0x94c1e785988c27)) (q (w 0xe244f74f158c16 0x213c42583351e5b 0x3b2c2548f151046 0x1cbc0cd8afb1d0a) (w 0x118c666860b10c6 0x1c6c17e899695f7 0x23943e4841f0d4a 0x218c3978cdb0f96)))) (q (q (q (w 0xcd430949978c16 0x2bec404880f102e 0x184e2318ccd132e 0x360c6c680b11d0d) (w 0x165c07585670f3e 0x204412983cf1db6 0x218c39787c5108e 0xf3c5694afb8c16)) (q (w 0x3a163058253199b 0x3c145ca4e87900a 0xbf412d89e9142e 0x23943e48ad395a6) (w 0x2224458819b19b6 0x3a1c3fb4ecb8c16 0x6a40cd8afb1d96 0x1c6a309c7a90c26))) (q (q (w 0x1f8478a841f0952 0x1f7c4318e850e5e 0x1fdc3da87db0fa6 0x66c30580bf0c26) (w 0x118c3d4838b0352 0x184e2fa8c12817f 0x11ca57dc41f0e35 0x15d42b98c291dd6)) (q (w 0xf3c44488691162 0x204440f841f04a6 0x182c3e28849108e 0x279c7894e858352) (w 0x20244118253079e 0x2fa743c82519b6 0x18d43ef40bf8c26 0x1cbc4388f15194a))))) (q (q (q (q (w 0x2bec43185ef0952 0x184e0d487db0c16 0x2b2a05fc0bf0f9d 0x18d630582fd05ee) (w 0x20f44f08ed71089 0x304c231881f1022 0x1f6c424881f083e 0x118c0d4860b0bea)) (q (w 0x9144cf812a9597 0x17d413c8cbb0486 0x18d44f34ecb80ee 0x20944108823079e) (w 0xf3c31a85989db7 0x218c397884b1e0b 0x3c144204f138c16 0x12a4789838913da))) (q (q (w 0x218c3978afb083e 0x8c0844f058c16 0x20ec0648b03121e 0x1d3420c8939013a) (w 0xe241e789ed0812 0x210c426884f066a 0x1b5476d8f050ede 0x3262fa860b1112)) (q (w 0xf741ec84f10d4d 0x367c536874714ae 0x20544098d49115e 0x324404880f102e) (w 0x66c30589e11d96 0x6743e78463044a 0x2fc56581a1034e 0x622064c7a90716)))) (q (q (q (w 0x3a7406444f18052 0x22be0d488008193 0x42c314849f1d99 0x18a62fa8279048a) (w 0x66c42583cf15a5 0x243e30588891162 0x1fe448788831211 0x1b5403b85f30c52)) (q (w 0x118c3a489411112 0x1f3c4f087f70c16 0xe2c05f80c9115e 0x32445788a70f52) (w 0xe2c3d485f50be6 0x1cf470040bf88ca 0x182c3a088631d82 0x18743558ab48193))) (q (q (w 0x92c27b84f515be 0xbfc5178531049e 0x22c434d871315de 0x222432488630d66) (w 0x3261b380c90c16 0xe2e40e8f2f103d 0xd9c41e84030f89 0x159c2d383c508e6)) (q (w 0x118c1c5841f14ea 0xbfc12488891162 0xe2e30586490d36 0x3b52064c0c9103d) (w 0x107c314c5d309d2 0x1cf42c584630192 0x32630582b110c6 0x2dec53a8de51535)))))))) (q (q (q (q (q (q (q (w 0xe2c0648cdb0f8a 0x192434d82ff0492 0x392a064c60b0562 0x19f433385f303b6) (w 0x8ac1d941db8c92 0x107420d8adf03b6 0x12a42d583c508e6 0x93c1b380b10a62)) (q (w 0x1f2c41288490f4a 0x3ac17f82490192 0x1b14458869b0e26 0x2224324886310b2) (w 0x162c23182b10c16 0x1c4c5bb40c98f52 0x159c43183c50b46 0x107c53a83671536))) (q (q (w 0x3244048811102e 0x32623182b10c16 0x27b41c4855d1089 0x29d42b3841f0be6) (w 0x20f2115c463103e 0x2124408822b1826 0x182c2fa80c90352 0x52a064c2b10f52)) (q (w 0x76a0a5c00d03a6 0x336c74b80b11e3a 0x8ae72287b883a7 0x4221c5cca50f35) (w 0x8ac3ca86ab85b2 0x11cc1ac854502e2 0x169c25484c5078a 0x174c2b384e90b4a)))) (q (q (q (w 0x9240e9841f14ea 0x1a6c39e887105fe 0x218c2f789211162 0x182c2fa88890c92) (w 0x52c08441d38562 0x2c416e82d903b6 0xbfc3d2876f0492 0x216434d80eb01e6)) (q (w 0x182c0e987cb0c92 0x52e3d4851d0562 0x74e3c6838b0f29 0x320c36584a901d6) (w 0xb740bc8c570a86 0x17bc43882b10bea 0x3aa457d422b8c16 0x66c11582d91e62))) (q (q (w 0x12fc0e9422b88c6 0x1b2c38d80eb0952 0x17bc438822b18ae 0x201c23182b10c16) (w 0x32606487a90296 0x208a0a5ce730f45 0x1ee20e9ccdb04a6 0x1a6c17f822b92fe)) (q (w 0xb66158860b0c92 0x1e521c5c4631d0a 0x3ac23987a3079e 0x5e42a2835915ba) (w 0x222445885f505ba 0x3c5440246cb8c16 0x12a430588630e5e 0x3a1c4cb8afb0fee))))) (q (q (q (q (w 0x3241c582d9100e 0x32623180bf0f52 0x218c3ec873d0c51 0x1f84309841f0806) (w 0x3243fb87b50fa6 0xac43d4860b08c6 0x3ac77640c9817e 0x182c40f8e9705b3)) (q (w 0xe2454c8b528717 0x16ac3d08567078a 0x14c42548dbd0b4a 0xbfc3cf824906ce) (w 0x1a6c389894101d6 0x218c3a488590d8a 0x100e30588890c92 0x182c3e282d90f19))) (q (q (w 0xb643ca46138562 0xe2c30984031022 0xb8415884630c16 0x208c0758f2285b3) (w 0xe2e66d881f1d2e 0xf3c17f88b308e5 0x1e7c3d1814b06ce 0x22c474144038c16)) (q (w 0xc0c47c8699079e 0x100e305840301d6 0x52c309c73b05fd 0x182c20184210297) (w 0x3ac2108ee88807 0x100c408879511c2 0x182c23182d90716 0x216216cc2e10562)))) (q (q (q (w 0x177c769875301e6 0x42426282870b4a 0xb8416d82b10c16 0x31a4084438b85be) (w 0x3ac21088f9078a 0xb7c16d82b10716 0x182c0a5438b9e62 0xf3c76e8f148297)) (q (w 0x336c4118ee11622 0x100e231860b0bea 0x100c2108e7d11f1 0x1a5434c885d1162) (w 0x182c0a580eb0606 0x21620a5c2e10562 0xe2c0a5879501d6 0xac43d4860b05b2))) (q (q (w 0x92c30e414b85c2 0x1a6c1ad83010d4e 0xf341e3864915ba 0x1e7c07587c50c16) (w 0x1e7c075860b13d2 0x6a44088463110e 0x36ca16cc1a1033a 0x4242fa84c5050e)) (q (w 0x22c4201438b8336 0xc0434a869910ba 0x182c74b81d301d6 0x74e23182e10562) (w 0xc02013c02700a1 0x11d4373869b0456 0x1e4c07584211cfa 0xac4170860b03a6)))))) (q (q (q (q (q (w 0x1a64311802680a3 0x3ac2108301001a 0x1e5447081090ebe 0xe2c23180511012) (w 0x52c0cd81a705b2 0x182c16d82e105be 0x2fc3e782b10f52 0x4aa013c4650192)) (q (w 0x6a4400899f1d46 0xa433381870336 0xa8408580d50c92 0x9e403b8243048a) (w 0x9c05f87a90c16 0x1dc16e8ef680a3 0x192401488d68193 0x914150810b01aa))) (q (q (w 0x924309412b8486 0x1dc158860b0256 0x3ac1e789f48257 0x212440888470c6a) (w 0x6740d4860b0f3e 0x1b2c77b414b8342 0x118c0648c570296 0x2512064c19b00ee)) (q (w 0x91409f88011d3a 0x6a4064810304ea 0x14403b812b0336 0x9c05f87a90bea) (w 0x91409e809280a3 0x1dc0848ec704ea 0x14416d82e105be 0x11943e78027017e)))) (q (q (q (w 0x14621f85e8804f 0x24e62383a713d9 0x9c30582911879 0xa443058ed0817f) (w 0xf341b0886c8193 0x7ac1c4855a8257 0x182c0758cde827b 0x4ac1e38eea8297)) (q (w 0xacc17d89e915ba 0xae440341d38c16 0xb644c88c6685b3 0x9e403b824303be) (w 0x2fc01387a90c16 0x61c57588668717 0x914121810b03be 0xb64201c2ff0492))) (q (q (w 0x1924333869b00ee 0x106c35346138c16 0x18740e9812b083a 0xacc17d82b9104a) (w 0x188e0d0819d0c16 0x40438d86b71de9 0x15d42b984a90c2a 0xf3c2a588690b32)) (q (w 0x208c76d881f0c6a 0x218c39788890d8a 0x3bc423946298c16 0xf3c61485750ae6) (w 0x18a420f8a75100a 0x18a630588891162 0x11cc17e83591331 0x222445885f513d2))))) (q (q (q (q (w 0x66c30588630e5e 0x3c6c09586a28c6b 0x182c324862505fa 0x188c31488068257) (w 0x184c0d4819d0342 0x1fdc3d4838b08c6 0x21121c5c0bf004e 0x184e40f896f17fa)) (q (w 0x25bc311cbfd1005 0xa406a809d0ff2 0x77c122810b030e 0x222436a82790486) (w 0x1d244a086490cce 0x18a623180770c16 0x27414a84f101a9 0x20f2309c4630c26))) (q (q (w 0x184c4c886959d3a 0x90c0ef82450216 0x199c44486d504f2 0x1dc3a489410c92) (w 0xd6472c46138352 0x17cc27f868f0bd2 0x2a4019895e8d1f 0x55451381890156)) (q (w 0xacc17d868f0ffe 0x90c0ef82450216 0x182c324866704f2 0x1ade0d0819d0336) (w 0x1adc4c88c410ffd 0x18a40cd86130ff2 0x77c12284630c16 0x184e03b82790486)))) (q (q (q (w 0x1924333869b0805 0x165c17c89e88807 0x17cc73e8cc88c53 0x19244a586948d6f) (w 0xf3c31446cb80ee 0x17a42b38419100a 0x1b2c3ff84ff0bca 0x17cc4a584030d6e)) (q (w 0x218c397864900ee 0xbec77f46298c16 0x265412146b78c16 0x264427481df0bca) (w 0x1adc34a85f31cd6 0x118c423881f079e 0x1c0c431872f00ee 0x1ade0d4860b0bde))) (q (q (w 0x33344118e6b1081 0x1a3c20c85e909d2 0x17cc17d82f703a6 0x66c30585ef0e06) (w 0x107420d812a83a7 0x20741e78635199a 0x74c0cd860b1082 0x35408584f08257)) (q (w 0x2d740ef809d048e 0x192433381551322 0x13c4453812a89e3 0x17cc31486b703a6) (w 0x1dc231860b0bea 0x1ea405f838b0c26 0x251205fc0270fee 0x2072095c54302f2))))))) (q (q (q (q (q (q (w 0x20ca0e9c843083e 0x1dc2014613994a 0x1ea430580c90807 0x184c3e146298562) (w 0x1ffc62088008c27 0x9140d4819b09e2 0x18a4064827900ee 0x1ea415887f70c16)) (q (w 0x1a5478087fe8c53 0x182c064807709e2 0x1ea43fb81a90562 0x32601380bf0716) (w 0x1a6c17f84030455 0x324158860b0c92 0x1ea405f838b0c52 0x1862013c465004e))) (q (q (w 0x9c3fd40bf8156 0xc74243896a804f 0x8ae78c80988193 0x3261c481eb0191) (w 0x1b1436c846f1591 0x121c74a86f70d66 0x100e2fa8bcc8717 0x38fc2b6816f059d)) (q (w 0x4644f784091322 0x222436a838903d6 0x1d244a086490cfa 0x2fe05480be859f) (w 0x11be3a68bdf0231 0x1bc4f88cc306a1 0xed41e683c700e2 0x1b1435983890e9a)))) (q (q (q (w 0x3092278c8890daa 0x1692314c5f50be6 0x9c3f146358afe 0x1a3e1c1869e804f) (w 0x19b234ac4210f21 0xc6402980730c5e 0x2d4c5aa84091552 0x240c358841b083a)) (q (w 0x28742f789ed11a6 0x1ce1c483350e92 0x139235bc1790a85 0x29c14e46cb89d2) (w 0x1f3c3ff879302aa 0x286c18682b105ae 0x1cee44a8e888e37 0x9c50e88b90e35))) (q (q (w 0x7ac4c8471b8f52 0x1f4c410881d0562 0x220e2318cdb061a 0xc3244ac11719cd) (w 0x422457c88305ae 0xb5c6c588d783a2 0x1ea4457802691c3 0x11943fb471b8e36)) (q (w 0x181c3e2838b115f 0x23e4231881e91f3 0x211441a883d0c0e 0x180c40286071b96) (w 0x1c6e38d87a9004e 0x22ba47cc4631031 0x1fea064c1170192 0x2b24419471b8e36))))) (q (q (q (q (w 0x1f5c167898a9213 0x1bfc5648073066a 0x2d545a9800b143a 0x24243a488d3079e) (w 0x1ce1e7874911a6 0x211433b819b1d89 0x20fc69f8155022e 0x1cc3ee87c7106e)) (q (w 0x1fdc39d83cf0b32 0x1cd4431872f08ca 0x1ce2f786b10e92 0x208440e8ecf1035) (w 0x11942318cdb0fee 0xb5c386407380e6 0x1f5430f8de0859f 0x1d243df882d104e))) (q (q (w 0x19d43ef407380e6 0x357a386c8411096 0x180c3fd473b85d2 0x244c486892f0e1a) (w 0xa0413d82cf00e6 0x20438d8249050a 0xb3e3d4802705ea 0x1f6430984a908dd)) (q (w 0x1cd423287f71d9e 0x11be44187491282 0x121c26e833519b5 0x184e3da87c302aa) (w 0x11be50e86ff08de 0x55408b89bb0ced 0x1c363ee87c7107e 0x17644c8446f88de)))) (q (q (q (w 0x1f04419883703d6 0x176453a471b8fae 0x210442185691106 0x13741ff855a8fbb) (w 0x25040aa81eb144e 0xffe50e86ff0e92 0x29c426e8bbb0aad 0xcd4126858d083e)) (q (w 0xffc3ef87e10642 0x287437f89031282 0x125c09b88730652 0x45c3a48735090e) (w 0x1bfc30987dd1106 0x11bc039870d143a 0xffe17a80810e36 0x203a237c31d09e1))) (q (q (w 0x2072237c46f08ca 0x3a42237c46f08c6 0x16942c38b05042e 0x45c673846e89e3) (w 0x1eea309c7490e6a 0x121c24a831d08ca 0x1d2439a86130f86 0x1c36232880c8c27)) (q (w 0x206a38dc9ed0712 0x1e6c218871b08c6 0x184e30988331076 0x1cd465284651025) (w 0x184c3e388370e92 0x1ea466384f10952 0x1f0c23788328e37 0x1c04e8a7088df)))))) (q (q (q (q (q (w 0xc440cd874503b6 0x30b408b8a1d1206 0x1eee08b88731446 0x11942318ecf1011) (w 0x220e0f689608fbb 0x21cc19487bb0fb9 0xac474847bb822e 0x10c42ab85d103be)) (q (w 0x1f243e5878d0ad2 0x184c38d84870f76 0x1d244a088630e7a 0xb3c1ff8a2308de) (w 0x1742237c7a9004e 0x15a421885d98bb2 0x11bc41c883b0f36 0x288c38d88630e7a))) (q (q (w 0x9c3d482cf07fe 0x2744dd81da88df 0x28744818335080e 0x184e231882083b7) (w 0x1e8408b843103b6 0x1f1c41b883f109a 0x9c1ff8a2308de 0x3c320edc2cf0f52)) (q (w 0x2cb44b043ff85aa 0x3b3c19a881509ba 0x287437f8465090e 0x7b411988730016) (w 0x45c30f822f03c6 0x1ffc3ee87490e6a 0x1ea40ed8249050a 0x9c0ed8c11004e)))) (q (q (q (w 0x279c1e7870c88df 0xb3c23788391076 0x9c0ed8249050a 0x2745dc861288df) (w 0xffc3d084311d02 0x187c481822f03be 0x213408b8749143a 0x11bc3e38837107e)) (q (w 0x924142827b00e6 0x9c17a808103b6 0x202a039c2cf0f52 0x20b44138ecf08ca) (w 0x1ea403988290f7e 0x76e231882480e7 0x17f41c58465102d 0x20ec426884303b6))) (q (q (w 0x23e20edc5fd0f96 0x25ec2ab40c98192 0x135c5dc85c7013a 0x23e42f98335084e) (w 0x1bc436a86ff12c6 0x1e6425484970dee 0x3243ea8cc709e2 0x209c4188117090e)) (q (w 0x76c41487bf105a 0xb3c039866f050a 0x1ce20187a9004e 0x205a064c10b1e75) (w 0x21020edc75f1c46 0xb3e421883d1b96 0x4221c5c5fd100d 0x17cc0fe43ff8396))))) (q (q (q (q (w 0x11be1e788688807 0x1d62201c40300e5 0x35dc42044f188a2 0x1f7a2e3c833107a) (w 0x184e3eb87db1aee 0x2012378c6031009 0x39da37bc56708de 0x132c24f470d8a0a)) (q (w 0x41c1728c728e37 0x45c5dc881a8f43 0x2ee43de47bb845e 0x187c48185c70f76) (w 0x218c3a48a1d0e5e 0x102c0ef85670e36 0x10645fd8dcd013a 0x2a2c462817513aa))) (q (q (w 0x92414282811152 0x17d42f9830d061e 0xffa205c2d70f52 0x1c6e78485c783a2) (w 0x15f476189f31b19 0x9c20584028f77 0xb5c38d830e8817 0x24cc66387ba8f8f)) (q (w 0x100c16b840b0f8e 0x2d9a205c073004e 0x2edc41147bb8be6 0x1f7c420884f0f46) (w 0x1f763dd82f08f8f 0x20fe30385fd1091 0x20f2426c5671dbd 0x1c6a47cc7db02aa)))) (q (q (q (w 0xb4413d830b05a2 0x32ec58d810884f7 0x17cc52285f5050a 0x1cc013827b0b8e) (w 0x2eaa039c4030816 0x2e9c626427b85a2 0x1d0a2e3c27b061e 0x5147528af5078a)) (q (w 0x24e41698109039e 0x20fc1428cc7061a 0x1c6e2e3846304f6 0x2b5a484c2d51e71) (w 0x50c7528473078a 0x24e40848281039e 0x1b6c2e3827b1212 0x50e231883f10c6))) (q (q (w 0xea442089ed1045 0x26844074909879e 0x1a744848811102e 0x77c49c847311ca) (w 0xab415482490162 0xb4c0e4830d1d4a 0x218c36d87130286 0x118c2e3819b0e36)) (q (w 0x9c41f85f308ca 0x1ce20580730806 0x1fea0a1c2e51755 0x1dc122407380e6) (w 0xba40a181088807 0x100a0a1c271061a 0xc440a1840b8272 0x41c0eb414384e2)))))))))) (q (q (q (q (q (q (w 0x3bcc2f4471b820a 0x9c0a180729213 0x1cc13883108287 0x1dc714490d804e) (w 0x72c56d8109121f 0x1cc138890d03a2 0x1cc138830d004e 0x2eb4084490d804e)) (q (w 0xc340b88ba91227 0x33fa490c2710622 0x5c449082f100ee 0x1cc138830d0622) (w 0x2a220a1c143004e 0x248613883110816 0x24340a1802700e6 0xc446c082428287))) (q (q (w 0x243413880771242 0x9e01380730286 0x9a039c1390211 0x29c67140279d3a) (w 0xf3c2d3884f1046 0x1b544588473078a 0xd9c485881e8287 0x20fc01981430696)) (q (w 0x24362f98be68287 0x31ca490c43116e9 0x1fba37bc5f30dee 0x21b2497c78501e2) (w 0x72c1be496b86ea 0xbac2fa8df30a0a 0x25be1f087de86fb 0x24224bdc3e11009)))) (q (q (q (w 0xdf4484c1751d4a 0xdf617585f308ce 0xda43b683e10ea1 0x19c24c5c47508ee) (w 0x17cc386499584da 0xdf4187470d85d2 0x11e21bec2e91be6 0x119c64e870d1d4a)) (q (w 0x370c4848ae08e1b 0x37cc1be870d04e6 0x119423185f305d2 0x5ec013886b0212) (w 0x9a44fd437d88ce 0x2fea1bec37d0e1b 0x9bc18649099982 0xda46928cec932f))) (q (q (w 0x21ac4c584791333 0x9bc50c8a1b08c6 0x119c0bd802706fa 0x26ee752886c933f) (w 0x9bc50c899f1b86 0x3c5c64e499f86fa 0x265c16b899f078a 0x11941be810504de)) (q (w 0xdf6233817b004e 0x1de44cfc0ef0eb9 0x2756233817b004e 0x7543fb8e9d0ded) (w 0x92423289d50392 0xdf4175830f04e6 0x1dc407787528def 0x3943c949d59bae))))) (q (q (q (q (w 0x37ca4f9c77913c3 0x1bdc4f949f585d2 0xdf4233817b004e 0x28644ea46f79b76) (w 0x1bdc1378a1b13f7 0x119c0bd802706fa 0x37cc084437d8fc6 0x11e423a83691dc6)) (q (w 0x213a37bc86b07f2 0x1de2435c78b07c2 0x25bc3ba4a6d87c2 0x32742308c3292df) (w 0x386440b4a7188ce 0x2a66233893908c2 0x33aa55ac4310f45 0x2b2e23c8475083e))) (q (q (w 0x323c0e58f111cdd 0x10c43cf4ad394aa 0xf443bc4ad79092 0x262c20f886a95bf) (w 0x1e2c1e8881695d7 0x2ad655a884e95f7 0x1e12565caeb1595 0x2dd2490c7711242)) (q (w 0x24841e888111532 0x73c638492195f6 0x2b561378ad49533 0x11d423b836710b5) (w 0x2ebc68b4aeb88ce 0x2c161398b03861a 0x327408482e70ded 0x1bde233817b004e)))) (q (q (q (w 0x3464588c3ff061d 0x22d258dcb0304d2 0x2c6e58d88b584de 0x1bde23286f71e61) (w 0x1bda5b3c2d51e69 0x1bde5828b0304d2 0x3a940a28cbf10d9 0x1bdc1378a190622)) (q (w 0x119c0bd80271636 0x24e44f446f788ca 0xfc452a4b1b88ce 0xac42e8856716ef) (w 0x118c37b8b1a96f7 0x2ede1e887809637 0x2b4c570873f16f5 0x9c58d83c515f6))) (q (q (w 0x1bdc49c846502f6 0x422569c46308ce 0x32744f44b1b83ee 0x5ec0138ad316f7) (w 0x119c37b893908ca 0xbc3b04ad388c6 0x4240b883109777 0x365c5a788f897bf)) (q (w 0x12a4188819b0306 0x3994110810b0b4a 0x1bdc49c85f50be6 0x2f7c139846308ce) (w 0x11d43738667165e 0x2b4c23386f71272 0x17625a7c46304e6 0x24842b386dd11d2)))))) (w 0x2d3c1e28afb14aa 0x24e4232817b004e 0x2b4c23184670dee 0x5d984e6)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,7674638260566769148044),(15,129660024460957366941220875),(19,1008928923755683934),(40,9335178530960946200733),(57,98967926177959),(61,118761685704857),(73,6774641752611949055907143394975824),(77,7969822194543208071312),(86,2139948428184489377798),(95,1824007880823758854),(96,1013416031312617608),(97,68010268680575252851663001),(100,15503974439),(127,174243515532930815350438074963846827999279),(128,222104838832168),(135,31131758528153741401669642),(140,111829918476942290041921591),(142,10847144907794660253719),(149,76171219038350535755800752),(158,111829881506892948957519927),(161,321038933008263747416739887059674099749401425147568143),(165,3579091724402713559069),(174,32038452888361113923944458),(191,130845172359183),(218,33851841631294956146851856),(233,9298212975316300472413),(236,1080969475564880016),(237,5111697105610455293370215239958560),(247,207996898847108949220239237138),(248,13355929156955920621615),(249,34456525915544702910005266),(254,137455262449846),(277,7969822202790619062422),(283,619041957665775254447674753199),(317,106115422920857),(319,1121529912375025817),(358,37478951172067865624117276),(359,8633945489401927565418),(364,138542827675707),(375,9335178530961013186717),(377,9298023808193999020188),(395,36271058496239748084465688),(408,3357699280217485934598),(413,67797402372312750923463191584376979466),(441,309519165997517736970058792977),(446,626465064244930779738068746287),(453,16912490593),(457,34457559077345613054541842),(458,6937420966373282454330931436748870),(465,623993717859805760094525948046),(475,1008928926641356951),(478,14497276057),(480,122060287959063),(497,309519165923789298674753200160),(511,1085473625149415592),(513,101167352037529),(517,828762948629766297),(521,777500098112332844917401813051),(533,1837521980522823709),(535,14429634649),(539,37480131907821365445066780),(548,9298285036216658911388),(550,827018908498896212193383628870),(552,12322888965331752443921),(567,38690090862204860699959352),(604,33853797224871843798024232),(605,36271648864101102147436584),(615,4650209049288385189583074884517069763633700946),(617,517286689427102108695301729244003095109658),(623,137455128641771),(632,827000166606372321211361738799),(636,33853944816841031007174696),(637,37480722275694266527842348),(670,130307833077937),(682,35063091988392191936053318),(688,9224471038321102831712),(693,113643749955256794804297784),(701,921139219441970303187357696050),(712,911162559004888571988586995760),(724,1121523865060548665),(726,9187577554574884929689),(739,106115422879897),(742,63140926257732844179407098236942032968),(747,1139548710609158337),(748,2810232853308457118670153922139493614257299488),(759,28455207006),(774,213856219643910),(775,2941243),(776,216055242899462),(777,7626800101776549144912080545464376),(778,213308745809960),(779,9298028306845622304814),(780,222652312666118),(781,224851335921670),(782,224853617901608),(783,3449143),(784,3023169),(785,139104932847730),(786,3547451),(787,309521584070553929409848901682),(788,139103993323693),(789,3350797),(790,3514641),(791,3186967),(793,3186971),(794,1121529913448792245),(795,155582103371782),(796,3318043),(797,75566645218361657575718958),(801,3350817),(802,8892402629996791070865),(803,220455571390504),(804,28992077918),(805,61479310120983581885907971940762877992),(806,162181455118376),(807,1139547611231617208),(808,32038674276311596202786826),(809,255044061059643067450268180494),(810,3350823),(811,218258695880776),(813,164378196393990),(814,9187564022332975931565),(817,20335034462),(818,28412708573288342992797710),(819,3547439),(820,921139219441970303187357958226),(821,34456378341592113233592338),(822,213310893555784),(823,138555109933185),(824,1139547609419415733),(825,3383607),(826,2434173912501107104681488659439663),(827,4722789847626051567654),(830,3547447),(831,36269877760486248263516184),(832,3350841),(833,139104933011634),(834,32340979549718945017839630),(837,232760536037143348928926007322),(838,13208332681418425950255),(839,284752506234715910802440798214),(840,11806479192865622130736),(842,7084252339178893434944),(843,11585037196439035723823),(845,3547457),(846,4722789852024635015190),(847,3099395317538511470598),(848,3318099),(849,222656742391880),(850,563003285842886688),(851,224306009833544),(852,6774587279321063975440068133847110),(853,851283145454321821),(854,3023183),(855,1508769654561849426),(856,3481935),(857,3514703),(859,8892402627795351896237),(860,2332704912893443004169322554933273),(862,6957492967278382196123699555794976),(864,21269980649851854681295169527417667606),(866,3514711),(867,200666509836360),(869,16779141229),(870,316950432973898964300431056925),(871,1824024375511933004),(874,3514715),(875,222108463186019),(876,12322906983029065572432),(881,316946806196395083315376676896),(882,76171477306280565729444048),(884,11585118278274758623261),(887,316949223900487379383126261798),(888,16644055137),(889,2941263),(890,31435871654542306642878486),(891,41875205322466633632232771261397590048),(892,3911169165215450349574),(893,16980517099),(895,3416427),(897,3481963),(902,139101174423733),(904,309521584107542002496432750657),(906,309521583996834513706558095408),(907,1139548159443116093),(908,32644945066126123295170586),(909,1080963428250927248),(910,1135044560085041371),(911,287236849347309189185243791398),(912,35063092006408789468790858),(918,96718788228419618752167965),(921,1657386792527921249),(922,3449191),(924,36573880323514957748928556),(925,626473226892803397596241887405),(927,25569525854),(928,38690238422652149052342320),(929,4722803383716721393744),(930,38689426680315922522431502),(931,4722929496601989464156),(932,28186771550),(933,34760417753075723381850126),(934,4722884453457749278807),(935,137455128600798),(938,1080959577744744497),(949,9298248963432396005392),(953,1116992773347090489),(976,76473782561672416254763189),(983,1396207697464320022),(984,9150639005139001606187),(985,16779165921),(989,133605629599925),(995,6369300612288459218998474782474287),(1006,76171292757748094084677788),(1055,138554572284001),(1062,16309280885),(1064,1504264404458881094),(1065,132504104698029),(1066,2941231),(1067,9150621011627119288416),(1068,4722789856972772868128),(1069,9150666047626010296409),(1070,3449209),(1071,36574286084320138514333728),(1072,13872496542763753201752),(1073,27717009502),(1074,589329278888835222493649625110),(1075,4722789854223926706202),(1076,4722911482202540408888),(1077,9298275989428407902297),(1078,4722803383716452892704),(1079,8855473062466563088465),(1080,3481959),(1081,38689869460746878073749542),(1082,4464634545523806421080),(1083,100615380738099),(1084,136355549921511),(1085,130853628919847),(1086,4722875446808451612720),(1087,11142297321521979711530),(1088,37480722275684918531293224),(1089,2332742040212997880927001661210630),(1090,96718788444595699400957984),(1091,8855419025868775497821),(1092,28723642462),(1093,8855139778499468304443),(1094,106389641527148872540037137),(1095,11142315338119512449038),(1096,8356652372349728772538716756770848),(1097,11437526296992653131814),(1098,108203104088588605979025455),(1099,138555110105273),(1100,14020088512500382261301),(1101,13577348635934796931113),(1102,102266998014131),(1103,15100723342),(1104,191870416814152),(1105,1121523864993988761),(1106,3579091724402445123609),(1107,1139548160853393643),(1108,106115288629401),(1109,21270183533375360128731592733323919392),(1110,122060220342414),(1111,1826902),(1112,3514721),(1113,2892097),(1114,132504104657065),(1115,2892123),(1116,3416379),(1117,9298010295745849467036),(1118,9298028310144627409052),(1119,162183602864200),(1120,3099395317540793450536),(1121,138554573168833),(1122,1139548159443738797),(1123,1071983717189550255),(1124,3481903),(1125,1753183),(1126,1445686270402904086),(1127,4612109392530448449568),(1128,2810167),(1129,3449175),(1130,127005875363982),(1131,1085473625149415596),(1132,1544761063621574670),(1133,2810191),(1134,106115489980589),(1135,139101174358189),(1136,5132063721132004198084110181605548),(1137,1040432131183337622),(1138,9150593984536427307062),(1139,2892119),(1140,3416445),(1141,9187573042176412975271),(1142,1121530459983323305),(1143,9150593972441799458873),(1144,869293696008708268),(1145,106114953126063),(1146,1139516820677845160),(1147,1126006022265520301),(1148,8855491099955487432747),(1149,12550627418),(1150,1085473625686343855),(1151,2580791),(1152,139104194642139),(1153,3416411),(1154,2842967),(1155,9298280537558256320614),(1156,9334921798841735151784),(1157,38689094629935189449990173),(1158,16175161567),(1159,851280947034923152),(1160,132506654728361),(1161,869289297358069913),(1162,139104395731117),(1163,8523265060698026549423),(1164,14497275927),(1165,8486484121853924925523),(1166,8929260079443331440723),(1167,1134992872366907451),(1169,8486340029205837258813),(1170,8929206021953145167936),(1171,9298212941231439749181),(1172,13208413754460270542886),(1173,8634085096041432768608),(1174,12013764757),(1175,8855301930079440609313),(1176,74962293218737005958398120),(1177,136355549806721),(1178,1126006022265561269),(1179,3481969),(1180,1135030266030686301),(1181,94905289007684416478355482),(1182,1116994424628682904),(1183,96718788228417968880746513),(1184,3449203),(1185,9224241334399612108977),(1186,76171219038350535755694252),(1187,122060220350617),(1188,8486484158686758821927),(1189,130872972157213357795311663),(1190,1670866251771428886),(1191,9298010295746184970396),(1192,15200693644016407478328),(1193,16040599647),(1194,1126002723596443802),(1195,316950433453554850310979551288),(1196,1835103),(1197,1400645325454360590),(1198,106115355820211),(1199,1918659564040838266886),(1200,32340684347767820887670790),(1201,3416435),(1202,316949224343141665564552216598),(1203,11142315338119445266446),(1204,13577871061738244931632),(1205,38689795628729638756548625),(1206,13651153631026661179442),(1207,9150422813660022513722),(1208,1116998270905163831),(1209,5111736730875826035725387250909340),(1210,5111763965556690314089785361506460),(1211,76171218835662161023672476),(1212,9335178537559559864540),(1213,136345952133145),(1214,96718788480624496352821280),(1215,136343804387383),(1216,136352327213111),(1217,1071960626908471438),(1218,130853629141134),(1219,1071983167366619278),(1220,11585073225236054728730),(1221,7140022244689367922009004334350368),(1222,123159933321309),(1223,1139548159443697773),(1224,38689574254271261716135983),(1225,186372858675272),(1226,1139547609419407541),(1227,106115490046121),(1228,8043483056850581823569),(1229,1080943079768596527),(1230,114852675792884724251983932),(1231,79171347030041),(1232,13577366650333239574576),(1233,7084252354570109820987),(1234,8855301946026721869968),(1235,9150670558927857172688),(1236,1135044011537268952),(1237,113643749955257344492765209),(1238,8634112159971199967296),(1239,136903694680169),(1240,1121530463741853912),(1241,1121515066820534441),(1242,1914089222441615402),(1243,911162558709718156508953706535),(1244,1035928531555958934),(1245,72540862415685063759560736),(1246,1785951),(1247,12953493680),(1248,17833685210871661313736710),(1249,138555110105277),(1250,136355885326525),(1251,101716906614956),(1252,136905573728361),(1253,1121520017173307542),(1254,9150454358654328406168),(1255,136904298971351),(1256,1126033510056255642),(1257,8486331036855090659496),(1258,702645114417979425),(1259,12953518253),(1260,1139548159779520731),(1261,8043744272225300602907),(1262,2535581007247682065363910395166737),(1263,136905573990569),(1264,85768416796697),(1265,16308986039),(1266,130857387352239),(1267,4612231017210527285304),(1268,4722803383716721393696),(1269,4722789871818260496410),(1270,576519582350270546),(1271,563003285842837578),(1272,3357685765020355543046),(1273,85772108308513),(1274,139101174341777),(1275,1126020315983863986),(1276,1004402780179947574),(1277,58337459959419091928490017),(1278,13356005721448725102666),(1279,9187564047074940551344),(1280,27506272503542194532073478),(1281,62480206769723252257225476491819876377),(1282,9298244511517399384272),(1283,137455396675765),(1284,133606636503227),(1285,1139547611231781084),(1286,12765709902292852490266),(1287,316941969902793790644325449754),(1288,287236849347507371761057022026),(1289,13577312604388663763017),(1290,14698127502),(1291,106390195037559124553965600),(1292,106115221495953),(1293,139101174431901),(1294,27918336094),(1295,38690238350587407785787421),(1296,38690238350587407987572768),(1297,106115422945437),(1298,15200693646216236204092),(1299,4722789853673566847002),(1300,3579091739248066830361),(1301,9335178535360402374876),(1302,12952477745),(1303,111225898279994891749040175),(1304,5111786265102230606628070207406254),(1305,13208413754460270772294),(1306,869295345343209638),(1307,1121523865060974759),(1308,1121527164602876073),(1309,1126036812349235381),(1310,1121530463808970968),(1311,131957033582759),(1312,623997044361407791257462661287),(1313,1117015867790123191),(1314,138555244347635),(1315,61147003124512628533347499552801423432),(1316,13208918158718316372038),(1317,1126006022265520285),(1318,1126003273486450845),(1319,12322934004627232448586),(1320,1121528814205984976),(1321,96718234826095207838384153),(1322,1121530462130938039),(1323,1842040971433844776),(1324,4612109392529710120989),(1325,106114483200145),(1326,23287824478),(1327,9298285049412207411378),(1328,195164521971718),(1329,38690090763108074094198816),(1330,264944558653512676857186967592),(1331,999917878961954969),(1332,1126021967399051291),(1333,12952510513),(1334,83571004678233),(1335,12322888963682014994439),(1336,9150589446846235230297),(1337,15975456864322930016288),(1338,38690238436157450376405052),(1339,12953550905),(1340,2941275),(1341,264950604278852041718247383122),(1342,63145348290971402350547985950191345693),(1343,12618009843415447429145),(1344,27506272508045244336586758),(1345,34760602292582301121052759),(1346,123709957054545),(1347,37783101318056363772248104),(1348,8855306451275415355536),(1349,132504104689837),(1350,1085495617328259256),(1351,4612194984016132948048),(1352,13577366650333239771233),(1353,3039579),(1354,72543851081006264855240848),(1355,1052321879954918158025959948358),(1356,136902151053457),(1357,62128917282904),(1358,37480832969660159670714408),(1359,11806461196059701379097),(1360,114852565094406983399596124),(1361,132504104698001),(1362,15772483815),(1363,8892402614601480544361),(1364,12619077197077225750535),(1365,62476312257366017395436919340032163912),(1366,1139548160987144370),(1367,1504253958830006342),(1368,123624987904019421229932562),(1369,137453719216285),(1370,9298275991627162722397),(1371,1630361895557636173),(1372,198465338834984),(1373,16309379303),(1374,619043468453849145890615033916),(1375,139101174456474),(1376,1126032960300433562),(1377,136905506644149),(1378,15200693613226860347424),(1379,15973802089),(1380,12618090917005437370455),(1381,58491143595820622608647124931540901920),(1382,12618036868861905264662),(1383,111225898334040836526579789),(1384,1657393389933232205),(1386,76171513983567890065268905),(1387,9298239962829606887517),(1388,435603471565315064417894016839432261795872),(1389,132504104665233),(1390,4722803383716721328160),(1391,83569393999959),(1392,1121502422705299632),(1393,14899429391),(1394,8929260061856581927062),(1395,136905573728345),(1396,136905572950073),(1397,7140022271286031101436025530712096),(1398,137454725947614),(1399,12987070831177098764368),(1400,137455128633566),(1401,136902151110809),(1402,1121523865061171353),(1403,96718788498638895130804256),(1404,76473745650164369345388712),(1405,9298122867041077305433),(1406,9224462011331243327668),(1407,17531343052985563827470346),(1408,4722888963654916227154),(1409,106115221487773),(1410,1121502422369632413),(1411,1121523865061089449),(1412,9298280542513844240600),(1413,130857656107195),(1414,1085498363892015185),(1415,13651108587333000773682),(1416,1085473625686311080),(1417,9335178535360200933549),(1418,1121530462130856089),(1419,9224466514930870706330),(1420,9335178535360469106861),(1421,1094475326778867880),(1422,73450729886136926427529384),(1423,76473745663680668939780273),(1424,9298280542512233324728),(1425,9335178535360066453677),(1426,8929061902373466046630),(1427,13651153627726985224245),(1428,14020088512500852293692),(1429,1842034374364004401),(1430,13208413748962376736809),(1431,136902151209143),(1432,36272091640008665385730100),(1433,9150422813659485626426),(1434,63140926257734053179022696360545189960),(1435,1751928294405693446),(1436,103916332564659),(1437,130305081344173),(1438,136905372844263),(1439,136905372786911),(1440,205064556347464),(1441,58491143595821831534466739560715575328),(1442,13208332681419164295238),(1443,13355924648406880313355),(1444,3039575),(1445,1121523315305160857),(1446,2596448044912654372142095438118944),(1448,2596428235151942711924780267995153),(1449,12618090910408166268950),(1450,12618090910408166268998),(1451,1072111691360620170398830813226),(1452,2332704912893443004169322554957849),(1453,9335178534809304006837),(1454,4722789854223926640666),(1455,1121523865061171369),(1456,9335178530959201370293),(1457,9298280542513306992820),(1458,122058072858766),(1459,137451907014813),(1460,133606435250398),(1461,13577380161131920498736),(1462,133603280773303),(1463,37783396502006285545832488),(1464,4868328015542959141751472734281878),(1465,104575551798932480008347677),(1466,1585329197751697440),(1467,75264635291042613615321240),(1468,62478746394127924395127306217507848288),(1469,5030592243526353851597226603413536),(1470,9664847919),(1471,981863890114265169),(1472,8781519470032237764750),(1473,114852675792881974466011165),(1474,37783396483989687744757812),(1475,34456378341592113233592347),(1476,11806479223652350337056),(1477,101716839465128),(1478,1747432393037717551),(1479,1094507216106143931),(1480,13429788193594314203180),(1481,96718788228419618550841369),(1482,1819489987075645487),(1483,137453853434043),(1484,137451504312474),(1485,1085498365033439398),(1486,316941969865886788396133883930),(1487,1085498363825463438),(1488,9335178535359059763379),(1489,123707608768654),(1490,1126033510123397301),(1491,106114684625049),(1492,106114214731921),(1493,106115490029721),(1494,106115020071065),(1495,106115221594269),(1496,72846488431829688402452620),(1497,128108541165735),(1498,127005405601961),(1499,8486186877131357364311),(1500,12765628835850359627802),(1501,981863889644150799),(1502,67707852753721205614714937),(1503,15973802023),(1504,9335169526511208620205),(1505,15200693639618360901680),(1506,896344759033901351275193958474),(1507,114852675792886373519163437),(1508,6125438744705404038538038238920710),(1509,1040432681274695830),(1510,130857387344046),(1511,8043465016613079097377),(1512,8634085135073625366571),(1513,96718788228419618215272465),(1514,8929210526109240049818),(1515,9187577558973266985128),(1516,126447528566823),(1517,133605361139894),(1518,139104530317534),(1520,1878064824006098994),(1521,14698602646),(1522,11437499272096421175334),(1523,16779190507),(1524,134706416558269),(1525,14698381499),(1526,9335178523264364552346),(1527,16980336797),(1528,76473782561672416254722225),(1529,8486511180284925698087),(1530,11585118260682304167978),(1531,72544146228911994165379216),(1532,13651113095330943262770),(1533,139101174456498),(1535,13577380161131920097297),(1536,8264843975289668640829),(1537,122058341326998),(1538,871548477895258300936769241117),(1539,1504264404458881038),(1540,4612109392530448465962),(1541,17531121683048928624328710),(1542,14698373298),(1543,819751900950102158),(1545,15973834939),(1546,846779546498138266),(1547,9335169527061300076717),(1548,9298285049412207452338),(1549,132502963740838),(1550,1035945574924869696),(1551,137451504345269),(1552,132503567720617),(1553,76473782552636076452118701),(1555,75566645218362758362513550),(1557,833265998434263182),(1558,1134992874514653275),(1559,15772115119),(1560,9150287705671201398812),(1561,9150566928848098377817),(1562,1914087023149891622),(1563,14899929271),(1564,1761463),(1565,8264979100320718872634),(1567,1761334),(1569,8781686108717082607791),(1570,4206317070397085155368),(1571,12322906978081263190086),(1572,11745222672),(1573,106390194929471083826642961),(1575,316950432567998533785643909146),(1576,122060489056410),(1577,14899962043),(1578,14698602683),(1579,1135026963334570077),(1580,9298172445126194561180),(1581,846779546699473050),(1582,1139547611231781052),(1583,16779010202),(1584,106115422945461),(1585,869298644482097320),(1586,12550791274),(1587,1826922),(1589,129204361674894),(1590,139101174456501),(1591,1071958428220776620),(1592,136902151110825),(1593,76473782561672416254722220),(1594,123709957054553),(1595,9187577558973266985127),(1596,623997044361407791257462669479),(1597,8744797145060078903469),(1598,111225898316026438285582384),(1599,111225640025577860217970735),(1600,1085497268139516080),(1601,1121528814205984944),(1602,576519582283071502),(1603,1896078671618916402),(1604,9335174027362191507637),(1605,136349643120727),(1606,614091106047866508673444847784),(1607,1121523865061171383),(1608,103915929870504),(1609,1008923974476701785),(1610,1117015863091470423),(1611,16980582643),(1612,106115154444457),(1613,106115154436265),(1614,1117015867252736089),(1615,1135035757280059467),(1616,14899396694),(1617,15200693639618629533776),(1618,13208337187767973240879),(1619,122060488786013),(1620,8634085116382599127127),(1621,1139516820946280621),(1622,1013431976714764369),(1623,74962292998031483535220909),(1624,9150593988934541443161),(1625,8117414163730685657232),(1626,75869024256231153060970662),(1627,284755831186615783449415794710),(1628,1071984816164249742),(1629,76171514199768713148104873),(1630,136902151209113),(1631,8560298174177856389209),(1632,842273747646120104),(1634,137454457438383),(1636,76473782309401008938876976),(1637,1080963972637270070),(1639,12282159190),(1640,14020088508102268911676),(1641,16040779926),(1642,16846086294),(1643,16175194158),(1644,16712081639),(1646,132504104607790),(1647,38689094508320405579890717),(1648,1080987620527014032),(1650,134702859387048),(1651,13208386729564038815782),(1652,1071957328440713385),(1653,1134986279256858705),(1654,702640713217220636),(1655,869298094457921712),(1656,7121289989798959087784),(1657,869296445190406312),(1658,106115288719532),(1659,824257699600760999),(1660,4908922549543368172693783256186894),(1661,233104854622302),(1662,1135033558256771143),(1663,851281496925184150),(1664,74962293209700666021634215),(1665,134156727591093),(1666,75264635363083714307678375),(1667,1139516821281865896),(1668,1008925625824772247),(1669,1761430),(1670,7084252339176946802713),(1671,9150666055327893749926),(1672,15503581350),(1673,15100756118),(1674,9298276032309361516649),(1675,869298644012302493),(1676,106115557032093),(1677,1826912),(1678,9150598492536249647256),(1679,74962256266694365728145552),(1680,16106922065),(1681,1008885488952279121),(1683,16309403867),(1684,122058072866969),(1685,621519046707045605875471753385),(1686,73146875104243433854083241),(1687,134156727541941),(1688,1121523863249158325),(1689,122057535963281),(1690,9187523484988258820246),(1691,15503646895),(1692,114852565094406981989916701),(1693,9298285045013825806508),(1694,309519165997612324659009060904),(1695,9150675058121249792105),(1696,1499222),(1697,846818694760842776950768074774),(1698,1062225701984066208323351543830),(1699,12765628835850292445210),(1700,9298249001915302977622),(1701,138555110080629),(1702,1630361895557619754),(1703,139104529899701),(1704,12323366352390885957719),(1705,9298023757610624966720),(1706,5111781311226268831380319266767016),(1707,106115557187752),(1708,76171551124784803583828151),(1709,137454054768859),(1710,137453853433949),(1712,623997346814237114257389314226),(1713,9298276039460415545527),(1714,9298253493974487998647),(1715,869297544769167533),(1716,9298249016208954138736),(1717,9150566931049000927325),(1718,18438258805648117498970122),(1719,9298239945236414078993),(1720,869298094524981417),(1721,1121502422705234089),(1722,16779141295),(1724,14899929111),(1725,15680308985534809243696),(1726,940909693458982192140555878460),(1727,132507124490385),(1728,7121285486199533084817),(1729,1139544861982556347),(1730,76473708765686720051503284),(1731,76473708734137883092770989),(1732,103367622207080622914215958),(1735,626473226745220408669849903276),(1736,1544798451580682290),(1737,1135041808822624435),(1738,5132063721132225743661129644015793),(1739,9298285045013825806513),(1740,34760565385583354886971479),(1741,8523238036351483216022),(1742,127008559784105),(1743,4612231017210527318076),(1744,76171514204273958687506601),(1745,127006546452649),(1746,138005421367527),(1747,11437499272096421175318),(1748,1139513522210095258),(1749,576512434316558350),(1750,133606636609758),(1751,824254950418882710),(1752,623997346629544489140610302130),(1754,1139543212782157992),(1755,139104396099819),(1756,139101174472872),(1758,1139547611231748280),(1759,1008926170479853643),(1760,136905372475561),(1762,16175136999),(1763,1121502422503948460),(1764,136902151184556),(1765,139104932995265),(1766,1139544861982597307),(1767,130853696299047),(1768,102261762416683),(1769,4464548966684787605536),(1770,85771571437601),(1772,4464548966684519170080),(1773,96718788444595699669393440),(1774,11437247068317056942099),(1775,1121502422369714342),(1777,76170591758954743282745492),(1778,136901546647641),(1779,827014676889007141744320053262),(1780,8634112112688173015079),(1781,747786514375139103323181146126),(1782,109412398870107956040917039),(1783,106115489980561),(1784,137453853220959),(1785,106115489964177),(1786,12322888963682485272590),(1787,4612194984015461482513),(1788,846763051944345693),(1789,15100756110),(1790,1824026575072108616),(1791,297140974715081595626671513649),(1793,1837537373954220104),(1794,6863017558368784269427),(1795,37783396502000237560561704),(1796,36271648864101102483046444),(1797,747804643539490373091471999016),(1798,1842038771873669164),(1799,15200693639618361040944),(1800,63145794043468081231188187460934246448),(1801,6125540256393235927987932551790632),(1802,122057535996049),(1803,1914089222441812010),(1805,1121530463808970936),(1806,1121530462734844057),(1807,132503232192687),(1808,13577380161131920236561),(1810,1121529912375124149),(1811,554661819743394718282082918417),(1812,851279845644222608),(1813,132502963740711),(1814,10335928343),(1815,614085967227338116651662868536),(1816,1139547611231649980),(1817,66497856887841767810113680),(1818,76473561115165242275889329),(1819,127005405601958),(1820,13872496542763753201720),(1821,891425031574052344718489354278),(1822,96718677764131257345048623),(1824,136189122091238943172161781766),(1825,2176963526717933445159),(1827,1121502422705209512),(1828,10335993871),(1830,11142846812903321231398),(1831,11142099159290017587238),(1832,1085491220154384529),(1833,1121530462734917785),(1834,139103120883931),(1835,136901614297260),(1837,12322848423588384858129),(1838,7627107077052457967525339045756980),(1839,13429788193594314154028),(1840,1010270902270517682980094640178),(1841,7261399777570449922909246547361830),(1842,103916131229862),(1843,37389040385904353703804702304569638972),(1844,37783101250491923128770592),(1845,13355929156955450859567),(1846,73146875104243433854066857),(1847,616566985941803192001534238888),(1848,76170370280882236046180384),(1850,9298276025712023183453),(1852,130853696028718),(1853,119855156830301),(1854,136345952133207),(1855,1040437629479772335),(1856,122608097312922),(1857,106394622792077815088644128),(1861,1071953479478657070),(1862,8228090128972100378778),(1863,133605629583541),(1865,130853696225326),(1866,13208332681419566800943),(1867,122606016217116),(1868,9298163401636814004317),(1869,1121528813870096557),(1870,1925343),(1871,111834825621627465345155122),(1872,122607761178678),(1874,131951059804241),(1875,1121524415823511724),(1877,1004408832326475930),(1878,9224241334399477842088),(1879,1071962826468614313),(1880,132504104591526),(1881,9187568541327712297144),(1882,1080987064529297504),(1883,7084234324780115484736),(1884,9187577550176100221080),(1885,1071952930192629902),(1886,1071983717122425000),(1887,8781474434036165386382),(1888,4169387534761486311456),(1892,1139533313822048429),(1897,9187564045974891733137),(1899,4722884455656839667799),(1900,15033958529),(1903,16376553695),(1905,9298140877039728304144),(1906,38689094508318756245340177),(1907,9298239962829606625341),(1911,14429134871),(1915,6899906536868456636566),(1916,6604510890821396422682),(1917,73148535320217816925634729),(1918,56831352556529929865878990329846833225),(1920,139104396075231),(1921,53175245572228331539964286925090848782),(1923,1121528813870317752),(1925,69520134538887693346373800),(1927,139105000104171),(1928,134702188298408),(1930,113643491624268673533354039),(1935,297140974715045566830726447156),(1936,12618550290764498919446),(1937,36574175430877293685628960),(1938,61147084264056981564232900480975929392),(1939,127008559800489),(1940,38689869402176441069002778),(1941,1053965472737525835),(1942,4612203985716957077578),(1944,1826906),(1946,137451571470493),(1949,15503974566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc2ec8d570619 0x17642328b7a8bb3 0x9c23186f71272 0x31c22ecc46702f6) (w 0x265c1788b7b15aa 0x24e42ec81050206 0x119c0bd80270dee 0x2dda2ecc46508c6)) (q (w 0xc440b882f10442 0x9c1398b05061a 0x1bde232846702f6 0x2022490cbaf0211) (w 0x11943e987970286 0x50e23184671272 0xd2c3ed890b0f3d 0x61c23981431536))) (q (q (w 0x218c44488c90db6 0x3994110810b0bde 0x275449c82f103aa 0xc440cd81711242) (w 0x327423185d9061a 0x119c0bd80270dee 0x107c3c5414388ca 0xd2e77180ef0efa)) (q (w 0x119c64e8ea50e86 0xc3c1ff81091be6 0x119c0bd802708c6 0xd643a1490b88ca) (w 0xb9c0bc89390a8a 0x327423185f50212 0x1194233817b004e 0x3943cf4ad39216)))) (q (q (q (w 0x2d3e54d8b058f0a 0x2b4c08482e71272 0x50c134890b060e 0x5ec01386f7193a) (w 0x1764232846308ce 0x37cc79a89d48287 0x1bde18682690212 0x50c37b82d513e5)) (q (w 0x119c0bd80270be6 0x32fc3a141438bb2 0xd2c0e881451d4a 0x50c1378a190622) (w 0x9c23184650bb2 0x17420a1c46702f6 0x176640b88151a92 0x50e1be81430fc5))) (q (q (w 0xc2202fc05f0189 0x6ac4ee40c58392 0x107c77181d3103e 0xe84555437d8b8a) (w 0x1cee083873a8def 0x16ec3a78d591639 0x277616b8b6c9217 0x291250cc5b91489)) (q (w 0x2b4e2dc8aab84e6 0x2bc258ec36710d9 0x30cc6254b778b6e 0x2b2e4c58acb1dc6) (w 0x3125efc2e30211 0x166c24f4bfd85ce 0x30462f885630772 0x30441e1823d094d))))) (q (q (q (q (w 0x1adc1854c118be2 0x35ba612c5f10396 0x11e423a8ee306fa 0x30a65fe892086fb) (w 0x42261ec2691b61 0x14442534c4194b6 0x20346a488749897 0x313640a8c9d1022)) (q (w 0x31a642489e71089 0x330e3f081551085 0x3c2a663c1051df5 0x211a32ec2730cba) (w 0x131c5b14c6998d2 0x333613989d303ea 0x21bc3b4876b10c1 0x32d43a7486f8eda))) (q (q (w 0x7441858105024a 0x4146d04cb584de 0x218c4a84cdb84de 0x2c8e1748b2292a3) (w 0x2bb2671c4ab12a1 0x16145914d258b62 0x2c744004d598b62 0x30ee61d87d29abf)) (q (w 0x1d3a6b7c26f0211 0x17246514c119822 0x12ac43a8a9b10c6 0x13044a24ca386ce) (w 0x1bda6bbc10303a2 0x21d4397836d06e2 0x12ac4318dd913d2 0x362e2bf81088def)))) (q (q (q (w 0x128a6c6c57f0ac5 0x75a6d8c1250986 0x345c1864db382ea 0x3c942974d17975a) (w 0x370e6e887fe9b77 0x1fda6e8c4bf191d 0x8845704dd79cfa 0x161e2c3871b8e36)) (q (w 0x2bca6f0c1cf0211 0x2eb45b18d17028a 0x386663c8b249c03 0x14c2711c21313a5) (w 0x38fe25583750356 0xc42722c5b71489 0x392e5448d2d9a5a 0x396618882e711ad))) (q (q (w 0x274a43ec4ab10f9 0x26443b34e738402 0x26444194e778eb2 0x26444204e858fae) (w 0x35a45fc4e878fbe 0x26826b4c845107a 0x6ac5a84e8986ea 0x3a46275874696a3)) (q (w 0xf02751cab516e9 0x7ec6b043c1878a 0x5142504d618b76 0x10c45504125824a) (w 0x200440187930ffe 0x2d0c0ed4aa1900e 0x2b5a5a1c8630db6 0x27a4436886f06ea)))))) (q (q (q (q (q (w 0x205a437c8630e5e 0x1d7c40887951c4e 0x162c233886f079e 0x31616980c490df) (w 0x2ddc2888d771605 0xfc256bc2f50286 0x2dea608cdd11822 0x27545bdc4671272)) (q (w 0x30dc3a785b915ae 0x119c17a81431822 0x2ebc72c830c95af 0x76c35984509823) (w 0x30dc4448e851cee 0x2b8415881df13aa 0x25cc0fb81090396 0xbd40a18b771822))) (q (q (w 0x2d0a0edcad702f6 0x30444ea81db186e 0x25d20edc2f50286 0x25cc0fb81db0206) (w 0x76e0bd8ad71822 0x1e5440b8a7d1011 0x2d0a4bac7d11026 0x369465a8b0313aa)) (q (w 0x76c17a81430e9e 0x2b5e17a8143186e 0x2ebc18881d11ce5 0x33ac2188cec95c3) (w 0xf14581c9e910da 0x25dc739821714aa 0x25ce0bd8ae112e6 0x262c43584311861)))) (q (q (q (w 0x218c36d89d51606 0x5ec57089d512e6 0x4920edcad703b6 0x36c41888a450be2) (w 0x4960bd81db1512 0x21ae3c283d11021 0x25ce3a983750f3d 0x323a4c5cca9101d)) (q (w 0x2b5e122807d07e2 0x119c09c85b7148a 0x76c5448311028a 0x23e45ab4ae182f6) (w 0x19243898e3f0fb6 0x3a1473b8e8710c6 0x28d40ef8ae115ae 0xac40cd81450272))) (q (q (w 0x119c18683111512 0x4960bd81db024a 0x2b5e3ba83d10fa1 0x25ce4368a1f12e5) (w 0x25cc3b7896b1091 0x1dc41e8879492d7 0x5ec5d78e4a95c3 0x30da581c12503b6)) (q (w 0x16925a1c2f50286 0x1e7a38dcb630e36 0x2122608c75316a2 0x304450f876f16a2) (w 0xf142c385a696a3 0x5ec38d84a916a2 0x4940ed8b0313aa 0x161e4ea8972824b))))) (q (q (q (q (w 0x213c42483751bb1 0x32c44ea85870ede 0xbd40a18467024a 0x2482092c1db1606) (w 0x37820edcbfd1532 0x161e5fe8311175e 0x2c1423389391535 0x25ce2338c9d16f6)) (q (w 0xbc4581c2211a5d 0x161c18683110392 0x331c6144b51824a 0x20142b488750ffa) (w 0x30dc3fb83d103b6 0x2dee56d88011006 0x1de25fec56910e9 0x50c092880716f6))) (q (q (w 0x169a5bdcb5105ea 0xbc41108cff1a12 0x304659783110392 0x1e4c40284311b3d) (w 0x1e4c1608803100e 0x27a2647c7cf100e 0x30446474b4f969e 0x4945bd8b5108ce)) (q (w 0x345c09c8af2824b 0x264115800e96a3 0x2bcc5a888ba8457 0xf0c11583ef165e) (w 0x1dc121824503ee 0x2d461f780968457 0x90c61b8201042a 0x22ea5bdce0100ee)))) (q (q (q (w 0x2dec18683111c52 0x1122115c0770456 0x11262c380b90b72 0x1e4c0ef82c110cd) (w 0x27412187cf100e 0x8ac2248b7b01b2 0x119c092807701b2 0x1fe2092c2f50286)) (q (w 0x8e460c85b91442 0x1a943fc422b900e 0x8ac06c80b30893 0x1d7440383e101de) (w 0x9cc1388779100a 0x8ae17a8143024a 0x201c3c983e1143d 0x27541398779100a))) (q (q (w 0x8ae09282710456 0x1ade0e586b7061d 0x16643e348bb8212 0x1b9c36f862510ba) (w 0x12a42a2835908e6 0x253c49c86b702f2 0x9242338c9d1a32 0x30e4510c1d51546)) (q (w 0x2ddc3a785110b72 0x9cc13882f50286 0x2dee115812504de 0x304613782691881) (w 0x8ac6088ad312e5 0x494139827116f6 0x17c455549739872 0x9cc1388b771442))))))) (q (q (q (q (q (q (w 0x4941378c3915a6 0x8ae17a81430456 0x1ff44028ce31001 0x30e464e822b1443) (w 0x9c4124846712e6 0x201a115c12504e6 0x25ce401880513ce 0x214a555c5010211)) (q (w 0xf84434485385ce 0x9243bc88051a96 0x494139822b04e2 0x333c36087f8824b) (w 0x1db2115c0631006 0x32741154b7b805e 0x20146c487f88457 0x323e2878b0a9823))) (q (q (w 0x9a030c22300c1 0x1e43bc40278896 0x32c603b87789953 0x37c2591c5b11645) (w 0x144c6bf4cb58896 0x342622c8df499ff 0x3942623c457188d 0x18247104d1788be)) (q (w 0x35fe2e28e989a5f 0x356239dcdcb0e75 0x9b469a4d59820e 0x30e14080c284db) (w 0x2b3a442c6091109 0x114c50b4acf8bf6 0x34d62628e6e942f 0x336a63ec60118f9)))) (q (q (q (w 0x16d41574cdb9b96 0x369622a8de69b13 0x29d24abc5f912ad 0x113c3604a758bfa) (w 0x37461398b628d83 0x24a6d5c4571b55 0x17e46dd409388b2 0x36ee2db855c88b3)) (q (w 0x34ca456c4651159 0x180c50b4de188be 0x115e22b8bb8942f 0x32da517c609145d) (w 0x1814531445588aa 0x1d062fd874094c7 0x1b8a227c44f14e9 0x114c19d46e38c12))) (q (q (w 0x114e631830c8677 0x235a53ac36906a5 0x2a2c186831105a2 0x2ee60928a8b19ea) (w 0x32de4238d691069 0x14b41ba84eb0ecd 0x1dc1154cf58a62 0x2012115c93901b2)) (q (w 0xdf436e88e91542 0xf3c3fb437d9772 0xdf66eb837c8dbb 0xdf2550c2d50559) (w 0x50c5b38b971baa 0x34aa1bec12505ea 0xc341888a8905a2 0x1c6c5fb83109a57))))) (q (q (q (q (w 0x5ec695837d0e37 0x1d1a1becbb9024a 0x201c40184eb0ad2 0x2fde40287ff1002) (w 0x34ae06c89e11961 0x2e5c5fbc93917ed 0x8aa5b3c46716ce 0xc3415282d51a56)) (q (w 0x8ae2338b670b82 0xa961688ad50211 0x3141158b2f0622 0x49417a814306fa) (w 0xf3c4b5422b9772 0x2ee41bec8050fee 0x288c0bd8dd50e36 0x27a238dc1251772))) (q (q (w 0x25ae40287f7079e 0x366c42e88610ff9 0x3942028cb10da2 0x1e4c1e785690712) (w 0x20043fb88071006 0x34ac04e88fb100a 0x1b46233893912d6 0x2bb41888ad51999)) (q (w 0x2e5c38d80c50da2 0x5ec11585bf1446 0x2ee409282f50286 0xdf2115c12513c6) (w 0x5cc0eb437d93aa 0x2c416a805f061e 0xdf4138826904de 0x9c41398bb902f6)))) (q (q (q (w 0x2fda1bec1250456 0xc3a368cc5308ce 0x36c023c05f008e 0xdf436880b105aa) (w 0x2ee409282f50286 0x8ac138827304d2 0x24e44f9896a86fb 0x8ac138827308ce)) (q (w 0xbd40a1812518a6 0x292c11c80d88da3 0xdf42df86d10162 0x8ac09282f50286) (w 0x2d0c092822b1aca 0x36140ba88e0824b 0x8ae2da82d7126a 0x9bc1348d870211))) (q (q (w 0xc341878b2f0456 0x2e72115c12505ae 0x121c3fe437d814e 0x16cc6ae89e88da3) (w 0x327403b8b708e37 0x1922430c311078a 0x1f3c3ff80771296 0x66c4308d5f13e6)) (q (w 0x50c2338a1b0622 0x5ec115812505ea 0x24d62c285ea91c3 0x25ae2338c9d1abd) (w 0x292e3ac80ef0ee9 0x24d420c8ea508e5 0xc3c6d988630db6 0x42249ac9d505d6)))))) (q (q (q (q (q (w 0x32744b5893513ea 0x2384137826904e2 0x2386092846702f6 0xbd40a188611abd) (w 0x8fa49ac17b08ce 0xa40ef81870216 0x192406e88670cce 0x27cc6958077013a)) (q (w 0xac40cd89350f9e 0x50c50d830d0622 0x8fe092822b05ea 0xbac187819b1991) (w 0x200464e8d5f13e6 0x23842d8823f04e2 0x223a11fc12508ce 0x199c470c09d15c6))) (q (q (w 0x1ffc0aa864916ba 0xc44158819b0f9e 0x24540844935861a 0x1bec49a826f04d2) (w 0x49417a8143047e 0x1cc592423f8456 0xc44172893585d2 0x8ac11f8273165e)) (q (w 0x5ec28d422b824a 0x32741388860847f 0x25ae0e78c9890c3 0xc44544840b13a9) (w 0x3a943a1440b9436 0xc3c0eb88c50832 0x9bc13889d505d6 0x119c43089bb0816)))) (q (q (q (w 0x50c092822b0b5e 0x422205c17b05ea 0x102c3a1c915116a 0x422205c1250e1a) (w 0x1c3420589f512d6 0x4941158c97024a 0x13ac414422b9872 0x164c5c285ce8817)) (q (w 0x97442e88e90866 0x279c3a48a1d1b3e 0x1fea12ec5690582 0x9941b944338456) (w 0x14b429885750ae6 0x133a132c5930b32 0x20a21b9c90312c6 0xbc44744cf89c2))) (q (q (w 0x1ab63568d0890c3 0x27624ddc3d70f15 0x1ab45ff49f58b66 0x20a4692882695ab) (w 0x2d0e20c8cac95c7 0x10cc0bd8a951a3d 0x2d9e1fa8480952b 0x2dc66cf8c7513cd)) (q (w 0x2e1627285f109c5 0x1fdc1248c8b12e5 0x316062845292e7 0x3125cec2d31be5) (w 0x2a545ce896b19e6 0x227c0248310818b 0x12603b82710182 0x11625dcc0a70f49))))) (q (q (q (q (w 0x2dca5fbccfb126e 0x35ac3ef838914ba 0x24843c94a5d9046 0x201c3e78c8b04ba) (w 0x1fdc3bc88051002 0xc3418881711006 0x2a5402480c512d6 0x2a5402489730866)) (q (w 0x33cc22940c58866 0x304024800e88a7 0x9a41ff4049916a 0x2d9a060c30d061e) (w 0x297442743ff8832 0x12a464049218f46 0x367c40149739076 0x2d9c20c8807100a))) (q (q (w 0x2976024830d0562 0xf5c68489730b31 0x1dbc3c5802f102e 0x201468e835916e2) (w 0x218c2f7872f0d62 0x5e468e83791006 0x4240e5830f0562 0x12452e824904d2)) (q (w 0x31621980c5116a 0x10ce4a889e71a29 0xa924b9c3791a39 0x5146e842a582e2) (w 0x30a41784a5d820a 0xd34298881e952b 0x25d40c383b316a6 0x234c45c89031192)))) (q (q (q (w 0x28742f787130e7a 0x1ffa4bac8630e92 0x19dc0aa89750b7a 0x42c171819b0f9e) (w 0xf14254824300c6 0x399424e85f70b4e 0x84c4e982210b4a 0x5c41528a89152a)) (q (w 0x9cc1888a5d165e 0x127640180c502f6 0x84c1108d350b49 0x12fc739497584e6) (w 0x297424e89751ba2 0x9cc5978311054a 0x1f3a062c17b018a 0x14c224ec30d05ae))) (q (q (w 0x1ff41ac88750b1a 0x34746458a211002 0x218c38987f7100a 0x2d4c18e881a8b1b) (w 0x35443be49d38766 0xf5c24287830f02 0xdc44f4a5d878a 0x2d9e1ac8d08952b)) (q (w 0x2974242883916f6 0x163252ec9d3078a 0xb5c696458d8336 0x36e4062870d061a) (w 0x24225b8c0c5061a 0x24266c28d950a06 0x38d2614c4410f25 0x18c52e4c538b0a)))))))) (q (q (q (q (q (q (q (w 0x234c2f786b115ca 0x4246ac81c90e92 0x1fec629843b02f6 0x9bc18789090456) (w 0x2dc413880c50e1a 0x42c11d8e4c9213 0x343c48487f68477 0x17c42f788c90476)) (q (w 0x4246ac858517e2 0xc3c115819b0ff6 0x2dc4062870d04de 0x2dc41378db91006) (w 0x3143868743018a 0xc4416b89348477 0x1c3411d8273165e 0xcf445f40c5818a))) (q (q (w 0x5544d084db1c16 0xdbc460423b89d6 0x15d42b984b7096a 0x1f644d582650e82) (w 0x1f843ed8b330eb2 0x1c4c3e887750fbe 0x8ea132c8630e5e 0x12dc25584b50ae6)) (q (w 0x1c4c4a888691a2a 0x232450e86ff10c6 0xd643a0423b8bde 0xf141eb84850f16) (w 0x26dc6f648bf8476 0x22fc427883909d6 0x218c38981550cee 0x338a45fca1d0dfe)))) (q (q (q (w 0x21043c1883307ae 0x13ac63e48bf917e 0x2054406880f1213 0x218c38988bf102e) (w 0x226c44c8c44917f 0x1dba44dc4eb1bda 0x1cf4389889b005e 0x123c50e86ff10c6)) (q (w 0x24d62f788c9111e 0x17bc464888f16f6 0x11641b786a2936f 0x15cc25b84b50202) (w 0xf5c4d589510aea 0x210c40787670f06 0x89445f89b71082 0xdbe431872f0e26))) (q (q (w 0xdbc3b488611079 0x9962f788c904ca 0x347a1b7c36b1a11 0x9c43fd8cf30392) (w 0x8ac4cb830f061a 0x1da64cb80c108b3 0x1f3a430c9910ffd 0x1ffa4dbc0c51ac2)) (q (w 0x29763248b5702aa 0xc1c0cd82b1136e 0xdac56a4b718ed2 0x1d643eb84ab005e) (w 0x2b563e887df0fb6 0x2dc60628e4516e1 0x20a464989350475 0x8ee1128265105e))))) (q (q (q (q (w 0x20bc4148c930e29 0x42132c8bf104e 0x15d42b98bf706b2 0x226c40787831356) (w 0x218c39e872f0e26 0x1f1a008ca1d0dfe 0x123c00848bf95a6 0x238414e401184ca)) (q (w 0x23864218cc304cb 0x89411d8011117d 0x584124854b0456 0x33cc17388e102ee) (w 0x22e42f788c904de 0x3146b289b7143a 0xac45b8831104e2 0x23e413240118ed2))) (q (q (w 0x22e41588011107a 0x26dc2f788c9143a 0x1da45b883111aca 0x22645c34011818a) (w 0x13ac4c88155053a 0x22e4431873d0ffe 0x81c5c3423b943a 0x1e2c4d58991053a)) (q (w 0x8ec40b88431986 0x8940d2819f100a 0x9c412482b10a96 0x287445c88630e5e) (w 0x3143b483111aca 0x2dc44db80111002 0x324c42b89508023 0x3147228010834b)))) (q (q (q (w 0x40421a86a28023 0x66c1588a5c8477 0x445bb87690622 0x30f2132c9b7018a) (w 0x264449881df0be2 0x291221ac7ff0a16 0x10d40bc89310be2 0x22d40628b770562)) (q (w 0x99418389b70022 0x24c4ed43078ed2 0x5544478b5d1776 0x24e2f786b11192) (w 0x10d640783d70f05 0x19ac1eb81a30ea1 0x81c5ae805913b6 0x10d44c881550126))) (q (q (w 0x16541e284810832 0x1adc3e384a912a2 0xd64084816110a6 0x16e43fd89731a3a) (w 0x22e4183874f0a22 0x8944318a1d0e5e 0x242c158854b0456 0x445bb817b116a)) (q (w 0x9a412489b7018a 0x463b4826504e2 0x2184008826f0939 0xc4409c8a3503be) (w 0x24e137830d0562 0x4406289dd0f9d 0x36c04e84568347 0x240c44780291776)))))) (q (q (q (q (q (w 0x9962f788c9143a 0x994420843510d1 0x72446284190876 0x8ac3fd81a30212) (w 0x9c412480930e1a 0x2fc42b3819b061a 0x4406285af061e 0x4438680931a0e)) (q (w 0x2ffc01786ac8127 0x2b8c42b8d230ec6 0x206a0d1c80b1056 0x276c566879b014e) (w 0x27643a4886711a6 0x68c68f80c3078a 0x28d412281df00c6 0xbac0cd813915aa))) (q (q (w 0x25ac18683110562 0x13342d7822b04de 0x3140498b6913ba 0x341c22c40938022) (w 0x1d0c008870d0126 0x1ea2008c0110e1a 0x146468740938a32 0x2ff441340c3824e)) (q (w 0x316418882d1056 0x68e3e883cf0fa9 0x34fa132c9090ff9 0x1e02183c9510866) (w 0x205a219c80d07ae 0x30bc3d444599376 0x1dac3898bfe893b 0x19ae255887510c6)))) (q (q (q (w 0x1dc43c38d390f15 0x1e5416085d88d5b 0x106435683d7102e 0x1cf4298835908fe) (w 0xf1425588630e26 0x1b6c75188468e87 0x34dc3d4476990c6 0x1ea40938b9a8ed7)) (q (w 0xb043b847878a22 0x1f423e3cb3307ae 0x1f1e3e387950582 0x6f43e8ccf30619) (w 0x21860de8d57036e 0xc3c18882d31add 0x443d48861137e 0x6dc0de8cf290c3))) (q (q (w 0x3144ea886e9133 0x20bc4ea8768818b 0x1da664e81c3018a 0xbc2437c1bd0185) (w 0x1da4138830d121e 0x1da60e181b710de 0x213c4208ab51339 0x31a439e8307105e)) (q (w 0xd406248bf90c6 0x248442540c5993a 0x13844c185bd018a 0xac462688bf0a2e) (w 0x38da062cc9d02f2 0x9c406284e1824e 0xc3c18882f10492 0x21d2062c769137e))))) (q (q (q (q (w 0x20146a587fd079e 0x21bc3fb88010ff6 0xc441738d6e8ed3 0x3143b489bf061e) (w 0x31600887a910c2 0x2ca23b4c0110f51 0x120442288490832 0x2ca23a1c3c50e86)) (q (w 0x19ac422884907fe 0xac40e188630e7a 0x1ea444c830d0336 0x1f5a1ffc0c50022) (w 0x20d43c0879b04ba 0x21bc1ff883b106e 0x97643080110f52 0x10643a18b330bb1))) (q (q (w 0x10cc39f83c50902 0xac40cd80c504ba 0x1ea44378899061a 0x3464402801110c2) (w 0x1ea40de8899061a 0x19ac400425d8022 0x87c04d83c50ffa 0x70c0de819b05e2)) (q (w 0x26e138830d036e 0x1ff46a58e671005 0x26c17188010c2e 0x21843d4886f018a) (w 0x9c418682b10022 0x31a204dc80504ba 0xf5c356421f860e 0x106439f85d91666)))) (q (q (q (w 0xac410f83c50902 0x3146b782e7100a 0x92418789bf10c2 0x30c04d831104e2) (w 0x1ea404d831104de 0x26fc084409b8022 0x22d43d481c50187 0xc3c65787a8818b)) (q (w 0x4404d80c50396 0x97647987a88137 0xc1e5478b4319a1 0xc1a1ffc5171b59) (w 0x10d422c83c50f8e 0x205a183cce30956 0x14aa22cc831079e 0x24dc1588cd1150a))) (q (q (w 0x1cc439b830f11d2 0x13ac38a85990336 0x12ac67a466b8956 0x66c0e187fb0ffa) (w 0x58408046ad8622 0x12d44f48dfd0212 0x16640d28575096e 0x924134826f1c5e)) (q (w 0x218c39787130d5a 0x2c7441741a5993a 0x443d483ff034a 0x20ea0d2cc9d0136) (w 0x69442788310dee 0x69664e809b0a96 0x207c75280351429 0x21b450f86a50f3e))))))) (q (q (q (q (q (q (w 0x1ea40d288491056 0x1ff20d2cc9d0022 0x1c4c356824919c6 0x1ea44028c9d10c6) (w 0x161c3d246ad8022 0x223407282490ede 0x20c441d878b19c6 0x1b6c1ff86ad109e)) (q (w 0x26c00887a910c6 0x69640081a5193a 0x16360d2858d0621 0x4245c181610475) (w 0x15cc3eb879b16de 0x338c25b84b50aea 0x9a413785990b2e 0x1cf4397858d0492))) (q (q (w 0x58604d8d6110c6 0x10646b585670825 0x13ac1608b830b9e 0x8ee3ef88410f46) (w 0x58412483070865 0x1cf41ff823b0b1a 0x1ea450e88b910c6 0x69404d80111ac2)) (q (w 0x1634124830682c3 0xffc0b0884f1076 0x35843d488630e7a 0x5860d2809b0022) (w 0xc440cd82650ffd 0x12141ac8a8e8477 0x12ac67183c5086a 0x1c4c11d82490ffa)))) (q (q (q (w 0xb8c30b426590c6 0x25441248311061a 0x205c3c58d1507ae 0xffc0b0880504ca) (w 0x69404d80110f52 0x69617388dc82c3 0x58440042658212 0xc1e43784e082c3)) (q (w 0x104e1388b030619 0x201467d89370475 0xc4420986171002 0xffc183816104e2) (w 0x58604d80110f52 0x16ec6b185131461 0x355211dca0903f6 0x71447e8977191a))) (q (q (w 0x2cec49843078a26 0xc1c134826f0212 0x306a183c513038a 0x144c4a28d55027e) (w 0x104c42983068827 0x4411d87a9038a 0x1e1c04d816116ee 0x1ea2008c1610022)) (q (w 0x30dc008409b93ca 0x58666082a88023 0x230211dc5171615 0x15c44604307895a) (w 0x2e0c2e78ab70742 0x124433b44138582 0x12de0828e6c886b 0x138617381b70615))))) (q (q (q (q (w 0x2eba2c6c26f198d 0x1b5422b46ad84d2 0x1c5613784b68def 0x28ca398cc390ed1) (w 0xc4239bc487063a 0x44655870d11e2 0x9bc47a473f8e62 0x1cc4008873f04d2)) (q (w 0x20441e7882a8023 0x68c3ef4731908e 0x1d0e0de83108e7f 0x208a3b4c70d0211) (w 0x22dc22b47878842 0x1f1e053842116ea 0xb5c18789dd1b29 0xd9c68448378e1a))) (q (q (w 0x1f8c13187789097 0x21be077875a90c3 0x22363f180f31891 0x1f8c44cc0f10ef1) (w 0x1f340788774916f 0x1dc44680dc917f 0x238653387e491bb 0x37f452b8b9510b1)) (q (w 0x2382478c9e91c06 0x383a470c3cf078a 0x6a43fe84ab10c6 0x24261b38c4691fb) (w 0x22da485c4210d81 0x2c43c948dd91ba 0x21be4378776921f 0xf3c490ca430fed)))) (q (q (q (w 0x3c46948778926b 0x1f8c47e87a892e7 0x31f247ec8010022 0x2cac30e885902de) (w 0x98412d83a10d4e 0x218c3898ce310ea 0x37644f4836d06e2 0x119c00887e3126a)) (q (w 0x1a543f349778ffa 0x26762d88d748d2b 0x26de3f68d470fcd 0x23f400888dd12ed) (w 0xad439c48dd9002 0x98c54f8b9312a2 0x274247ec8630d26 0x16bc44b49778b76))) (q (q (w 0x201244bc5650ac6 0xd140f748dd91ba 0xdcc3a38557071e 0x176422c8d49058a) (w 0x1cf43a48941143a 0x1dda0f7c81310c6 0x1fd435283e111c2 0x1766352880686e7)) (q (w 0x107c24381ef15b9 0x11644068813101e 0x17641e783d907ba 0x119c008822506e6) (w 0xdce1c48b0e83df 0x1ffc40181df0ffa 0xa440f78d890fee 0x1d244a084671486)))))) (q (q (q (q (q (w 0x107c2e68adc83df 0xf641ee84591a92 0x1cf423385d9079e 0x7bc26686fb10c6) (w 0x119c52188dd0a3a 0x1f8a0f7c7f912ee 0x106c06c8cb111fa 0x218c36d8475083a)) (q (w 0x440f787cf0ffa 0x2f9a0f7c467126a 0x98c4d548138b6e 0x144c5ee85d891c3) (w 0x173c0b5873891fb 0xae44678b890b26 0x1cbc34984290ad2 0x27a41a188630e7a))) (q (q (w 0x704674473990da 0x7bc3fc49778a26 0x23c43508efc83df 0x10a45c481a1172a) (w 0xf3c43689e9119e 0x222436288630d26 0x7c417b843491e3 0x159c274846f0b26)) (q (w 0xf3c15885e70bd2 0x287437f88630e5e 0x1a4c56c443582aa 0x329c4f4446f90c6) (w 0x7be233893503de 0x24024ddc2171741 0x10c43c849d18a26 0xe2462749db8fea)))) (q (q (q (w 0x1fe440188070fee 0x119c52186dd013a 0xf3c45546dd83de 0x1f8c3fb82cb0862) (w 0x1e4c5218803100e 0x119c00886dd016a 0x1ce43fe40b583de 0x1f3c40188070fc6)) (q (w 0x119c00880b5126a 0xf3c2338920816b 0x1ff43a689208dbb 0x1b7423387f91006) (w 0x1ce628989b88dbb 0x1ff40aa843516b9 0x10d63ff87cf0fc6 0x24d405a871b0db9))) (q (q (w 0x1c6e4f180b588ce 0x1a9440385af0869 0x1fe44f48419013a 0x23f43fb83cf0f52) (w 0x443fc87f7079e 0x1c6c05a81ef11ba 0x1f8a455c4671486 0xfe440387cf11e2)) (q (w 0x27a420c843491e3 0x23c41e785b9013a 0x22ac38d87a90fee 0x440f780b50a96) (w 0x28620f7c4671486 0x22ac05a81ef13a2 0x2f9c46e41ef91ba 0x2d605a81ef0b6e))))) (q (q (q (q (w 0x7be07980f10ea1 0x243a21ac9730fc5 0x1ffa38dc7e301d6 0xc741ab83351026) (w 0x17bc06e86b10052 0x1ff43fc80f11962 0x119c00889210fc6 0x1b7605a86dd11ba)) (q (w 0x2cc409c0eb0f25 0x2d436e84350fc6 0xe3434740b58022 0x1a3e48f8696886b) (w 0x232a2c4c1070b11 0x14b236ec44b186e 0x9246d348ab8352 0xf9c40248f180c6))) (q (q (w 0x2564225848291fb 0x24d636e87b89243 0x1ffc403866b0ff9 0x18c43286e51002) (w 0x254c65a840d01b2 0x10ec1e285ed0896 0x23f41f4877904ae 0x38c42f466b92b2)) (q (w 0x201c3c985690596 0x10f421d83c51006 0x10ec50c485f92b2 0x32d42de866a92a7) (w 0x95c4a9885f0fc6 0x256447e83e90ef2 0x19ae4908935137a 0xee242fc1e31125)))) (q (q (q (w 0x34ca335c66b0896 0x19ac465492180f2 0x24d669787668cd7 0x112c24283e71195) (w 0x227a335c9590cd6 0x28644de495380fe 0x7ac12b896492e7 0xf140318ca90ad2)) (q (w 0xf0c40187cf0f72 0x17b422583b9100a 0x17b64de85c10dba 0x17b41dc847d081d) (w 0x26f433589590896 0x253a2f6c80712e6 0x19ae188830f127a 0x256422589f50bd9))) (q (q (w 0x256422589cf137a 0x5344e0444b9196 0x23fc4c445ed82a6 0x25c43db46dd9b4e) (w 0x18042fc88489197 0x210c22b882491ff 0x25965dc882492b3 0x1fd427585fb0d99)) (q (w 0x1fbc3c887e70fda 0x17ec42346cd8896 0x3cc3f349738bf2 0x29ac66849bd8ec2) (w 0x29c160868a93bb 0x3342504c3350896 0x1cf426d8457052a 0x222443187030daa))))))))) (q (q (q (q (q (q (q (q (w 0x112c27585fb19f6 0x28c65e787e69433 0x28ce3f680f10f05 0x268251ac27d175d) (w 0x95c43249dd93ba 0x21943728a2090cb 0x1de403e87b904ae 0x11f41f383e90bf2)) (q (w 0x110c47e83c500c6 0x16dc40383b90786 0x112c2f985f10b5e 0x112c77c8abc8dcb) (w 0x297628985f690cb 0x28f2504c1551411 0x3b43b14a678afe 0x1dba0f7c1ef0efe))) (q (q (w 0x29ae2258ceb1cb6 0x112c08b86630311 0x2a161248d7c8cc7 0x219250cc3351431) (w 0x8ca432c2c1014e 0x17da54fc2550226 0x26cc6384ab58a2e 0x23fc42749b38506)) (q (w 0x102e205882a957b 0x1d72566c1bd18e1 0x13ac7354ad3805e 0x2b661b3881e95ab) (w 0xc323a1c2810e85 0xcd44fe4ae38422 0x2c2e2558d2e9607 0x65a519ca331051)))) (q (q (q (w 0x39c3b04b0f838e 0x2cee0d482fe9667 0x7be0f7886f0fd1 0x21be4118601103d) (w 0x20a2378c6f10ff5 0x1ea40aa87b10c06 0x222c3f74b438522 0x2da63b983049117)) (q (w 0x110c4e7c45d139d 0x35040fe4443948a 0x2dc637283a50522 0x2dee3c980e30ef1) (w 0x248255ec9731579 0x11944a3492188ca 0xd9c41e4b878162 0x112c1ab8355066a))) (q (q (w 0x2e6e20588309727 0x2e8641a81170f89 0x20fe41f8eb51061 0x2c7a4f5c44b13d5) (w 0x3bbc4344bb98282 0x2604302844b0d3a 0x77c4f187b90fc6 0x20142ae85670aca)) (q (w 0x2f3e1f489cc9777 0x11141fb80911445 0x11941dc83c3179e 0x15742f0857d1776) (w 0x1f3c2218d4f13c6 0xeba048c6e516e2 0x112c23c43af8896 0x110e225847487ef))))) (q (q (q (q (w 0x1012203c44b080d 0x112c20044058896 0x11d622584768803 0xeca239c44b08e5) (w 0x112c1da43b38896 0xec622583b0876b 0x2242204c44b0811 0x112c1a944778896)) (q (w 0xd56225835486a7 0xd5a1a8c44b06a1 0x112c52c43578896 0x178622589e888f3) (w 0x1a72372c44b13cd 0x112c431469d8896 0x21a6225886890c7 0x1922388c44b0e21))) (q (q (w 0x112c3a446498896 0x22462258a1c8e93 0x17ba444c44b1111 0x112c50845ef8896) (w 0x27a62258ab093cf 0xe52508c44b144d 0x112c53e43958896 0x288e2258a6e943b)) (q (w 0x1aa2513c44b155d 0x112c46746a98896 0x21b6225886c919f 0x2dca52cc44b1811) (w 0x112c5474a6f8896 0x21ce225887294fb 0x28a2547c44b1601 0x112c4524a298896)))) (q (q (q (w 0x2abe2258cde914b 0x21d2558c44b15b9 0x112c33248758896 0x1d1e22587468ccb) (w 0x219a56ec44b1b3d 0x112c34548678896 0x298e2258a628d17 0x3762580c44b1bed)) (q (w 0x112c6e94b718896 0x2eee2258cfa96e7 0x2642269c44b09a5 0x112c3a049918896) (w 0x2f3e2258e688e83 0x19da42cc44b10b1 0x112c3a246778896 0x194e22586528e8b))) (q (q (w 0x2baa5aec44b16b9 0x112c0a54aeb8896 0x2fde2258f228297 0x3b020a1c44b0285) (w 0x112c7944bfd8896 0x8ae225822a97ff 0x87a092c44b0249 0x112c671421f8896)) (q (w 0x30de2258e909813 0x274a61ec44b1945 0x112c53a49d38896 0x28862258a2094eb) (w 0x2b2a602c44b1809 0x112c4a84acb8896 0x287e2258a1e92a3 0x425a7c44b169d)))))) (q (q (q (q (q (w 0x112c05a40118896 0x31162258ee4816b 0x23724dbc44b136d 0x112c58e48dd8896) (w 0x2d362258b4c963b 0x11ba43ec44b10f9 0x1b54444444b8896 0xac0168a0088df)) (q (w 0xcd436c835706be 0x6643d44c4d863a 0xa40178e78989f 0x2d7e2628b5e98a7) (w 0x414262828316c5 0x2fa42d24b639b96 0x31a636283b297d3 0xc4263ac1790a89))) (q (q (w 0x32361398c818396 0x13146468b1b0ac5 0x120a262c2730b4a 0x22742d285f3151a) (w 0x15742dd84c50ac6 0x201c2ff87e2898b 0x131664b84c5151b 0x2c6e4a288d71519)) (q (w 0x16dc58d8c251519 0x166c2bf8c970be2 0xeca58dc4c50b3e 0x2366036811711b2) (w 0x11ee502847b0bed 0x2a3424185370621 0x166c64b847b0bea 0x2f9c58d84c50b3e)))) (q (q (q (w 0x362c2ae447b9636 0x1adc2ce8310898b 0x15742bf81090396 0x17cc2404b1b96be) (w 0x2c6e23d8b1b184b 0x11ec58d85f50901 0x11ec64b8a8c88f7 0x25943f0447b9006)) (q (w 0x29c3454b1b92b2 0x324e18e83b4991b 0x424223c853088d 0x325c5468e2516be) (w 0x17da64cc80308f6 0x200c64c85b908b6 0x328e13983109933 0x4240e580b703fa))) (q (q (w 0x329e7128b5f082e 0x17c465384470989 0x2a345af8c990bea 0x111e401847b192e) (w 0x15fc2cf89d70211 0x325c5468dc10aba 0x22f2262c4471006 0x72c5ef830d1a06)) (q (w 0x166c2d08311061a 0x16dc2dd8dc1140a 0x325c54684c50be2 0x11ec223847d1006) (w 0x16840bc8548888f 0x11ee0e589d7061e 0x26fc186853517d1 0x11f423d810904fa))))) (q (q (q (q (w 0x11ee223854b16c6 0x11ec4d485330909 0x111c2a5845b1b96 0x116e22d85f71ab6) (w 0x11ee18e802f11b1 0x203a262cbb31835 0xee2299c3351b4a 0x3acc23f445d88ba)) (q (w 0x168622e87f68a6b 0x2002407c5fb100d 0x5bc25d48d98bf6 0x308a4d4c5310a5e) (w 0xf7c3534a058b6a 0x87414443db87b6 0xcd40aa866487bf 0x22ce45983f68ccb))) (q (q (w 0x1c4c23a83470a5d 0x11d21a3c36d0db6 0x2e7a5afc35b083a 0x4c40c14b9f8a26) (w 0x27fe28889fe8263 0x27fa5f4c5c10bed 0x24fa528ca5102ea 0x140464148b39166)) (q (w 0x4c60988e12927f 0x308e34d86671e05 0x40412582b305fd 0x4540a681530c32) (w 0x199c0c38185021a 0x22c42394c838d36 0x180c1e78c999112 0x32b64748890994f)))) (q (q (q (w 0x1fa2657c1551421 0x2d4c3f34cb59d6e 0x33362df82ae998f 0x236e68488db1591) (w 0x26aa0a1c1430fd1 0xe244f549ab8ad2 0x337e135824293d7 0x187c671cbbf0469)) (q (w 0xe242b04ce98bea 0x129441345618be6 0x1022252c5f5063a 0x8642f34cf38712) (w 0x1f8c304880099eb 0x2d265a483b499f7 0x3b62681c6051009 0x121c53d4d0788be))) (q (q (w 0x24b404b4a7b8ffe 0x346660f8afc925b 0x1fc268fc1eb0fb5 0x1f8a695c82d0c16) (w 0x1b0a696c8050c0a 0x2a0c56484e9152e 0x102254bc487063a 0xe843904d35871e)) (q (w 0x1c044a083fd0cd2 0x7ac38f466989ae 0x1bcc24b471f822e 0x306c014810b06a6) (w 0xcd42438513032a 0x16bc3ff88030ff2 0xd6454685b10b66 0x1f8c2cd8d028de7))))))) (q (q (q (q (q (q (w 0x3b6423e8a8d0bc6 0x1ff425f8d2c8b37 0x150c254859b0de6 0x322408445438a26) (w 0x14fc0dd81c11a5a 0x3b6423e8a8d0a86 0x166e24f87fc8a87 0x1fdc72a87f91506)) (q (w 0xf14683844707ce 0x14e4274851308fa 0x150c54684ff0ffe 0x1fe22a1cd2d1db2) (w 0x33643fe88db1caa 0xf143fb875d005e 0x150c3d4837906b2 0x1f8c3028d2d11fa))) (q (q (w 0x3b6423e8d07151a 0x111c69645439006 0x3b642a186f38a96 0x1ddc03687b68a87) (w 0x1dce3b988ca8e43 0x1ea424d81811a99 0x1b0c28988710e06 0x1d2c54b831d090e)) (q (w 0x1fe43fe83351592 0xf143ff87f719b2 0x34b41f388030a86 0x341c4ec849b9db2) (w 0x2a347878ed9151a 0x16c42d9849a8a87 0x3b643798a8d0a86 0x1104240449b99f6)))) (q (q (q (w 0x1b6424386ae8a87 0x121c4f346af8712 0xee43fb46c3866a 0xe2424d8d070de7) (w 0x111c64b8d2a8e97 0x33ec3a58d2d151a 0x232e21d8d5a8e97 0x27d43fc48db8b66)) (q (w 0x3b643a58a8d1a0e 0x2766009860c8e97 0xd6462383530642 0x19a420c872508fe) (w 0x156c204840100b2 0x1c144a086b30daa 0x162c24384d70e02 0x13a42e287fd066a))) (q (q (w 0x1d2c76c844719b2 0x341c546849b19f6 0x33ec27f87ff0ff2 0x341c54689f5151a) (w 0x16c426f46699db2 0x1fe435784df8ffe 0x159c3fe86f311b6 0x111c23f83590b46)) (q (w 0x1fe435786f28e03 0x229c1ac87ff0ffa 0x1b0c3ff45418a82 0x1012357c7fd0ff2) (w 0x77c04e85591526 0x150428786ae8d87 0x10ec20c84470e96 0x19a438085d50ace))))) (q (q (q (q (w 0x341c24d8cfb1db2 0x371424d85a3151a 0x121c26f454199f6 0x1ff4379831d0aaa) (w 0x155625f84a90ace 0xcd424a8a790811 0x1ffc3fc80a7090e 0x16d42d885b30f9e)) (q (w 0x1bcc3c9831d0bee 0x12fc25485430ffa 0x1d2c76c84470a82 0x341c546849b19f6) (w 0x1ff453d86f28d5f 0x178c20c843b0ff2 0x155435785f10a1e 0x19a42a084a9097e))) (q (q (w 0x126c5468d07088e 0x34b476c874b19f6 0xbbe28282ee8937 0x1fe22a0c5111471) (w 0x2b12299c3530a66 0x1d143da455590c6 0xed2334cdeb0fae 0x1cb43cc46af8712)) (q (w 0x1c0624d87e90faa 0x1642382c1b30a5d 0x16462f78555126e 0xed2392c42710c9) (w 0x2f84448474b8d8a 0x1fdc401838910cb 0x279e1378d70914f 0x5866b385f302c2)))) (q (q (q (w 0x16ec58b49f585a2 0x29ce53986489473 0x110a4dac9b50bdd 0x16d42f44a79883e) (w 0xb7616e86aa94f7 0x130626085110a8d 0x18d2355c2191a61 0x9c1f8463584fa)) (q (w 0x168c1ef85aa9507 0x2a3638185ee87bf 0x13ac2fd88631449 0x4b60968192944b) (w 0x29ea549c45f004d 0x25a6241835912d2 0x346253dc41f16e9 0x2a5e2da817518ba))) (q (q (w 0x2fe2562c36707ed 0x160c6394ac98ace 0xd406a4b17820e 0x32260d98e8897c3) (w 0x38ea25cc1350971 0x1acc4444cfb844e 0x341e04e84069a07 0x26da4dac3351369)) (q (w 0xcd42044925924a 0x13fc26f49b78712 0x13fe65685d289bf 0x32b61e383cd0d4d) (w 0x280a36ccd030db1 0x1a9a501c6930e5e 0x101a695c36306ba 0x239c5a94d2d814e)))))) (q (q (q (q (q (w 0x2ac2473c3d107ee 0x2162698c5fd0862 0xbd407382b70936 0x31a663488889a73) (w 0x6cc4674d3f863a 0x13fe15c84fe9a8f 0xeba3a3c5690e8d 0x275c24d4d499402)) (q (w 0x353e28184e49a97 0x354628a85bd09cd 0x1cd41e289af0929 0xc7424387491a7e) (w 0x2a3654684dc935f 0x35563ef82530f99 0x35660c386670c91 0x21c474a4d5b8216))) (q (q (w 0x357e09687a89abb 0x28426b0c8711949 0x6a40c14a1183d6 0x2cbc15283109ac7) (w 0x355c67842a584e6 0x27d613489f499e3 0x359c0db82d3046d 0x15da11bc5f50be6)) (q (w 0xae427f85cf0742 0x28ba2bbc8630e7a 0x2b12310cddb0c42 0xb841564d6592de) (w 0xb845264d698162 0x35c658087fe9ad7 0x2d4a6becd750f51 0x105c3fc83891d3e)))) (q (q (q (w 0xf443fd4d858be2 0x1fe479085a69b0f 0x17dc2da85c11b26 0x1d244b188d31b0a) (w 0x8e403181df1122 0x333c6c2c1fb1006 0x2b9c22a4d898936 0x2fa42da87f91b26)) (q (w 0x8e403181df0bee 0x1ff424381fb1006 0x7ec401823d094e 0x1c8c3628c9288ab) (w 0x1c8e1c484870ab6 0x130c0848d4b1b09 0x1fe439187fd0946 0x77c22a85f1082e))) (q (q (w 0x8f411c806303ea 0x33406981fb1006 0x126c6c24455999e 0x159c2d284c712d6) (w 0xed435f89630ab2 0x14543fe8037063a 0xe2411c806303be 0x200c06684170ff2)) (q (w 0x34c5788ccf03f6 0x11543ff85bf1aea 0x115622a87ff1826 0x8ec28c86d10ffd) (w 0x1afe1b387408477 0xf443f180f110d9 0xc2a391c22b06ce 0x1f8c3ae82a11b02))))) (q (q (q (q (w 0x2b9e07180e101b6 0x2bc66fd82a10619 0x27ac403841912d1 0x23ec15084790e26) (w 0x36240d48863013a 0x1e4c5738af10fc6 0x8e439187fb1746 0x200c6678cb108aa)) (q (w 0x1fea391c7a903f6 0x1c8c24d860715e2 0x1972391c4550472 0x126c4d7465d99b6) (w 0x323c3fe87ff0cba 0x18c391880119b2 0x7ec4018ccf0472 0x159c6c883b08cbb))) (q (q (w 0x1fec2d3838907a2 0x118c22f8a830ff2 0x18c0ef865d1006 0x32c461c81fb0472) (w 0x2d242ad4239999e 0xc745cb87f90712 0x17c428c823b0ffa 0x333c03181df0332)) (q (w 0x8e40fd8803047a 0x17d40cc423b88aa 0x8f422a82390476 0x8ee49588268473) (w 0x1aba22ac3d10ea1 0x331c3f2465d863a 0x20845fc881c8d5f 0x207624d88888e47)))) (q (q (q (w 0x1fa44158b9b1155 0x21ac41548218936 0x15641c487229157 0x24ae303822a8e47) (w 0x25a642481a90fe9 0x20aa4d7cc010fd1 0x3682573cea51a46 0x366c5204af184ee)) (q (w 0x42413b8af1048a 0x9de11c81f503f6 0xc32520c1250ff5 0x19bc5204af185a6) (w 0x9cc11b87a91483 0x305c41b4af195e2 0x2bc459785f30e76 0x42239dc1fb05a6))) (q (q (w 0x1cec0fa82d7132e 0x1ea24cbca41106f 0x1ea20b0c99702c2 0x189a4cbc7fb0456) (w 0x118c40588191272 0x422313c83108ca 0x7d4520c5f51d5e 0x20bc313882c95e3)) (q (w 0xb5457887a9024a 0x7ec0ef81610562 0x35bc41b866f0e76 0x20dc13b873b03ea) (w 0x27d467b41258e76 0x7d62f98eac82c3 0x7d409f83b7160d 0x23dc0b080270486)))))))) (q (q (q (q (q (q (q (w 0x9cc0928ddf0be6 0x1fec49587a883eb 0x180c11542779002 0x189e3fd87a9100a) (w 0x17cc47b816103ea 0x33c20b0c1250482 0x9bc2f982371286 0x4940fa81610c4e)) (q (w 0x5867528b72824b 0x7d64f3870d11e9 0x7d417482e51481 0x84c03b8cde83eb) (w 0x8de138830d117a 0xd46f783a30621 0x17d411b89d50386 0x8dc3568264846f))) (q (q (w 0x12da1d1c7a91936 0x4242f9826f148a 0xc341098cde84df 0x337a39dc26900ee) (w 0x22c4444482d83ee 0x19bc53685e0906f 0x9bc39d81f5100a 0x4943d481f50746)) (q (w 0x23d45d7893891eb 0x7d4137826907f2 0xc42137c1250f52 0xd40b048f5836e) (w 0x5e44c181931a02 0x17d40d2830f18ae 0xfe40fa8805036e 0x23de522880282c3)))) (q (q (q (w 0x7d41d1816104dd 0x200a0b0c1250f52 0x69411b426f94be 0x24ae2fa81928747) (w 0x20141d183cf0bc1 0x250e09281f50cde 0x1cc43af827115b5 0x17841b3836914e2)) (q (w 0x11841d1894316e6 0x7d433788050ff2 0x17d44f24943824a 0x7d4337888893cb) (w 0x27d61b388aa93cf 0x2b2a522c27311e9 0x118c337893914b6 0x9c44f388b10746))) (q (q (w 0x4940fa894311ea 0x1fec522817b02c2 0x327450f882483eb 0x1194231873b1d2e) (w 0x88448b8c7702c2 0xc3411b883f1cca 0x1c3435680c50622 0x7d40bd812504d2)) (q (w 0x7d452041618ff6 0xedc122416182c2 0x9c4d98c710272 0x7d6139810902c2) (w 0x8de09c8bb91649 0x9cc54481c90621 0x32040fa81610206 0x189a0fac1f504e6))))) (q (q (q (q (w 0x1e620fac1f502c2 0x206441488311412 0x29aa138c9390faa 0xac43588cef03aa) (w 0xcd44ac8c8d0da6 0x210c66189650f4a 0x8ac2fe87e1104a 0x9a45d7893904e2)) (q (w 0x4940b087a903ea 0x8ae48681f50e1a 0x1ec45a186030fa9 0x8ae231822a84e3) (w 0x286c75c84610889 0x20fc17285830bce 0x58401385f31266 0x7d611581f504d2))) (q (q (w 0xc421d1c32d1c11 0x336440043b78386 0xeca313c80508c3 0xa9239dc3d100da) (w 0x20a2152cb2f05ae 0x15f45f848f58b6e 0x1804402490d8b5e 0x28fc6ef49179002)) (q (w 0xc320fbc1f70c6a 0x4224a1c2691cca 0x19bc00849599d36 0x279e6e586f092cb) (w 0x9122b0c1df0ac1 0x9cc6ef8a098472 0x1fc41b987e6947f 0x1fc63f687eb0fca)))) (q (q (q (w 0x1424502c1071409 0x29161e784429483 0x90252fc1c70a8d 0x6a447c4a099412) (w 0x7d60fa849a94d7 0x35aa536c5b51ad1 0x17044fb4a898b6a 0x2bc62fe8c0493ef)) (q (w 0x1ce2583c5111aed 0x17fc57b47398a22 0x18263048dda95ef 0x126a592c4410905) (w 0x17f453c445b88b6 0x2d0e2318b9694f3 0x126a0a1c1f50285 0x181c56241f593ce))) (q (q (w 0x2d630180b4958b 0x26aa5a4c5bb0559 0x181c1a349ab8bf2 0x18863058620868f) (w 0x126a54bc171152d 0x2904283445388a6 0x17ee2fd8c369483 0x21f250fc5fd143d)) (q (w 0x181c61e487d8c02 0x182e3058b4c972f 0x112a10fc8ff043d 0x126c181444b8c0a) (w 0x117c2a1430385ea 0x181622f8b248a87 0x2d247fc5c11685 0x180460440b58b16)))))) (q (q (q (q (q (w 0x1d1e2fc8746964b 0x2c7227fc5ff09fd 0x162c10f45ff8c0e 0x118c05980d8843f) (w 0x1af635e83b0963b 0x2f1a5a1c333086d 0x29c3cc4b4d857e 0x25940fa8010975f)) (q (w 0x5844cb41f58456 0x7d449941618022 0x388c45e416182c2 0x3060608abc83eb) (w 0x8ae40285f9100d 0x29c38c49658022 0x1dbc2fc876c8e33 0x2d6e1728b5a9773))) (q (q (w 0x1344df81770211 0x25ac1bc81d51546 0x312026c161122e 0x25ae014804d15a6) (w 0xbc5e3cb9f0f51 0x1344b589151772 0xc3a026c9170052 0x30c4b5c1b71306)) (q (w 0x13422f80109307 0x5e45d8404d82c2 0x17e43f0417782ee 0x24544b24bb18fbe) (w 0x356a48ac16108be 0xbc418889430336 0x2454062804d129e 0x13648a88b50fa2)))) (q (q (q (w 0x318c48a88b50fa1 0x13648a88b5009a 0x58213dc27b0211 0x127c0fa40498092) (w 0x347429f853702f6 0x117c02482691872 0x30408489bf02c2 0x31402688b508a6)) (q (w 0x245445a8769122a 0x12435681088093 0x37e2024c915116a 0x1362048401013a) (w 0x1d8440f836f1035 0x117c0b040c19012 0x1e8c300879e818b 0x31448b801082c3))) (q (q (w 0x9cc11b40118092 0x1fea024c1050022 0x36f42c640c58c0e 0x12400882730986) (w 0xc4438681090093 0x44139880f054a 0x7d600882731a96 0x200211bc9cf0fed)) (q (w 0x17fc3cf41f583ea 0x344457c42698f32 0x35ea152c011020a 0x1fdc63485ef069a) (w 0x18c254819b03ea 0xf9c1e282130486 0x4241108a550d56 0x2cbc139831102e2))))) (q (q (q (q (w 0x34143d48d590022 0x4244a1810b0442 0xc440cd8b2f02e2 0x20040fa801104e6) (w 0xf1469f87fc85e3 0x9140318db10fee 0xf9c13983110272 0x7d400882f11366)) (q (w 0xbc608584a28273 0x2be40848cab1ce5 0x441398b1f0092 0x49c152810888a7) (w 0x328c00842a59956 0x4413982a48a6f 0x265c29b84530092 0x9da024c13903ea))) (q (q (w 0x4e409285f7031a 0x14dc00882731412 0x9da024c0490b6a 0x85c5eb41258272) (w 0x1241398e190e2a 0x28fc6ef81251a6e 0x23cc18841398022 0x44139813903ee)) (q (w 0x22f209cc1251a6e 0x7dc08484e11ace 0x484024801104e6 0x6360928d370272) (w 0x63463c8221165d 0x34dc1398c770092 0x12609281390022 0x1e643928a1911e9)))) (q (q (q (w 0x20ac41887d51032 0x340c1b741259272 0x6362de8ab48273 0x7d64038af10f25) (w 0xc440b889750211 0x441398b2f1b82 0x1c8c48e40118092 0x1a92024c86512c6)) (q (w 0x107c3be41f787a2 0xfdc23a83d115f6 0x22fc3ea4273874a 0xa964dd810884ef) (w 0x114e3ba82630fbd 0x1ea2270c25710d1 0x9c14745379d76 0x163600888e30486))) (q (q (w 0x365a356cb130bc5 0x1552386c5f50be6 0x327c41247158352 0x1c8c2fe8f2a8e47) (w 0x16c1cb83928e4b 0x20bc42b8b788727 0x1ed21cbc9331056 0x94c42347699aaa)) (q (w 0x4223e8c7c50fde 0x20dc575480f9d92 0x38c40bc8a0a906f 0x22f61298af6916b) (w 0x247c3c782cb0fc1 0x1e2c5018848917f 0x23d66a987e691c7 0xed21d7c31d075d))))))) (q (q (q (q (q (w 0x1e02468c23511a2 0xebc1d887c100da 0x24761b387ee922b 0x1aa248fc3670fb5) (w 0x16042ae46a9867e 0x34fc3f549438212 0xd84701494f8936 0x5724b2c44307ee)) (q (w 0xa6c14c801902c6 0x58e037895e82bb 0xed24bac25500e2 0x21e1c48b55010e) (w 0x1d924cbc7430211 0x194a4ddc7570ca6 0x21020d5c02f0356 0x194e3f687c312fa))) (q (q (w 0x5c40ba8c250bd1 0x27b42ce8d4a92fb 0xdfa501c5f30bca 0x2f0a1bfc49b0392) (w 0xd641bf8a3f90c6 0x16841c48a03090a 0x20043fc88030ffe 0x10ec20c819b19b2)) (q (w 0x5d462e84a912fa 0x36643fe437f82e2 0x1fe440187ff0b42 0x16d41564a038952) (w 0x295604e80a70fb2 0x317420c837f1405 0x25f421d817102ea 0xdfc2d884e486ff)))) (q (q (q (w 0x3174401437f82ea 0x2ad60b881751407 0x1b40f5894d0231 0x1dc63b887970f1a) (w 0x1fe43dc8b590ef1 0xa142d185670ee2 0x10ec22084190492 0x16ac008837f12fa)) (q (w 0x1a4a3b8cab506fe 0x16ac12482ff10c6 0x1f8c15b837f0336 0x25f422087930936) (w 0x10ec3fc47718ee2 0x139452a478d92fa 0x240c2028401066a 0xe24008849b1122))) (q (q (w 0x168c2ea84190f1a 0xdfc0b8817512fa 0xaa41c486c2880b 0x10143c78797055a) (w 0x159c21d84410832 0x25f41bf85a30baa 0x3174502437f82e2 0xdfc3e7817102ea)) (q (w 0x11743fb8ab50ee2 0x101619a835286ff 0x252240c45f0901 0x42204ac0990436) (w 0xdfc4e644e5828e 0x4408382e9061e 0x17562be89de8b47 0x11be24d846f1249))))) (q (q (q (q (w 0x7f2361c15516b9 0x74426047718022 0x262438b81188f1b 0x1ee238bc9631172) (w 0xbac4e649258022 0x9443f3494d8022 0x26dc3ff497d8efa 0x277e2ea8108936f)) (q (w 0x1f9c41188e10ef9 0x1c12470c49b1012 0x229c3fc470586d6 0x272c008849b03be) (w 0xaa411c86ad0ace 0x103c2da845f05be 0x20d211cc5b508be 0x211440f883d06e6))) (q (q (w 0x8e42c248459022 0x8e62da86ad020e 0x1fda356c5b51a9d 0x1fe43ff88031dae) (w 0x8e4356843b0832 0x2db461c80110936 0x87467a423985be 0x29ba356c5f305bf)) (q (w 0x229e1c48b53120a 0xd441780f30ed9 0x241606c80d508be 0x26662f0899910d9) (w 0x1a9a4e5cdaf1ded 0x9f46304a55864e 0x2e34727861494df 0x198a55ac24b049e)))) (q (q (q (w 0x3772575c1530062 0xd1426b4af180de 0x864084433d867a 0x1756718864f0baa) (w 0x9da327c46517b9 0x2be624d83050d22 0x19dc34982270d21 0xae40aa88631322)) (q (w 0x2c7e07187989627 0x2cbe3ec84870fad 0x21fa5acc3cf10d9 0x1acc1ab4b6d82aa) (w 0x2f0e28a84a696f3 0x1a7a2eac8b50ba9 0xe146a680190642 0xd5c19e8325071e))) (w 0x10144f6848708ae 0x17bc38186b1066a 0x192c8890daa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(8,1581239),(15,129660024460957366941220875),(19,123160269013145),(35,477901681319213690031805964431),(36,69290918202838283242896288751320490034),(38,104579020079579251822182474),(40,9335178530960946200733),(47,6936786505969716887692),(48,16442949781),(57,98967926177959),(61,118761685704857),(67,103367400738063147178860569),(72,133605495619799),(73,16040910894),(74,972877035583225992),(77,130857387352110),(86,2139948428184489377798),(90,1035949972367810657),(95,1824007880823758854),(96,827016490278295077665666449422),(97,106114684649640),(98,15033442417),(100,15503974439),(127,174243515532930815350438074963846827999279),(128,222104838832168),(135,31131758528153741401669642),(140,111829918476942290041921591),(142,10847144907794660253719),(146,5111768931523127941758064478126176),(149,76171219038350535755800752),(150,8781686107067412504744),(152,6125540257300004097690147737665578),(156,4722875446258225520654),(158,111829881506892948957519927),(161,8265145753304180457519),(165,436884901942657053),(174,6368939076971017257972522568499240),(176,1117024659453255708),(177,215418191484335433024773636102),(187,72845455328593169156866193),(191,130845172359183),(198,129207516225711),(209,8265105217604838694970),(210,106114617548957),(213,34155954825249610090799121),(218,33851841631294956146851856),(233,9298212975316300472413),(236,1080969475564880016),(237,1121502422436651153),(247,1008911879848984609),(248,13355929156955920621615),(249,34456525915544702910005266),(250,12987642820766038949920),(251,4612122917624860639257),(254,137455262449846),(271,76171255940843675956478008),(277,16913465473),(283,16711950422),(284,1139534413333717165),(285,8634112177563386011744),(287,1080995317913796655),(302,106114953125934),(306,869293695874433181),(308,8855446047464928575516),(310,1121523862846480534),(311,9298285049407979536498),(312,74962034901242087692312619),(313,7140032168157253376597763792961568),(315,8265006138415116664865),(317,869297543963803801),(319,1121529912375025817),(338,9335178522162168692904),(358,37478951172067865624117276),(359,8633945489401927565418),(364,138542827675707),(366,103916399558813),(367,1139548159443673269),(375,9335178533709792256157),(376,15571148839),(377,9298023808193999020188),(385,1441187618913386528),(387,279806186981668449480836743208),(395,36271058496239748084465688),(402,38689869460746877939703822),(408,3357699280217485934598),(413,8276050094276458852959615952977930),(414,1630361895557537869),(419,15200626076826045120544),(421,76170370100764090078830625),(424,183623811153990),(425,183623811153934),(426,183623811121166),(427,183623408467982),(439,12322934004626560786446),(441,111829881547431942942285874),(446,316941969865886788397945847837),(447,9335174021313803460781),(453,16912490593),(457,34457669766817254566592539),(458,846853145309220565352855535686),(459,7626800101776549316084055187292256),(465,36271648864106050285371436),(471,1540287703315832914),(472,1540279456911474710),(473,1540279456911376406),(474,1540278906820018198),(475,106115221545105),(478,14497276057),(480,122060219818007),(493,1837521980254421017),(495,75264192533143952200892568),(497,309519165923789298674753200160),(507,12987084341976047943712),(511,133606435176623),(512,1558296054712647754),(513,101167352037529),(514,1504261105521393678),(515,1558296054712582170),(516,1558295504352788506),(517,8855491120847081283680),(521,34714700495735221733825297156590293775344506044445),(533,1837521980522823709),(535,14429634649),(537,8486466127797655748697),(538,34759827421229969580310534),(539,37480131907821365445066780),(545,12987084341976316444704),(547,1121528813466951794),(548,981853444753784864),(549,626473225859240709792364691488),(550,827018908498896212193383628870),(551,563013731606028348),(552,12322888965331752443921),(553,9150422813657874776121),(554,5608458770086332391440),(555,1558304301117038618),(556,9298167937122211668057),(557,9224493565668243497089),(558,15101264087),(560,16711999600),(567,73148646144801838861910042),(569,12987084341976316444752),(570,12987084341976316379168),(571,1020099166546597742856454406176),(572,562985690770702365),(573,255042247670801051667463872529),(576,15101296856),(589,1572993),(590,15772114990),(594,70125962683387496823971911),(603,8929061902373466005673),(604,33853797224871843798065196),(605,36271648864101102147436584),(608,1085494517749383337),(610,8892380108697233653935),(615,9224444023323495317600),(617,63145347830456800377835441619514777626),(623,139104396075114),(624,4722911482202137485337),(626,128105521250476),(632,827000166606372321211361738799),(636,33853944816841031007174696),(637,37480722275694266527842348),(639,563009333223759931),(665,100953940049995807582715918),(666,616567287878240813012624056504),(667,1071951828801929262),(670,130307833077937),(672,1121528813870317737),(673,139103322177693),(682,576496490189815840),(688,604182447244844245856861970483),(693,113643749955256794804297784),(699,7545373322991838050063339166851124),(701,921139219441970303187357696050),(707,106115221397649),(708,138555110105261),(710,5030609577711838081359729759944854),(712,316949224232465717916732882976),(717,15973810278),(720,15101263958),(721,9335065929973400707224),(724,1121523865060548665),(726,9187577554574884929689),(739,106115422879897),(742,63140926257732844179407098236942032968),(746,1139547611231650008),(747,1139548710609158337),(748,1134960438518939680),(752,576514084792107040),(758,17833685210873310782750726),(759,3473536),(765,563013732679901276),(767,62128917250080),(770,139103322112157),(772,11806425149670160719904),(773,36574175444400737622622240),(774,213856219643910),(775,2941243),(776,216055242899462),(777,7626800101776549144912080545464376),(778,213308745809960),(779,9298028306845622304814),(780,222652312666118),(781,224851335921670),(782,224853617901608),(783,3449143),(784,34156139337718097458356256),(785,139104932847730),(786,3547451),(787,15503130736),(788,139103993323693),(789,3350797),(790,3514641),(791,3186967),(793,3186971),(794,1121529913448865973),(795,155582103371782),(796,3318043),(797,75566645218361657575718958),(801,3350817),(802,8892402629996791070865),(803,220455571390504),(804,3539072),(805,61479310120983581885907971940762877992),(806,162181455118376),(807,139104530317527),(808,32038674276311596202786826),(809,6490985162157264901185089604812832),(810,3350823),(811,218258695880776),(813,164378196393990),(814,12618090917005437362198),(817,4722830383870988599310),(818,32342123342433154566053902),(819,3547439),(820,6125867125761287662362824324538382),(821,623996740321928747607938793624),(822,213310893555784),(823,138555109933185),(824,1139547609419415733),(825,3383607),(826,2434173912501107104681488659439663),(827,576487143736950822),(830,3547447),(831,36269877760486248263516184),(832,3350841),(833,139104933011634),(834,32340979549718945017839630),(837,27808651491857247890653210),(838,13208332681418425950255),(839,777502512753720606170252984367),(840,11806479192865622130736),(842,8043645193034236928064),(843,11585037196439035723823),(845,3547457),(846,576491542320398358),(847,3099395317538511470598),(848,3318099),(849,222656742391880),(850,563003285842886688),(851,224306009833544),(852,6774587279018832520536410773061702),(853,136904768463029),(854,1139533316036698293),(855,846816881224440323224990384150),(856,3481935),(857,3514703),(859,1085498367650832557),(860,2332704912893443004169322554933273),(862,344407298161287724538416036308078697906198),(863,563012083009724464),(864,2596433184796295188168745448374294),(865,4722848401019082498074),(866,3514711),(867,200666509836360),(869,16779141229),(870,623994323983066653078063677499),(871,1824024375511933004),(872,126451555590243),(874,3514715),(875,222108463186019),(876,4722848424660730306640),(878,34758831188952601950634006),(881,34156139337732941200875552),(882,563016481593032760),(884,11585118278274758623261),(887,316949223900487379383126261798),(888,16644833409),(889,14899937366),(890,31435871654542306642878486),(891,1932103070188789786),(892,3911169165215450349574),(893,16980517099),(895,3416427),(896,792349332072929274772731658272),(897,3481963),(898,13577380161132188672017),(902,1135039063265108145),(904,37783396497502685851615297),(906,4722875425365424463904),(907,69291141348954978553658156077862543386),(908,267427390608957551485506674717),(909,864793943195000865),(910,1135044560085041371),(911,2353044271366085089298874074783786),(912,7084369463005371957271),(913,1135035763588563019),(914,9298212978622351810635),(918,96718788228419618752167965),(920,9150666047630171045977),(921,1657386792527921249),(922,3449191),(923,108203325485551235583762519),(924,1085498914118189206),(925,12618009843414642122777),(927,9150593984536695742522),(928,563012083009585200),(929,106114617516185),(930,4722830383871055749134),(931,563016481593196636),(932,3440768),(933,1932092074401251350),(934,4722884453457749278807),(935,137455128600798),(938,1080959577744744497),(948,9150449853955188408377),(949,15503646766),(952,137455262507194),(953,1116998272919207993),(963,9150566911255912357917),(966,1085494517749522601),(976,76473782561672416254763189),(983,1396207697464320022),(984,9150639005139001606187),(985,16779165921),(989,133605629599925),(995,34156102444244243623182365),(1000,9150666030035837517881),(1006,76171292757748094084677788),(1016,7505090787060779112545626662371378),(1031,9335056906830354989224),(1033,85768417058849),(1038,3506368),(1040,7464550728467797809687260811755567),(1046,1094475326912929942),(1051,74962255937879908031365152),(1055,138554573062273),(1058,7505090788874315469965556129333298),(1061,12322934004627232448526),(1062,16309280885),(1064,1504264404458881094),(1065,132504104575133),(1066,2941231),(1067,9150621011627119288416),(1068,576496490458251296),(1069,9150666047626010296409),(1070,3449209),(1071,93696215650149293718151206),(1072,105563317805113),(1073,3383424),(1074,576524531696025650),(1075,576493741612089370),(1076,576527280542253112),(1077,8855401009271242760281),(1078,576514084523606048),(1079,1117024663614005338),(1080,3481959),(1081,4722884455657577693222),(1082,544999334170386520),(1083,100615380738099),(1084,136355549921511),(1085,130853628919847),(1086,544997684231667760),(1087,11142297321521979711530),(1088,37480722275684918531293224),(1089,2332742040212997880927001661210630),(1090,11806425149669892284448),(1091,8855419025868775497821),(1092,3506304),(1093,8855301932278463569979),(1094,864787345319927841),(1095,11142315338119512449038),(1096,3408000),(1097,11437526296992653131814),(1098,108203104088588605979025455),(1099,136355750813874),(1100,83569393803297),(1101,4237642543515028428393852329292736487647207468),(1102,102266998014131),(1103,15100723342),(1104,191870416814152),(1105,1121523864993988761),(1106,436884901674221593),(1107,284754017687192385712879280150),(1108,106115288629401),(1109,8855446079355061403737),(1110,14429659278),(1111,1826902),(1112,3514721),(1113,2596388616234354981376979225542673),(1114,1139547611231649965),(1115,105563317608481),(1116,3416379),(1117,8892402627795620364456),(1118,96718677800160054364004384),(1119,1135009371148263485),(1120,3099395317540793450536),(1121,138554573168833),(1122,1139548159443738797),(1123,1071983717189550255),(1124,3481903),(1125,139104999973083),(1126,1445686270402904086),(1127,562985691509030944),(1128,26297162157928486757777430),(1129,3449175),(1130,127005875363982),(1131,1085473625149415596),(1132,16107184253),(1133,16980386011),(1134,74962256289212361784426593),(1135,139101174358189),(1136,931005870987166365753912754266),(1137,560827216195302327306834584947078761816096),(1138,9150593984536427307062),(1139,2596433184796258276661797782233110),(1140,3416445),(1141,9187573042176412975271),(1142,1121530459983323305),(1143,9150593972441799458873),(1144,11437814574651831443511),(1145,106114953126063),(1146,9298140903428007370816),(1147,138555244347506),(1148,8855491099955487432747),(1149,12550627418),(1150,123709622509688),(1151,1794235),(1152,139104194642139),(1153,3416411),(1154,74959857870169621215584289),(1155,9298280537558256320614),(1156,12322934006826255736902),(1157,2596433184796258281169245700333590),(1158,76473745663680669208248497),(1159,12550627356),(1160,132506654728361),(1161,869289297358069913),(1162,103371643899063401802555474),(1163,16644964481),(1164,14497275927),(1165,8486484121853924925523),(1166,1080969470195408960),(1167,1080966171660525626),(1168,118209245290641),(1169,8486340029205837258813),(1170,1581110),(1171,9298212941231439749181),(1172,13208413754460270542886),(1173,122607359090854),(1174,7969822200590723391638),(1175,8855301930079440609313),(1176,74962293218737005958398120),(1177,136355549806721),(1178,111229809129352856005836865),(1179,3481969),(1180,1135030266030686301),(1181,94905289007684416478355482),(1182,1116994424628682904),(1183,9187564045425672847533),(1184,3449203),(1185,1139548160987070632),(1186,76171219038350535755694252),(1187,122060220350617),(1188,8486484158686758821927),(1189,130872972157213357795311663),(1190,9335169500119573962904),(1191,8486367013419199496214),(1192,576527279736946744),(1193,1013427576117592206),(1194,1126002723596443802),(1195,37783396497499936803749944),(1196,9187564043223831052456),(1197,1400645325454360590),(1198,106115355820211),(1199,1918659564040838266886),(1200,32340684347767820887670790),(1201,3416435),(1202,123323420685049545634807840),(1203,11142315338119445266446),(1204,9298239982621621100591),(1205,1071962825931726990),(1206,13651153631026661179442),(1207,9150422813660022513722),(1208,1116998270905163831),(1209,136355549028477),(1210,299607785746815195682787483658),(1211,132503433502889),(1212,9335178537559559864540),(1213,136345952133145),(1214,8043645190834743615543),(1215,136343804387383),(1216,136352327213111),(1217,8781519470582597746830),(1218,130853629141134),(1219,1071983167366619278),(1220,11585073225236054728730),(1221,8634085150470546735193),(1222,123159933321309),(1223,1139548159443697773),(1224,4722848401019082522671),(1225,186372858675272),(1226,1139547609419407541),(1227,869293695874465945),(1228,65892213201737008997400608),(1229,1080943079768596527),(1230,16980467887),(1231,79171347030041),(1232,13577366650333239574576),(1233,7084252354570109820987),(1234,8855301946026721869968),(1235,9150670558927857172688),(1236,500916914189722934589693033385873897816104),(1237,113643639274792352479641625),(1238,8634112159971199967296),(1239,8265006121920630620221),(1240,1121530463741853912),(1241,136903694753961),(1242,576520133112717354),(1243,12766200804547840630810),(1244,1035928531555958934),(1245,4665404862538723675837768451358734),(1246,8043645186437167136801),(1247,12953493680),(1248,17833685210871661313736710),(1249,138555110105277),(1250,136355885326525),(1251,101716906614956),(1252,136905573728361),(1253,6899906538517992513686),(1254,9150454358654328406168),(1255,16711950551),(1256,1139543211775844527),(1257,103371644061172647422779414),(1258,702645114417979425),(1259,12953518253),(1260,1751915099662180358),(1261,9298023790046486437952),(1262,940945658153299779342303985744),(1263,9335174031209408135340),(1264,85768416796697),(1265,16308986039),(1266,127008559784111),(1267,1139543211909849217),(1268,15090940898555117887506),(1269,4722884447410435317786),(1270,576519582350270546),(1271,563003285842837578),(1272,3357685765020355543046),(1273,85772108308513),(1274,72543814282076662012780625),(1275,120409141239986),(1276,1004402780179947574),(1277,58337459959419091928490017),(1278,13356005721448725102666),(1279,1121528813870252208),(1280,27506272503542194532073478),(1281,1139547610761625714),(1282,1139543759182545069),(1283,137455396675765),(1284,1121499123901980838),(1285,1139547611231781084),(1286,12765709902292852490266),(1287,316941969902793790644325449754),(1288,4722884429266077171738),(1289,13577312604388663763017),(1290,14698127502),(1291,1585333595798052896),(1292,4612194984015327617083),(1293,139101174431901),(1294,7708172398800220013494626989596701),(1295,563003285641101341),(1296,9150666050922934370360),(1297,1504258905759424519),(1298,563013732679901244),(1299,183624683593798),(1300,436899747295928345),(1301,9335178535360402374876),(1302,12952477745),(1303,13577312604388260847663),(1304,8043645190835213647905),(1305,8634085138375918829601),(1306,136902151151773),(1307,1121523865060974759),(1308,1094478076094898330),(1309,1126036812349235381),(1310,1121530463808970968),(1311,576522881690370096),(1312,8929305125893824798902),(1313,1117015867790123191),(1314,106390195037559124419862560),(1315,61147003124512628533347499552801423432),(1316,13208918158718316372038),(1317,6862873421734660751393),(1318,1126003273486450845),(1319,12322934004627232448586),(1320,1121528813870252205),(1321,96718234826095207838384153),(1322,1837517581872365639),(1323,1842040971433844776),(1324,562985691509047338),(1325,106114483200145),(1326,137455128527023),(1327,8892402627796626956433),(1328,195164521971718),(1329,544971292731113504),(1330,264944558653512676857186967592),(1331,9187573055923462799541),(1332,1126021967399051291),(1333,72544183090809514660061227),(1334,16980074653),(1335,136902151200949),(1336,9150589446846235230297),(1337,576496490458316832),(1338,1504255606821888014),(1339,12953550905),(1340,12987070831177367224352),(1341,12987070839973862924320),(1342,563012083009781840),(1343,12618009843415447429145),(1344,27506272508045244336586758),(1345,1008928926641864878),(1346,940909693458729988909940834361),(1347,37783101318056363772248104),(1348,139100771729565),(1349,132504104689837),(1350,576519582752784426),(1351,576524531696156754),(1352,13577366650333239771233),(1353,14966702233),(1354,123706736296080),(1355,76473745411448850015985837),(1356,136902151053457),(1357,62128917282904),(1358,37480832969660159670714408),(1359,11437526317883373985814),(1360,1126006022265348250),(1361,132504104698001),(1362,15772483815),(1363,8892402614601480544361),(1364,12619077197077225750535),(1365,1085497818096238760),(1366,1139548160987144370),(1367,4722659249284238802973),(1368,576514084792041504),(1369,137453719216285),(1370,960732746783178471124440047654),(1371,1630361895557636173),(1372,198465338834984),(1373,16309379303),(1374,138555110064257),(1375,139101174456474),(1376,1126032960300433562),(1377,136905506644149),(1378,1585329197751664672),(1379,15973802089),(1380,13651694059682874056754),(1381,7140032177226632102037444595818528),(1382,136902151102633),(1383,13577366650333038387277),(1384,1657393389933232205),(1385,9664061455),(1386,109412398870107955571154991),(1387,7896044216647773003834),(1388,1080983763846643793),(1389,132504104665233),(1390,563016481593065532),(1391,83569393999959),(1392,7895909108658951888924),(1393,106115490029747),(1394,8929260061856581927062),(1395,131956428898385),(1396,136905572950073),(1397,4722830386070548766731),(1398,137454725947614),(1399,12987070831177098764368),(1400,11437373171306787553299),(1401,136902151110809),(1402,1121523865061171353),(1403,11806479192865622130720),(1404,6490925728341436600939762757861424),(1405,9298122867041077305433),(1406,9224462011331243327668),(1407,17531343052985563827470346),(1408,563012083009323025),(1409,13356005721448725102683),(1410,8855139800492855271457),(1411,9298244509318174482601),(1412,9298280542513844240600),(1413,13577348635934461534225),(1414,1085498363892015185),(1415,8892402596457726746766),(1416,1085473625686311080),(1417,316950432936816305724792897583),(1418,1121530462130856089),(1419,76473782584190414391574709),(1420,9335178535360469106861),(1421,856730678146176985348088758364),(1422,14698127510),(1423,8264843959344669401113),(1424,9298280542512233324728),(1425,1139544861915488429),(1426,544997684231733304),(1427,13651153627726985224245),(1428,14020088512500852293692),(1429,1842034374364004401),(1430,13208413748962376736809),(1431,8634112156672665083962),(1432,36272091640008665385730100),(1433,8043428983966091452445),(1434,63140926257734053179022696360545189960),(1435,1751928294405693446),(1436,103916332564659),(1437,96718788444595699669467183),(1438,136905372844263),(1439,136905372786911),(1440,205064556347464),(1441,307041471939948767366368264220),(1442,13208332681419164295238),(1443,13355924648406880313355),(1444,133603280773274),(1445,1121523315305160857),(1446,114852675792886373519155245),(1447,72541305245646266477281368),(1448,74961665921323516306833556),(1449,12618090910408166268950),(1450,12618090910408166268998),(1451,1072111691360620170398830813226),(1452,4722911471756710117408),(1453,9335178534809304047797),(1454,576493741612023834),(1455,12987084341976249245728),(1456,9335178530959201370293),(1457,1121529364297031849),(1458,122058072858766),(1459,1504317181419773966),(1460,792356585258758943291015036960),(1461,13577380161131920498736),(1462,91277847448039477437923375),(1463,37783396502006285545832488),(1464,544988887132012576),(1465,544988887400448032),(1466,1585329197751697440),(1467,133606837936350),(1468,235850210787342),(1469,85772108046369),(1470,9664847919),(1471,981863890114265169),(1472,8781519470032237764750),(1473,114852675792881974466011165),(1474,1933547),(1475,118210050629785),(1476,11806479223652350337056),(1477,101716839465128),(1478,1747432393037717551),(1479,1094507216106143931),(1480,13429788193594314203180),(1481,100954161428872561898864654),(1482,1819489987075645487),(1483,4612231016111619711064),(1484,137451504312474),(1485,9298240005718076661856),(1486,106115422855313),(1487,132502896615566),(1488,8855473083357954695207),(1489,123707608768654),(1490,1126033510123397301),(1491,106114684625049),(1492,106114214731921),(1493,106115490029721),(1494,106115020071065),(1495,8264843959346414444571),(1496,1135043458022514746),(1497,128108541165735),(1498,127005405601961),(1499,8486186877131357364311),(1500,1135043455203942416),(1501,28455182449),(1502,67707852753721205614714937),(1503,15973802023),(1504,9335169526511208620205),(1505,15772475558),(1506,896344759033901351275193958474),(1507,132502762143790),(1508,6125438744705404038538038238920710),(1509,1040432681274695830),(1510,130857387344046),(1511,4612194960923368480800),(1512,8634085135073625366571),(1513,96718788228419618215272465),(1514,8929210526109240049818),(1516,126447528566823),(1517,133605361139894),(1518,139104530317534),(1519,869298643475431581),(1520,96217603424401),(1521,14698602646),(1522,11437499272096421175334),(1523,16779190507),(1525,14698381499),(1526,9335178523264364552346),(1527,16980336797),(1528,76473782561672416254722225),(1529,8486511180284925698087),(1530,11585118260682304167978),(1531,4464621008333423632416),(1533,139101174456498),(1534,508942496047685664),(1535,4722884429816101527578),(1537,122058341326998),(1539,1504264404458881038),(1541,17531121683048928624328710),(1542,14698373298),(1543,819751900950102158),(1544,103372308143959300899020822),(1545,15973834939),(1546,846779546498138266),(1548,9298285049412207452338),(1549,132502963740838),(1550,1035945574924869696),(1551,137451504345269),(1552,132503567720617),(1553,8782736489774992637541603795533838),(1555,75566645218362758362513550),(1556,139103322218524),(1557,833265998434263182),(1558,1134992874514653275),(1559,15772115119),(1560,9150287705671201398812),(1561,9150566928848098377817),(1562,1914087023149891622),(1564,1761463),(1565,8265123232005697019962),(1567,1761334),(1568,869293695404581009),(1569,8781686108717082607791),(1570,4722659247634904252433),(1571,1504261105521393734),(1572,11745222672),(1573,16175128742),(1574,826976288808747869547623153681),(1575,130853024940078),(1576,122060489056410),(1577,130853695004687),(1578,14698602683),(1579,1135026963334570077),(1580,9298172445126194561180),(1581,846779546699473050),(1583,16779010202),(1586,12550791274),(1587,1826922),(1589,129204361674894),(1590,139101174456501),(1591,1071958428220776620),(1592,136902151110825),(1593,76473782561672416254722220),(1594,8892402614601212362925),(1597,8744797145060078903469),(1598,13577348635934797389872),(1599,111225640025577860217970735),(1601,8782600290678451883182326737420302),(1602,576519582283071502),(1603,1896078671618916402),(1604,111225787599529899735916561),(1605,136349643120727),(1608,103915929870504),(1610,1117015863091470423),(1611,16980582643),(1612,576514084792107088),(1614,1117015867252736089),(1616,14899396694),(1618,13208337187767973240879),(1619,544988887400505424),(1620,14429642776),(1622,1837521980254511180),(1623,4722848400468722704410),(1624,12282159128),(1625,8117414163730685657232),(1626,8265006119719191371840),(1627,7505115550093248009750285254524978),(1628,1071984816164249742),(1629,76171514199768713148104873),(1630,136902151209113),(1631,8560298174177856389209),(1632,842273747646120104),(1633,9298212957725321977899),(1634,137454457438383),(1636,76473782309401008938876976),(1637,1080963972637270070),(1638,129205167079578),(1639,12282159190),(1640,14020088508102268911676),(1641,16040779926),(1642,16846086294),(1643,16175194158),(1644,16712081639),(1646,132504104607790),(1647,824258249557745814),(1648,1080987620527014032),(1649,11438053309408520585238),(1650,134702859387048),(1651,13208386729564038815782),(1652,15533198964176602939414),(1653,1134986279256858705),(1654,702640713217220636),(1657,12765664862997775466522),(1660,4908922549543368172693783256186894),(1661,59822521210098784730594229708680224808),(1662,1135033558256771143),(1663,16174669969),(1665,2744448),(1667,1558330689396105290),(1668,1504258906229702670),(1669,1761430),(1670,7084252339176946802713),(1671,9150666055327893749926),(1672,15503581350),(1673,15100756118),(1674,9298276032309361516649),(1675,132506252443793),(1676,9224462011331243352246),(1677,1826912),(1678,9150598492536249647256),(1679,8855274888140710928435),(1680,16106922065),(1682,139103993389278),(1683,16309403867),(1684,122058072866969),(1685,224307956056145),(1686,12765561280205473407005),(1687,1657386792259166225),(1688,563003285104230429),(1689,122057535963281),(1690,12765664862996902658067),(1691,15503646895),(1692,292766414593564689),(1693,9298285045013825806508),(1694,309519165997612324659009060904),(1695,576517383058546710),(1696,1499222),(1697,846818694760842776950768074774),(1698,1062225701984066208323351543830),(1699,4612194960923368357905),(1700,6936809416135599331503817682403334),(1701,12349448321),(1702,1630361895557619754),(1704,15772475611),(1707,106115557187752),(1710,15680196387296646717487),(1711,8781686107067412447278),(1712,15680200893645053157423),(1713,11142342363015744405542),(1714,7140022254965532536647327966248992),(1715,869297544769167533),(1718,18438258805648117498970122),(1720,1053911039865126929),(1721,1121502422705234089),(1724,14899929111),(1726,16779141166),(1727,1004388487199989853),(1729,1139544861982556347),(1731,123151275712537),(1734,136905506594994),(1735,626473226745220408669849903276),(1741,8523238036351483216022),(1742,127008559784105),(1745,127006546452649),(1746,100953940049925980071526414),(1747,11437499272096421175318),(1748,1139513522210095258),(1749,576510785049116686),(1751,824254950418882710),(1752,136904701305001),(1754,1139543212782157992),(1755,139104396099819),(1756,139101174472872),(1757,16376553707),(1758,1139547611231748280),(1759,1008926170479853643),(1760,136905372475561),(1761,128655343083563),(1763,1121502422503948460),(1764,136902151184556),(1765,139104932995265),(1766,1139544861982597307),(1767,130853696299047),(1770,85771571437601),(1771,136353803935833),(1776,123706803404945),(1777,76170591758954743282745492),(1778,136901546647641),(1780,8634112112688173015079),(1783,106115489980561),(1785,106115489964177),(1789,15100756110),(1791,297140974715081595626671513649),(1793,1837537373954220104),(1794,6863017558368784269427),(1795,37783396502000237560561704),(1796,36271648864101102483046444),(1798,1842038771873669164),(1800,63145794043468081231188187460934246448),(1802,122057535996049),(1803,1914089222441812010),(1805,1121530463808970936),(1806,1121530462734844057),(1807,132503232192687),(1813,132502963740711),(1814,10335928343),(1816,1139547611231649980),(1817,66497856887841767810113680),(1818,76473561115165242275889329),(1820,13872496542763753201720),(1822,96718677764131257345048623),(1824,136189122091238943172161781766),(1825,2176963526717933445159),(1827,1121502422705209512),(1828,10335993871),(1833,1121530462734917785),(1834,139103120883931),(1835,136901614297260),(1838,7627107077052457967525339045756980),(1839,13429788193594314154028),(1840,1010270902270517682980094640178),(1841,7261399777570449922909246547361830),(1845,13355929156955450859567),(1848,76170370280882236046180384),(1850,9298276025712023183453),(1852,130853696028718),(1853,119855156830301),(1854,136345952133207),(1855,1040437629479772335),(1856,122608097312922),(1857,106394622792077815088644128),(1861,1071953479478657070),(1862,8228090128972100378778),(1863,133605629583541),(1865,130853696225326),(1866,13208332681419566800943),(1869,1121528813870096557),(1870,1925343),(1872,122607761178678),(1874,131951059804241),(1875,1121524415823511724),(1877,1004408832326475930),(1880,132504104591526),(1884,9187577550176100221080),(1885,1071952930192629902),(1886,1071983717122425000),(1887,8781474434036165386382),(1897,9187564045974891733137),(1903,16376553695),(1905,9298140877039728304144),(1907,9298239962829606625341),(1911,14429134871),(1920,139104396075231),(1923,1121528813870317752),(1928,134702188298408),(1930,113643491624268673533354039),(1935,297140974715045566830726447156),(1939,127008559800489),(1942,4612203985716957077578),(1944,1826906),(1949,15503974566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38344a883ab0465 0x21c424b848d0dda 0xe16324867d0bde 0x2d7224bc2d11749) (w 0x329a5d2c8671c86 0x16bc47a4bd7883e 0x3bc43648f58b72 0x8ec5e24be986d2)) (q (w 0x22425e2c82b1052 0xdcc3b340498092 0x21b46a24bf98eca 0x2f3c4184c019112) (w 0xec2602c7d51056 0x17f41674c098d8a 0x13fa167c49b0c06 0x305e4678ab10a4a))) (q (q (w 0x2dc24d2c1051349 0x24a22c8c1a90b22 0x2a7c08989510756 0x192433e84ab04aa) (w 0x16dc0fe41138c02 0x2744a34a9f9006 0x1d9c0d987ec984b 0x267e4cf8ca8986f)) (q (w 0x1f8a61ec3e70909 0x201c40087ff07c6 0x2ede5db882687c7 0xee262ec9c90931) (w 0x2a2c2724c6188ca 0x15da272c311137e 0x2cac2a785778e56 0x13ac5fa84d914b2)))) (q (q (q (w 0x19243128bbb0e06 0x15da631c2b9144a 0x3c7c29645779656 0x136452c8c630a9e) (w 0x2eec381893717ea 0x28941d086490c4a 0x13ac27f83430572 0x153c1968a648a9f)) (q (w 0x1d04296824f0686 0x1a6c5dd89370d22 0xae451283a10c92 0xd421a1c4eb09fe) (w 0xeca2a7c6b309aa 0xe4430c83550006 0x156c4fe83fb00b6 0x1a9c194832f0a9e))) (q (q (w 0x1c0c44486c50d66 0x25cc44889631776 0xae451283a10a3a 0x1f7c0ac84eb09fe) (w 0x121c25d41598d76 0x14a40ac8313156e 0x2cac27f8bbb0e06 0x14744b984eb0aee)) (q (w 0x6c40d681010fbe 0x5646958a7c82b3 0x2cac2bb81eb1312 0x1924312834318c6) (w 0x28941d0851d12e6 0x210427584ff0572 0x27448241598fbe 0x2bdc118886700c6))))) (q (q (q (q (w 0x2fd412581e10f62 0x189433e869b02b2 0xae428e89730c92 0xe044f641598fbe) (w 0xac453b43818846 0x390c5d2869d0723 0x19243338185030e 0x9245d2823287f7)) (q (w 0x66c18783110562 0xfee324867d07f6 0x21b420d83610d4d 0x22c45af83db0bc2) (w 0x97c2aa43db9112 0xf84459425f8342 0x112211c0f104c6 0x3114444808b0c5a))) (q (q (w 0xda40d380f117d2 0xf3c1d94045805e 0xd14440408b863a 0x153e12b82328977) (w 0x18b61ac802906a5 0x90a09fc13f0325 0x8e450246bb84f2 0x1ec603b8bca8473)) (q (w 0x29ca440c1030259 0x2cac52b8a250416 0x295c1298a729167 0x25ce1ac89fe920b) (w 0x299613183d70895 0x2b1253bc0110fc5 0xe1c2ad4ba587a2 0x1c2c306865703ce)))) (q (q (q (w 0x148c27e8a9d0e12 0x5c003816b026a 0x339c0c486770652 0x17bc43886490cce) (w 0x2a341a0889112c6 0x340c62341e7890e 0xe1e0d987508683 0x13f615c8a8515ed)) (q (w 0x263a384c4871605 0x13a473542e185c2 0x2ffc1fe88648e17 0x263e2b481eb15ba) (w 0x2a1633e8e2b17c9 0x318e1e283df1929 0xf34238833106a1 0x1acc18e8d3f076a))) (q (q (w 0x1002198c8890d8a 0xbec33b4c6993e2 0x1c2c2f24c7796ba 0x1a2c36982b10e06) (w 0x1a2e0aa833508ae 0x1b4e20d841d0cd9 0x107620e835b08e5 0xa62385cc971005)) (q (w 0x31e60f58be502fa 0x181c3c48dcb0f09 0x29a45084c818c06 0xc444df8c6e94d3) (w 0x17f4640878a98df 0x125e24b81089903 0x125a646c2d7061d 0x16d464681bd036e)))))) (q (q (q (q (q (w 0xb5c2da8d8e892f 0x6f40848a07038a 0x346418541bd8b6a 0xb5c2da8011037a) (w 0x4424b8a05092e 0x1f1430387be837b 0x281e640877e892f 0x1ff2640c0111409)) (q (w 0x201409484a310fa 0x21a2251c3591002 0xf1440088050c02 0x360c2b384a3090a) (w 0x66c54b81750996 0xc341878a8b0492 0x6f416b801108be 0x2dc22241bd8206))) (q (q (w 0x16d453688c51692 0x2de0de8c8105ae 0xb5c0088c9715f9 0xaa416b8ae30b6a) (w 0x20aa0dec2d70b6a 0x209c3df87630356 0x2732222cae70f5a 0x1f12251c30d183e)) (q (w 0xfda54bc78500da 0xf5c41146038c06 0xecc1da83890efa 0x440de84a287af) (w 0xc320dec2d70b6a 0x6f416b80b71152 0x23e43038bd0816f 0x6f63d482711b96)))) (q (q (q (w 0x330a138c607059d 0x126c0de87d50bfa 0x6f63ff815502f6 0xb3e008807f1529) (w 0x370a22ec3e908b9 0x8aa251c49b016e 0x201a454c4a307ce 0x19cc31848d991b2)) (q (w 0xc3413e822a8ce7 0x19e25e8c49b05a2 0x121c33cc2331aba 0x336403687fd022e) (w 0x4422387790f72 0x8ac46c83ed0936 0x22a43fb87ff0492 0x11ec3fe4c818946))) (q (q (w 0x1ee43bc875d19b2 0xf141f688d915b6 0x128c00888a90fee 0x126c64083110336) (w 0x11ec46b8abc88f7 0x2f4464083111a96 0x8aa23dc4a30936 0x1b433c48a99b82)) (q (w 0x1ff43bc8487022e 0x4412482850f72 0x2c8424d46798936 0x3364223854b0cf2) (w 0x11ec25187ff0456 0x128c46c847b0b42 0x11ee3ff81550f9e 0x2a2c6e08a6f0211))))) (q (q (q (q (w 0x307c4e344a38936 0x16d416b830d061e 0x126c54584a30cde 0xc3c4868afc8b43) (w 0x24cc2da82d7162e 0x11ec0de85a1107e 0x1bca0dec49b0022 0x16ec401447b87ce)) (q (w 0x1f1430087c88b43 0x20ea2ddc49b0022 0x200a33cc8270bfa 0x249424d46f3971e) (w 0x24966ab849a91af 0x20a24e3ca070935 0x215444a427184e2 0x17f43e5485590fe))) (q (q (w 0x281e24d80110f7e 0xc324e4c9c910a9 0x126c0e881cb1716 0x1f2c2fc87c894df) (w 0x1f26008889c8bf3 0x126a44eca6f11b1 0x126c18687c9016e 0xc3c24d47c9913a)) (q (w 0x2ce23e4c7c9113b 0x126c0088a6f85ae 0x4453788d89517 0x7fa55ec7c90936) (w 0x4422381ff8a96 0x2af43e482130936 0x442fc4abd8456 0x29bc55e45f98936)))) (q (q (q (w 0x2af63e4849b0022 0x17f63ea85fd0fc1 0x126c0088a6f107d 0x126c5838958907f) (w 0x4459c49598cde 0x2a2c33784a30936 0x128e3e48abd107e 0x32ec2f8856516c5)) (q (w 0x126c33784a303a2 0x21fc5168be48f93 0x1a2434388c90c3e 0x45c24d81eb0532) (w 0x1b445780dc907f 0x624119802900c6 0x1a2434388c90c3e 0x3b7c2ce812a8d0f))) (q (q (w 0x256c119459d8bea 0x36406d80630052 0x1a1c14e809d0b3a 0x45c33783110492) (w 0x17f441f8803138e 0x126c15887c9124a 0x158a2cec1bd140e 0x5c408486878442)) (q (w 0x6f441f88030b3a 0x17f41588a070946 0x200a2cec7c9124a 0x352c41f81090d0e) (w 0x24942fe859d050a 0x19bc25181bd0f92 0x1676158849b140e 0x19e425f86ab12b1))))))) (q (q (q (q (q (q (w 0x1c922cec66f0b3a 0x159c38f85fd13ee 0x121c26e84a30b4a 0x1bfc13886351006) (w 0x336433c887f0cbe 0x19bc13e830b0336 0x6f4503849b0b3a 0x21546c6880289bb)) (q (w 0x336433c84dd0952 0x6f413e830b0336 0x281c33782710946 0x2c42138c59d0936) (w 0x9c42ce849b0f92 0x13762f88c1884e3 0x5e441f89311006 0x26fc2fc81091762))) (q (q (w 0x126c5d3831115e6 0x123c15884a3037a 0x200c26e89448b3b 0xa3449e883f028e) (w 0x6f424d80110bf2 0x20fc3dc44dd8946 0x6f400884dd088e 0x86424d82b104e2)) (q (w 0x126c188859d0f9e 0xb441698dc689bb 0x137624d84dd0622 0x187c11980631529) (w 0x45c01781890cc2 0x92426e85f91772 0x6f40bd849b0622 0x33643fe44dd84e2)))) (q (q (q (w 0x137611584dd0b3b 0x13222fcc9bf0935 0x19142a4851115e6 0x126c084817902ee) (w 0x9c426e85f906f2 0x5dc454849a82ef 0x45c3dc4177913a 0x137624d80110b3a)) (q (w 0x1fe222dc5c108b5 0x1f3a22dc45b1a9a 0x111c18682b1107e 0x116c084849b04fa) (w 0x197c37f8447090e 0x235c3ff87fd0306 0x72c0e88cd909ba 0x126c0bb82710336))) (q (q (w 0x15944014177837a 0x5de0bb822a84e3 0x7ac673860f0531 0x126c4f38176888f) (w 0xdc05c8dfa88b7 0x110405b889d03aa 0x5ec24d85e90876 0x2ab408444dd8b5e)) (q (w 0x137428285af0946 0x5da26ec17708b6 0x87418545059b6a 0xc2e0bb849b0bce) (w 0x2fec3e780a70d15 0x126c3ff87f90f26 0x17742a4c1770946 0x106421d84410b3b))))) (q (q (q (q (w 0xc2e22d81770616 0x17c42eb8ebd0991 0x5ec00885050616 0xc2e0bb849b1b96) (w 0x181424184190b39 0x14ec2eb853d08be 0x126c0bb845b0616 0xc2c29d85d71196)) (q (w 0xc2e22d81770936 0x14162f28b610b09 0x14fc187453b8936 0x126c6e5853b0bae) (w 0x14ee18584dd02ee 0x126c0bb8dcb0a09 0x4475e89a68a0b 0x5ec28285f11b96))) (q (q (w 0x5dc29d84dd0936 0x126c0bb8db90616 0x27142ed85488617 0x116c6e584190876) (w 0x137624d817705d6 0x1f3c3c983350e31 0x178c27487ff0ff2 0x5dc17582d70562)) (q (w 0x25e2282c4dd0936 0x126c6e5801103fa 0x5dc16b85050bbe 0xc42282c4dd0936) (w 0x74428285d7028e 0x51e24d81770616 0x51a282cbdd1005 0x116c22f84dd1caa)))) (q (q (q (w 0xc2c0e8889d02ee 0x1a0c40141478936 0x1f6c30387d482ef 0x18c0368ca08617) (w 0x1e7c303879888b7 0x28c15e895e89bb 0x9241048a1b09ba 0x8d4118810d022a)) (q (w 0x51c24b86610c3e 0xa6414f849b0022 0x6f40c2865f1172 0x2742fa80d8857b) (w 0x156402d82bd00c6 0x200c18581eb053e 0x444998497121a 0x17c40a38bf10ace))) (q (q (w 0x61432f89631172 0x22745fd81bd0336 0x200a0c2c49b0946 0x51c48b429f921a) (w 0x167c1bf8108857b 0xc340a0821d057a 0x126c44e8bf1030a 0x51c46c85f1028e)) (q (w 0x125e4e08298830b 0x236226ec55304e1 0x314400453b828e 0xbc61788188818b) (w 0x200c14c81eb11ad 0xbc432f88b90f9e 0xac425181bd0d06 0x126c0c2853b05ae)))))) (q (q (q (q (q (w 0xbc60a3817b0a36 0xbc47538147047d 0x61429d82e505d2 0x232c43741858936) (w 0x245a11fc933014e 0x254a0c2c147030a 0x444d983ed07ce 0xaf424d81850052)) (q (w 0x4241728b16830b 0x51c24d818511b2 0x2fc20c2c2bd0be2 0xba42d1830f0b3e) (w 0x275c46c849b050a 0xaf42f881470936 0x6160a380c5030a 0x1c7c12485671391))) (q (q (w 0x1bfc26c851f0cea 0x21fc24388550cbe 0x181c41a42bd8b16 0x4409442f1904e) (w 0x130c253817b0936 0xaf41788185093e 0x126c2518bfb0616 0x6f40cd890d1006)) (q (w 0xf9c1674129828e 0x5ec24d81d706fe 0xa0c47642cf828e 0x75a167c49b059e) (w 0xc340a0859f06fe 0x4a424d8cbd059e 0x391a094c17b028e 0x126c09481c9039e)))) (q (q (q (w 0x11ec3fb4129913a 0x1ee409487fe83af 0x111a094c49b0022 0x1ff408b82bd0a4e) (w 0x6f440087ff0f9e 0x4a416b82b1028e 0x445e688d70936 0x5dc0c2817b0936)) (q (w 0x16043d041298946 0x4a448b41778b5e 0x16cc4374129828e 0x23620c2c23f014e) (w 0x2342094c1470252 0x51e036831d0712 0x7ac08b87f903ae 0x236440187fd1196))) (q (q (w 0x2f9c2b285f50a2a 0x4a43e7895d09ce 0x6f624d80110f72 0x6f45f380b711b1) (w 0x1fda0dec1290936 0x7ac08b89cf028e 0x1f3c3fc88030ffa 0x16fc2de85b7179a)) (q (w 0x1ee43bc81bd0be2 0x4a40bd849b0022 0x6f63008784828f 0x8ac30084df1001) (w 0x1c5a0ebc4cd100a 0x6f43c4423f8832 0x61412486dc837b 0x6162dd849b0622))))) (q (q (q (q (w 0x51e094814703ad 0x3392094c1d70251 0x32f41f68e531366 0x51c09482851a96) (w 0xe2c3fd41298936 0x314094849b1b96 0x4a609486f10252 0x1ea444e81c5122d)) (q (w 0x3120a3c49b0252 0x16cc3fc40c59b96 0x1ea446f849a83af 0x1ea46b98e470252) (w 0x51e24d81470252 0x97215ec99d0f51 0x126c0a382e50252 0x126c6dc814684bb))) (q (q (w 0xb3c12e8c70859f 0xb5c3b842e58936 0xbc62d7849b028e 0x5840de845b0309) (w 0xbac15883111842 0xb3c5d3845f028e 0x126c09487a905ca 0x586178880304ba)) (q (w 0x126c0b080c50de2 0x1f3c24d80110f72 0x31624d814705ae 0x4ae18784e50255) (w 0x23620a3c0c50455 0x126c09487a9038a 0x31446c4161818a 0x372474d812c818b)))) (q (q (q (w 0x44188830f1b82 0x144c0b081470936 0x31609487a9018a 0x208a094c36b0355) (w 0x51e0628841190a 0xc8432b8b450681 0x2a340ad8c0b0cb2 0x3143a48735066a)) (q (w 0x2944533810882b7 0x14c417e895082c3 0x218c38984b506c6 0x2a1c7084185818a) (w 0x31417f825b04c2 0x4220d5c6a71656 0x6f66d7882d1d76 0x27ea115c8f30b8d))) (q (q (w 0x2d2408482d50506 0x1b54506809d1d56 0x349c3be8889066a 0x7e42fa87830f16) (w 0x9760628467004e 0x2e745a78dc10211 0x7e44ea87a51afe 0xb545a44283818a)) (q (w 0x119c01382830162 0x39423287f707a2 0x1b43bc425d84ba 0x1fac66c892e8507) (w 0x107c3908d3f1536 0x1de407883d10fea 0x9c12e8d271462 0x119c23287f70bea)))))))) (q (q (q (q (q (q (q (w 0x4220fdc0c503f6 0x17d4479896b18e2 0x3124077877884bb 0x1f8a12ec8b704ba) (w 0x97411582cf81e6 0x204c3f142e583f2 0x3b4c2fd880085e3 0x201c2858567083e)) (q (w 0x15743fc87ff0212 0x17d469381f90be6 0x223438d8c270eba 0x8ac2fa85f305ca) (w 0x15940fc81fb04ba 0x2b9c64c41fb8be6 0x26cc54c83c50696 0x8ae06284671b82))) (q (q (w 0x2bec4358a190ef9 0x1b6c23983d11316 0x292c1a58ae710c6 0x8ac0848a5b10a6) (w 0x349c23287f7146a 0x7ec23380270bea 0x21342e8425d818a 0x1b5458d80c50562)) (q (w 0x7ec43188890e7a 0x37cc06284671272 0xb964ea85f51a4e 0x1ffc23889dd15f5) (w 0x1f745518b4f160a 0x218c389873d05ca 0x349c12e89d51272 0x9c0fd84650bea)))) (q (q (q (w 0x253a12ec0c508ce 0x2864390892f19b2 0x1f9c3fa8143083e 0x9dc69380f107a2) (w 0x9c12e8a330ef2 0x11943fb85f50f52 0x280212ec1fb08ce 0x2aa422b83610156)) (q (w 0x1acc36a8473083a 0x1d2444486db11a6 0x107c4f6833510c6 0x3c41e887e70fea) (w 0x28cc3bc82771a4e 0x119c23287f70bea 0x8ac084430b818a 0x17d46938a35034a))) (q (q (w 0xb943ee8dee8457 0xc2c12e822b13aa 0xd40de422b83f6 0x8ac12e85f500ee) (w 0x1f8c079875c837b 0x2bca0dec011037a 0x1afc3ed422b8386 0x7f212ec7e10fb2)) (q (w 0x6f62f981fb037a 0x7ee0df81b90211 0x2cea172c5f5118d 0x314444430b818a) (w 0xe2e0628a3e86ff 0xc444d98c910619 0x116e4e1830c888f 0x1ffa238cabb1005))))) (q (q (q (q (w 0x7ec0ca447b9826 0x7ac125815c8937 0x38b434e41338266 0x31450881eb013a) (w 0x200c2d781fc82bb 0x137e5fd87ce8947 0x802272c1c915a5 0x16e440142018a96)) (q (w 0x7e60fc88028a17 0x200a28dc57f1005 0x1574401451f8abe 0x14ee2b188028a4f) (w 0x161229ec5b71005 0x314182453f8a96 0xbfe06282fe860b 0x110a1fbc0c507ed))) (q (q (w 0x16bc4014443818a 0x154e2be88028a93 0x16622acc0c50b2d 0x3142c9455d818a) (w 0x158e06285948abf 0x14aa297c0c50a5d 0x3142e9452b818a 0x14b6062852c8acb)) (q (w 0x11d22bec0c50b9d 0x3142394475818a 0x15fe06285d088e7 0xc022c0c54b0b85) (w 0x3142984301818a 0x161647588028a63 0x17822b5c0c50ad5 0x278c4014593818a)))) (q (q (q (w 0x165e062869c8b2b 0x200a2ccca0b1005 0x314507459d9476 0x168e06288628b3f) (w 0x19222d7c0c510d1 0x3143a445b7818a 0x16ee06288908b73 0x27b22e1c0c50bdd)) (q (w 0x31450e45c7818a 0x17460628b348b9f 0x200a2e9c0c50e99 0x152c57245d797b6) (w 0x1776062886c8bb7 0x200a2efc54b1611 0x152c5ea45e19586 0x17be0628bd28bc7))) (q (q (w 0x2a3a2fcc0c510e5 0x31407f45fb818a 0x17f60628aae81ff 0x2ac2300cd271005) (w 0x36f44014607818a 0x7f60fe88028c1f 0x219a324c54b19f1 0x3146d54659818a)) (q (w 0x134e06284d28cbf 0x2162330c0c51321 0x38c4401466f818a 0x19e60628e5c8ceb) (w 0x1d1233bc0c50ced 0x3142e64683818a 0x1a1e0628b5c8b9b 0x184a344c0c50d81)))))) (q (q (q (q (q (w 0x3143774613818a 0x1a763dd88028d17 0x87a360c0c517fd 0x314209421f8a96) (w 0x1b765bb88028827 0x200a377cdbb1005 0x31451043ff87fe 0xdf6062837c8de3)) (q (w 0x32da38bc0c51595 0x3144a847198a96 0x1c960628b828e3f 0x12da3a2c0c5169d) (w 0x31462244b78a96 0x1d3606288dc8e93 0x242a3b8c8971005 0x2444014789818a))) (q (q (w 0x198e06286628123 0x200a3d0c0c516d1 0x3145af47bb9692 0x1f7606289ea8f93) (w 0x3462409c0c51351 0x152c57e483f8a96 0x15560628554909b 0x320a42ac0c51845)) (q (w 0x3143344859818a 0x14d62a585348cd3 0x2842431ce8f1005 0x3143964867818a) (w 0x21a606288e68e5b 0x34fa436c0c51ac9 0x18d4401486f818a 0x21ce0628a8c8c6b)))) (q (q (q (w 0x26d2444ca391005 0x31436c4891818a 0x225e0628a448db3 0x9ca44ec54b1481) (w 0x152c3f84273818a 0x22a62a58ac08fe3 0x49606281251005 0x4e2432c0c510c9)) (q (w 0x3145a64139818a 0x232e2a58a04918f 0x200a422c54b1089 0x3144cc48b5916a) (w 0x11be2a5846e91a3 0x200a41bc0c5106d 0x2d6c40148d793be 0x23760628a7291b3))) (q (q (w 0x32ba382c0c50e09 0x31427048e7818a 0x23ae062896489c3 0x2daa476c9431005) (w 0x314329490b818a 0x24360628aea8ca7 0x97a327c64f1005 0x314361425f818a)) (q (w 0x108e06284228d87 0xc9238ac0c50e29 0x31460b4325818a 0x1160628044922f) (w 0x200a1a1c0c50685 0x3142c848f591ea 0x152c06280488b23 0xf6e06283da8093))))) (q (q (q (q (w 0xfea2eac5d51005 0x31458943fb818a 0x24ce0628be8924b 0xe022bbc0c50aed) (w 0x152c6004381818a 0x3141c24943818a 0x8e62a58238870b 0x24122a5c0c51165)) (q (w 0x3145ac48b3818a 0x79e06281e6920b 0x38421a0c0c50681 0x31427e494f818a) (w 0x2546062898e89fb 0x31da198c0c50661 0x31420e4953818a 0x3160628a68883b))) (q (q (w 0x200a0bbc1771005 0x9fc401416182c2 0x20b6416880284ff 0x1f6a0dec1bd1005) (w 0x30143f448039116 0x8064ca82009117 0x3740148dc30311 0x256e42b8d2e92b3)) (q (w 0xc744b2cc350b85 0x4924bcc4651016 0x22e43ea80bb0b9e 0x20642dd88e91206) (w 0x187c2dc41259062 0x1e1e3c3882e8b9f 0x4aa4c7c4871a99 0x30bc095c513038a)))) (q (q (q (w 0x168447b4991957e 0x26666df8bc4932b 0x24ca2f1c0110bc5 0x1d743fd8ca907c2) (w 0x119406c8e15100a 0x101460687f8934f 0x165c1b586b303be 0x1d743ff880106fe)) (q (w 0x18c65487b904ae 0x38546898029100a 0x4423289a71bf6 0x1e4a4d3c991185e) (w 0x1eee3dd82d51a62 0x1fe44d4c41f0c0d 0x267c57387bb0bc6 0x36470a88070ff6))) (q (q (w 0x2afc4d389cf08ca 0x1bdc1bf45e39322 0x4442646f7884e 0x201c63682d70b6a) (w 0x23ec487809d0dee 0x1eee2f18c2f0ffe 0x16840bb85e111ed 0xa8461583088bc3)) (q (w 0x23cc1e18271019a 0x168452e85e10022 0x30bc2f187bb08ca 0x119406683c28613) (w 0x3346628986819b 0x38c46e40cd88ca 0x3346698ca904a2 0x243c3f182a90562))))))) (q (q (q (q (q (q (w 0x17861848c390f72 0x18c65482510b2d 0x77c0668cd30bc7 0x30e43dc87e30bc2) (w 0x1bdc40340cd8612 0x30bc3ff80cd0b6a 0x33604e890f11f6 0x1fec6fd862d0905)) (q (w 0xcd422b8a0d0832 0x18c1e2808e8bc3 0xc1466a8041090a 0x29d407683590ff6) (w 0x11940148c4906a6 0x2e1c3bc83090fc6 0x2e1c3bc825101b6 0xc243f180cd08ca))) (q (q (w 0x93c088822e8083 0x15444398aff1816 0x15fc27985710a9a 0x29405085650b8e) (w 0x1043c982cb084e 0x5ec2da88070bc2 0x1f8c066829108ca 0x168c39e86310d26)) (q (w 0x187c1bf86d50d66 0x10619a83090b72 0x22a2047c7af094d 0x10611280cd0082) (w 0x1043fc85c11151 0xf0a020c225019a 0xabc23281df0bc6 0x1f8c06680410b42)))) (q (q (q (w 0x2372020cc650612 0x29d441840a584a2 0x30fa066c7230ede 0x134c14e40418082) (w 0x44605384270582 0xa4603c82510ef1 0x1f3c14ec1eb0b2d 0xa4602080630522)) (q (w 0xc262e184871c2d 0x134e40c83cf1045 0x350a2a6c2b90af9 0x327436288b10e2e) (w 0x1f642fc87d68ae3 0x236339808c8afb 0xe8e29783a30a59 0x398209fc145027d))) (q (q (w 0x22543da45c19656 0x1f022f0c7d90fae 0x22643fd45e38ba6 0x1eda318c7e30c5b) (w 0x30ec2c94673912a 0x1c9c2bd47238faa 0x1fac33987ec8f77 0x1f6c2ff87d48ce7)) (q (w 0x1f0c48487c4909b 0x24260f588e69133 0x16e24c8c0a70fb9 0x269e5a9899f91a6) (w 0x14640df8035032d 0xd44c149b58246 0x17d40138ba90386 0x270e0ef851e9307))))) (q (q (q (q (w 0x33124e2c43d0121 0x23343d049c788be 0x233604e86c08f43 0x1d724e4c4190b8d) (w 0xf0a4ebcc2901ce 0x1f8a4efc46500f2 0x164c3fd49e396f6 0x27ae1c485c693cf)) (q (w 0x1c8a2cfc3890b3d 0x4020d1c7df0346 0x1e1c3d14723817e 0x1ffa3c3c607120a) (w 0x33ec2bd49ed8b62 0x191c30e87270dfa 0x398a4fbc24b049e 0xadc36049fb8342))) (q (q (w 0x281e4778700940b 0x34d2505cbaf1031 0x47411740a18142 0xf3c592411d8462) (w 0x269c0f587d2941f 0x92450d4a118b2e 0x369c1e887d49433 0x16dc33e8a191422)) (q (w 0x4405b87b900da 0x110421f87f70ef2 0x1abc0788d429433 0x110450c86308d5f) (w 0x7ac6bc85969433 0x9242328a6d0f9e 0x286400887b91436 0x287607887fa9433)))) (q (q (q (w 0x28662208a190c61 0x1fa2510c0f1163d 0x28863bc8a211a1a 0x229a516ca1913c5) (w 0x29c03686b90112 0x23f412b85968d73 0x229e1e183b900c6 0x1fdc05b86b90f9d)) (q (w 0x1ae600887b90832 0x229c0ef81eb09bd 0x1e4c3bc86b908be 0x28b400887b91432) (w 0x278226fc43b0ff2 0x1de426f87fb1432 0x1dfc070879889bf 0x1e6a35cc9d50ec6))) (q (q (w 0x229e41387eb01d6 0x286622f80270ef1 0x25a516c1a90fc5 0x159c4e1406180c2) (w 0x27462480d49467 0x2d54031834919e6 0x1fdc1b487f9134e 0x240c2dc88d3078a)) (q (w 0x219a1a4c4630b76 0xd242ee4a398156 0x8540ff4349878a 0x1fea063c2ab018e) (w 0x33c6f14215911a 0x1743388221012e 0x126c2d3845f08c6 0x117c01385f5006a)))))) (q (q (q (q (q (w 0x1dc49686ba80bb 0xd42fa849a812f 0x1e7a24dc45f004e 0x97448586cd0296) (w 0x1e620a5c5a30e26 0x66c0a58125824a 0x2ecc78381951a76 0xd422f85f50be6)) (q (w 0x52e23185ab0952 0x52c58784a70bbd 0x85c33882210556 0x33c24d81070a36) (w 0x17cc2d3809700c2 0x260c01380350bea 0x1bdc3ff406188be 0x181c4fa8592812f))) (q (q (w 0x1fe44f587fe8297 0x117c49c82ab9d3a 0x126e23184650fee 0x19c65d681a5132d) (w 0x171c3ff46cd804e 0x118c3fc8389083e 0x269a446c4650fee 0x20943c58afb00da)) (q (w 0x118c68d888d0f96 0x1b3423280110fee 0x126e74e849b08be 0x208c446c2570dc9) (w 0x242e03689a7104a 0x1de2496c9a70ff1 0x26424c1ca1b050a 0x1e4c3fc87cf131a)))) (q (q (q (w 0x2dc22f89831323 0x11943fb84630936 0x253413280269307 0x106426f844284cb) (w 0x2eb4356877f193a 0x286c187814104ca 0x1b6c4c1899105d6 0x1fdc231845f0b46)) (q (w 0x996232849b016e 0x26424c1c8df0f51 0x118c05b845f1436 0x28424cbc4650fee) (w 0x369a4fac7b900da 0x28ee3df87d500da 0x92451d83d113e9 0x126c05b845f132e))) (q (q (w 0x118c2dc861f04ca 0x99623280110fee 0x126e22f89e5004d 0x1fdc1c485c718cd) (w 0x1c4634499788ca 0xf341e389030152 0x2a6c2dd87dd0b2e 0x8ba4fac1eb0712)) (q (w 0x7ac2dc861f0192 0x265c20f87fa8193 0x26f24cbc80708be 0x2374031809d17c2) (w 0xae43f385970cb2 0x20643f3882503d6 0x99423189970f7a 0x126c22f80270492))))) (q (q (q (q (w 0x1ee224dc7cf0ef2 0x27d43f740c98192 0xbfc3db87e70fd2 0x2f924cbc5a30d26) (w 0x92406449f59b9e 0x3263e7877904f2 0x1fec3ae80f30aa9 0x92413281c70fc6)) (q (w 0x28ee0cd845f004e 0x207c41183cf1991 0x5743dc4a3f9032 0x265c51f87dd052a) (w 0x1ab44d28419006a 0x118c2f9826b0432 0x66c22f80270492 0x5c429f85e482bb))) (q (q (w 0x574145810918f6 0x9942f981411476 0xa2a0aec45f004e 0x9c13282e51e4e) (w 0x132c2cd426b88be 0x414247828b8bea 0x3c1f78094852b 0x9c082846519fe)) (q (w 0x34c0ca409588be 0x5741358295012a 0x1fdc22f85f5004e 0x1f3c064877908ca) (w 0x17cc60f40958936 0x654179883e8193 0x574465810882bb 0x17cc05880d111aa)))) (q (q (q (w 0x9c79382650bea 0x7fa0aec0c908be 0x17cc0ae82af0192 0x9ac64882e484d7) (w 0x9c79385f3055a 0x1de40ae80c908be 0x297c4244095812a 0x3261ac8ceb120e)) (q (w 0x168c36d8ac508c1 0x174030415d9a36 0x1860d9838a80bb 0x9ae3f3881f0ec2) (w 0x77c34a8a890fe9 0xe2c30388650366 0x160c40742959352 0x181c4328ee303be))) (q (q (w 0xe242b38801052a 0x12a422f8ae704d6 0x9ae23184650fee 0x1d8c3f480611055) (w 0x12a402e8ae704d6 0xf142d385ab1696 0x117c66c826502ba 0x36a40678b5080c3)) (q (w 0x117c2328f110446 0x1574402415d820e 0x1b7c42e849f0952 0x2102135c5f50886) (w 0x9ac1e7882313d6 0x18423287f708c6 0x20644f5882884d7 0x5742f3841904d6))))))))) (q (q (q (q (q (q (q (q (w 0x1fdc23185f305b6 0x117c013891100c2 0xf3c352415d88ca 0x1fe440287fb100e) (w 0x1843fb846304d7 0x1ee214ac46508be 0xa540ae82ad9302 0x9c03087b104ca)) (q (w 0x344454415d88be 0x17cc0ae8109173e 0x117c01389110f62 0x34622f8027185e) (w 0x34479d81230515 0x117c013848f00c2 0x1fec38d88a880c3 0x1ec413285f308be))) (q (q (w 0x1de4030845f004e 0xb3c3fd4061812a 0xad432540d18eba 0xa56254838a82bb) (w 0x123c1b4859b08c2 0x1d7468d819b0bea 0xbce1b485dc859f 0x1d743f183cf01e6)) (q (w 0x1fdc13282cf100a 0xa52079cd1b08ca 0x1fec400859b06ce 0x1efc5028798852b) (w 0x282c167c7e90faa 0x3cc0e382948937 0x9c24781950336 0x26214ac5f508be)))) (q (q (q (w 0x8543fd800f0692 0x9c01a80d308ca 0xdf4167400f88be 0xfba134c269014e) (w 0x2ed400742cf99b2 0x25414a803501e6 0x99422f8081004e 0x2b84210814a801f)) (q (w 0x1fdc1c482690936 0x1f5456b884c81e7 0x1b41e88a1084d3 0x3cc3de877d12fa) (w 0x3ce3fb82690936 0x327425f854118c5 0x1e245bf42958fee 0x21a43fc434999da))) (q (q (w 0x1ee4036834906fb 0xd263fb81ef0ff6 0x1d8c12881b30aa9 0xf4445587e90f7e) (w 0x1fdc3bc8349052a 0x9940f7846308ca 0x38221a4c45f001e 0x15543378209058e)) (q (w 0x92465f43ef8716 0x6cc69785550952 0x1d8a24dc5a30e26 0x22ac24d845588aa) (w 0x7bc2fa8c9d167a 0x36741a444cb94ee 0x36a42b8837e8a7f 0x33046cd8063019e))))) (q (q (q (q (w 0x7bc23284630212 0x150622f8265001e 0x117c2c680cf1d01 0x26342cf40cf820e) (w 0x117c04e88fb0ff6 0xdc06a457188c6 0x1504067823d0ae2 0x99400781ef1e76)) (q (w 0x2552067cd3708be 0x17cc067828f0ae2 0x117c132800f03de 0x1f540d38d38819f) (w 0x33c46887630f32 0x7bc69b87a90a7e 0x3c1a484cb14ee 0x119422f846304ca))) (q (q (w 0xc644698086819f 0x6cc1f785b90aaa 0x1dfc3b187991056 0x2cf44688ae71032) (w 0x123c26580cf0b16 0x7bc23184650bea 0x9941a48a77001e 0x22143d5408788be)) (q (w 0x12a42d5824905ca 0x17d459e88111a5e 0x108c3d540cf8ebe 0x24dc0678d37102a) (w 0x11d437386e10d36 0x1dec3af842106d2 0x21c3ca88091016 0x1194231834914ee)))) (q (q (q (w 0x117c132800f03de 0x20bc1318748810f 0xbbc08440cf8ec6 0x2b9c20c87170982) (w 0x17742c986db06b2 0x69e0f785f30b46 0x69c067c0cf0efd 0x21520d3ca7703de)) (q (w 0x250c3b18063005e 0x2b9c3aa85b70bba 0x18c496423d82f6 0x1c5c15286ad0486) (w 0x168c2c986db0832 0x69c0828107019e 0x17d42f9823d167a 0x1dac2658a7703de))) (q (q (w 0x3c2318465115e 0x21e043845f04ca 0xf7c25f8ae70bb9 0x3c0f7892b0246) (w 0x33e132808708be 0xf44435849b0eed 0x1fdc0f7829508aa 0x1a2420c86bc834f)) (q (w 0xe24352806d0ede 0x1d843b687570eb6 0x1fdc2f987791266 0x118c0d380cf0ee6) (w 0x119422f800f03de 0x117c3fd8265010e 0x1d8c1288748819f 0x7bc3f4877f0f7e)))))) (q (q (q (q (q (w 0x1db4532875a851f 0x106477189ff0ea2 0x164c1ac8ae706d2 0xa3c0d381ef0bba) (w 0x21c3fb80cf0f52 0x3c23184650be6 0x2b9a043c45f04ca 0xdf2067c35913fe)) (q (w 0x1ee43fd877900da 0x9940f784630fee 0x119404383f3019e 0x1ea2067c45f001e) (w 0xb3c69b8463047a 0x9940f780cf14ee 0x3c2328087078a 0xd3442a408788be))) (q (q (w 0x269c362806316aa 0x29dc40e85b70bba 0x1df40228760819f 0x1fec0f78a77019e) (w 0x1f9c452877c808b 0x29fc3ab40cf8f7a 0x207417986c50ea2 0x1fec02280cf0712)) (q (w 0x50c1ef404583de 0x12fc12481410e92 0xf1464e84551e0e 0x5ec0ec88af008a) (w 0x3c0f7846308ca 0x21c0cd845f04ca 0x28f410e8108808b 0x5060e081bb1e0e)))) (q (q (q (w 0x7bc22a849b1969 0x32740a088ab0fee 0x1194132845f078a 0x1143d48087001e) (w 0x7bc2ff87fa8283 0x2f2c1248304834f 0x1b9c0318a970d36 0x1e143f783f710d2)) (q (w 0x22bc0d3882b103e 0x3c0f7846315ce 0x21c0cd845f04ca 0x69e0a080450f52) (w 0x160c12886a50f15 0x386c3dc897d0212 0x7662aa82490ee6 0x1d6c390836910d1))) (q (q (w 0x1fec0ec87e70eee 0x3c23189e503de 0x5040cd845f04ca 0x1ea40d381bb0382) (w 0x11943fb8087008a 0x30bc58b828a808b 0x26d42f9848f05b6 0x21e02281c703f6)) (q (w 0xa2a079ca2101e5 0x123c02281c7136a 0x50474e8b168283 0x17cc04380f305da) (w 0x3c132845f08c6 0x1140e3846503f6 0x3ce0e3870c810f 0x2f920a0c27704d1))))) (q (q (q (q (w 0x187c3dc877904a2 0x11bc0cc85b90216 0x274058814101e6 0x118c22f85f501aa) (w 0x11943fb800f04ca 0x21c02281c7006a 0x20c423c879881ab 0x288449c814b0fd2)) (q (w 0x66c0e3808701aa 0x3c132845f08c6 0x17d40ca8465008a 0x119403f8045006a) (w 0xa0c6744087801e 0x1fdc3dc81eb0b72 0x117c132800f0282 0x29fc3f440d588ca))) (q (q (w 0x25f412880f38712 0x52e1c48a7e8283 0x31a079c0f30fcd 0x2884158809d0832) (w 0x294c1858cf30802 0xf541e588ab13e2 0x207436a8389134e 0x165c0f685b70d36)) (q (w 0x187c0368233022a 0x31e3fb87b90b72 0x20645188ba5103d 0x1de40a080f3018e) (w 0x1b1445887b901aa 0x118c22f85f3103a 0x1ea423287f7001e 0x250a043c265010e)))) (q (q (q (w 0x33c1e8819b12e6 0x31e3fb88191462 0x32fc1da813b0949 0x269c36283d118c6) (w 0x31c3fb8389103a 0x31e25f87f700da 0x7ac067c56710c9 0x1df43ba8e1b0712)) (q (w 0x117c063809500c2 0x11943fb800f08c6 0x1863dc808704ca 0x2064470855114fd) (w 0x269c2cb86c510ba 0x1b464e881d0b72 0x3c3bc40878f72 0x1fdc0308773010e))) (q (q (w 0x994231845f08ca 0x29944024061801e 0x20bc563871e810f 0x2a0204ac08701e2) (w 0x164c200882f0ad6 0x19c04a841909be 0xe244d38b5500d6 0x21a04ac5b910ba)) (q (w 0x20645188a290832 0x207436a86c5012a 0x1a8c5ca8854810f 0x106c0318319069a) (w 0x3c451485dd083a 0x208c41789a716aa 0x22c4043826304b2 0x327440e85b70d8a))))))) (q (q (q (q (q (q (w 0x25673a882e810f 0x1c5447183590bb9 0x26ac41880f10b46 0x31e2dc885d04c6) (w 0x31c41780951451 0x21e3fb8c9d010e 0x77c43285671d71 0xf445a980630486)) (q (w 0x294456c40c78712 0xf4407885dd06b2 0x31c3fd40d59032 0x21c06a881d0d8a) (w 0x17cc2fa8465001e 0x117c132806114ee 0x17a2063c8af08c6 0xac4418850309be))) (q (q (w 0x6a438a830b15f2 0x358a079c93f1056 0x129c0aa882b0216 0x1f540798829167a) (w 0x29dc00785f50be6 0x199c34d826500c2 0x17a079c45f0b6e 0x288415880b10046)) (q (w 0x2cfc41587150616 0x3c2db869b01e6 0x9940308a77008a 0x13202fc10708be) (w 0x19c158802313e2 0x106c443836100d6 0x17744d388dd0daa 0xf441c4881d0b26)))) (q (q (q (w 0x2cf4011c0f10e2a 0x21c45780d500be 0x17d4232800f008a 0x9940308a770be6) (w 0x31c124846308be 0x1346df84ce80bf 0x20742aa86d51442 0x5c40ba81730046)) (q (w 0x92402f819b039a 0x21c06a8389018e 0x3c022806114ee 0x118c232845f04ca) (w 0x8e45785f30bea 0x1abc2ee89a715b1 0x3c4475c40459a86 0x361c02280630486))) (q (q (w 0x336440e86c51b62 0x21c0118e57115e 0x117c132800f14ee 0x119403085f308c6) (w 0x279403040238bea 0x1ea40118778808b 0x17dc007c045001e 0x8e3d485b50a32)) (q (w 0x23ea022c3350ffd 0x16ea026c09d136e 0xc02026c04d1206 0x1343fb405f84a6) (w 0x186617800f01b6 0x19e007804d01bd 0x21e73f81c5061d 0x31e1688bb50211))))) (q (q (q (q (w 0x1d744008c2f1ae1 0xb44063819b0c2e 0x8c0308087006a 0x129c0c5830e810f) (w 0x21e03080870a32 0x15a4063c38910c9 0x1344038c510ff2 0x13602682a703be)) (q (w 0x1ffc23081b31601 0x20144038c490fc6 0x1fdc0078c2f009a 0x1d742758704809b) (w 0x24dc23d8461100e 0x2b7206ac7e30b86 0x1fd43f38791084e 0x1e4c073805e81bf))) (q (q (w 0x16dc34d8c490f72 0x303406a880501be 0x13415882dd0426 0x344409181270212) (w 0x21c0118519006a 0x16dc34d82fe8047 0x5e00b8974809b 0x42c3dc85cf0465)) (q (w 0x1fdc03382ad00c6 0x8c28c8199185e 0x8c0304067810e 0x268c3fa40238f52) (w 0x172c4324061917e 0x7ac1c486c10fba 0x334447485ba810f 0x37e275830881ab)))) (q (q (q (w 0x182a079c45f1805 0x2dd2091c253079e 0x9244fa41278832 0x5c616a830e8283) (w 0x5ce3ed87150f99 0x213a0bac74b06fd 0x22fc3e6418b88b2 0x7ac643406180c2)) (q (w 0x1ff43e784870b72 0x23743e641998ffe 0x7360f5896c834f 0x158c2ae85690315) (w 0x84e036854e83b3 0x8f6158809d0d85 0x90e289885318dd 0xc340cd82b1129d))) (q (q (w 0x4aa132c2490622 0x4ae0e2830f05ae 0x37fa134c5670a3d 0x35446e866f0742) (w 0x1c41d94277944a 0xa2e0b286508507 0x13f2147c549138d 0x3c4435d4295878a)) (q (w 0xb3e29e84e6854b 0x2ba216dc0110bad 0x21942cb89a70ace 0x15642b684b885bb) (w 0xd6c23a42ed8aba 0x119c64e8a2885df 0x1b94114896c85e7 0x1df43c58389134e)))))) (q (q (q (q (q (w 0x1b943fa43499216 0x1de435782f30106 0x20141a487b90022 0x137c3fb86c512c6) (w 0x32742c9837f0b76 0x164a179c41908ce 0x117c40c434987c2 0x117c541437d9462)) (q (w 0xf5623289b3159a 0xfbe3d680f10f4d 0xfce22f84651505 0x21bc3f584c31549) (w 0x50c39083d1037a 0x1de423287f70fd2 0x40c08288d70c5a 0x117c3bc83ef07e6))) (q (q (w 0x11941f8410587aa 0x28dc0cb414388be 0x7bc0df80351972 0xf54082814308be) (w 0x8540cb41058bea 0x51422f85f5004e 0x40c4d985850b56 0x32ea0a1c105050e)) (q (w 0x183c1bd81fd185e 0xd465c8ebf009e 0xa1c2fa85f3001a 0x4140a183ed004e) (w 0xfb40138acd01a2 0x342006c1050286 0x9c566800d037e 0x36082814307da)))) (q (q (q (w 0x65c0a480d30131 0x40c2fa85850b56 0x30bc0fe404f850e 0x34e01380998be6) (w 0x9c06981210805 0x29e43fd40d3850e 0x26140148035019a 0x168c2e186db0d62)) (q (w 0xf142fa800d0ff2 0x9c0698623009e 0xf142ee87fa809f 0x6fc0a28ae70b56) (w 0xa1c006804f0382 0x201a027c45f004e 0x1fdc3bc87fb03ee 0x13c00687f908ca))) (q (q (w 0x7f2006c62308be 0x81430e404f8be6 0x165c46e825f033a 0x3c412888a507b6) (w 0x34e071872c819b 0x1f1442388bd0fb5 0x2372081c8490fde 0x168c34986090fa2)) (q (w 0xbd41568714820b 0xcc018860c8243 0x30b422b89268287 0x16fc2da809d0162) (w 0x2fac15482a7103e 0x16d477341458562 0x51441582a901e6 0x50c0c482930fb6))))) (q (q (q (q (w 0x77c02a8205171a 0x8cc1178a6300c6 0x1f145d088470fa2 0x187c2dd89030242) (w 0xac42e188c90b72 0x20d2090c2f5020a 0x118c40f800f0ba6 0xf6c12f861c828b)) (q (w 0x20ac17a892f0f0a 0x1c2c4b887a08293 0xbd444487c5152e 0x1ac32a811e837f) (w 0x269c1ed88a50cee 0x2c454481df037e 0x59442487db0f3e 0xb2415a819d058e))) (q (q (w 0x123c3c2881101fa 0x8c2035c86b0562 0x22243e28a97011a 0x1e7c3ed80b1018e) (w 0xacc102820d041e 0x1ac0a482590586 0x1e14408846710d6 0xf443fb406b8562)) (q (w 0x3f6231818c811b 0x101416e8b370da5 0xeac3e088390812 0x1b6448186b1063e) (w 0x11a42dd85c30682 0xf341e785c7066a 0x3a74419411f8712 0x11a41a84149801e)))) (q (q (q (w 0x1ac44f8818d8802 0x170c03780711206 0x52418e81750b76 0x47c1c483c7079a) (w 0x3a8423287f7001e 0x11943fb800f023e 0xd044d488428293 0x4b470f81b915ce)) (q (w 0x149c0de82171e22 0x3474e870b04e2 0x117c23185f50be6 0x11943fb831d091e) (w 0x387c2628546837f 0x149c2268359042e 0x210419a86d904e2 0x117c23185f50be6))) (q (q (w 0x11943fb831d091e 0x170c35881bf1d3a 0x52423287f7079e 0x7062328dd6837f) (w 0x280412480050465 0x2b9c435801300ba 0xd6c2348161080e 0x21441a8835706b2)) (q (w 0x341e6845f078a 0x240c1d383a908c6 0x1fdc2dc861f0b76 0xd640b0889908ca) (w 0x341e2804506a2 0x11943fb83a708c6 0x170a022c5c30d62 0x2a43f0405d8d62)))))))) (q (q (q (q (q (q (w 0x1b4c0848c270c1a 0x101413f80290026 0xc7c04e85d504e6 0x102420c846b08d2) (w 0xcd42e389ef031a 0xf342fa85f3078a 0x16ec4818463001a 0x1743ff85a30db6)) (q (w 0x70423287f7008a 0x3a740df87fd0292 0x2b9c0fd812c808b 0x117c2fa8109173e) (w 0x149a054c463001a 0xd5c01480a90a36 0x17cc413831d0db2 0x170c3588829066a))) (q (q (w 0x2a623287f708be 0x146c2d382110a3d 0x7ec60741498be6 0x2e6c3828763006a) (w 0x5243118b3d1056 0x3a742e189370152 0x1fa423185f5001a 0x2745f040a988be)) (q (w 0xea41a0840915ce 0x42c11980630756 0x52619a845f1e76 0x12a41178a330ac5) (w 0xd4587849f0216 0x187c42e85f50be6 0xf401f830482c3 0x1ac419a834106ae)))) (q (q (q (w 0x6fe2db869b0b86 0x1d8c0df83ab011d 0x20bc2fa814902c2 0x187c2dd89031052) (w 0x302a047c45f0b72 0x102402c8019052e 0xc7c1d583a70b2e 0x19e202cc5bb1206)) (q (w 0x1cc420582030a42 0x65467f872903f6 0xcf401487630d9e 0x1641a08357037e) (w 0x17d426b8d4d02ce 0xcd4417817b08ca 0x21742dd86ff1052 0x117c2e186b10b72))) (q (q (w 0x66c63e873080b3 0x17d4268819519fe 0x1320a4c46508be 0x149471c861d041e) (w 0x1ad41bb811309de 0x22441a286a70cae 0x6fc01487630292 0x209c18e86d906ae)) (q (w 0x24dc3588059011e 0x170c19a885d0e6a 0xf241e988290b72 0x1efc04c845f105e) (w 0x23bc23287f708be 0x1143f483c50152 0x289c34f405988be 0x197c20084090026))))) (q (q (q (q (w 0xe241e983c913e2 0x10244ec86c8811f 0x2664f883e506ae 0x8ec085802918d5) (w 0xcac24a849906aa 0x1ac42dc8735065e 0x2a6413831d0b86 0x20a40ef8ccd0fa9)) (q (w 0x171c0638119013a 0x2641ce839f0fba 0x1bc038808f0152 0x258c358817500da) (w 0x16ec2e1831d1206 0x1641c4800f104e 0x1fdc22f80450f7e 0x1974006404588ca))) (q (q (w 0x19ec25486c507be 0x2fcc18e82330dea 0x1fa41288463104e 0x117c3df877f00da) (w 0x1c4a02cc4650fee 0x280c41840998b46 0x13a402682b114ae 0x14c4296810d1a56)) (q (w 0x6a42e780990466 0xf7c25484bf1056 0xf2c02c800f001a 0x1fa43bf825100da) (w 0x1ea423183c50f7e 0x1145498c9d0fee 0x286202cc46508be 0x1fdc022805907a2)))) (q (q (q (w 0x2032022cf3108ca 0xf3c3014059976e 0x2a61e883f68133 0x6432482e11121) (w 0x1e6c30680130156 0x27bc21086d31076 0xe242e384190be6 0x1acc55486d519e6)) (q (w 0x206c5aa8319066a 0x2034419837f0d8a 0x2ac1d5818c8157 0x33cc359838900a6) (w 0x209c19a837f0daa 0x20cc40d880d08be 0x1dc72484048157 0x274c08f805908d2))) (q (q (w 0x27422f88270156 0x1acc36286d519e6 0x20341c4837f0b8e 0x2ae419881b066a) (w 0x2372089c3c713e1 0x165a08fc7ef1006 0x34a20a4c5af1466 0x117c70a416188be)) (q (w 0x6362d08cc482cf 0x38d20cac54911b1 0x444ae41c188be 0x7de28b888083df) (w 0x19a102c0111399 0x4433540678082 0x83e2a488ec841b 0x1fb43ec88bd1081)))))) (q (q (q (q (q (w 0x9c2108c8430f86 0x21c42e142318a7a 0x289c656425999ce 0x97e03783ab13d2) (w 0x1c4c09b82b31025 0x168c1c585550cde 0xa1e142844684ff 0xc3414382210b4d)) (q (w 0x15446044221850a 0x1b4270859706fe 0xce45a3428784ae 0xa6400c829a855b) (w 0x21c44a089f6858f 0x16e42aa8487056a 0x298c467866f0b86 0x7445d342e1907a))) (q (q (w 0xd1667f87a883a3 0x18946d382f90531 0x7ac2dc85b70c3e 0xdee0f3830886ef) (w 0x20121cfc0630cb9 0xb043c943a7939e 0xeae04e80b30d0e 0xf2618e8b7906fd)) (q (w 0x38221e5cd1f0f89 0x2b14104832f865e 0x1a4c36d8303060a 0xf7e248855687ab) (w 0x10da1f2c4190895 0x285c372856b06b6 0x29c4131834916e2 0x1cbc36d80811046)))) (q (q (q (w 0xcfc30343498b46 0xdfc359835b06a6 0x65e0fd8196867f 0x14c4297816f07a9) (w 0x2e4c56c835483f7 0x9be2f8826e87df 0x9bc4a281d50eb9 0x4442982e31672)) (q (w 0x832137c4650dba 0xb8e4ea820d83aa 0x2a8c1028e330619 0x1c7a102c85304de) (w 0x12a440283e104ae 0x1ee407782e3040a 0x81604889950022 0x201a137ca9b1001))) (q (q (w 0x25ec13742e39cf6 0x23da102c20505c6 0x7f2102c2050a16 0x8142a489f314da) (w 0x2a8c28442058022 0x32c2f585b1004a 0x24f410d821d05be 0x137c50d82eb129a)) (q (w 0xf8444640258022 0x1ee40128805100e 0x3943c982050022 0x2f9404182348197) (w 0xedc3d440e583d6 0x1b041c88596840b 0x2a64620421b83d6 0x28d4084421d946a))))) (q (q (q (q (w 0x278410e80ca84df 0x392065c0ef0eba 0x113a1c8c67d022e 0x32c3bc43f18ace) (w 0x152416f894c8197 0x32c3fd42df9436 0x1ff41c885b687e7 0x24243ff85bd15da)) (q (w 0x1ee423287cf0bae 0x1943064391813a 0x219c10d815300d2 0xf1427088fc8803) (w 0x271429d84810ace 0x3e40f7863d0802 0xe4405c80bb0f9e 0x443dc82f5013a))) (q (q (w 0xe41f980cb0ef2 0x1dc402583108197 0x244240848307ce 0x161c3c940f988ca) (w 0x86c2cb80a70492 0x18c3fc80f903d6 0x14d2053c1ef0f9e 0xc44402804b07ce)) (q (w 0x165c1248257061a 0x1f3c05385d703d6 0x32c68980db00c6 0x1de400887b908ca) (w 0xf9c47b404b87e6 0x119455088a918b2 0x7fa053cabf0022 0x29c2d082a315c6)))) (q (w 0x1ff2053cc550022 0xc9406a8b290c4e 0x168c3ff84270e7a 0xac416a85bf0f26) (w 0x29c15380f9055e 0x36c55f8029100e 0x29e62a87f908ca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,1121518917392867442),(7,15503974515),(8,1581239),(11,2454386986278150071790719528525839),(15,129660024460957366941220875),(17,8523359635189950996526),(18,76473708544966905184542753),(19,123160269013145),(32,14429937839),(34,122608432889945),(35,477901681319213690031805964431),(36,70730646931578211273465906),(37,64986884085251873333174305),(38,35738154893360),(39,122608030236786),(40,9335178530960946200733),(44,8486511197880870289497),(46,335),(47,11806461178467179749408),(48,1135012671697158205),(51,614088081851533396103169728558),(53,326709458043291237177571974314865044348960),(57,98967926177959),(61,118761685704857),(67,37783175023969513712836634),(69,12618117938603604238358),(70,117654254460953),(71,57495885442121480643095490468843241478),(72,121510666362994),(73,16040910894),(74,9298276029017134923869),(75,1053911038388576282),(76,12987052816778589241376),(77,130857387352110),(80,12765664862996902682643),(82,292766964819165209),(83,8302003213204605583505),(84,12986944724889504055321),(85,70730646954152291147341926),(86,2139948428184489377798),(90,1035949972367810657),(91,16980123835),(95,1824007880823758854),(96,827016490278295077665666449422),(97,106114684649640),(98,619037123143232493345233625130),(99,522480784801194034),(100,5111783786197328252215774617018449),(102,29319808725840388128186390),(103,134697892593714),(104,123158188392481),(105,11806208973589243469849),(106,563012083009683516),(111,4612203994514123972650),(114,93695994037013331371630617),(121,123707608768662),(126,15772377263),(127,18943669410322057190275958781503733807),(128,222104838832168),(129,6490995069910590485377454237941792),(130,614090802119094909275252056096),(135,31131758528153741401669642),(136,940939013525403961419945697309),(137,240187873967672305668554113030),(140,111829918476942290041921591),(142,767611684168065468537604784168),(143,72542633564357355064721440),(144,74962256289190363632361504),(145,36574175444400187866800160),(146,76171182081803194373210208),(147,1585388572453380128),(148,4169428079252425007121),(149,1085496166010282159),(150,8781686107067412504744),(152,6125540257300004097690147737665578),(153,52174531574125303540517569615538561070),(156,508963388580306958),(158,111829881506892948957519927),(159,130857521504425),(160,767594762269290877895288774711),(161,213858165866511),(162,8855441521326923907159),(163,9150639022727563444238),(164,75562328351438900921032726),(165,103367400765086945107173401),(172,614088988508747883508341940279),(173,145657968840508864789447987494046799118346),(174,4125806661722910743014262085153365794906062888),(176,123707340308633),(177,215418191484335433024773636102),(179,123706803437713),(184,106115422879901),(185,72542633564303475236790304),(186,47834259308566),(187,9335133493863415980146),(191,130845172359183),(194,4464621020979015458849),(197,9298276029016866521177),(198,1040453572264058994),(202,1139531664957284466),(203,8781460923237081948302),(204,8634112156672664944695),(209,614085967375191324306421792800),(210,106114617548957),(211,7084387426824400338976),(213,4237642536536581450522740695042061408007585844),(218,33851841631294956146851856),(222,76171514168235261365592097),(223,3948013097827204268049),(224,9335151503315935133873),(230,111830250545370408382062647),(232,132504104542361),(233,9298212975316300472413),(235,16980598874),(236,7626810007714493832351594782195768),(237,1121502422436651153),(243,2515303550009019421672902249234470),(247,12953534643),(248,13355929156955920621615),(249,34456525915544702910005266),(250,12987642820766038949920),(251,8671005642625155195053),(252,102816485367922),(253,560846487607681651636061303835176284323872),(254,137451437211762),(256,76473745542053789032669299),(258,106115221299246),(262,623996742092847706079128387729),(263,139099765014642),(264,6490995069910369124448569723273248),(265,11437526309087280939033),(266,1008911881392480289),(269,7120961158848318750742),(270,136902150955153),(271,76171182108771461058199608),(272,136903694753945),(277,1121502421832638609),(280,15772041330),(283,16711950422),(284,1139534413333635187),(285,8634112177563386011744),(286,851265548905308207),(287,69291141348923243439236532818806235162),(289,1085473624880963741),(300,517972787999858726),(302,76171182126821592487378992),(303,826973266125254944301039149079),(306,940945658153299783740753281081),(308,137450899808370),(309,9298276029017134653472),(310,1121523862846480534),(311,1121502421631434909),(312,16778674290),(313,871585958027008451779867836448),(315,309521281802300121991927529504),(317,869297543963803801),(319,2434168957717639150335546098057248),(321,12617969311017995788295),(323,4464630028179209642009),(325,32038784983802034270830602),(327,1139537714418671730),(328,7932888164650742980663),(330,7708108006273021775885082789634080),(334,517946396499173398),(335,76473745650166568704155762),(338,75264671999860084890083478),(341,1004422571389321303),(342,1630361895557357579),(350,16980467758),(355,1414163272303001611),(358,37478951172067865624117276),(359,15973834866),(364,138542827675707),(365,120409476776050),(366,616528899539132577154924429334),(367,76473708666583886668693618),(368,39881586242154793436902133908132724768),(369,138553095626845),(370,1040454121751445679),(374,62476170258213150600719049684406378540),(375,1585320401323008032),(376,105563586043937),(377,74961555258889965166026849),(383,1441187618913452080),(384,1441187618913452064),(385,1441187618913386528),(386,1441187618644951072),(387,279806186981668449480836743208),(388,517973337956999210),(389,11806425149670160793647),(395,36271058496239748084465688),(402,4243233078744349106190),(407,36271648864110448331882540),(408,31133418933302397962993670),(413,8276050094276458852959615952977930),(414,1630361895557537869),(415,53331481591822),(416,58829979648070),(417,2535598340221989594370845293576240),(418,16174424110),(419,15200626076826045120544),(420,41210591386450623707335989552910401561),(421,76170370100764090078830625),(424,183623811153990),(425,183623811153934),(426,183623811121166),(427,183623408467982),(439,12322934004626560786446),(441,111829881547431942942285874),(443,34759015656392788417978390),(445,307043890308155370335036063782),(446,8228229747156544340001),(447,428),(448,563008783401017429),(450,20106885893416393068330141798646513702),(451,5608458778880814489624),(453,62129386946608),(457,34457669766817254566592539),(458,846853145309220565352855535686),(459,7626800101776549316084055187292256),(463,12618253053189897805911),(465,7464223873909382567510261274902572),(467,15101255800),(469,986373538934382634),(471,1540287703315832914),(472,1540279456911474710),(473,1540279456911376406),(474,1540278906820018198),(475,106115221545105),(478,14497276057),(480,122060219818007),(484,56630687907854),(485,8855274924974552252467),(490,68457675951881792599830439355583135776),(491,846825948315481241548315213846),(493,1837521980388278297),(495,111829918476949987696984103),(497,623994323982949507254440026144),(498,626473222206659282408307097632),(503,100954161428939082754998286),(504,1103450634692812860),(505,1008924526984232993),(507,1585320401054597152),(509,58332847759930375180304398),(511,129207515865202),(514,1504261105521393678),(515,1558296054712582170),(516,1558295504352788506),(521,4237634337359640094458002761658449904707895325),(533,1837521980522823709),(535,14429634649),(537,8486466127797655748697),(538,34759827421229969580310534),(545,1585320401323098144),(546,594280740356571468950361866327),(548,981853444753784864),(549,626473225859240709792364691488),(552,12322888965331752443921),(553,9150422813657874776121),(555,1558304301117038618),(557,1135043461982462136),(558,15101255833),(560,16711999600),(568,15772475506),(569,1585320401323098192),(570,1585320401323032608),(571,1020099166546597742856454406176),(576,15101296856),(587,6368825186185023938097789209231366),(590,15772114990),(593,139100704653426),(603,6863017558368448749683),(604,33853797224871843798065196),(605,37480722275687667310362664),(617,9150593986729276547159),(622,1125997770021953587),(624,544999332492271641),(626,869292046471782415),(632,827000166606372321211361738799),(636,33853944816841031007174696),(637,37480722275694266527842348),(638,7708108006276379231926934898696224),(639,563009333223759931),(642,139104194642034),(645,16846119026),(653,136905640812658),(659,16779214962),(661,1657386792527921232),(662,1657386792527921200),(663,1657386792527724592),(664,1657386792259289136),(665,100953940049995807582715918),(667,1071951828801929262),(669,16376021106),(670,16846250098),(673,139103322177693),(676,16980598898),(677,1012672735236750103585097056288),(678,14020088509751603241019),(681,139104933027954),(682,35737886392352),(684,1693419988130136120),(687,1693419988130267224),(688,604182447244844245856861970483),(689,1693419988130267192),(690,1711436585126035516),(699,2535598340524442603861469882122289),(701,921139219441970303187357696050),(702,70730646787462470421659686),(703,1711436585662906428),(704,9298289545313575714931),(708,138555110105261),(712,36574175444396339576037408),(713,53332488683552),(714,12550856818),(715,30790016974870),(716,1139547610761887858),(718,1126036808322687090),(720,16845856882),(721,413),(724,1121523865060548665),(726,9187577554574884929689),(727,66528238829624),(731,432),(732,420),(733,416),(736,61479310120983582144144381721146966065),(737,424),(739,58830046847058),(742,7707625169460437423097580949741640),(744,7707625170669437038695704552898632),(745,517970588104065111),(748,1134960438518939680),(749,8486340044054076768371),(750,53332220182560),(751,9298280541413661409395),(752,7261682063565781206096727329161263),(753,69519949760647998655356982),(758,17833685210873310782750726),(759,11806208973588706598929),(764,517972787932479526),(765,63779392733266),(766,292766414593589277),(767,62128917250080),(768,15973703794),(770,139103322112157),(771,53332488618016),(772,11806425149670160719904),(773,36574175444400737622622240),(774,213856219643910),(776,216055242899462),(777,931005871798895159290219675704),(778,213308745809960),(780,222652312666118),(781,224851335921670),(782,224853617901608),(783,3449143),(784,34156139337718097458356256),(785,139104932847730),(786,3547451),(788,139103993323693),(789,3350797),(791,3186967),(792,123158188458017),(793,3186971),(794,1121523863517569138),(795,155582103371782),(796,3318043),(797,75566645218361657575718958),(801,3350817),(802,8892402629996791070865),(803,220455571390504),(805,61479310120983581885907971940762877992),(806,162181455118376),(807,139104194584690),(809,792356587177400500631468638240),(812,32989308665882),(813,164378196393990),(814,12618090917005437362198),(816,481918149437308975),(817,463901001343385614),(818,32342123342433154566053902),(819,3547439),(820,747786514375157185341655736334),(822,213310893555784),(823,35738154827808),(824,106114617417881),(825,7261682063566002567025611843829807),(826,1139547609687883890),(827,26391433527334),(828,931043344219167655751412285492),(830,3547447),(831,36269877760486248263516184),(832,3350841),(833,463901001410535438),(834,32340979549718945017839630),(835,32989308600346),(837,36573843430029008950460454),(838,13208332681418425950255),(839,777502512753720606170252984367),(840,11806479192865622130736),(843,11585037196439035723823),(845,3547457),(846,122608231555186),(848,3318099),(849,222656742391880),(850,563003285842886688),(851,224306009833544),(852,6774587279018832520536410773061702),(853,136904768463029),(856,3481935),(857,3514703),(859,1085498367650832557),(860,1008892088639684641),(861,1121496924475826326),(863,563012083009724464),(864,517946946456313882),(865,481918149437284378),(866,3514711),(867,200666509836360),(869,16779141229),(870,1008928925030785177),(871,1824024375511933004),(872,126451555590243),(874,3514715),(875,222108463186019),(876,481941791085092944),(881,34156139337732941200875552),(882,563016481593032760),(884,11585118278274758623261),(887,16376488050),(888,1117024664418975800),(889,1085494518688997490),(891,563008783400542234),(892,3911169165215450349574),(893,16980517099),(895,3416427),(896,792349332072929274772731658272),(897,3481963),(898,1657386792527601681),(900,109412398879118454434881627),(901,16980582514),(904,37783396497502685851615297),(906,508942495779250208),(907,871585959134110364018242494496),(908,7505115550093174195750185911320626),(909,864793943195000865),(910,1135044560085041371),(911,66527433523256),(913,27505239346244884015308806),(914,14020088505352482938909),(918,11806208973589243494429),(920,9150666047630171045977),(921,1657386792527921249),(922,3449191),(923,108203325485551235583762519),(924,1085498914118189206),(925,12618009843414642122777),(927,9150593984536695742522),(928,563012083009585200),(929,106114617516185),(930,8855139800491848597592),(931,563016481593196636),(932,292764765259038737),(934,9150666050929243381857),(935,137455128600798),(948,9150449853955188408377),(949,15503646766),(952,136351858442354),(953,1116998272919207993),(963,614085967374930066595136536608),(966,1085494517749522601),(983,1396207697464320022),(985,16779165921),(989,990463861641951598581708652594),(995,34156102444244243623182365),(996,1585320401255899168),(1000,9150666030035837517881),(1006,517964540790104090),(1016,7505070978810781986962331767668786),(1038,3506368),(1040,7464550728467797809687260811755567),(1046,824258247879999602),(1051,9150666008039900545056),(1058,7505085835300621971024521898885170),(1061,12322934004627232448526),(1062,8855446063957603205152),(1065,132504104575133),(1067,9150621011627119288416),(1068,1072075721242671580855396352014),(1069,9150666047626010296409),(1071,93696215650149293718151206),(1072,105563317805113),(1073,122608097337458),(1075,517946396431958042),(1078,871584747920597225230045757472),(1079,56630755123222),(1080,3481959),(1081,58830449360938),(1082,544999334170386520),(1083,100615380738099),(1084,136355549921511),(1085,130853628919847),(1086,544997684231667760),(1087,11142297321521979711530),(1089,2332742040212997880927001661210630),(1090,11806425149669892284448),(1091,8855419025868775497821),(1093,623994323614014674710999457824),(1095,11142315338119512449038),(1096,59380809293866),(1097,11437526296992653131814),(1098,108203104088588605979025455),(1099,12987052816778924843040),(1101,4237642543515028428393852329292736487647207468),(1102,8855504637147682881651),(1103,15100723342),(1104,191870416814152),(1105,1121523864993988761),(1106,436884901674221593),(1107,8486511185786510819361),(1110,14429659278),(1111,1826902),(1112,3514721),(1113,123617277286585553232658464),(1114,1139547609687761010),(1115,105563317608481),(1116,3416379),(1117,8892402627795620364456),(1120,3099395317540793450536),(1121,138554573168833),(1122,1139548159443738797),(1123,14020088509751536082989),(1124,3481903),(1126,698121168188039223),(1127,562985691509030944),(1129,3449175),(1133,16980386011),(1134,35738154893344),(1135,139101174358189),(1136,931005870987166365753912754266),(1138,9150593984536427307062),(1139,481917599077490714),(1140,3416445),(1141,15054128499941815549984),(1143,9150593972441799458873),(1144,11437814574651831443511),(1145,106114953126063),(1146,9261130278809323151424),(1147,138555244347506),(1148,8855491099955487432747),(1149,12550627418),(1150,123709622509688),(1151,1794235),(1152,139104194642139),(1153,3416411),(1154,544988887064903712),(1156,4243233054552609906714),(1157,623996741243946144036853047321),(1158,463903200903553035),(1159,12550627356),(1160,132506654728361),(1161,869289297358069913),(1162,103371643899063401802555474),(1163,37783101264017565820608544),(1164,14497275927),(1165,8486484121853924925523),(1166,1080969470195408960),(1167,1080966171660525626),(1168,118209245290641),(1169,8486340029205837258813),(1170,37782879758955350617096239),(1172,13208413754460270542886),(1176,74962293218737005958398120),(1177,53332219731985),(1178,111229809129352856005836865),(1179,3481969),(1180,1135030266030686301),(1181,94905289007684416478355482),(1184,3449203),(1187,122060220350617),(1188,8486484158686758821927),(1189,130872972157213357795311663),(1190,9335169500119573962904),(1191,7708226811039945284971416212938800),(1192,37783396492986988374745143),(1193,19647221496230696597069850),(1195,37783396497499936803749944),(1196,91282533457032380684820518),(1197,911198830801367131686361899025),(1199,1918659564040838266886),(1200,32340684347767820887670790),(1201,3416435),(1202,57181517430822),(1203,11142315338119445266446),(1204,9298239982621621100591),(1205,1071962825931726990),(1206,13651153631026661179442),(1207,9150422813660022513722),(1211,132503433502889),(1212,8265145704920300388390),(1214,8043645190834743615543),(1215,136343804387383),(1216,136352327213111),(1217,139101174341678),(1218,130853629141134),(1219,1071983167366619278),(1220,11585073225236054728730),(1221,8634085150470546735193),(1222,123159933321309),(1223,13355960682153648021546),(1224,8265123232005697200215),(1225,186372858675272),(1228,60152678570769512973785292020720164960),(1229,1080943079768596527),(1230,16980467887),(1231,343),(1232,13577366650333239574576),(1236,563003285842821152),(1238,8634112159971199967296),(1239,8265006121920630620221),(1240,1121530463741853912),(1242,127005338443921),(1244,1035928531555958934),(1245,4665404862538723675837768451358734),(1246,8043645186437167136801),(1247,12953493680),(1248,17833685210871661313736710),(1249,137455328968755),(1250,1013431426622922866),(1252,121503216263250),(1253,6899906538517992513686),(1255,16711950551),(1256,1139543211775844527),(1257,103371644061172647422779414),(1258,702645114417979425),(1259,9335065932718890557473),(1261,9298023790046486437952),(1262,940945658153299779342303985744),(1263,1761433),(1265,105563586494497),(1266,127008559784111),(1267,123151477047328),(1268,15090940898555117887506),(1270,16980598890),(1271,563003285842837578),(1273,85772108308513),(1275,4126125166683064173642484422395012804478689324),(1276,1004402780179947574),(1277,487304290122605574295806762269036482232358),(1278,13356005721448725102666),(1279,1121528813870252208),(1280,27506272503542194532073478),(1281,1139547610761625714),(1282,4243043903368260198426),(1283,6490985159134950370192605347315744),(1284,1121499123901980838),(1286,12765709902292852490266),(1287,4464621029226963460152),(1289,13577312604388663763017),(1290,14698127502),(1291,1585333595798052896),(1293,139101174431901),(1294,123149664657433),(1295,563003285641101341),(1296,1008911880117485601),(1297,1504258905759424519),(1298,563013732679901244),(1299,183624683593798),(1301,9335178535360402374876),(1302,105560699969583),(1303,13577312604388260847663),(1306,136902151151773),(1308,4243160996958571937803),(1313,1117015867790123191),(1315,61147003124512628533347499552801423432),(1316,13208918158718316372038),(1318,1126003273486450845),(1319,12322934004627232448586),(1321,96718234826095207838384153),(1322,1837517581872365639),(1324,562985691509047338),(1325,106114483200145),(1326,137455128527023),(1328,195164521971718),(1329,544971292731113504),(1330,626473225859240709242608680985),(1333,72544183090809514660061227),(1334,16980074653),(1338,1504255606821888014),(1339,1499200),(1340,12987070831177367224352),(1341,12987070839973862924320),(1342,563012083009781840),(1346,1072128918295813206576848109623),(1352,13577366650333239771233),(1357,62128917282904),(1358,37480832969660159670714408),(1359,129205100003442),(1361,132504104698001),(1363,8892402614601480544361),(1365,1085497818096238760),(1369,137453719216285),(1370,960732746783178471124440047654),(1371,1630361895557636173),(1372,198465338834984),(1378,1585329197751664672),(1380,13651694059682874056754),(1382,136902151102633),(1383,13577366650333038387277),(1384,1657393389933232205),(1385,9664061455),(1386,109412398870107955571154991),(1387,7896044216647773003834),(1388,1080983763846643793),(1389,132504104665233),(1390,563016481593065532),(1391,83569393999959),(1395,131956428898385),(1399,12987070831177098764368),(1400,11437373171306787553299),(1401,136902151110809),(1402,1121523865061171353),(1403,11806479192865622130720),(1405,9298122867041077305433),(1407,17531343052985563827470346),(1409,13356005721448725102683),(1413,13577348635934461534225),(1414,1085498363892015185),(1418,1121530462130856089),(1420,9335178535360469106861),(1422,14698127510),(1425,1139544861915488429),(1426,544997684231733304),(1427,13651153627726985224245),(1429,1842034374364004401),(1430,13208413748962376736809),(1431,8634112156672665083962),(1432,36272091640008665385730100),(1433,8043428983966091452445),(1440,205064556347464),(1441,307041471939948767366368264220),(1449,12618090910408166268950),(1450,12618090910408166268998),(1451,1072111691360620170398830813226),(1458,122058072858766),(1459,1504317181419773966),(1462,91277847448039477437923375),(1463,37783396502006285545832488),(1465,544988887400448032),(1466,1585329197751697440),(1469,85772108046369),(1470,9664847919),(1471,981863890114265169),(1472,8781519470032237764750),(1474,1933547),(1475,118210050629785),(1476,11806479223652350337056),(1477,101716839465128),(1478,1747432393037717551),(1480,13429788193594314203180),(1482,1819489987075645487),(1483,4612231016111619711064),(1484,137451504312474),(1485,9298240005718076661856),(1486,106115422855313),(1487,132502896615566),(1488,8855473083357954695207),(1489,123707608768654),(1492,106114214731921),(1493,106115490029721),(1501,28455182449),(1502,67707852753721205614714937),(1503,15973802023),(1504,9335169526511208620205),(1505,15772475558),(1507,132502762143790),(1508,6125438744705404038538038238920710),(1510,130857387344046),(1511,4612194960923368480800),(1515,4612231007314721300560),(1516,126447528566823),(1519,869298643475431581),(1521,14698602646),(1522,11437499272096421175334),(1523,16779190507),(1526,9335178523264364552346),(1527,16980336797),(1529,8486511180284925698087),(1530,11585118260682304167978),(1531,4464621008333423632416),(1532,7505070978808051422927532427984912),(1533,139101174456498),(1534,508942496047685664),(1537,122058341326998),(1539,1504264404458881038),(1544,103372308143959300899020822),(1545,15973834939),(1546,846779546498138266),(1549,132502963740838),(1550,1035945574924869696),(1554,122060220342299),(1556,139103322218524),(1557,833265998434263182),(1560,9150287705671201398812),(1561,9150566928848098377817),(1563,8633940996796946661425),(1564,1761463),(1566,1121520017173307600),(1567,1761334),(1569,8781686108717082607791),(1571,1504261105521393734),(1572,11745222672),(1573,16175128742),(1574,826976288808747869547623153681),(1575,130853024940078),(1576,122060489056410),(1577,130853695004687),(1578,14698602683),(1579,1135026963334570077),(1580,9298172445126194561180),(1581,846779546699473050),(1582,108208048433037489553850406),(1583,16779010202),(1584,1769687),(1591,1071962825998852268),(1593,76473782561672416254722220),(1594,8892402614601212362925),(1596,6369444173129812637842476311650351),(1598,13577348635934797389872),(1599,111225640025577860217970735),(1604,111225787599529899735916561),(1605,136349643120727),(1614,1117015867252736089),(1618,13208337187767973240879),(1619,544988887400505424),(1620,14429642776),(1622,1837521980254511180),(1624,12282159128),(1625,8117414163730685657232),(1629,76171514199768713148104873),(1634,137454457438383),(1637,1080963972637270070),(1639,12282159190),(1640,14020088508102268911676),(1643,16175194158),(1644,16712081639),(1646,132504104607790),(1647,824258249557745814),(1648,1080987620527014032),(1649,11438053309408520585238),(1651,13208386729564038815782),(1657,12765664862997775466522),(1662,1135033558256771143),(1663,16174669969),(1667,1558330689396105290),(1668,1504258906229702670),(1669,1761430),(1671,9150666055327893749926),(1672,15503581350),(1674,9298276032309361516649),(1675,132506252443793),(1678,9150598492536249647256),(1680,16106922065),(1682,139103993389278),(1684,122058072866969),(1685,224307956056145),(1686,12765561280205473407005),(1687,1657386792259166225),(1688,563003285104230429),(1689,122057535963281),(1692,292766414593564689),(1694,309519165997612324659009060904),(1696,1499222),(1699,4612194960923368357905),(1700,6936809416135599331503817682403334),(1704,15772475611),(1711,8781686107067412447278),(1712,15680200893645053157423),(1713,11142342363015744405542),(1715,869297544769167533),(1718,18438258805648117498970122),(1726,16779141166),(1745,127006546452649),(1746,100953940049925980071526414),(1747,11437499272096421175318),(1751,824254950418882710),(1755,139104396099819),(1760,136905372475561),(1764,136902151184556),(1765,139104932995265),(1766,1139544861982597307),(1770,85771571437601),(1776,123706803404945),(1778,136901546647641),(1780,8634112112688173015079),(1783,106115489980561),(1789,15100756110),(1793,1837537373954220104),(1794,6863017558368784269427),(1795,37783396502000237560561704),(1798,1842038771873669164),(1802,122057535996049),(1806,1121530462734844057),(1822,96718677764131257345048623),(1824,136189122091238943172161781766),(1834,139103120883931),(1839,13429788193594314154028),(1841,7261399777570449922909246547361830),(1845,13355929156955450859567),(1848,76170370280882236046180384),(1852,130853696028718),(1854,136345952133207),(1857,106394622792077815088644128),(1861,1071953479478657070),(1862,8228090128972100378778),(1865,130853696225326),(1866,13208332681419566800943),(1870,1925343),(1874,131951059804241),(1880,132504104591526),(1884,9187577550176100221080),(1905,9298140877039728304144),(1911,14429134871),(1920,139104396075231),(1930,113643491624268673533354039),(1942,4612203985716957077578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577046 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9a04bc5bf012d 0xac4138842715ba 0x2fec40380970552 0x243c04e8c550ff2) (w 0x73c5c54097814e 0x25c150830f061a 0xfcc0258b9d014e 0x1d7407087928097)) (q (w 0x29e0258779012f 0x94065c6e5100d 0x14ec251845a804b 0x23f412b80250ee2) (w 0x1ee463083c507ce 0xfcc0f787790022 0xa6c2f68686804b 0x29a070c5b70c4a))) (q (q (w 0xdc06d40a7804a 0x2c404b40f988ca 0x12c0bd877901f2 0x9404b404b814e) (w 0x70c01a8c2a804b 0x9404bc011076e 0x12c3d480410ef2 0x1b941e08da6804b)) (q (w 0x277c012404b88ca 0x29e03086c0804b 0x3e60128079116d 0x7ac15c86610ffd) (w 0x1f8c3e78807170a 0x1fec07c8d0a839f 0x32a41f483ba81f3 0x1f8c3ae80ed0ef2)))) (q (q (q (w 0x3e40ffc02508ca 0xa6e232848484e3 0x201c37289c50905 0x1dcc07187930c0a) (w 0x119403e87e3100a 0xf9c1e28779004a 0x38e22e829b1a16 0x1ea45158507039d)) (q (w 0x17c428c85150a4e 0x1ff427088790ace 0x218461c8b250f72 0xf9c23e88fd1002) (w 0x38c1bc8c61078a 0x3e4012845d0ef2 0x6a449240e384e2 0x5660ac884e81f3))) (q (q (w 0x73e36082f90539 0x30f2138c1910f51 0x1b940a4429b88ca 0xe9c5e683c50be2) (w 0x119434187fd0772 0x1043d481a91872 0x30fc3bc82511002 0x201c0318ba30052)) (q (w 0x11745bd80f314da 0x3ce07180250fc6 0xf1440287730195 0xa6c5bd8441138a) (w 0xde422e8d17090a 0x11943f18c3903fe 0x362065c0f3004a 0x288403c87fb0e36))))) (q (q (q (q (w 0x32c071802508ca 0x3cc5c3863081e7 0x9601280e30196 0x1ea4065c0cd0ff1) (w 0x119462840e38082 0x1de403180e281e7 0x3cc61c87b9170e 0x38e2328c030162)) (q (w 0xb540238c5b0619 0x1fec06d80e30fc6 0x11e2328b870162 0x164c300864f05c5) (w 0x201412b83e1053a 0x30e43dc8025043a 0x17c465480630f9e 0x95c14e81fc81c7))) (q (q (w 0x8743e787b9100a 0x30e40318ca901c6 0x1a1c0b6802081c7 0x186c0a98337003e) (w 0xf6c03480650c56 0x1de200fc37f067e 0x941fd801f13be 0x30e43dc80390176)) (q (w 0xa401a87f90f52 0x36406e809d0166 0x7e23287cf01c6 0x285403180cb1951) (w 0xf0a010c46501ba 0x201c15c80a51952 0x55440087ff0df6 0x119434186630352)))) (q (q (q (w 0x8201cc7fd004a 0xe63e780390052 0x1ee400f80210fc5 0xc9c1aa40219872) (w 0x6a41b385ff04fe 0x1961bf86b317ee 0x19440085111799 0xe424780210052)) (q (w 0x1f3c3dc80250f52 0x8661c801f0fc6 0x8cc0cd810b0321 0x94445280630cfa) (w 0xd43bc80dd0b6e 0x7c3f180211242 0x30e423287fb0f72 0x17fc3c24021808e))) (q (q (w 0x16ac45183c5177a 0x259201cc249004a 0x5a42b24047870a 0x14ac296810108da) (w 0x15cc5678b6f0d46 0x329c2e4852a80cb 0x9342af806506e2 0x23a4389872f04aa)) (q (w 0xf3c2dd85a30e3e 0x534113829880cb 0x21640a18615156a 0xbf4127824b05f2) (w 0x8ac3d440698cce 0x1774586871e8197 0x3ce2858cc481c7 0x1ca42bc82070b2d)))))) (q (q (q (q (q (w 0x1c2fc416d8d46 0x6c4394007800a 0x6ec3d440198032 0x1de4232808c8037) (w 0x6460a18b8c811b 0x292046c08d0ff5 0x77c26e40a58572 0x45c74a823503ff)) (q (w 0x23622f808c843b 0xc14180816905d9 0x209c41c82630c16 0x2d542e98319183a) (w 0x98c069834882d3 0x206441187d30fce 0x1a4c1bf86c502d2 0x1fdc00785a30e5e))) (q (q (w 0x27e448a422b88ca 0x274c036822b0022 0xdfc362808d001e 0x209a115c4650fee) (w 0x2d5460e80f10ba6 0x234232837d001e 0xa1c5a9882284ab 0x95400887b900da)) (q (w 0x1b1404687f70456 0x205a115c46506fe 0x1a942c9826307ca 0x205440588090fca) (w 0x274a13fc4650be6 0x1b140b44287811a 0x168c397869306fe 0x1194008827f001e)))) (q (q (q (w 0x29944124169811a 0x208c3f3856905e6 0x9fc0b488e11032 0x1cbc04685f30022) (w 0x1ef20b4c4650b46 0x1b4143427f8bc6 0x5a43fb800f04fe 0x11941bf86c5011a)) (q (w 0x2dc48587b882d3 0x5a43fb82550022 0x2341bf86c50456 0xf942c9416988ca) (w 0x118c0b4422b8be6 0x95615a813082d3 0x2372143c2b50605 0x98c2c985af0b96))) (q (q (w 0xa6c11588068537 0x20143f1808d04c6 0x10fc3cc422b8022 0x8ae11587fa8537) (w 0x8ae1158a1d14ed 0x5220cac1950211 0x23440282570be6 0x1fdc3dc806d02d2)) (q (w 0x1de422f84650456 0x5a42f9859c82d3 0xa7631181688457 0x5a423285531d71) (w 0x5147808cfc8543 0x209c05585ff0d4a 0x1b1422f8b550ba6 0x2343fc846506fe))))) (q (q (q (q (w 0xa8e231800f115e 0x83e1518107041d 0x1f2c3d4806d0199 0x17743528e710192) (w 0x5a404685f50bfe 0xec42b085968193 0x1fa43df806d04a2 0x322066c37f0d8a)) (q (w 0x34066848f041e 0x22bc0b4851b0456 0x326046845f0546 0x207c1ac819b13fd) (w 0x1ef42ff85dd114a 0x8ac06487e71032 0x117c1518169011a 0x1ea4442806a8193))) (q (q (w 0xac40cd8b1905ca 0x1b9c34d8301060a 0x106475c84430492 0x11942f98553116a) (w 0x29dc4038169011a 0x117c3fd808d0d4a 0x1ae0b4800d0212 0xac44d781df1499)) (q (w 0x29446e85970faa 0x1efc418806d04a2 0xa2415085d90fd2 0x22bc04685f300d6) (w 0xa8c00680c908be 0x1ae23187f902d2 0xe52064c5ff1091 0x289c21483611326)))) (q (q (q (w 0x164c2ee88d30d62 0x206c18e85b90b86 0x23414e88070d4a 0xa8c232806b0fee) (w 0x1ae231845f0ff6 0x1ae035845f0c61 0x652066c86f104d 0x3c3854195916a)) (q (w 0x296c771420f82d2 0x24e451a89330212 0x3c006808d0b26 0x1ac107816908c6) (w 0x234c4e9420f8ff6 0x8ae13f85b900da 0x656231800d0329 0x10640ca8449100d))) (q (q (w 0x1fdc107822b0b26 0x234035801108ca 0x21ba0cac16908c6 0x6543df882700da) (w 0x1ac00887f7011a 0x338a0cac20f08ca 0x7fe2fa85f303fe 0x7da0cac45f0329)) (q (w 0x3c11541f7836e 0x443fb808d08c6 0x22ea107c46500d6 0x342fa84bf0c6a) (w 0x9f434e830c8457 0xba414f830e84ff 0x20ac58188288513 0xa240de88191062))))))) (q (q (q (q (q (q (w 0x7fc13f81091d3a 0x1bfc33e88d30762 0x2342dd85b70b72 0x11943fb87b900da) (w 0x118c1158011001a 0x5a40358195041e 0x1ac13f816883ff 0x11cc5f9422b841e)) (q (w 0x19f445883590466 0x5e42db837f0a8a 0xc3c49c82490f52 0x72c4298311025a) (w 0x1b404685f51b96 0x7fc00887f70f72 0x3411584650212 0x1ac0b4820f08c6))) (q (q (w 0x5e600881f6825b 0x26ea0e5c5531645 0x724573844501de 0x1ea4008819b09ca) (w 0x24e43a2812481df 0x3bc18782e705a6 0x65404681790396 0x4240ff806b0fee)) (q (w 0x5a400684650456 0x3be0968463041e 0x3bc14481bd0199 0x1ee4036808d025a) (w 0x1ac00887f7032a 0x1194115810903fe 0x118c1078169001a 0x4ca035c77908be)))) (q (q (q (w 0xac4466408d85ee 0xf1c1e686a8819b 0x293c18e8b7506ce 0x1ac13a84b681df) (w 0x337c0ef8372824b 0x1fdc1e781091082 0x1ac013812508ca 0x4b41528b14825b)) (q (w 0x4943fb85d3078a 0x1dc2dd8963004e 0x4963fc806b08ca 0x1ac0138bc104d5) (w 0xc742b38c5c825b 0x38140ef810b0092 0x41c09682790d76 0x1fdc0558077024a))) (q (q (w 0x11942dc873500d6 0x4960078e9d08c6 0xc746848b0d0931 0xa45cf412d8bea) (w 0x1fea096c1bb025a 0x1dc4e54125824a 0x1ff2099c06b004e 0x6ec60d810b025a)) (q (w 0x1acc39a88af0266 0x1ac013837f0b72 0x2dfa092c00f024a 0x11467f85dd0ba6) (w 0x1fdc74e84630156 0x494035802708ca 0x174c40c412d801e 0x4ce3fb8463008a))))) (q (q (q (q (w 0x4b44138465024a 0x17fc41a4125801e 0x210419a8a4e825b 0x5a61e7873109a6) (w 0x16aa0cac5ff0289 0xf140b48279098e 0x1ac0138daf08ca 0x2ac40088af0bfe)) (q (w 0x1acc035846300ee 0x1194007812506fe 0x85c70241bb9d3a 0x12a413c82410b4a) (w 0x17e424a882f0216 0x202c035831d0e6e 0x6f62dc873508ca 0x20bc08582791411))) (q (q (w 0x6f418e87370bf2 0x20a4413882b0476 0x1cd403581bb1016 0x119400781250b72) (w 0x1140ca41bb9d3a 0x11940dd87f7024a 0x258c1e58844824b 0x119409941958b76)) (q (w 0x6ec092800f104e 0x17d40e38192824b 0x77c1b989bc8267 0x17e408582470266) (w 0x1ac03b87f7004e 0x3c23284630156 0x1fdc18e81250ffe 0x3c23284630156)))) (q (q (q (w 0x17e4014887a8267 0x118c2fa831d07de 0x1ffc3fb80270266 0x119423180ab00d6) (w 0x1acc4b18e9d001e 0x4ce3fd837f0b76 0x1a9a0c9c5d31379 0xccc4f481bb895a)) (q (w 0xd9c24a838d0706 0xc741d789d3149e 0x1cd41bf86c50d66 0x33fc0a284870b72) (w 0x118c02280ab0326 0x1fdc007806b004e 0x3a743ff813308ca 0x1fe2007c7fb024a))) (q (q (w 0x23457b40ab8cba 0x22e42d18693119e 0x4ce5e781258b76 0x5d2007c45f001d) (w 0x26443fb4145886a 0x9c007867108ca 0x24e20c9c46300d6 0x1ac3fb82ab0d9a)) (q (w 0x11940078193016e 0x9da007c45f08c6 0x12ac03241938572 0x17cc4f281fc80cb) (w 0x6f60358027001e 0x3c03580771059 0x17cc00781fc838f 0x23da0e3c1c70393)))))) (q (q (q (q (q (w 0x17cc4bb81091782 0x1ac013804f001e 0x13e0e3800f037a 0x20e40b4850309c5) (w 0x11943fb85f5079e 0x1b620b4c04f037a 0x211c41c884106ce 0x21d440041cb9046)) (q (w 0x149c2b381cb0ffa 0x36bc08481690c52 0x9c00785f300ee 0x1acc0e387f700d6) (w 0x6f4027846506fe 0x23dc00785f303fa 0x65a0b4c00f0be6 0x42c4ad8763006a))) (q (q (w 0x12ac2d189790e26 0x1fa4413882f1056 0x6f402781c702d2 0x13e03580270bea) (w 0x13e02780110391 0xfc20b4c00f0c46 0x1fe440385270572 0x3c2f987e30f9e)) (q (w 0x4220b4c7fb02d2 0x2bcc18681b70d3a 0x13c0068169050a 0x13e0358027001e) (w 0x16520b4c00f10c5 0x26344f34197801e 0x13c0cb804505e2 0x17cc53688f6808b)))) (q (q (q (w 0x2c4746800d001e 0x13c007804502d2 0xa1447b400d8ff6 0x3c03585f31ace) (w 0x1d0c13d400f816e 0x9c027800d001e 0x15dc1a1400d80d6 0x9e326811c801f)) (q (w 0x1232006c4630019 0x29ac0c3404594c2 0x117c006404f8312 0x1ae13180d2801b) (w 0x29e2069c12f004d 0xbb208ec7d50e7e 0x134c78a8099065a 0x26641182531032))) (q (q (w 0x5a60d9837508ed 0x65e1b383d50a61 0x6de1ad842d08e9 0x65a0dec5bd17cd) (w 0x6c401341c78e26 0x71a013c2b50566 0x3a0a0e3c693050e 0x9c02f41c9912e)) (q (w 0x7de0068e54804f 0x285c35383d911d5 0x54414c41ff836e 0x2cc4463861c841f) (w 0x8ae25c871e842f 0x8d2120c269118d 0x2bdc4034247852e 0x94c0ac42698f9e))))) (q (q (q (q (w 0x10ac177426b8fa2 0xb0c080861d0d46 0x9de00680b484eb 0x291a13dc00d0e99) (w 0x9fe38983d907ba 0x2dd450b83d9148d 0x9a143c3670bfe 0x7ac531825317ee)) (q (w 0x168c34988350f82 0x1732013c5b90c3e 0x26a43528a1707b2 0x1f843e98569083e) (w 0x168c39e86db0fbe 0xa762b4854c8513 0xa7e0a884f309b1 0x2d600680b5109d))) (q (q (w 0x165c3058eef03b1 0x2d43e581eb04a6 0x1cbc42788491a2a 0x397c43940b58b46) (w 0x1cac2bd829309b2 0xacc15a861d0e1e 0x13620ecc5b91282 0x962150c15102d6)) (q (w 0x15540ec8135025e 0x12ea097c48711ba 0x31f4298816f82de 0x12ac12d826105ee) (w 0x1b3c03d87f684b3 0x98427a84f70202 0x1c445c4876908a6 0xf14349872f0ac6)))) (q (q (q (w 0x1f6c43a85a30956 0x1b1a03dc5690fae 0xcf41958b9107b2 0xa6a12dc6070b26) (w 0x1cac33c42618876 0xf14225429b8c3a 0xa961e28b248547 0x168c2ff827f16e5)) (q (w 0x20e432e882284ff 0xa419a83c8854f 0xabe45084388557 0x943fb83d30309) (w 0xb0e0d88304830b 0xb563e989a90fc1 0x16a2161c24f0585 0x29f45128af70952))) (q (q (w 0xf1463042e58572 0xba60068a5c85cf 0x121c09782a113ed 0xbbe092884285db) (w 0x19ba179ca591075 0x7ee2d1871303f6 0x20d44d88ac91079 0xbb617682e085eb)) (q (w 0x1fe2181c2e71099 0x2b62182c80115aa 0x7f218cc3f714f2 0x15a441143278022) (w 0x1ffa19fc557104a 0x346704349911e 0xdc60068bec86ab 0x198a1b6c36d0ba1)))))))) (q (q (q (q (q (q (q (w 0x1fda123c117048e 0xffa032c02500ca 0x16cc1b84375801a 0x79415d866086e3) (w 0xde629e8be68577 0x25821bdc0df06f5 0x7b40f1837b0646 0x178411a857d095e)) (q (w 0x1f643da87d7022e 0xc8e2dc87350c3e 0xdee3eb865d0fa5 0x84c3ef437d933e) (w 0x4f2109c1170eea 0x219a1c1c0710df2 0x23c4186438582a6 0x1a5c04e82b101b2))) (q (q (w 0xe4600681eb1212 0x3620f3c1e70d19 0x924031830d019a 0x340f58be5046a) (w 0x4f405f86d6875f 0x4743f043b1810e 0x8f4187411d8fa6 0x19dc014819b01b6)) (q (w 0x5542db866712ce 0x2484573423d801a 0xeba1dbc8370c0e 0xee63fe87cf022e) (w 0xc421ddc3cf0bfd 0xf060bc81c51b92 0xf0e2db867d0771 0x1ea21e9c0351701)))) (q (q (q (w 0x25241d743c38786 0x16dc33e80110fa6 0xc440a0828887ab 0x147426681c50782) (w 0x16dc33e850f0df6 0x310c18841418786 0x5060a087fa8513 0x27bc038806f0225)) (q (w 0x1f841bd83610d4a 0xe241bf86c505aa 0xf3c18c80c88227 0x12a04ac1c9012a) (w 0x1fdc24486ed1c1a 0x25440638557057e 0x19f40f5848f0ad2 0x12e2dc89410b6e))) (q (q (w 0x3260f5813d067d 0x42413e86ab0619 0x9f66e084bf0d6e 0x237c63980cd082d) (w 0x512066c00d0b66 0x97c5138339000e 0x293c4258b75079a 0x1f6c426891f063a)) (q (w 0xdfc45886b30fae 0x79e0f381f0828b 0x1464250813f1a1d 0xe441d787a90216) (w 0x4fe2db86250cfa 0xebc3d4810b1a21 0x19f43ff83910633 0xa2219cc5b70c4a))))) (q (q (q (q (w 0xa2600881c50a26 0xe443e7433f8f52 0xf6e0e28c6e8787 0xebc3d4810b1d61) (w 0x18943e783e58722 0xfa63ff85b70cfa 0xa0650d828105bd 0x114038821d02e9)) (q (w 0xc7474a890d15e2 0x19f429e84cd022e 0xfbe2dc87350b6e 0x30cc43687c71861) (w 0x17fc1e283bd129a 0x22c40bb87ff1002 0xd9c3c343bd86fe 0x23140848281110e))) (q (q (w 0xef43fb81c90832 0x5dc2a4837f1162 0x97444787a88503 0x1fc579819b031e) (w 0x2854059802901b2 0x342db86670022 0x22c41718b74831f 0x3094506425d86fe)) (q (w 0x207c352833510b6 0x2543fb825d1092 0x1ffc1bf86d51162 0xb8c3034095801a) (w 0x1e7a12ec01f15ce 0x247c56c88490222 0x1b5462b860716ea 0x16dc312837f1162)))) (q (q (q (w 0x76a171c5a30e7a 0xf1411041db850a 0x76e0ed8ae70bba 0x1fdc0ed8d2104e5) (w 0xdfc45882e304ba 0x8f204ac0950ffe 0x1ff43d481db822e 0x1d3c3ff82890f9e)) (q (w 0xda110c00d0a92 0x7c38b88ad0ce2 0x3405c8946803f 0xdc1068716806f) (w 0x7e1bf88b1003e 0xde42981d11225 0x1b0c48a83fd1291 0xa343d4878d047a))) (q (q (w 0x164c15882190486 0x2a8c0ea8adb06b2 0xdc38b8273193a 0xdfc36288b1023a) (w 0x1fdc3fd87ff0022 0x134c08887a2806f 0x189439e818b079e 0x168c0d185930daa)) (q (w 0x315c3fb837f0b6e 0x8843ff801f006e 0x97c3fb401f8ff6 0xc441248c611b4e) (w 0x19f4389852f0336 0x168c30383c50d66 0x1f3c2ff837f0b6e 0x13a4118803786ce)))))) (q (q (q (q (q (w 0x20043fd8b8503de 0x142c1d58416823b 0x88c659418b801a 0x237c0e185eb11e6) (w 0x1ea427482eb061e 0x39541c88037131a 0x10642db86250cfa 0xdfc45887fb16ea)) (q (w 0x200408e87ff0f9e 0x13ac01b41a3801a 0x1ffc3fd81a3100e 0xa0201bc801023a) (w 0x2dd420c870b1caa 0x4741bf88b10ff6 0x68e00680371002 0x68c04a850b081d))) (q (q (w 0x22c45ba8419006e 0x1fec400811d06fe 0x24440614037801a 0x16f40a08bcd038a) (w 0x2e1428784e70a02 0xdc1f480370022 0x34285871c812b 0x1e4c429826e8187)) (q (w 0x1fe400f81111b82 0x1b54312873d0186 0x201c1bf85b70b46 0x2541bc87ff0442) (w 0x1c9200fc7cf006e 0x12242ad40378862 0x4765ec8234812b 0x15fa0a0cc610fed)))) (q (q (q (w 0x10c41608a1f1bca 0xc9a0d1c5a30e7a 0x52c41241c58a92 0x4443b0414b8f16) (w 0x1212088c76f0ea6 0x3423f420d801a 0x88600684828433 0x1042111c00d0829)) (q (w 0x3406e4231801a 0x36600680d881bb 0x36a06bc00d01ad 0x3452140db801a) (w 0x9be00686f284bb 0x3162139c00d1201 0x3468e4281801a 0xb060068d24851b))) (q (q (w 0x2742175c00d1a51 0x3470a43ab801a 0xfa60068504877b 0x34ca0c6c00d0319) (w 0x345b243f1801a 0xfde0068cc487e7 0x2562062c00d0189 0x3407943fd801a)) (q (w 0x1e3c1b48d30801b 0x158a079c7e10eb2 0x7ac2b48be507be 0x26741dc87a887bf) (w 0xc9a1ffc5b70cfa 0xeba193c3ff0b62 0x189433e83911bd2 0x1cdc40243ff8b6e))))) (q (q (q (q (w 0x1782200c7fd0ffe 0x1f6c3eb87df0956 0x16e439a801107fe 0x10646968c2887ff) (w 0x1ffc04b8355066a 0x100e3d487cf0ff2 0xdfc36a88db07fe 0xdac36c43ff838a)) (q (w 0x1ffc400875d0ff2 0xc9c1ff440b8ffa 0x8fc3ee43ff803e 0x103e04e87dc847f) (w 0x1ffc0f583730fed 0x1f3c3fe87f9074e 0x16e44a0870b11b6 0x7c1ff858b064e))) (q (q (w 0x10462558ca487ff 0x10563ed87d70fbe 0xc740378071011d 0x1acc3e9837b0ba6) (w 0x105e1bf86d50d8a 0x20e448d81cd1075 0x230c5c241cd8fae 0x1cd42008800883b)) (q (w 0xdac53e44018b72 0x70c3d444218956 0x20941b583408387 0x21a211c76f19fa) (w 0x108c4244427813a 0x10641b589dc8847 0x25c214c3550eba 0x201c3ff81db0f52)))) (q (q (q (w 0x1cf43e788010ffa 0xffc20e85a30e26 0x144c1ed43ff803e 0x84c1d7837887b7) (w 0xa406d4213822e 0xde43ff442d813a 0x1ea433e83b903b6 0x1f3c3fe82890b6e)) (q (w 0x145c3d4428987fe 0xd601a87a887ff 0x176a0dcc1b90f51 0x5ec5e6443582f6) (w 0x10e662487a8886f 0x1ea2221cde10f51 0x6943d44445930a 0x5ee0bd89b8834b))) (q (q (w 0x1ea2223c9770f51 0xba43d443ab8756 0x11266f787a885d3 0x1ea21dec3bd0f51) (w 0x24843d4444b8e86 0x6360c687a8889b 0x1ea2227c96b0f51 0x261c3d443f187e2)) (q (w 0x59e0b387a888a7 0x1ea21bac3750f51 0xfdc3d44455950a 0xa4614887a887ef) (w 0x1ea222cc9b50f51 0x19c3d440418082 0x85610a87a880cf 0x1ea2121c2430f51))))))) (q (q (q (q (q (q (w 0xa3c3d4412b8256 0x3f607e87a8851f 0x1ea2006c00d0f51 0x5e43d4445b9b46) (w 0x25e04b87a882f3 0x1ea21dbc3b70f51 0x3343d443d387a6 0xf061e087a8819b)) (q (w 0x1ea222ecacd0f51 0x943fb43db87b6 0x118e4c6840688bf 0x7361d781170399) (w 0xb7e35c843f05bd 0x1cd440284111001 0xaf400f845f0b72 0x39f45cb44118ffa))) (q (q (w 0x201c3fd8801100a 0x104400f846588be 0x10c4559879a88d7 0x20ec1e78a9b0832) (w 0x11ac4138839106a 0x104400f845f0b7a 0x2e409d8bde8863 0xef41e98449040a)) (q (w 0xfea09dc3ff02f2 0x1140388033048e 0x16e439a890d1d2a 0x16dc33e811715e2) (w 0x16dc33e81cd040b 0x2f5a0e6c5b91282 0x20d440d883b06ce 0x10c423588271072)))) (q (q (q (w 0x91e00f845f0822 0x2f5c40343d38df6 0x8143ea43fb8ff2 0x91a208c01f08be) (w 0x2aac4984431837a 0x16dc33e821303a2 0x117c0ea813b137e 0x10c4123850f003e)) (q (w 0x1acc0e684f083a3 0x1f52109c45f06fe 0x74419f8213039a 0x133400f845f0862) (w 0x2a9a0e8c3d3048e 0x9245eb871f06b2 0xf3c28781d50622 0x1d941b48bd683ab))) (q (q (w 0x20ec218881b03aa 0xf4c0e888271072 0x74600f845f048e 0x19f438583af0f9d) (w 0x1ff40e881170b6e 0xebc10241d5857a 0x117c2db867d0f9e 0x1ff42668117003e)) (q (w 0xe2416e420581fa 0x36403187f90427 0xac44c48247813a 0x16dc3128285061a) (w 0x2b7c23942dd83d6 0x1b6c3e782dd0696 0xe2a16ec45f0b46 0x117c1b7803b0922))))) (q (q (q (q (w 0x20641d7813d104e 0xb743ea882b0ec6 0xdfc33e89410d66 0xb3c57385b70b72) (w 0x117c1ff83c10276 0x8140ea81d1003e 0x1bac05f80868077 0x45c08a84891076)) (q (w 0x36209dc3af027a 0x1f84031841f081e 0x19f41ea813b06fa 0x4ee2dc89410b6e) (w 0x12a41e28af515ad 0x247c20f8ca508e6 0x1b6c3eb87d30fc2 0xb762dc87350b46))) (q (q (w 0xde416e83ef0ff9 0x104209dc4cd0276 0x1f544138bf3075e 0x16dc33e84cd0022) (w 0x81401d813b0076 0x117c01281d103aa 0x100422f403b803e 0xb7c22581088277)) (q (w 0xf6c09d8177012e 0x4ee00f803b1306 0x4ec19f84650ff9 0x2b243fe413b803e) (w 0xcfc38580cd03d6 0x27ca066c5b91282 0x5de06583bd0166 0x2004199861b0375)))) (q (q (q (w 0x12541a8839b071a 0x46c15685570ab6 0x250439a8487063a 0x1acc2dd86ff0b72) (w 0x19f41d781eb06fe 0x63c6ea41bb8b6e 0x2b9c3fe81bb0c02 0xcfc3e780cd02ee)) (q (w 0x1ffc22f80250276 0x33601d801f0ff6 0x33422f80970815 0xec00f898307b6) (w 0x206c032881e8277 0x25c2118ae717ae 0x3343fd87ff0396 0xec09d833f08be))) (q (q (w 0x1fc06e4177803e 0x9400880cb006a 0x66c4d088008197 0x2774400418f95e6) (w 0x108c573818f0696 0x1ffc19f81770196 0x168c39e87130ff6 0x7c22f803b019a)) (q (w 0x76c3e740cb8276 0x1ff401d87ff0196 0x26fc22781088077 0x24c22c81c3006a) (w 0x16dc33e83188197 0x33601d87cf08e2 0xfa44c183db027d 0x2efc1d7413b8126)))))) (q (q (q (q (q (w 0x16dc33e800d027f 0x24c43c400d8126 0x51a0ddc03b02ef 0x444014836907f6) (w 0xf6c66e8243089e 0x18942d1873d0376 0x24c2dd89030b6e 0x1f3c09d800d08be)) (q (w 0x3343ff87fb0196 0xfa209dc01f0076 0x24c3e780cd0672 0x69408441478076) (w 0x1e920d2c45d146a 0x2754088818f01d2 0x9f40a38ea5034a 0x1894481800d0276))) (q (q (w 0x16dc2dd87130e7a 0x1fec06587cf0b46 0x7c04980cd0ffe 0x77c330400d8076) (w 0x3342065c2bf0482 0xea066c89b057e 0xb0401d40e99aa2 0x2d4c11480c68223)) (q (w 0x1f843e985690dca 0x16e4469873f0fbe 0x186404e83848277 0x51e031806f01b2) (w 0x51c10d80bf0ff1 0x32408a84890dd6 0x2504088813b075e 0x942db85b90cfa)))) (q (q (q (w 0x7c006848f08be 0xec23880e9099a 0x364213877c81d3 0x369c0a5806300da) (w 0x1962036c249050a 0x1b418682b1048e 0x19f40f585b911a6 0xec4418406d8b6e)) (q (w 0xebc08a806d1032 0x16e433e89410f9e 0x34247845f0b6e 0xb046a8801f099a) (w 0x7e01d80e908e2 0x16dc33e86250785 0x1b6006801f0ffe 0x1b416d40e9838a))) (q (q (w 0x446182880680db 0x9403fc07f01b1 0x16ec37f81108277 0x1ffc07487cf00da) (w 0xec625800d003e 0x1ffc3e7823d0216 0x443dc800d003e 0x2eec6b08178801b)) (q (w 0x12ac19388070a1a 0x1ff44028b851002 0x73200fc28908be 0x36dc19f84e70b7a) (w 0x1ff422f801f0a1e 0x7e3e784cd0512 0x16f4403804b0ff1 0x145423884e70b62))))) (q (q (q (q (w 0x1f3c2668805003e 0xf041dc8378803f 0x16dc33e8327083a 0x4fc238401f803e) (w 0x16dc33e801f0a2a 0xcfc201401f8f9e 0x1ffc3fe88db03b6 0x7c1bf86d50f9e)) (q (w 0x1084400403b801a 0x76c04b833f0eba 0x1ffc40287fd100e 0xee00f803b0f9e) (w 0xbe1b5802f0809 0xec049845b1a1d 0xe44085898307b6 0x1f3c3ff84a3075e))) (q (q (w 0x7c2db86250cfa 0xf14240404b8022 0x1d1c372806d8832 0x189433e83e481d3) (w 0x17c443c41118b6e 0x13ac13280e911ee 0x3a640388051002 0x10dc29d858907b5)) (q (w 0x7bc07485110222 0xec02587cf0ffe 0x7c2d187130e7a 0xe4201dc00d0022) (w 0x12e2db867d0c4a 0x1f3c46d870b0806 0xec1bf86d50ffe 0x2002088c00d003e)))) (q (q (q (w 0x62c3fc413f8852 0x25c0aa804b15aa 0x20040888807027e 0x1cf438987ff0f9e) (w 0x7c2dd86ff0b46 0x76c19f400d801a 0x1ffc0068cd90ffa 0x1ee400f803b0f9e)) (q (w 0x117c13f400d8022 0x283c3ed401f941e 0x3a2a01dc7d50fae 0x2f942aa810b0336) (w 0x212a025c5b70cfa 0x5ac527808b002e 0x1b14399845f049a 0xe2c00f87130d66))) (q (q (w 0x168c1bf84ab04fe 0x1fac3f487ef123a 0x4846be4017801a 0x34200fc5b1044a) (w 0x2c74453409787e2 0x18c00f8097022e 0x19f444982530b2e 0x8fa04bc1eb0b6e)) (q (w 0xffc06c8949013a 0x25c00f845f09ce 0x165c33e80631126 0x1f3c0f585b70b76) (w 0x894006801704a6 0x5e2d885c5099a 0x14bc15a84ad09f5 0x236046866f0716))))))))) (q (q (q (q (q (q (q (q (w 0x5e37d80171009 0x25bc5fb844d0eb1 0x2c9422f87f702d2 0x1f5c3ea803b0b46) (w 0x1da43e687df0fb6 0x60a01dc00d044a 0x11c333814d033e 0x11e08b84ab0b6e)) (q (w 0x6c40d682b30535 0x168c53188dd0e5e 0x343f1409784a6 0x1fba00fc01f0223) (w 0x343e687eb008e 0x45c18e868a8243 0x20041e782530956 0x7c22f81210ffa))) (q (q (w 0x4862668017057a 0x1f5441380471055 0x133400f845f0242 0x3a5200bc2bd002e) (w 0x19f439a8af1008a 0x201200fc5b70b72 0xac43374017802e 0x16c45f38016808b)) (q (w 0x20c4143883a802f 0xae436d87131092 0x94c01d88dd0b46 0x48600b84cd0222) (w 0x1fa43f780650fe9 0x1bc2032c00d0fd6 0x194129845f079e 0x6aa09fc0170242)))) (q (q (q (w 0x2b4415c85730aea 0x215c4188397030a 0x1cbc39e813f1056 0xec2d186930e26) (w 0x4840328225001a 0x2bc4034403b802e 0xee01d880480d3 0x1c7c090c0210e7d)) (q (w 0x22cc0d784b30eb2 0x237436d806103fe 0x1f5c3f08a630b46 0x201a09fc253001a) (w 0x94c46e4147802e 0x44409f81470572 0x198a09fc7fb002e 0x27414b80d70052))) (q (q (w 0x3461a280d081af 0x35c4a9829301c1 0x224c119806300e2 0x16dc38f867d0966) (w 0x117c3f0883b022e 0x674026414784a6 0x8cc02a81f30592 0x19f425985751126)) (q (w 0x16dc38f86e50b5e 0x52e12987d7022e 0x1c4070c0d701c1 0x45c449823300c6) (w 0x1340d085b70cfa 0x2f5c1ca416984a6 0x2e54194832d0d42 0x15d40ce81690972))))) (q (q (q (q (w 0x16bc02686c50ae6 0xf3c1bf871f0dca 0x52c0b4c2b904a6 0xf3c28e8017028e) (w 0x4fc08880d108be 0x20143fd800d0076 0x1c40d080e0802f 0x8cc026822f00c6)) (q (w 0xa8a01dc5b70cfa 0x1f8c12985430882 0x94c5fb811e81c3 0x1bec00680e10fc6) (w 0x5e15e85b1002e 0x5c088825304d1 0x1f9200bc5a30d26 0x18c1d683c5077e))) (q (q (w 0x15a44b6823510ea 0x25042db867d03d6 0x3862dc87351252 0x1f3a08fcbf70fc5) (w 0x45c11781fd03d6 0x94c2db867d044a 0x1ff42d882bd0222 0x1c40478824827f)) (q (w 0x2f941ef849300de 0x1cbc20b80c91b4e 0x1acc2db867d0b46 0x16e44a0837f0daa) (w 0x1bc429e85bd011f 0x44412984e70ffa 0xffc09f801708be 0x324248871e828f)))) (q (q (q (w 0x250420b808f17ca 0x16f42db85b90cfa 0x94c27387fd06f2 0x51c09f845f0222) (w 0x382047c3ff002e 0x1fbc3fa8047022e 0x11e00687cd0fd6 0x3263f085690c25)) (q (w 0x45c1d4896d1075 0x3245f281eb1b4e 0x19f42d1872f043e 0x3262dc89410b6e) (w 0x35c4a98153003d 0x8cc0318071082a 0x16dc33e8117045e 0x94c06485b90e6a))) (q (q (w 0x4fc04784cd008e 0x20ea00fc01708be 0x7c3eb88351c7a 0x168c349804704a6) (w 0x4fc00b845f099a 0x2f943e74017811e 0x19f408b811104a6 0x143c167808f0b6e)) (q (w 0x5e40287fd002e 0x8d457880711791 0x11e149801f822e 0x1a0c43f80150515) (w 0x7c325408f8fae 0x82404781eb056a 0x6a45fe82c30e2a 0x19f433385a30d26)))))) (q (q (q (q (q (w 0x7e2dc89410b6e 0x8d41e2825f0281 0x7ac08b85ff16ea 0x1fac3f487ef123a) (w 0x168c36d800d0f9a 0xdfc35985b70cfa 0xe2c0b7852c8193 0x171411280390952)) (q (w 0x8240d485a30e26 0x35c00f87f681af 0x294c5fe82c30e2a 0x168c34985c50b16) (w 0xfac63040d78192 0x4fe038860c81c3 0x3843fb814795e2 0x2ad448682510f0a))) (q (q (w 0x2e841e58be5046a 0x32406b88350fb6 0x16dc33e8667044a 0x5c15e84cd0e16) (w 0x57c02a865a8193 0x8cc00a800302ca 0x1a0c43f8be5045e 0x43432540d7822e)) (q (w 0x7ac15a8be50566 0x6a418580d70fae 0xa640a6864a8297 0xa403180dc82bf) (w 0x7ac08b884b046a 0x1f343f587e90fde 0x1acc2db867d001a 0x35c185416b86fe)))) (q (q (q (w 0x1b2c51740d78352 0x4fc30a416f8faa 0x7ac578814d046a 0x35c127824b02de) (w 0x45c341887f002a 0x57a09fc1a9099a 0x52c17c824f0496 0x133409f87d703d6)) (q (w 0x16c42e280170b16 0x1a45f2413f88be 0x1f6c0afcba100d3 0x1a4c112816b027e) (w 0x19f433385a30e26 0x16e44a085b70c4a 0x1c2c064845f057a 0x7c11b40c9802e))) (q (q (w 0x5c2e2858b099a 0x32400687e31002 0x92c04740c9857a 0x5cc0d48bfd0586) (w 0x1a4c00687cd0fb6 0x23e2db86670b46 0x2bc411a80030c19 0x192c30a81170d06)) (q (w 0x92c1638299029a 0x6a40a582f9049e 0x57c001c1eb08be 0x32422f87cf0fc6) (w 0x162c2668225001a 0x199c2d186930b8a 0x25042db86250cfa 0x1c2c00b82bd0b72))))) (q (q (q (q (w 0x246411a40c9802e 0x201a09fc5b70cfa 0xd43b7414b824a 0x2342aa804b0366) (w 0xd9c2ff8b75073a 0x494418883b1092 0x1b6c38986250fc6 0x133400685a30b6e)) (q (w 0x12e3e783ff0192 0x1fdc046c3eb027d 0x7c3c58125822e 0x162c5e78a531076) (w 0x57e0f585a30d26 0xf14077813f0fed 0x247408b85ff1352 0x7ac3f587ef0fea))) (q (q (w 0xdfc35985a30db6 0xdc20f80ae827f 0x18cc27c805309fe 0x1b040ce81a10496) (w 0x2ad411a81b7121a 0x2e8415c88cf15ee 0x4fc0af8849106a 0x1b6c39e86670cfa)) (q (w 0x168c2db81eb0d26 0x34025888b011e 0x32400b84cd044a 0x89410a8452806f) (w 0x4fe10a80da8097 0xdc00683ff0095 0xdc0b5845e8097 0x2bbc69e416b8096)))) (q (q (q (w 0x92c48f8ca5145e 0x1f843ed80d7049e 0x32426687d50fae 0x1b6c349803708be) (w 0x19f433385a30e26 0x12c2dc87350b6e 0xc424416f82d6 0x19f433385a30d26)) (q (w 0x16e44a085b70c4a 0x60e03180d882f3 0x1834376838d0129 0x45c08a861d0c2a) (w 0x165c11a824f0496 0xb1c0a6809d0306 0x5e415c8a590d82 0x25040b5816f03d6))) (q (q (w 0x16dc2dc867d0c4a 0x133401b845f0096 0xde06480170b16 0x1f3a025c3e70bbd) (w 0x44406484cd0296 0x5ae04e8182812b 0x201c3fc80870cba 0xdfc36280fd0ffa)) (q (w 0x32404a845f0f9e 0x1c4163860c812b 0x5be55a823515e2 0x2e843fb82b915ee) (w 0x8940af804b1092 0x19f433385a30d26 0x23c0f585b70c4a 0x324266800d0fc6))))))) (q (q (q (q (q (q (w 0x23e00b8095006e 0x13dc27a856f060d 0xd642b2857f0a62 0xfb4240820d0832) (w 0xbe4127824b0eea 0x1f6c06b81a904a2 0x343eb87e10f9a 0x168c39e87130d26)) (q (w 0x63e2db867d0cce 0x1c407d86110c7d 0x2bc411a890d0252 0x1fac3f7811701ca) (w 0x16dc33e8467001a 0x23c0c781eb08be 0x5c0648037012a 0x60c08e40e5899a))) (q (q (w 0x5e415c86c1013a 0x23c0c781eb01ca 0xdc04a85b70cfa 0x32400b858b099a) (w 0x24744d487e6806f 0xdc54f408f8fea 0x54c51c4037844a 0x1fdc57880710c1a)) (q (w 0x2ad4128878b011a 0x209408b8be5046a 0x16dc33e86671076 0x68c057409583d6) (w 0xa5435240c99032 0x168c39e8693083e 0x824127804681cb 0x199c337855510fe)))) (q (q (q (w 0x1f4a023c5b70cfa 0x3ee3ea87e11e5a 0xda04ac0950fe9 0xfc4079411d837a) (w 0xd143ac40f3963a 0x1bec3ea82d506d2 0x1f8a094c037023a 0x3437d81290296)) (q (w 0x340688037099a 0x18dc0574129806e 0x1964163806f00e2 0x5e62db86250b2e) (w 0x4a61128129153d 0x51e55a81470469 0x44c35282e70fed 0x322089c7d30fc2))) (q (q (w 0x8d4029863901ca 0x54c0be86c1172a 0xae446782490496 0x7ac04a8af714b2) (w 0x168c349800d0226 0x1fda064c5b70cfa 0x2e5407080bf00e2 0x8d43bf824b0d82)) (q (w 0x29457b82b9119e 0x20c440c8bf303d6 0x44408e80c90faa 0x19f42d18693044a) (w 0xdc37d80170b6e 0x1ba419d40c98252 0x12f407a8313062a 0x186c00086fd0c82))))) (q (q (q (q (w 0x8d4578813700e2 0x1144652873b17ca 0x30740f58117121a 0x1f343f587e90fea) (w 0x16dc312867d001a 0x1cd41bf86c50d66 0x622f80250b72 0x1c403780ad0fb9)) (q (w 0x3ec1bd841f066e 0x2522056c7d30fc2 0x93c12581150e46 0x2740c18da7046a) (w 0x296415c814d0d82 0x47405681eb012a 0x19f4112800d01d6 0x117c1bf86c50b6e))) (q (q (w 0x4a437d80c90002 0x5c2c580370a3a 0x2fcc03440ad899a 0x117c00080ad0faa) (w 0x133411286fb0192 0x19f401b851d0b16 0x5c09485b70c4a 0x1a674a87d68003)) (q (w 0x61128001153d 0x13343e786fb0295 0x51a056c111006e 0x296457b82c702fa) (w 0x47404a82b9119e 0x7ac08889cf0fee 0x199c33e86250f9e 0x1bec2d185b70d26)))) (q (q (q (w 0xdc00b800d015a 0x61128a9f0002 0x21c04ac16b0425 0x1f3c0f588070ff2) (w 0x6f437d80ad88be 0x2a7c01b80170002 0xeec3f74001844a 0x34a00bc7f30fd2)) (q (w 0x15545f282b50566 0x7ac2db867d11ba 0x32604e8166806f 0x21e2069c0b902cd) (w 0x1e5a07ac0010a2a 0x66c17f40fb9666 0x255a089c69b08aa 0x127c2b482b90952))) (q (q (w 0x36dc5c2880709d2 0x26043f187cf100a 0x34000851501ea 0xbec0c0885881eb) (w 0x36404e865910ce 0x19f4031806f17ca 0x7ac22f85b70b2e 0x189463c8690823b)) (q (w 0x4a615c869b0cfa 0x51e03881150469 0x1cc40ce82b30455 0x94c38a8a6311ba) (w 0x2414196871e8297 0x1c540a5882b0e62 0x8ba0a5c2530fee 0x16bc33e85671386)))))) (q (q (q (q (q (w 0x3d454f414d8b6e 0x6a429640f5844a 0x63e160800082a7 0x572047c08f0fd1) (w 0x1c545fe82c30496 0x1184099880682bb 0x3d400084cd0f9e 0x63c0568111031e)) (q (w 0x89421b80f501fa 0x89454f80010a2a 0x51418187f68003 0x2b63ea80010fb2) (w 0x20f442082871065 0x168c38986db1052 0x2cc502879281eb 0x5162d98223013a))) (q (q (w 0x63e1db81c90fed 0x281a0cfc0271071 0x51420c843f031e 0x168c36d8693044a) (w 0x68e00680ad0fc6 0x2b141e280ef0281 0x1b6c414883d1066 0xfe41bf86b30b46)) (q (w 0xea41058da68283 0x318439487f70af6 0xcf419583c50d46 0xe6c20c86070b26) (w 0x19f42ad8557028a 0x7ac2dd86ff0b6e 0x162c2e285b91282 0x92c2e041a58da2)))) (q (q (q (w 0x10fc13087010bfa 0x694415823b028a 0x1f8c0d1858b0282 0x7ac2d18693001a) (w 0x171400085b91282 0xacc4af4141815a 0x237408d8057035a 0x19f45f28da70aaa)) (q (w 0x168c34982c30b6e 0xc5c18d834080af 0x15c2c782511046 0x1b6c5628367055a) (w 0x155c2ad839b0b46 0x2adc0f585b91282 0x67c24385bb0dfe 0x48c0e5411b844a))) (q (q (w 0xa84460411b8236 0xb84596856d142e 0x63c55b811b108e 0x1bfc39a85a30db6) (w 0x155c2ad839b0b76 0x2504112819f090e 0x15a08dc1eb0b72 0x23bc4158123855a)) (q (w 0x67c243855b0236 0x16e44a0822501ea 0x3d60f585bb0dfe 0x2d0208dc02115cd) (w 0x92c3fb857b079a 0xf1455b805718c2 0xe6c5628b75055a 0x1b6c243855b0aae))))) (q (q (q (q (w 0x7ac2dd86ff0b46 0x5162c585b91282 0x1f241a0841b14a9 0x92c1b38b751656) (w 0xdc09681c71036 0x162c2d186db028a 0xbb441a41458ffe 0x25042dd86ff0e6a)) (q (w 0x2ef4630418f8b72 0x156c15687f700ae 0x209c40c823b06e6 0x162c3ff818f028a) (w 0x17140a087e301ea 0x16e44a08225001a 0x7ac00085bb0dfe 0x2cc05340f5815a))) (q (q (w 0x8c2053c00d013a 0x1fbc5ba81418832 0x5162d186db0fd2 0x2d40cf83df02b1) (w 0x894006871904d6 0x16dc33e85a30e5e 0x7ac00085b91282 0x15c12485a6816b)) (q (w 0x1b6c56282ad078a 0x156c2dd86ff0b46 0x250424385570ace 0xcba0c7c1eb0b72) (w 0x71c1258a91035a 0x63c01b812d1076 0x162c17785a30e26 0x23ac1958a22825b)))) (q (q (q (w 0x16c46081b50c1a 0x93c30a861d0736 0x155c15686c10496 0x2bdc15081b70ab6) (w 0x212417084870572 0x1a4c05a812d106a 0xdfc35985a30db6 0x16e44a085bb0dfe)) (q (w 0x7ac053814505de 0x2b400080f5001a 0x20c40a084fe816b 0x29c0a280b51736) (w 0x3d40568001001a 0x1b0404e83bc816b 0x322415c89171dc6 0xbbc2d18713100e))) (q (q (w 0x3d400680b5011e 0x26a2096c0ad0002 0x212440f82e30236 0xbbc112812d032a) (w 0x3d400680b5011e 0xbbc4cc80ad0002 0x2b407a80b5011e 0x42dd86ff001a)) (q (w 0x18c0e787e2815b 0x85462f80dd013a 0x2740e740b58b66 0x3d606e80db00c6) (w 0xa401a8ae70a65 0xdfc35987f101ea 0x7ac01285b91282 0x2d4053813e8237)))))))) (q (q (q (q (q (w 0x3405687cf0236 0x2d646d80ad8002 0x2bfa08dc2c51ad9 0x69c337824b035a) (w 0x37c4fe801d0236 0x1f6c16180b50fc2 0x1f5c59787d90f9a 0x1bfc2d18693001a)) (q (w 0x1d9206fc0010b76 0x48a08dc83b1a8e 0x1bfc112800d04d6 0x2504243855b0b76) (w 0x4b60f580010b72 0x120420c84fd100d 0x4fe39e869307da 0x1e2c156825100ad))) (q (q (w 0x121c2ad85bb0dfe 0x5060f585b91282 0x5040528387119d 0x168c08d812d027e) (w 0x29c0b387e305de 0x405a800d015a 0x4fc3c2414181be 0x5044248103014a)) (q (w 0x3406f80b50fc6 0x2b42d18693044a 0x149402285ea816b 0x5422b83530832) (w 0xe3c2b3815b0032 0x1acc2ad85570736 0x16e44a0837f0daa 0x13b427784e9131e)))) (q (q (q (w 0x16ec37f833509ae 0xd4c1cc8d2a808b 0x6400a84570812 0x1140f18aff0c3a) (w 0x263c19a84d709de 0x1bfc1bf86d50d66 0x1f6459787d70b76 0x1f6c16180b50fa6)) (q (w 0x1f3400085a30d26 0x1c243f04015801a 0x1f643ed87d3002a 0x42dd86ff0fae) (w 0x43ff4015816a 0x15ec1298122808b 0x16ec37f86470e4e 0x156c2d186930586))) (q (q (w 0x7ac2dc8941090e 0x201206fc2b50566 0x17e2d1869300be 0x37e112819f01be) (w 0x9244be84a90b59 0xab418e8057092a 0x159c4e787f706e6 0x1cd4243855b0aae)) (q (w 0x16ec37f85b91282 0x246c4e4405783d6 0x1e043fb83ed0902 0xdc40d8251139e) (w 0x171402280df00ae 0x2b405a80150fc6 0x1fb206fc801001a 0x1fd43f787e70e12))))) (q (q (q (q (w 0x4b40cf41238fd6 0x324043412d844a 0x1fdc41d881b0236 0x2b4096804b00ae) (w 0x1bfc05a812305de 0x406f800d0b76 0xf9c17a404b802a 0x37c02581950206)) (q (w 0x3405a801503d6 0x25042d18693044a 0x5605680010b72 0x343e681eb0fe1) (w 0x8b42be404b8002 0x1f4c1be831d06e6 0x15e00087d70fb2 0x14cc060836b17f1))) (q (q (w 0x21e07a8029006a 0x654025805703d6 0xdfc359822511b6 0x2b400085b91282) (w 0x15e00a845f004a 0x369c05ac0a70305 0x16dc33e822504d6 0x402b87cf0fc6)) (q (w 0x4e43b340c1801a 0x4e43b740c99066 0x92c06483431076 0x18c4008da705fa) (w 0x3d40b380d90052 0x19f4060858b014e 0x1f3c05687e30b6e 0x400a845f00ae)))) (q (q (w 0x21c0ca4057801a 0x1f3c0f587e300ae 0x3400a802508be 0x25041bf86b3044a) (w 0x1eea00ac0010b72 0x1c4b0864703da 0x92c0278d6302ca 0x45c25584af0c12)) (q (w 0x1f643e687db02e6 0x343eb8b2f0bc2 0x199c2d18693044a 0x16e44a087350b6e) (w 0x3c0150002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(1,152225242857700545257931879526049548336988993870468548825360752673),(3,594280738954357678128683737120),(6,1581242),(7,20771621605576233811022315757700046900),(8,1581239),(10,8855473085557179342894),(11,74962256262174264902811680),(12,58830448975883),(13,132503030833198),(15,2564838888517478948072423683665542946046205984),(16,123159732002961),(17,8523359635189950996526),(18,1761313),(19,4868347812305061599175295669592096),(23,12322934006825852723217),(26,9731956782),(27,284757039042380109021027090464),(28,5050914272654085565462310967255064),(29,2089303610390216153604136597053478),(32,14429937710),(34,12483117111),(35,255041944627707427013817393184),(36,70730646931578211273465906),(37,916145150349553533322818748471),(38,35738154893360),(39,747788327911460495553596801038),(40,9335178530960946200733),(44,8486511197880870289497),(46,335),(47,1116928445742768160),(48,1135012671697158205),(50,5111761500860577536288913768243233),(51,74961924054142260064706606),(52,886434588225590314021402632239),(53,11806461178467112427545),(54,15100256345),(57,98967926177959),(61,337599989490874137266487351415016740306976),(63,117659959247000),(69,12618117938603604238358),(70,9187446906743572283430),(71,76171182081803194775109664),(72,121510666362994),(73,16040910894),(74,75259875432023017860251675),(75,2515318406800869486183673919627296),(76,2305136713789156526455048811058514265880364059068893331488),(77,130857387352110),(80,12765664862996902682643),(82,4611978784842451255321),(84,12986944724889504055321),(85,12618554794364931596310),(90,76170407147358679359479831),(91,16980123835),(95,1824007880823758854),(97,138553499279474),(98,75565981279658299894456362),(99,522480784801194034),(101,940909992332814410859493580845),(102,4237642543515028428393852329292736489861898287),(103,134697892593714),(104,1085490668383879201),(105,8302016720153116549166),(106,563012083009683516),(107,435612943369210359391100203294945976967215),(108,1261718),(109,1261710),(110,1228942),(112,16711868569),(113,596759036515619265770166878240),(114,75260244393928289509924896),(116,7708226849428026102755398451208299),(119,58492806419150407278871016666615701536),(121,623987975351319948190739185696),(122,5239393266628748042273),(124,37783101309038718284652591),(125,8043483056850111832097),(126,15772377134),(127,18943669410322057190275958781503733807),(128,222104838832168),(129,6490995069910590485377454237941792),(130,614090802119094909275252056096),(135,31131758528153741401669642),(136,1523776),(137,8782880080239124507760249193029678),(140,111829918476942290041921591),(141,623991298347630755792403521568),(142,34759015656393339046322209),(143,7084094721985477992480),(144,74961665795207882796113978),(146,75261277438615265558806575),(147,1585388572453380128),(148,1072093857196046178592678666287),(149,1085496166010282030),(151,492749472769627473792103545255422111186976),(152,6125540257300004097690147737665578),(153,309519770608100567270501572640),(156,508963388580306958),(157,100065894137889),(158,111829881506892948957519927),(161,213858165866511),(163,11437373169107428827143),(164,75562328351438900921032726),(165,337599989369234129360412514405947936202784),(166,75562328351438900921032742),(169,13577312604388730609711),(172,623996741834561727563032961079),(174,276896101591522423837835427811600580613174695381295136),(175,2810232854471389462306085681190089305163685920),(176,123707340308633),(177,215418191484335433024773636102),(179,123705394077742),(180,2535600815799467874428754212610095),(181,221207),(182,2515308503279485165888258095636502),(183,3501638996484411368382235422130799376385564710),(184,106115422879901),(186,47834259308566),(187,136355549863982),(188,222855503421820099679570247708),(189,1035928531555762223),(191,130845172359183),(193,1261591),(194,544997682218278945),(197,986357045521768490),(198,127006143299630),(200,2398310943704054120463),(201,309521281802300121991927521312),(203,68462706006797076615730131380839219232),(204,8634112156672664944695),(219,1585335794821341216),(220,97318390079534),(222,16175161563),(223,3948013097827204268049),(224,9335151503315935133873),(227,8356649896469834682721456196288544),(231,34759015656392787813941270),(233,9298212975316300472413),(235,16980598874),(236,492749472769627473792103522737424108576808),(243,4036922185888840249218562394648995687376961574),(248,13355929156955920621615),(250,12987642820766038949920),(251,16980345051),(252,102816485367922),(253,297139765346468063435406311456),(254,137451437211762),(256,76473745542053789032669299),(262,15101264080),(263,11585037196439035723821),(264,6490995069910369124448569723273248),(265,75259875432023017860251670),(266,1008911879244202017),(267,4561019643068853864482938252869456751376105512),(268,123709823844560),(270,7261870236493319094595862009339926),(272,15101296848),(280,14765744282),(284,1139534413333635187),(298,411078048215947592297046454630857218318378),(300,7464233779847732975262144062267449),(301,492749472789902454848825116186344350384160),(302,136354475991223),(309,41875712499088503712552542970529128503),(310,1121523862846480534),(311,132506654826610),(312,96768164479022),(313,16980492507),(314,58487999416263542282847056395359223837),(315,126456119107681),(317,1117024664419754081),(320,1135030815786991772),(321,12617969311017995788295),(326,1117016417009008792),(327,1139537714418171950),(328,7932780058465121263662),(334,114852565094406983063707707),(335,13356005718149585920045),(338,977347647177023544),(339,846825948758500339643409162262),(341,644073577499025495),(343,37480242601796606584487964),(349,4612203991212367454255),(350,16980467758),(352,16980467943),(353,11806425149669825126432),(355,1414163272303001611),(358,37478951172067865624117276),(364,138542827675707),(370,53174170686215824254681170998230212640),(372,16779190318),(373,12282183833),(375,5111746610819134821233990375424032),(376,105563586043937),(377,76170812597398444479758378),(384,1441187618913452064),(388,517973337956999210),(389,11806425149670160793647),(401,38884584291486334148847883814657450006),(402,4243233078744349106190),(408,31133418933302397962993670),(414,1630361895557537869),(416,58829979648070),(418,16174424110),(419,15200626076826045120544),(420,11142887295272188502030),(426,131956496629904),(427,183623408467982),(438,517249969341432040698140380590894528208968),(440,139102919041178),(442,15771516974),(443,34759015656392788417978390),(444,16175161458),(447,428),(448,563008783401017429),(449,503637012845616319352831089184251855388682),(453,62129386946608),(457,34457669766817254566592539),(463,12618253053189897805911),(465,7464223873909382567510261274902572),(467,15101255800),(469,139104395943982),(473,1540279456911376406),(474,1540278906820018198),(484,56630687907854),(491,846825948315481241548315213846),(497,623994323982949507254440026144),(504,10067517486),(505,12282175630),(507,16779108398),(510,11142887365098021969958),(511,16040943662),(514,1504261105521393678),(515,1558296054712582170),(516,1558295504352788506),(521,4237634337359640094458002761658449904707895325),(533,1837521980522823709),(534,221199),(535,14429634649),(537,8486466127797655748697),(538,8486340044052465868847),(539,130857387343919),(540,9596944400),(545,123705125642286),(546,130853226266670),(547,132503433453614),(550,118207768829998),(553,1071983167366348846),(555,1558304301117038618),(559,704545),(560,16711999600),(561,104580348519880932272455706),(568,15772475506),(576,15101296856),(587,6368825186185023938097789209231366),(590,15772114990),(593,139100704653426),(604,33853797224871843798065196),(624,544999332492271641),(639,563009333223759931),(645,16846119026),(664,1657386792259289136),(665,100953940049995807582715918),(667,1071951828801929262),(673,139103322177693),(676,16980598898),(677,1012672735236750103585097056288),(682,35737886392352),(684,1693419988130136120),(687,1693419988130267224),(689,1693419988130267192),(699,2535598340524442603861469882122289),(702,70730646787462470421659686),(704,9298289545313575714931),(712,36574175444396339576037408),(713,53332488683552),(714,12550856818),(715,30790016974870),(716,1139547610761887858),(720,16845856882),(721,413),(727,66528238829624),(731,432),(732,420),(733,416),(737,424),(739,58830046847058),(745,517970588104065111),(750,53332220182560),(752,7261682063565781206096727329161263),(759,11806208973588706598929),(764,517972787932479526),(765,63779392733266),(767,62128917250080),(768,15973703794),(770,139103322112157),(771,53332488618016),(772,11806425149670160719904),(774,213856219643910),(778,213308745809960),(780,222652312666118),(781,224851335921670),(782,224853617901608),(784,34156139337718097458356256),(786,3547451),(791,3186967),(793,3186971),(797,75566645218361657575718958),(801,3350817),(802,8892402629996791070865),(809,792356587177400500631468638240),(812,32989308665882),(814,12618090917005437362198),(816,481918149437308975),(817,463901001343385614),(818,32342123342433154566053902),(819,3547439),(820,747786514375157185341655736334),(822,213310893555784),(823,35738154827808),(825,7261682063566002567025611843829807),(826,1139547609687883890),(827,26391433527334),(830,3547447),(831,36269877760486248263516184),(832,3350841),(833,463901001410535438),(834,32340979549718945017839630),(835,32989308600346),(838,13208332681418425950255),(839,777502512753720606170252984367),(840,11806479192865622130736),(845,3547457),(849,222656742391880),(850,563003285842886688),(856,3481935),(857,3514703),(861,1121496924475826326),(863,563012083009724464),(864,517946946456313882),(865,481918149437284378),(866,3514711),(874,3514715),(876,481941791085092944),(881,34156139337732941200875552),(882,563016481593032760),(887,16376488050),(888,1117024664418975800),(891,563008783400542234),(893,16980517099),(895,3416427),(896,792349332072929274772731658272),(897,3481963),(898,1657386792527601681),(901,16980582514),(906,508942495779250208),(911,66527433523256),(918,11806208973589243494429),(920,9150666047630171045977),(922,3449191),(923,108203325485551235583762519),(924,1085498914118189206),(927,9150593984536695742522),(928,563012083009585200),(931,563016481593196636),(932,292764765259038737),(949,15503646766),(983,1396207697464320022),(985,16779165921),(996,1585320401255899168),(1038,3506368),(1040,7464550728467797809687260811755567),(1061,12322934004627232448526),(1067,9150621011627119288416),(1071,93696215650149293718151206),(1072,105563317805113),(1075,517946396431958042),(1079,56630755123222),(1080,3481959),(1083,100615380738099),(1084,136355549921511),(1086,544997684231667760),(1087,11142297321521979711530),(1089,2332742040212997880927001661210630),(1090,11806425149669892284448),(1093,623994323614014674710999457824),(1095,11142315338119512449038),(1096,59380809293866),(1097,11437526296992653131814),(1098,108203104088588605979025455),(1099,12987052816778924843040),(1101,4237642543515028428393852329292736487647207468),(1102,8855504637147682881651),(1103,15100723342),(1112,3514721),(1123,14020088509751536082989),(1124,3481903),(1127,562985691509030944),(1133,16980386011),(1134,35738154893344),(1138,9150593984536427307062),(1139,481917599077490714),(1140,3416445),(1143,9150593972441799458873),(1146,9261130278809323151424),(1147,138555244347506),(1148,8855491099955487432747),(1149,12550627418),(1151,1794235),(1156,4243233054552609906714),(1159,12550627356),(1163,37783101264017565820608544),(1166,1080969470195408960),(1169,8486340029205837258813),(1170,37782879758955350617096239),(1172,13208413754460270542886),(1178,111229809129352856005836865),(1179,3481969),(1181,94905289007684416478355482),(1184,3449203),(1188,8486484158686758821927),(1189,130872972157213357795311663),(1191,7708226811039945284971416212938800),(1200,32340684347767820887670790),(1203,11142315338119445266446),(1204,9298239982621621100591),(1215,136343804387383),(1216,136352327213111),(1221,8634085150470546735193),(1222,123159933321309),(1229,1080943079768596527),(1232,13577366650333239574576),(1236,563003285842821152),(1238,8634112159971199967296),(1248,17833685210871661313736710),(1255,16711950551),(1257,103371644061172647422779414),(1259,9335065932718890557473),(1261,9298023790046486437952),(1265,105563586494497),(1270,16980598890),(1275,4126125166683064173642484422395012804478689324),(1277,487304290122605574295806762269036482232358),(1278,13356005721448725102666),(1280,27506272503542194532073478),(1281,1139547610761625714),(1287,4464621029226963460152),(1289,13577312604388663763017),(1298,563013732679901244),(1302,105560699969583),(1303,13577312604388260847663),(1316,13208918158718316372038),(1319,12322934004627232448586),(1321,96718234826095207838384153),(1324,562985691509047338),(1329,544971292731113504),(1334,16980074653),(1338,1504255606821888014),(1341,12987070839973862924320),(1352,13577366650333239771233),(1357,62128917282904),(1358,37480832969660159670714408),(1370,960732746783178471124440047654),(1372,198465338834984),(1378,1585329197751664672),(1385,9664061455),(1386,109412398870107955571154991),(1387,7896044216647773003834),(1395,131956428898385),(1400,11437373171306787553299),(1403,11806479192865622130720),(1405,9298122867041077305433),(1409,13356005721448725102683),(1413,13577348635934461534225),(1422,14698127510),(1427,13651153627726985224245),(1430,13208413748962376736809),(1431,8634112156672665083962),(1441,307041471939948767366368264220),(1451,1072111691360620170398830813226),(1459,1504317181419773966),(1462,91277847448039477437923375),(1466,1585329197751697440),(1470,9664847919),(1474,1933547),(1478,1747432393037717551),(1482,1819489987075645487),(1484,137451504312474),(1485,9298240005718076661856),(1488,8855473083357954695207),(1489,123707608768654),(1492,106114214731921),(1493,106115490029721),(1505,15772475558),(1507,132502762143790),(1511,4612194960923368480800),(1516,126447528566823),(1521,14698602646),(1522,11437499272096421175334),(1523,16779190507),(1527,16980336797),(1530,11585118260682304167978),(1531,4464621008333423632416),(1534,508942496047685664),(1539,1504264404458881038),(1544,103372308143959300899020822),(1545,15973834939),(1546,846779546498138266),(1550,1035945574924869696),(1563,8633940996796946661425),(1564,1761463),(1567,1761334),(1571,1504261105521393734),(1574,826976288808747869547623153681),(1575,130853024940078),(1577,130853695004687),(1584,1769687),(1594,8892402614601212362925),(1599,111225640025577860217970735),(1605,136349643120727),(1618,13208337187767973240879),(1620,14429642776),(1622,1837521980254511180),(1624,12282159128),(1629,76171514199768713148104873),(1637,1080963972637270070),(1639,12282159190),(1643,16175194158),(1644,16712081639),(1646,132504104607790),(1651,13208386729564038815782),(1657,12765664862997775466522),(1667,1558330689396105290),(1668,1504258906229702670),(1669,1761430),(1674,9298276032309361516649),(1675,132506252443793),(1680,16106922065),(1685,224307956056145),(1687,1657386792259166225),(1692,292766414593564689),(1696,1499222),(1699,4612194960923368357905),(1700,6936809416135599331503817682403334),(1711,8781686107067412447278),(1713,11142342363015744405542),(1746,100953940049925980071526414),(1747,11437499272096421175318),(1766,1139544861982597307),(1789,15100756110),(1793,1837537373954220104),(1795,37783396502000237560561704),(1806,1121530462734844057),(1824,136189122091238943172161781766),(1841,7261399777570449922909246547361830),(1845,13355929156955450859567),(1852,130853696028718),(1865,130853696225326),(1930,113643491624268673533354039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577046 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc5b6852303e1 0x1fac3f787ed135a 0x7c0924057844a 0x7ac41e88330f06) (w 0x1bfc00a800700ae 0x199c2dc87350b76 0x162c00680010b6e 0x20f45fb8a531082)) (q (w 0x1c02b85a30d26 0x1cd42dd86ff002a 0x42db86670b72 0xbdc5f2401f801a) (w 0x7ac330811716da 0x25240eb8050810f 0x40408a84e9017e 0x1c541618d630746))) (q (q (w 0x20d401389230352 0xac415982b5010e 0x7c0aa89090cc2 0x3400381eb00ae) (w 0x168c3898693044a 0x1cd42db867d0cce 0x42dd86ff0b72 0x1f32003c5c5002a)) (q (w 0x16dc333800d00ae 0x16ec37f85b90e6a 0x17ea00fc0150002 0xeb44b0855b040e) (w 0x12bc038806f1ac6 0x1f6c19181170d1a 0x1f5c59785e10fb2 0x1cd42db8667044a)))) (q (q (q (w 0x5400085b91282 0x94c06b4027803e 0x1a4c41e88330006 0x189433e86670b46) (w 0x42dc89410b6e 0x9c2e2801f002a 0xdda001c00708be 0x554028c90902d6)) (q (w 0x1c22f80270006 0x13a001c01f002a 0x45c34689fd069e 0x2cbc3ec87db0fc2) (w 0x1cd42db86670fae 0x42dd86ff0b72 0x1e001801f002a 0x3441e815f0421))) (q (q (w 0x42d18693044a 0x1c001801f002a 0x55404382f2804f 0x5bc22f404f83d6) (w 0x9c09482b9022e 0x7ac02788431066 0x5400f8003000e 0x16dc333867d0c4a)) (q (w 0x25fc01b40038002 0x10bc5624007891e 0x11343b140158db6 0x1c4c69780150efe) (w 0x12a401b82510b46 0x540708784802b 0x94411282910072 0x1d8a00ac48f006e))))) (q (q (q (q (w 0x34bc562801f87e2 0x17741f88ae6804f 0x12a41e280271056 0x159c03185a50b4e) (w 0x543fb81190426 0x1c4c36d83f703ae 0x16e44a081eb0b46 0x1c24780370492)) (q (w 0x5600181110f9e 0x12a43c28d2f0ea1 0x18c2d28e1d0886 0x1fdc08c82130ace) (w 0x541fb81d7074e 0x9241298251000e 0x25043e781eb006e 0x123c2d185b90e26))) (q (q (w 0x165a00ac1110006 0x9e0f5818312fe 0x7403784d50705 0x1b5443381cf19e6) (w 0x250422f813d06fe 0x274013401d8b72 0x72013c7f9003a 0x9c1fb81d7012a)) (q (w 0x7ac07a821511b6 0xc247800d0f9e 0x5600a845f0222 0x42c2c080b50469) (w 0x1f3c0f584a707ee 0x24c00085b70cfa 0x31200ac0150006 0x194a00ec5b30876)))) (q (q (q (w 0x23ba01cc83d0352 0x6a44428bf7032e 0x168c3898693091e 0x15e1128105056a) (w 0x298c0a580211335 0xadc02b879f108e 0x15e2478225020a 0x168c349815d1079)) (q (w 0x2562dc894103d6 0x75c02d80cf0bc9 0x4c27480bf0c1a 0x40430a83a3022a) (w 0xb0c4428d63111e 0x168c38986930352 0x24240aa85b70cce 0x198415a82b30562))) (q (q (w 0x29e4008bf703d6 0x168c34982250072 0x162c05380948073 0x342e281110072) (w 0x400a8003091e 0x4cc42140398f9e 0x162c0cb4095907a 0xc247888b00ae)) (q (w 0xad42d188490e26 0x55452c89690cc2 0x44404a800d03d6 0x5400087cf0072) (w 0x10f41f684808007 0x2094001826b0f16 0x358c0808115017e 0x2124161888514a6)))))) (q (q (q (q (q (w 0x1a3c52c82b3056a 0x2540aa89090cc2 0x1f3c0f580390222 0x168c3498225001a) (w 0x542db86250cce 0x1bc72040038002 0xddc6b182b3056a 0x55448486610026)) (q (w 0x51c33387ff0692 0x42db867d03d6 0x142009c1a908be 0x1f3c009883d11f2) (w 0xc00080150222 0x22c409385988007 0x1824310869909d2 0x106427486e28027))) (q (q (w 0x4c15886751406 0xb2438983a28027 0x1c545fe85a30496 0x313a00acbf70352) (w 0x128a01cc0630f5e 0x15e0018051844a 0x85406e80630115 0x343f587e90fe6)) (q (w 0x2d0c26d408b88be 0x50a04ac1551cd6 0x5b4336888f00de 0xe8404a84ed0a46) (w 0x199c38f85af096a 0x2a6c2dd86ff0b6e 0x345404b406f879e 0xc135815915ee)))) (q (q (q (w 0x8942d186930206 0x25600687cf0002 0x1fa43f984ab1521 0x84404a87eb0fea) (w 0x168c34987130206 0x340008057044a 0x32a04bc177012b 0x1fcc066889b11ea)) (q (w 0x9ac38a40a78fea 0x84404a848f014e 0x1c4c39e86ff0206 0x222c2d185bb0d26) (w 0x1f3c0018225012e 0x256006800100ae 0x42c62785f103f9 0x85406e80630466))) (q (q (w 0xc112808b04d6 0xdfc36285b70cfa 0x402b800d012a 0x85401c80dc8117) (w 0x24c088826b001a 0x8942db867d0116 0x254006800100ae 0x3403287f28073)) (q (w 0x20ea032c09500ae 0x56450781a9124a 0x5a4423408b8002 0x9ac3e7808b1092) (w 0x22e0068001044a 0x22c41588571041 0x2543ff845f00ca 0x15c01c85a30e26))))) (q (q (q (q (w 0x1fa2032c00d0002 0x1ba045c7ef014e 0x117c0ac81a9124a 0x22c075822504d6) (w 0x16ec37f8065091e 0xe42d187130e7a 0x1f3c02b80010ffe 0x1be04a800d0006)) (q (w 0x6430c83290505 0x2e540f48e070972 0x15640ce81a10d86 0xae45fa8a591e2a) (w 0x21244238731124a 0x55422f802500de 0x1894397881d0d8a 0x123c045822504d6))) (q (q (w 0x1cf42dd86ff00ca 0x2543ff85a30e26 0x15c2db80030f9e 0x6601c800d0002) (w 0x1be41580f91061 0x194247808b0032 0x16ec389873d0dfe 0x343ff80390b46)) (q (w 0x402b87cf0006 0xe602b88068033 0x32b41e683c7042d 0x22e0c987fe80cb) (w 0x26a440f40958b16 0x113403c8ae717c6 0x19469085dc80f3 0x1e140db80790fee)))) (q (q (q (w 0x92c1278095107a 0x29446e86db0e7a 0x162c00080030b46 0x1f3c01c82b90032) (w 0x20ea01cc7fb0222 0x6a45e7884316da 0x2ad40f4814280cb 0x2e8457b866314b2)) (q (w 0x19441a884911f2 0x168c2db86930cce 0x44402b87cf044a 0x71a032c0010072) (w 0x642c587cf0b46 0x4440d48065091e 0x6440c440658072 0x199c0f081e9044e))) (q (q (w 0xae42db8a5911ba 0x212441e88f9124a 0x44402b87cf00ca 0xe444580010072) (w 0x5e201cc057001a 0x1d0417e857703c2 0x13ac06a846d083e 0x200422f82b901d6)) (q (w 0x1e63ff880700cb 0x165c0d98063003d 0x3c12581e10d22 0x1e44158b9b1062) (w 0x7e3ff85a30d26 0xbe415981630b2d 0xc427784971382 0xd240868115145e))))))) (q (q (q (q (q (q (w 0x55442489691ac6 0x18942d187130ffe 0x7c22f85b70cce 0x1f3c02b80190b16) (w 0x3408880010006 0x4443ff80650072 0xc3e780190b16 0x7c03780390002)) (q (w 0x162c08880390ffe 0xc00080570032 0x2fdc40240198f9e 0x39c3ce401f9002) (w 0x1b643b240398ece 0x39c36c879a80cb 0x532032c45f00ca 0x120408585f1078a))) (q (q (w 0x10e420c82711cf2 0x1a4438280d50336 0x201c3ff82b909d6 0xc2d186930e26) (w 0x89413580190f9e 0x44402b8159001a 0x42200cc8010002 0x39e422282030372)) (q (w 0x17c4007875d0872 0x1ffc0fe84eb0e0a 0x162c3e78225100e 0x1c4c08880030032) (w 0x200400080570b46 0x201c49287fe8007 0x402b87cf0352 0xe40081110006)))) (q (q (q (w 0x38c31783cf00e9 0x298c15a819b0c2a 0x19f4449800900be 0xc0f585970b6e) (w 0x42c0cd8e928013 0x335c4498a63001f 0x27dc09740198006 0x644208839090e)) (q (w 0x171428e805f056a 0x1cd42db867d0222 0x16e44a085bb0dfe 0xc00087cf03d6) (w 0x15e10a80f48033 0x15c003c0070031 0x663e78111001a 0x1e3e780070221))) (q (q (w 0x369401c83590c09 0x4f4013848f090e 0x250401480350ff2 0xdfc2dc80f50d66) (w 0x6400388db08be 0x1e08880010f9e 0x1c2a482e90005 0xd644eb8220800f)) (q (w 0x34c07d803900ca 0x217a00cc8db0002 0x9e3eb82cd022e 0x5f4433809d01b1) (w 0x9c6d38be500c6 0x19f412988dd0b8a 0x298c0d0819d0b6e 0x9e05d8111000e))))) (q (q (q (q (w 0x1f543ac812101c5 0x1fdc5f780988073 0x40443380bf1a16 0x2f94031811502fa) (w 0x144401c82b31b4e 0x1d2428e8027091e 0x1cbc006881d1162 0x66c2db867d0b46)) (q (w 0x1c53181a1033a 0x444129800311ba 0x258412d8308804f 0x1874258800b0856) (w 0x17842be805503c6 0x224c3ec8b2f0f1e 0x248c08b8be50466 0xc28e8001044a))) (q (q (w 0x16dc33e825311ba 0x16ec37f85b90e6a 0x2e53181a1033a 0x2201cc2750f1d) (w 0xacc6d3890900a6 0xf841ec83dd0072 0x2c28880e30ffe 0x171400080270e02)) (q (w 0x2074458825311ba 0x19f42d18693001a 0x6740cd80030b6e 0x4440038a630342) (w 0x50c4b3400980a2 0x19845c681e9044e 0x92c2db86670cde 0x2600488048017)))) (q (q (q (w 0x474013cb2f00d1 0x128a01cc00108be 0x94c3e78051823a 0x1c0048111044a) (w 0x110468b4009900a 0x219c05f87970ec2 0x4540be8101003a 0x128c2db867d17ca)) (q (w 0x6843e7872d0566 0x1d2446e8693033a 0x2400385a314c6 0x4441298003044a) (w 0x1440034009900a 0x94c00487cf044a 0x12f2003c8050222 0x67443f40099572))) (q (q (w 0x16c057401d829e 0x14e10789f680a3 0x19f45f2800f0aa9 0x3e0018cd70b6e) (w 0x189424381d900a5 0x16ec37f87350b6e 0x93c2dc894103d6 0x171428e87fd00a7)) (q (w 0x3c00180070b16 0x128c3e78111008a 0x1c0018cd9044a 0x55408b81e6801f) (w 0x1cd43f687eb135a 0x1162dc85bb0dfe 0x16dc33e8bd917c9 0xb1a02ac7cf001e)))))) (q (q (q (q (q (w 0x2bc4023860d05ee 0x2ad404687f700e2 0x45c04382350f06 0x16dc312867d0cce) (w 0x206a023c25103d6 0x19dc00280bf06e2 0xbdc4918101111e 0x239c330809d056a)) (q (w 0x93c023883302aa 0x7ac02280550496 0x199c2e28001001a 0x3c00387cf0b6e) (w 0x147423080070e16 0x15a002c0070006 0x1cd400681110072 0x3e3e780050b72))) (q (q (w 0x1f8c17c866100ad 0x343e781eb001e 0x3e00280010ffe 0x3a4c22082b10381) (w 0x42c66b80190226 0x16dc33e8be5023a 0x1f3c0f580490ace 0x942dc89410096)) (q (w 0xc00788db08be 0x14ca01cc001000a 0x64014860506b2 0x1acc0008cd7189e) (w 0x60c11a810b06fe 0xe417c86c1013a 0x250402587cf03d6 0x3c01288db0b72)))) (q (q (q (w 0x142db867d0006 0x640c086688033 0xa6404e8183046a 0xe417e82f90d82) (w 0x250402587cf03d6 0x16e4333867d0c4a 0x9400082250b6e 0x1c2c002800f11b6)) (q (w 0x14740038461000e 0xb6402f40058006 0x1400687cf0fc6 0x3e029883a800f) (w 0x66c00cccbb1abd 0xda007c00f119e 0x168c3498af7025e 0xbbc00785bb0dfe))) (q (q (w 0x89466b87cf0222 0x400280030a3a 0x27ea007c0070b16 0x1a4c1808555058a) (w 0xde2dc87350b46 0xdc125824f1cc5 0x1f5c3f08117003a 0x343ec87cd165e)) (q (w 0x16dc33380030a3a 0x400285b90e6a 0x20cc0238128803b 0x743f1804f1086) (w 0x19f4003858b001e 0x1400685b70cce 0x39c028401d8002 0x1ff43ae81990cba))))) (q (q (q (q (w 0x1ffc0a886150c66 0x274125824f0306 0x296436082c70226 0x3d401a88070572) (w 0x3c22f87cf03d6 0x16dc31280030222 0x4002837f0d8a 0x16e439a8026801f)) (q (w 0x7422f800f0002 0xb1c578860c804f 0x4a415c8117156a 0x51c02788431066) (w 0x117c01381eb0fc6 0x19f4312800f003a 0x1400685b70cce 0x14403400f8002))) (q (q (w 0x335c00c8006803b 0x894467819b0006 0x1f3c00e8001000a 0x2c3ff40198222) (w 0x44400e82b915ee 0x168c34987cf0032 0x45c01d400b8002 0xaac229401988be)) (q (w 0x18043ff87fd0ff2 0x3c000822519ae 0x3e001800b08be 0x249415c82fd0031) (w 0x1f3c40387ff0ffa 0x14005800f0222 0x10c202400b8002 0xd1473c875d0052)))) (q (q (q (w 0x66c30087ff0ff2 0x144412986910226 0x1acc2d186930016 0x201c3e782b906fe) (w 0x1400380010b6e 0x640281110006 0x42888225086d 0x147423080030016)) (q (w 0x245a000c0030016 0xe41e884303a6 0x164218c37119d 0x26a43528a1306d9) (w 0x1f543e984eb083e 0x1f643ed87d70fc2 0x1e2d1873d0e26 0x2e0318c111961))) (q (q (w 0x1c5433382b304a9 0x5540d485b717fa 0x31c43b86e4801f 0xf8c3fd40198ad2) (w 0x1f145e787ca803b 0x1f3a013c0010f6a 0x201a00ec00d003a 0x43dc4037979e)) (q (w 0xe43b5827a8073 0x10e61c80388077 0x201c4d480ef0ff9 0x1acc2d186db0bba) (w 0xd9c04d804586fe 0xffc15e80430fee 0x1aea023c039099a 0xfc2024c0770402)))))))) (q (q (q (q (q (q (q (w 0x7dc3be404b80ee 0x1244c580590db2 0xf141b387f70ed6 0x380c0d8854a8093) (w 0x12402288070d7e 0x2dd405483cd0832 0x168c36d83670bfe 0x11c02187f70ed6)) (q (w 0x200401c803b0222 0x2c744ed40478ff6 0x1dc35d8201011e 0x181c1e283d10eee) (w 0x3448e85ff002e 0x5e02187f70072 0x1cfc1e882b50cfd 0x16441c581370412))) (q (q (w 0xd9c38a8bfd0bfe 0x6a402187f70002 0x13e02380170093 0x32b4257868104cd) (w 0x17fc1c580a903f6 0x2ff4104834706ce 0x22c40d485a30e2a 0x13c2c58051903a)) (q (w 0x3402187f7002e 0x1fec40080470002 0x3ca023c375002f 0x1141e2880705ca) (w 0x168c1b386930bba 0xec38587f70222 0x201a027c0170086 0x1a4c2ee83c505ca)))) (q (q (q (w 0x168c1b380070006 0xec385858b0222 0xe0278047002e 0xf1456b82e515f5) (w 0xd9c34985dd008a 0x1c2c3fb81110b46 0x1dc00b80430076 0xe43b580390006)) (q (w 0x9c00988e48007 0x343db8ccb0bba 0x10c00180170002 0x34028400784f6) (w 0x1c2c581110002 0x1e00180430fee 0x9e00180490221 0x9c23880130039))) (q (q (w 0x5c00180070222 0x1552001c7fb1002 0x1e467866f04b2 0x12643f683ff02fd) (w 0x1c4c43885310e6e 0x170c255836b0272 0x1fcc3ad8c1d0b46 0x4e3fb800d0fd6)) (q (w 0x1f7c03d88db0fc1 0x1cda00bc003001a 0x213a00ec5c310e2 0x1400e876d1a8e) (w 0x5c07e88db0236 0x1fdc001800d0026 0x21ba00bc0391872 0x12c03187fd1916))))) (q (q (q (q (w 0x30e43fb80170886 0x110a00bc0390006 0x1fac00987e7073e 0x1fdc1bf86c5001a) (w 0x1f5c58587588027 0x24dc003401d8fbe 0x6cc3ae40078b86 0x24d2003c4cd000e)) (q (w 0x24dc25580070e6e 0x227a003c5c310e2 0x1db4013c1390052 0x743fe8443000e) (w 0x1e2e189370886 0xc74153843313a5 0x1c031807707ae 0x1b1402187f70026))) (q (q (w 0xe4001801706fe 0x273c00140079002 0x15440ba4007800e 0x201c18e8659144a) (w 0x2cc46d87ff00c2 0x110c0b38063013a 0x10f41aa4013801a 0x12b42918412802f)) (q (w 0x6cc24a87530ede 0x19bc24381b1035a 0x5c46d8061000a 0x3f40888013063a) (w 0x1fdc001800d0f9e 0x1cf42e1870310e2 0x163fe80070b46 0x18c03e80ab0fed)))) (q (q (q (w 0xdfc36280030886 0x1d740318026800f 0x1c61c87f70156 0xc1bf86c50072) (w 0x1640087fd000a 0x23da003c08b100d 0xc002850b11b6 0x1f3c46d80068027)) (q (w 0x3f42c5800d0fc6 0x1400180131002 0x1d74025828c800f 0x30e436c835906d6) (w 0x20043fe87f90ffe 0x1c00183751a82 0x201a003c0050072 0x20043ff870b0326))) (q (q (w 0x162c00687e30f9e 0x16003800506ea 0x174c43e870b1009 0x150c30283c506b2) (w 0x1fe45fe82b70f26 0x2f3c3fb880711b6 0x20043fe8c390352 0x1401c87e30f9e)) (q (w 0x1ffa001c003001a 0xb0401b4005801e 0x20043b580050ed6 0x123c3dc87e30f9e) (w 0xe000800d0006 0xa43fc86650ffd 0xfcc5168b1d0a2a 0x1de4658876b10f2)))))) (q (q (q (q (q (w 0x3c4178827b06ce 0x1640087e30ff6 0x2f0c2748c7f0ff9 0x61c3ff810b170a) (w 0x16dc49b88c91296 0xfcc51680290b86 0x343f180770096 0x43dc88010f9e)) (q (w 0x1a4c185876a800f 0x201c2d186f10572 0xfd464588610a86 0x20043f18025000e) (w 0x1f3c002845f100a 0x3400180010f72 0x23a4274894e800f 0x16ec0268b85126e))) (q (q (w 0x1a1440387ff0b86 0x27405c802911b6 0xbac1f98a2d056e 0x1c4f187930096) (w 0x1440288010fc6 0xc00087b90f9e 0x1dac3fe4005801a 0xfcc0148b7d0272)) (q (w 0x117c3ae80ed0ef2 0x61c46485c2800f 0x28b412280290216 0x9e403b804b07e6) (w 0x8341ac8c46801f 0x1fe41ba83c50ffe 0x18c05980ab10de 0x4e18e844302ce)))) (q (q (q (w 0x5e059843d0461 0x117c2e980850cb9 0x22404183b2803b 0x7438588070d22) (w 0x1b1434980130352 0x170c1bf85a30d62 0x1c22f87fd063a 0x3c43fd80170ff2)) (q (w 0x127c25481528027 0x765c2851509d2 0xcd4447842d19e5 0x232436a801d0ffe) (w 0x168c2e1837f0e26 0x2d5c383401d8352 0x55407f8ad50492 0x11c440387ff0572))) (q (q (w 0x1dac0d4801d0e16 0x5c3fc8013091e 0x3c3bc80f10ff6 0x1f3c4008007000a) (w 0x1f8c22f80010f72 0x3c4f18003001a 0x1f8c4008007000a 0x400680030f72)) (q (w 0x1629c82188007 0x1de43fe83d110dd 0xda46298d08800f 0x3504337875d0336) (w 0x201c15c80d1068a 0x1ff42e183ab0d62 0x1ee40018cd70ed6 0x1f3c00687e30002))))) (q (q (q (q (w 0x1dc003400f8ff6 0x1ee461c87f700c6 0x1c2c06140078002 0x9dc4028007086a) (w 0x43dc800f0ff6 0x2c7417881f4801f 0x168c13186db1962 0x201425483cf0e3e)) (q (w 0x144466c849f04e6 0xc61c87f7001e 0x343f180010f72 0xd044f6400f8ff6) (w 0x1d740728369100e 0x1f8c1a282e901a2 0x3c3fc87cf001a 0x30e43fb87fd063a))) (q (q (w 0x1fec13b88050006 0x2962009c0010f72 0x77c3ff880702aa 0x10d40bd83790e16) (w 0x9dc00388050026 0x1f3c00687e30006 0x1e00087b90ff6 0x1bbc37d8019100d)) (q (w 0x1c7c1318cb10ff2 0x157c2b3800d0fc6 0x12a400785a30e5e 0x1fec1e78511093e) (w 0xc0038cd9100a 0x43dc8c390fee 0x98c3338cb107fa 0x12a41e7871f0b6e)))) (q (q (q (w 0x129c24f88050216 0x1c2888cd90ed6 0xc3fd8c390fee 0x343f180010f72) (w 0x151c6298b66800f 0x170c69c86b10336 0x343f180170f26 0x1ff400380030f9e)) (q (w 0x43dc8c390fee 0x201c0368746801f 0xdd437d84e90ba6 0x1fdc3fe8007170a) (w 0x3c3fc88051872 0x111c26483450eba 0xc66b80010f72 0xa4658889e8027))) (q (q (w 0xcd40df83c904c6 0x3c3fc80130ffe 0x111c1a284c90eba 0x343f1800319ae) (w 0x30e43fb831d000e 0x20143fe80010f72 0x103439c84e68027 0x1b0c68b81df0ffe)) (q (w 0x227c04e8b7d0cb2 0x1ac3bc8cb102c2 0x1e4c03085a30d26 0x1f8c00188db002e) (w 0x1ee400387cf001a 0x6600988050002 0xc1bc800b0869 0x43dc8c390fee))))))) (q (q (q (q (q (q (w 0x641bf86c50026 0xa41f9828c8017 0xcd436c83c906b2 0x643fc800b0ffe) (w 0x30e43fb87fd000e 0x1ffa005c0010f72 0x6f4300800f1492 0x1ee461c87f7063a)) (q (w 0x1ff42e188710002 0xc1a2875d19ae 0x1064002826c801f 0x42427f8063078a) (w 0x13a432e85d3100e 0x2e141ba86fb0a02 0x1fdc3e7800d0fc6 0x2c1bf86c51872))) (q (q (w 0x1ee422387fd000e 0x3c3fc80030002 0x171c1ce82ae800b 0x31346a485ef119e) (w 0xfc01e802b005a 0x1b641e4835f06ca 0x1fe400287ff066a 0xc1a2875d001e)) (q (w 0x119c3e7800d0fc6 0x1ee461c87f7063a 0x1ac42d186930002 0x1c1bf86c50b86) (w 0xa7c08740058ffa 0x62c0f284870bf2 0x55434780a3013e 0x201c3ff87931276)))) (q (q (q (w 0xc46d81bd002e 0xc743e7800d0fc6 0x43dc8c390fee 0x170c38185b70c4a) (w 0x3e00287fd000e 0x1fdc32e80630869 0x1b1400087b91872 0x1fe400287fd06fe)) (q (w 0xa46fd4013801e 0xae434383c9013a 0x1ffc4038155066a 0x1fe400983790e16) (w 0x1fdc0058005001e 0x1ee400187fd1872 0x1f3c00687e30002 0x27c0c84005800e))) (q (q (w 0x259c46385630262 0x15a415d893b02aa 0x180440387930ffe 0x1f8c46d80170b7a) (w 0x129c085848f0f9e 0x1cf4397849f0952 0x16dc31286670b46 0x1dac28880070f66)) (q (w 0x201400087b9001a 0x2e001800519b2 0x1bec274829d100d 0x1f3c3f18b8508e2) (w 0x201400685a30e7a 0x36001800519b2 0x13a4569819b0c89 0x55473589670cee))))) (q (q (q (q (w 0x2c3fc800d0ffe 0x16dc2e186670e06 0x14443b584a70216 0x1ee43e78007000a) (w 0x7e4000c0010006 0x1616880008007 0x2003c5bf0001 0x16d4000400b8162)) (q (w 0x3e2d08000801b 0x2009c2d70001 0x23ec000401785a6 0x762ca80008033) (w 0x2012cba30001 0x3054000402784de 0xe631d8000806f 0x201dcc130001))) (q (q (w 0x243c000403d9b9a 0x10e1548000807f 0x2022ca6d0001 0x23fc0004047913a) (w 0x12e0c680008093 0x2026c0b70001 0x2e64000404f8472 0x14e24e800080a3)) (q (w 0x2020c0410001 0x8c000405580ce 0x15e0b880008047 0x62000c12b0001) (w 0x6604e803f0dee 0x313a01fc0ab0ff9 0x14401c8e7900e6 0x160028baa8073)))) (q (q (q (w 0xfe031803f199d 0x14da00dc01b18e9 0x9341174035806a 0x53c004405183c6) (w 0x263418663026a 0x155a02cc21d0769 0x242b48b2d1106 0x16e44a08b270cc6)) (q (w 0x225408b85f90652 0x1fea004c5c310e2 0x1fe4403880114f6 0x1ee408f880080b7) (w 0x144421b405f900a 0x41c00b803680c3 0x6440340118022 0x145401d40178ffe))) (q (q (w 0xcd402e8c068033 0xf201dc0190ffe 0x5242b380e9008e 0x95c27088e9126e) (w 0x16ec2e187e30be2 0x10dc0318ca9078a 0x342c630858b17ee 0x200422f87f7074e)) (q (w 0xf611280190ffe 0x294c00f83ed0ef1 0x2004026820d0fc6 0x2ea40088108808f) (w 0x1fc00a87e3000a 0x11c403801709d6 0x1a6c1d28225091e 0x1acc017875d0b6e)))))) (q (q (q (q (q (w 0x643ff803d06fe 0x1602487f91002 0x260422b80bd0615 0x1e4c4f183ed0832) (w 0x11410682210fc6 0x4602487f9009a 0x1bac07b80a10915 0x2040ab86430c36)) (q (w 0x4ec4488d2b0d46 0x5c58184eb0702 0xc7c0028011100e 0xbc1ac836306ba) (w 0x1a6c37f840506ae 0x16dc2dd86b30daa 0xec3fd803d06fe 0xcd42478801044a))) (q (q (w 0x1243fc80190ffe 0x1fec1ac8220800b 0x1acc20c8c07080a 0x741c4837f0b8e) (w 0x1461f87b90fee 0x643ff83351002 0x2632002c0490ff2 0xd9c303805b008a)) (q (w 0xdfc45888010ff6 0x2c23140118092 0x1b5400ac0db013a 0x643ff833506fe) (w 0x1401480490ff2 0x17c0c28a00805f 0x1c2c21287e3100a 0x33cc2048407009a)))) (q (q (q (w 0xdfc04e80170daa 0xf4012879301b6 0xcd44008225005e 0x1243fc80190ffe) (w 0x1401980310052 0x33cc04e80da805f 0x1fdc00e837f0daa 0xa40178c3f0f72)) (q (w 0x643ff8335000a 0x52002c0490ff2 0x20043fd8c070052 0x1fe400c87ff066a) (w 0x1241bf86d50d66 0x5c011828e802b 0x24c00c8167006a 0x13c0ee40178082))) (q (q (w 0x2684403804d051e 0xa462984450336 0x5c3ae836b080a 0x170c3598937002a) (w 0x1ffc002809306fe 0x200402487f90032 0x3740318330800b 0x117c42580290066)) (q (w 0x1fec1bf86b30022 0x1fe400287fd1002 0xa9414040118092 0xc4402b80130492) (w 0x21f2009c049061e 0x4c0cd8683069a 0xe9c00f89290fc6 0x200422f87f7139e))))) (q (q (q (q (w 0x45c2dc87350022 0x1a0a009c0050ffa 0x16200acd090a52 0x37403180ab001e) (w 0x329418e80150052 0x1acc02488010026 0x16dc33e837f0d8a 0x143fe85b90e6a)) (q (w 0x34241ac820c801f 0x4c01480dc8027 0x7401f85d3078a 0x3c61f87b90fee) (w 0x441bf86b30d8a 0x1243fc80050ffa 0xf1420c8218801f 0x18c04e886f08ae))) (q (q (w 0x1fec3ae844302ce 0x1b54527835906d6 0xdfc19a86d90d66 0x14c02087ff0fee) (w 0x1ff402487f9001e 0x10da002c801000a 0x3e66c851104ba 0x164a003c00717cd)) (q (w 0xc942e384070726 0x3c01087fd131a 0xd8436a845f0fee 0x29d43ae840506b6) (w 0x1fe419a837f0d66 0x1400387ff0092 0x114403400f8ff6 0x1fe444b86a5131a)))) (q (q (q (w 0xf3c1bf88b10092 0xe2401340118ff6 0x2014008846d0b8e 0x3c1e487fd19b2) (w 0xcd41bf86b3080a 0x1c3ff80490ff2 0x171a007c7fb000a 0xd845008d4908d2)) (q (w 0x33643fe831d0db2 0x1fe43e48011100a 0xdfc45886c50092 0x1fec00280070ffe) (w 0x2c4c684568023 0x3c01480db013a 0xdfc36a80490ff2 0x2e00280070ffe))) (q (q (w 0x2426b833d1539 0x339c24380510966 0x1cd42db867d0a3a 0x10142dd86ff0b72) (w 0xd5c190800b074e 0x1acc02487f9066a 0x198c0a7811706fe 0x30fc61c80610ffa)) (q (w 0x2600280070ffe 0x2c00480910441 0x1243fc840506b2 0x1c3ff837f0d66) (w 0x10641104009800a 0x1ff401383890b8e 0xd6400487f70792 0x1243fc8335080a))))))))) (q (q (q (w 0x1c3ff837f0d66 0x341a004c0050016 0x2b4c68b80db0832 0x1b5400580090052) (w 0x1243fc833506fe 0x2600280070ffe 0xac66e80d10021 0x1fec53a8c53005a)) (q (w 0x335c02487f9066a 0xdfc35983450eba 0x1ffc00480410fee 0xda005c005000e) (w 0x33cc083801b013a 0x33643b5804b00aa 0x10141e483590ffa 0x335c02487f9066a))) (q (q (w 0x1fdc1bf86d50d66 0x1c3ff80090082 0x33cc001400f800a 0x3401c8043013a) (w 0x19bc15882cb100e 0x66c084879301ce 0x314c5e38445004a 0x43f1800f0052)) (q (w 0x1fdc1bf86d50016 0x335c1a280410eba 0x1243fc83350012 0x280070ffe) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h31 h55 h59 h61 h67 h79 h80 h85 h95 h97 h101 h103 h105 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u97 Z4096 97),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1286 u73 73) u81 81),(R Z2297 u61 61),(R u63 Z3269 63)⟩,⟨Z565,Z1437,(R (R Z2484 u80 80) u128 128),Z3587⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1629 u31 31),Z2783,Z3805⟩,⟨Z1141,Z2065,Z2998,Z3934⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4130,(R Z273 u2 2),(R Z273 u2 2)⟩,(R u82 Z1332 82),Z2333,Z3335⟩,⟨Z625,Z1479,(R (R Z2642 u113 113) u123 123),Z3633⟩,⟨Z948,(R u39 Z1765 39),Z2871,Z3837⟩,⟨Z1187,(R u34 Z2134 34),Z3117,Z3958⟩⟩,⟨⟨⟨Z372,Z4160,Z372,Z372⟩,(R (R Z1389 u95 95) u123 123),Z2371,Z3472⟩,⟨Z703,Z1510,Z2680,Z3719⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),(R Z2906 u128 128),Z3875⟩,⟨Z1215,(R (R Z2221 u99 99) u123 123),(R u127 Z3166 127),Z4044⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1412,(R u127 Z2420 127),Z3539⟩,⟨Z788,Z1536,(R (R Z2748 u85 85) u113 113),Z3761⟩,⟨Z1076,(R u39 Z2016 39),(R (R Z2961 u105 105) u123 123),Z3908⟩,⟨Z1236,Z2242,Z3222,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1299 18),(R Z2302 u61 61),(R u63 Z3273 63)⟩,⟨Z584,Z1441,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3594⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1653 u80 80) u95 95),(R (R Z2802 u102 102) u114 114),Z3810⟩,⟨(R (R Z1155 u31 31) u55 55),Z2076,(R (R Z3017 u106 106) u114 114),Z3938⟩⟩,⟨⟨⟨Z300,Z4136,Z300,Z300⟩,Z1344,Z2341,Z3368⟩,⟨Z637,(R (R Z1495 u85 85) u95 95),Z2647,Z3661⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1802 34),Z2878,Z3848⟩,⟨Z1191,Z2174,(R Z3121 u123 123),(R u97 Z4021 97)⟩⟩,⟨⟨⟨Z385,Z4164,Z385,Z385⟩,Z1394,(R (R Z2381 u102 102) u106 106),Z3491⟩,⟨(R Z721 u80 80),Z1515,(R (R Z2697 u100 100) u114 114),Z3725⟩,⟨(R u82 Z1012 82),(R u39 Z1959 39),(R Z2911 u128 128),Z3883⟩,⟨Z1222,Z2226,Z3194,Z4048⟩⟩,⟨⟨Z520,Z1421,Z2446,Z3546⟩,⟨Z792,Z1541,Z2753,Z3765⟩,⟨(R u18 Z1087 18),(R u39 Z2020 39),Z2966,Z3914⟩,⟨Z1247,Z2256,(R Z3227 u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4120,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R u82 Z1316 82),(R (R Z2324 u101 101) u105 105),Z3319⟩,⟨Z601,Z1447,Z2598,Z3613⟩,⟨Z925,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2837 127),Z3823⟩,⟨(R (R Z1176 u85 85) u95 95),(R Z2086 u33 33),Z3091,Z3946⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4140,(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R Z1364 u31 31) u59 59),Z2345,Z3432⟩,⟨(R u79 Z647 79),Z1500,Z2655,Z3684⟩,⟨(R u18 Z972 18),(R u39 Z1854 39),(R Z2884 u55 55),Z3859⟩,⟨Z1200,(R Z2193 u59 59),(R u127 Z3152 127),Z4032⟩⟩,⟨⟨(R Z405 u80 80),Z1400,(R u63 Z2388 63),Z3498⟩,⟨(R u79 Z765 79),Z1527,Z2707,Z3737⟩,⟨Z1032,(R (R u39 Z1979 39) u55 55),Z2922,Z3895⟩,⟨Z1226,Z2230,(R Z3200 u61 61),Z4054⟩⟩,⟨⟨Z532,Z1426,Z2453,Z3561⟩,⟨Z796,Z1551,Z2761,Z3786⟩,⟨(R u82 Z1113 82),Z2028,Z2972,Z3918⟩,⟨(R Z1259 u17 17),(R (R Z2271 u100 100) u106 106),(R u127 Z3254 127),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4124,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1325 82),Z2329,Z3325⟩,⟨(R Z616 u80 80),(R (R Z1469 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3618⟩,⟨Z936,(R u39 Z1751 39),(R u127 Z2850 127),Z3830⟩,⟨(R (R Z1181 u85 85) u95 95),(R u34 Z2122 34),(R Z3096 u59 59),Z3952⟩⟩,⟨⟨⟨Z353,Z4156,Z353,Z353⟩,Z1370,Z2355,Z3447⟩,⟨(R (R Z669 u69 69) u73 73),Z1504,(R Z2670 u50 50),Z3704⟩,⟨(R u82 Z997 82),(R u39 Z1868 39),Z2897,Z3866⟩,⟨Z1211,(R (R (R Z2217 u99 99) u105 105) u123 123),(R u127 Z3162 127),(R u97 Z4037 97)⟩⟩,⟨⟨(R u1 Z423 1),Z1406,(R u63 (R u39 Z2399 39) 63),Z3521⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z1532,(R (R Z2722 u55 55) u61 61),Z3756⟩,⟨Z1043,Z2011,(R (R Z2935 u59 59) u61 61),Z3902⟩,⟨Z1232,Z2235,Z3212,Z4060⟩⟩,⟨⟨(R u79 Z545 79),Z1430,Z2460,Z3577⟩,⟨(R Z801 u15 15),Z1618,(R Z2776 u50 50),Z3794⟩,⟨(R u82 Z1120 82),Z2057,(R Z2990 u50 50),(R u97 Z3927 97)⟩,⟨Z1268,Z2276,(R u63 Z3265 63),(R u97 Z4084 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R u97 Z4098 97),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1288,Z2298,(R u63 Z3270 63)⟩,⟨Z571,Z1438,(R (R Z2485 u80 80) u128 128),Z3589⟩,⟨(R u82 Z906 82),(R Z1630 u31 31),Z2788,Z3806⟩,⟨(R (R Z1151 u31 31) u55 55),Z2067,Z3004,Z3935⟩⟩,⟨⟨⟨Z287,Z4131,Z287,Z287⟩,(R u82 Z1334 82),Z2335,Z3337⟩,⟨Z626,Z1480,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3635⟩,⟨Z950,Z1766,Z2872,Z3840⟩,⟨Z1188,(R u34 Z2137 34),(R (R Z3118 u123 123) u128 128),Z3959⟩⟩,⟨⟨⟨Z373,Z4161,Z373,Z373⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2376 u102 102) u106 106),Z3475⟩,⟨Z716,Z1512,Z2682,Z3721⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),(R Z2907 u128 128),Z3880⟩,⟨Z1216,(R (R (R Z2222 u99 99) u105 105) u123 123),Z3175,Z4045⟩⟩,⟨⟨Z512,Z1413,(R u127 (R u79 Z2424 79) 127),Z3540⟩,⟨Z789,Z1538,(R (R (R Z2749 u85 85) u101 101) u113 113),Z3762⟩,⟨(R u18 Z1077 18),(R u39 Z2017 39),(R (R (R Z2962 u105 105) u113 113) u123 123),Z3909⟩,⟨Z1239,Z2247,(R Z3224 u128 128),(R u97 Z4066 97)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1303 18),Z2306,(R u63 Z3274 63)⟩,⟨Z585,Z1442,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3595⟩,⟨Z917,(R (R Z1654 u95 95) u128 128),(R (R Z2804 u102 102) u114 114),Z3813⟩,⟨Z1161,Z2077,Z3071,Z3939⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4137,(R u39 Z304 39),(R u39 Z304 39)⟩,Z1349,Z2342,Z3380⟩,⟨Z638,(R Z1496 u95 95),Z2652,Z3670⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1810 34),(R Z2880 u55 55),Z3849⟩,⟨Z1192,Z2179,(R (R Z3122 u123 123) u128 128),Z4023⟩⟩,⟨⟨⟨Z389,Z4165,Z389,Z389⟩,Z1395,Z2382,Z3493⟩,⟨(R Z723 u80 80),Z1516,(R (R Z2699 u100 100) u114 114),Z3726⟩,⟨Z1021,(R u39 Z1962 39),Z2912,Z3884⟩,⟨Z1223,Z2227,Z3196,Z4049⟩⟩,⟨⟨Z521,Z1423,Z2448,Z3553⟩,⟨Z793,Z1542,Z2755,Z3773⟩,⟨(R u18 Z1089 18),(R u39 Z2021 39),Z2968,Z3915⟩,⟨Z1248,Z2259,(R Z3229 u128 128),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1319 82),(R Z2325 u105 105),Z3321⟩,⟨(R Z612 u80 80),Z1452,Z2610,Z3614⟩,⟨Z926,(R u34 Z1719 34),(R u127 Z2841 127),Z3826⟩,⟨(R (R Z1177 u85 85) u95 95),(R Z2088 u33 33),(R Z3092 u59 59),(R u97 Z3948 97)⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4153,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1366 u31 31) u59 59),Z2348,Z3441⟩,⟨(R u79 Z648 79),Z1501,Z2656,Z3686⟩,⟨(R u18 Z981 18),(R u39 Z1855 39),Z2891,Z3860⟩,⟨Z1202,(R Z2195 u59 59),(R u127 Z3153 127),Z4033⟩⟩,⟨⟨(R u1 Z417 1),Z1401,(R u63 (R u39 Z2390 39) 63),Z3505⟩,⟨(R u79 Z768 79),Z1528,Z2710,Z3738⟩,⟨Z1037,(R (R u39 Z1982 39) u55 55),Z2932,Z3896⟩,⟨Z1227,Z2231,(R Z3201 u61 61),Z4055⟩⟩,⟨⟨(R Z533 u15 15),Z1427,Z2456,Z3572⟩,⟨Z797,Z1552,Z2762,Z3787⟩,⟨(R u82 Z1114 82),Z2030,Z2977,Z3923⟩,⟨(R Z1260 u17 17),(R Z2272 u106 106),(R u127 Z3255 127),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z4127,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1328 82),Z2330,Z3327⟩,⟨(R Z617 u80 80),(R (R Z1470 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3619⟩,⟨Z937,(R u39 Z1752 39),(R Z2855 u103 103),Z3831⟩,⟨Z1182,(R u34 Z2125 34),Z3111,Z3955⟩⟩,⟨⟨⟨Z361,Z4157,Z361,Z361⟩,Z1375,Z2358,Z3452⟩,⟨Z671,Z1507,(R Z2671 u50 50),Z3706⟩,⟨(R u82 Z998 82),(R Z1877 u33 33),Z2898,Z3868⟩,⟨Z1212,(R (R Z2218 u99 99) u105 105),(R u127 Z3163 127),Z4039⟩⟩,⟨⟨(R u1 Z424 1),Z1407,(R u127 Z2411 127),Z3524⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1533,(R (R Z2724 u55 55) u61 61),Z3758⟩,⟨(R Z1044 u17 17),(R u39 Z2013 39),(R (R Z2938 u59 59) u61 61),Z3903⟩,⟨Z1233,Z2236,Z3213,Z4061⟩⟩,⟨⟨Z548,Z1432,Z2466,Z3578⟩,⟨(R Z802 u15 15),Z1620,(R Z2778 u50 50),Z3799⟩,⟨Z1129,(R (R (R Z2058 u100 100) u102 102) u103 103),(R Z2991 u50 50),Z3929⟩,⟨Z1274,Z2281,(R u63 Z3266 63),(R u97 Z4086 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z100 1),(R u97 Z4100 97),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1293 18),(R Z2299 u61 61),(R u63 Z3271 63)⟩,⟨Z572,Z1439,(R (R Z2486 u80 80) u128 128),Z3591⟩,⟨(R u82 Z907 82),(R Z1631 u31 31),Z2794,Z3808⟩,⟨(R (R Z1153 u31 31) u55 55),Z2070,(R (R Z3015 u106 106) u114 114),Z3936⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z4132,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,Z1341,Z2338,Z3339⟩,⟨Z627,Z1483,(R (R Z2645 u99 99) u123 123),Z3639⟩,⟨Z952,(R u34 Z1800 34),Z2875,Z3842⟩,⟨Z1189,Z2170,(R (R Z3119 u123 123) u128 128),Z3960⟩⟩,⟨⟨⟨Z378,Z4162,Z378,Z378⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2377 u102 102) u106 106),Z3488⟩,⟨(R Z718 u80 80),Z1513,Z2691,Z3722⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R Z2909 u128 128),Z3881⟩,⟨Z1217,Z2223,Z3177,Z4046⟩⟩,⟨⟨Z515,Z1414,(R u127 (R u79 Z2427 79) 127),Z3542⟩,⟨Z790,Z1539,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3763⟩,⟨(R u18 Z1081 18),(R u39 Z2018 39),(R (R (R Z2964 u105 105) u113 113) u123 123),Z3912⟩,⟨Z1242,Z2249,(R Z3225 u128 128),Z4068⟩⟩⟩,⟨⟨⟨⟨Z184,Z4118,Z184,Z184⟩,(R u18 Z1305 18),Z2312,Z3317⟩,⟨Z588,Z1444,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3596⟩,⟨Z922,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2805 u102 102) u114 114),Z3816⟩,⟨Z1162,Z2080,Z3086,Z3944⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4138,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1355,Z2343,Z3397⟩,⟨(R Z639 u15 15),(R (R Z1497 u85 85) u95 95),Z2653,Z3680⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1811 34),(R Z2881 u55 55),Z3854⟩,⟨Z1197,Z2185,(R Z3123 u128 128),Z4025⟩⟩,⟨⟨⟨(R Z403 u80 80),Z4166,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1398,(R u39 Z2384 39),Z3495⟩,⟨(R u79 Z761 79),Z1525,Z2700,Z3733⟩,⟨Z1025,(R u39 Z1965 39),Z2920,Z3885⟩,⟨Z1224,Z2228,(R Z3198 u61 61),Z4050⟩⟩,⟨⟨Z522,Z1424,Z2450,Z3559⟩,⟨Z794,Z1545,Z2756,Z3774⟩,⟨(R u18 Z1093 18),Z2025,Z2969,Z3916⟩,⟨Z1251,Z2268,(R u63 Z3235 63),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),Z4122,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1322 82),(R Z2326 u101 101),Z3323⟩,⟨(R Z613 u80 80),Z1455,(R (R Z2615 u55 55) u59 59),Z3616⟩,⟨Z934,(R u34 Z1720 34),(R u127 Z2843 127),Z3828⟩,⟨(R (R Z1179 u85 85) u95 95),(R Z2089 u33 33),(R Z3093 u59 59),Z3950⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4154,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1367 u31 31) u59 59),Z2349,Z3445⟩,⟨Z654,Z1502,Z2664,Z3691⟩,⟨(R u18 Z983 18),(R u39 Z1866 39),Z2892,Z3861⟩,⟨Z1205,(R Z2196 u59 59),(R u127 Z3154 127),Z4034⟩⟩,⟨⟨(R u1 Z420 1),Z1403,(R u63 Z2394 63),Z3506⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1529,Z2719,Z3739⟩,⟨Z1038,(R (R u39 Z1983 39) u55 55),(R (R Z2933 u59 59) u61 61),Z3900⟩,⟨Z1228,Z2232,Z3209,Z4056⟩⟩,⟨⟨(R Z534 u15 15),Z1428,Z2458,Z3574⟩,⟨(R Z798 u15 15),Z1606,Z2767,Z3789⟩,⟨(R u82 Z1115 82),Z2031,Z2978,Z3924⟩,⟨Z1262,(R (R Z2273 u100 100) u106 106),(R u127 Z3260 127),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z4128,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1329 82),Z2331,Z3328⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2627,Z3620⟩,⟨(R Z940 u17 17),(R u39 Z1763 39),Z2859,Z3833⟩,⟨Z1184,(R u34 Z2128 34),Z3112,Z3956⟩⟩,⟨⟨⟨Z362,Z4158,Z362,Z362⟩,Z1381,Z2359,Z3469⟩,⟨Z674,Z1508,(R Z2673 u50 50),Z3716⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),Z2901,Z3873⟩,⟨Z1213,(R (R Z2219 u105 105) u123 123),(R u127 Z3164 127),Z4040⟩⟩,⟨⟨Z497,Z1410,(R u127 Z2414 127),Z3536⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),Z1534,(R (R Z2726 u55 55) u61 61),Z3759⟩,⟨(R Z1046 u17 17),(R u39 Z2014 39),(R (R (R Z2959 u105 105) u113 113) u123 123),(R u97 Z3905 97)⟩,⟨Z1234,Z2240,Z3220,Z4062⟩⟩,⟨⟨(R u79 Z557 79),Z1433,Z2472,Z3579⟩,⟨(R u18 Z890 18),Z1623,(R Z2779 u50 50),Z3800⟩,⟨Z1130,(R (R (R Z2059 u100 100) u102 102) u103 103),Z2992,Z3930⟩,⟨(R (R Z1282 u73 73) u81 81),Z2283,(R u63 Z3267 63),(R u97 Z4092 97)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z101 1),(R u97 Z4102 97),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1297 18),(R Z2300 u61 61),(R u63 Z3272 63)⟩,⟨Z575,Z1440,Z2499,Z3593⟩,⟨(R u82 Z910 82),Z1643,(R (R Z2800 u102 102) u114 114),Z3809⟩,⟨(R (R Z1154 u31 31) u55 55),Z2074,(R (R Z3016 u106 106) u114 114),Z3937⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z4135,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,Z1343,Z2339,Z3341⟩,⟨Z628,(R (R Z1494 u85 85) u95 95),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3641⟩,⟨Z961,(R u34 Z1801 34),Z2877,Z3847⟩,⟨Z1190,Z2172,(R (R Z3120 u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨Z382,Z4163,Z382,Z382⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2380 u102 102) u106 106),Z3489⟩,⟨(R Z720 u80 80),Z1514,(R (R Z2696 u100 100) u114 114),Z3724⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),(R Z2910 u128 128),Z3882⟩,⟨Z1218,Z2224,Z3188,Z4047⟩⟩,⟨⟨Z516,Z1418,Z2435,Z3543⟩,⟨Z791,Z1540,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3764⟩,⟨(R u18 Z1083 18),(R u39 Z2019 39),Z2965,Z3913⟩,⟨Z1245,Z2255,(R Z3226 u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4119,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u18 Z1306 18),(R (R Z2323 u101 101) u105 105),Z3318⟩,⟨Z590,Z1446,Z2594,Z3602⟩,⟨Z924,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 Z2834 127),Z3817⟩,⟨Z1165,Z2083,Z3087,Z3945⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4139,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1363 u31 31) u59 59),Z2344,Z3422⟩,⟨(R Z640 u15 15),(R (R Z1499 u85 85) u95 95),Z2654,Z3683⟩,⟨(R u18 Z971 18),(R u34 Z1813 34),(R Z2883 u55 55),Z3858⟩,⟨Z1199,(R Z2191 u59 59),(R u127 Z3151 127),Z4030⟩⟩,⟨⟨⟨(R Z404 u80 80),Z4167,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1399,(R u63 Z2385 63),Z3496⟩,⟨(R u79 Z763 79),Z1526,Z2706,Z3735⟩,⟨Z1027,(R u39 Z1971 39),Z2921,Z3886⟩,⟨Z1225,Z2229,(R Z3199 u61 61),(R u97 Z4052 97)⟩⟩,⟨⟨Z528,Z1425,Z2452,Z3560⟩,⟨Z795,Z1546,Z2757,Z3784⟩,⟨(R u18 Z1094 18),Z2027,Z2971,Z3917⟩,⟨(R Z1256 u17 17),(R (R Z2270 u100 100) u106 106),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4123,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1323 82),(R (R Z2328 u101 101) u105 105),Z3324⟩,⟨(R Z614 u80 80),Z1464,(R (R Z2616 u55 55) u59 59),Z3617⟩,⟨Z935,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z2847 127),Z3829⟩,⟨(R Z1180 u95 95),(R u34 Z2119 34),(R Z3094 u59 59),Z3951⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z4155,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,Z1369,Z2354,Z3446⟩,⟨(R u79 Z660 79),Z1503,Z2665,Z3697⟩,⟨(R u18 Z985 18),(R u39 Z1867 39),Z2895,Z3862⟩,⟨Z1210,Z2203,(R u127 Z3161 127),Z4035⟩⟩,⟨⟨(R u1 Z421 1),Z1404,(R u63 (R u39 Z2396 39) 63),Z3517⟩,⟨(R (R u79 Z772 79) u80 80),Z1530,(R (R Z2721 u55 55) u61 61),Z3745⟩,⟨Z1039,(R (R u39 Z1984 39) u55 55),(R (R Z2934 u59 59) u61 61),Z3901⟩,⟨Z1231,Z2233,Z3211,Z4059⟩⟩,⟨⟨(R u79 Z544 79),Z1429,Z2459,Z3575⟩,⟨(R Z799 u15 15),Z1617,Z2768,Z3791⟩,⟨(R u82 Z1119 82),Z2037,(R Z2989 u50 50),Z3925⟩,⟨Z1265,(R (R Z2275 u100 100) u106 106),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R u97 Z4082 97)⟩⟩⟩,⟨⟨⟨⟨Z218,Z4129,Z218,Z218⟩,(R u82 Z1331 82),Z2332,Z3333⟩,⟨Z624,(R (R Z1473 u31 31) u61 61),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3632⟩,⟨(R Z941 u17 17),(R u39 Z1764 39),Z2870,Z3835⟩,⟨Z1186,(R u34 Z2131 34),Z3113,Z3957⟩⟩,⟨⟨⟨Z363,Z4159,Z363,Z363⟩,(R Z1388 u95 95),Z2365,Z3470⟩,⟨Z694,Z1509,Z2678,Z3718⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),Z2904,Z3874⟩,⟨Z1214,(R (R (R Z2220 u99 99) u105 105) u123 123),(R u127 Z3165 127),Z4041⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1411,(R u127 (R u79 Z2418 79) 127),Z3538⟩,⟨(R (R u79 Z776 79) u95 95),Z1535,(R (R Z2747 u101 101) u113 113),Z3760⟩,⟨(R Z1048 u17 17),(R u39 Z2015 39),(R (R Z2960 u113 113) u123 123),Z3907⟩,⟨Z1235,Z2241,Z3221,Z4063⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1436,(R Z2482 u128 128),Z3582⟩,⟨(R u18 Z891 18),(R Z1628 u31 31),Z2781,Z3803⟩,⟨Z1135,(R (R (R Z2060 u100 100) u102 102) u103 103),Z2995,Z3931⟩,⟨(R (R Z1285 u73 73) u81 81),Z2294,(R u63 Z3268 63),(R u97 Z4094 97)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
