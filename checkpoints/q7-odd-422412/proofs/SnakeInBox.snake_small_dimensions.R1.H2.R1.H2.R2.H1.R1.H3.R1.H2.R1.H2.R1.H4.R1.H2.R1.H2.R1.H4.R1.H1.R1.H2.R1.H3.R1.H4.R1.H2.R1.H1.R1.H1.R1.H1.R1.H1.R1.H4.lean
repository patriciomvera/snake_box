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
private def s2577046 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297241) (lf 62129454243913) (lf 3457383)) (node (lf 14832345229) (lf 106115557171377) (lf 132507057856689) (lf 1245208)) (node (lf 58827831894059) (lf 63227757748243) (lf 2072701) (lf 1884262)) (node (lf 63225610018867) (lf 1810525) (lf 3522863) (lf 63225610018867))) (node (node (lf 1140973579) (lf 1414162721943142426) (lf 1925227) (lf 3457393)) (node (lf 1843353) (lf 5973352521) (lf 137455330025650) (lf 123155772080156)) (node (lf 1433647) (lf 47834326425623) (lf 1139544861982818492) (lf 128657491050586)) (node (lf 7852171315) (lf 139103322218653) (lf 3350935) (lf 7852171315))) (node (node (lf 46731190542357) (lf 33539064438813) (lf 68727060930667) (lf 3187075)) (node (lf 30239724216359) (lf 7315628109) (lf 139104664576181) (lf 117659958689846)) (node (lf 35737416622125) (lf 66526963769431) (lf 3162371) (lf 131957099724906)) (node (lf 1396146124410372118) (lf 1827035) (lf 3440975) (lf 1396146124410372118))) (node (node (lf 1269787) (lf 139100906021037) (lf 16175194347) (lf 102264245534736)) (node (lf 126456052383911) (lf 6510223377) (lf 136905574121688) (lf 133053390143546)) (node (lf 106114751783081) (lf 123159866687640) (lf 3178789) (lf 106114751783081)) (node (lf 35737953542169) (lf 194620672491619) (lf 3391835) (lf 35737953542169)))) (node (node (node (lf 4764852231) (lf 106115288604825) (lf 66528037642313) (lf 3359083)) (node (lf 1237135) (lf 106115490054320) (lf 1085498367919390896) (lf 126454038577176)) (node (lf 10994736874783114616842) (lf 12470512453668838203410) (lf 14020102025498824769596) (lf 2031736)) (node (lf 63225878470707) (lf 53332555816989) (lf 3408183) (lf 63225878470707))) (node (node (lf 3154239495) (lf 103366643826842) (lf 58830516477995) (lf 3391859)) (node (lf 12953297049) (lf 6107537483) (lf 2007157) (lf 133051376877596)) (node (lf 1360113478899417126) (lf 12617996332616565440534) (lf 1958111) (lf 138553095848026)) (node (lf 7852236853) (lf 1826911) (lf 3506497) (lf 7852236853))) (node (node (lf 47832447000599) (lf 68723839311925) (lf 68727060930637) (lf 3416479)) (node (lf 30239724199943) (lf 1504253957957566534) (lf 138555110105268) (lf 128655075131446)) (node (lf 62126769446959) (lf 66526963769429) (lf 3350935) (lf 136355548954736)) (node (lf 101167352135846) (lf 106390194929471084095537232) (lf 3162451) (lf 101167352135846))) (node (node (lf 50029725442059) (lf 106115557073053) (lf 16040943791) (lf 119856431841296)) (node (lf 7046832169) (lf 62128917192777) (lf 136904768684216) (lf 117660629778496)) (node (lf 132504104607919) (lf 1794139) (lf 3309861) (lf 132504104607919)) (node (lf 66524816023593) (lf 1612345848116297798) (lf 3318163) (lf 66524816023593)))) (node (node (node (lf 1812062219) (lf 9150418326558640242840) (lf 13282196226605859799080) (lf 3506539)) (node (lf 14966546575) (lf 6912811079) (lf 64329148555347) (lf 136349643374616)) (node (lf 7315234859) (lf 6241853525) (lf 139105067180253) (lf 126458199326806)) (node (lf 133602945179827) (lf 68725987057741) (lf 3522871) (lf 133602945179827))) (node (node (lf 10035389090457605750792) (lf 137451504287898) (lf 1630361895557480490) (lf 3277173)) (node (lf 1008911880117485712) (lf 7181262859) (lf 68727329415221) (lf 105564793733166)) (node (lf 97318524477583) (lf 14497276054) (lf 8658067553) (lf 133055940280416)) (node (lf 12685090997) (lf 794719) (lf 3195205) (lf 12685090997))) (node (node (lf 12282175639) (lf 95509714816837451367415836) (lf 13429788193594314162220) (lf 3441023)) (node (lf 10847144907794660253702) (lf 1712209) (lf 66527500640313) (lf 105565599039546)) (node (lf 62125695672337) (lf 66526963769369) (lf 3547567) (lf 62125695672337)) (node (lf 1515577) (lf 12987084341976450662480) (lf 3359063) (lf 1515577))) (node (node (lf 10404368996933625331722) (lf 139100905906333) (lf 62129722695729) (lf 131951059927056)) (node (lf 15637749927) (lf 132506252353681) (lf 16980599003) (lf 128655746220096)) (node (lf 132504104607913) (lf 12765570287955625000986) (lf 3162411) (lf 132504104607913)) (node (lf 106115288719541) (lf 131407277777063) (lf 3473761) (lf 106115288719541)))) (node (node (node (lf 5033385995) (lf 32439015923739) (lf 136905372803241) (lf 3342701)) (node (lf 1581213) (lf 12027736550504451858438) (lf 1666395641519816754) (lf 105563585773596)) (node (lf 12685025453) (lf 1761367) (lf 1139548161054703836) (lf 136353804124246)) (node (lf 133053122248883) (lf 105181121531399715324264476) (lf 3391803) (lf 133053122248883))) (node (node (lf 5570224147) (lf 35738222026781) (lf 137454927315179) (lf 3375481)) (node (lf 1482921) (lf 6241755211) (lf 13724936101522781667380) (lf 138550143057966)) (node (lf 130853696299150) (lf 53332287348821) (lf 8658034753) (lf 131956831289446)) (node (lf 31339772796967) (lf 15101321435) (lf 3162439) (lf 31339772796967))) (node (node (lf 117659959230615) (lf 139101174472891) (lf 139104396091565) (lf 83572547584016)) (node (lf 127005875314855) (lf 6510223433) (lf 13872528070709319761976) (lf 123157785346106)) (node (lf 91882494582086001678942224) (lf 123709622509721) (lf 3162391) (lf 91882494582086001678942224)) (node (lf 35737953558553) (lf 15101305041) (lf 3539287) (lf 35737953558553))) (node (node (lf 14698373275) (lf 11806492703664571351088) (lf 13577380161132188991536) (lf 85772107743256)) (node (lf 32438747504683) (lf 63228026200147) (lf 16846315707) (lf 138551351017536)) (node (lf 8855301943827497287824) (lf 122060556427418) (lf 3408175) (lf 8855301943827497287824)) (node (lf 106115288719513) (lf 130857454854310) (lf 3162467) (lf 106115288719513))))) (node (node (node (node (lf 4764803079) (lf 106115288703129) (lf 62129454243881) (lf 3506535)) (node (lf 1269911) (lf 12953559225) (lf 132506789224625) (lf 117657945423896)) (node (lf 58827026554891) (lf 63228026183699) (lf 68727329235005) (lf 1917034)) (node (lf 63225878454323) (lf 53332555817045) (lf 3211569) (lf 63225878454323))) (node (node (lf 1140973575) (lf 103916399648923) (lf 59930565173323) (lf 3482023)) (node (lf 1581201) (lf 7047094345) (lf 137455330025650) (lf 126454307012636)) (node (lf 26941189349415) (lf 12617996333166656897094) (lf 25636634718) (lf 131956025983066)) (node (lf 4094107701) (lf 138553499295962) (lf 3375425) (lf 4094107701))) (node (node (lf 1237015) (lf 68723570860077) (lf 62129722712141) (lf 3219847)) (node (lf 56628003282983) (lf 5436432399) (lf 139104933028021) (lf 119858981978166)) (node (lf 35737416622121) (lf 53332287348761) (lf 3187075) (lf 136355146301546)) (node (lf 101717107957927) (lf 1827031) (lf 3457359) (lf 101717107957927))) (node (node (lf 32437539397651) (lf 139100906021021) (lf 16175194343) (lf 105562780467216)) (node (lf 3288670247) (lf 7583965201) (lf 136905574121656) (lf 136351925076026)) (node (lf 97318524493969) (lf 1117015867454570648) (lf 3195173) (lf 97318524493969)) (node (lf 66524816023605) (lf 194621209362531) (lf 3473755) (lf 66524816023605)))) (node (node (node (lf 2617434119) (lf 136902151184553) (lf 66528037642281) (lf 3391851)) (node (lf 1826967) (lf 630857) (lf 1085498367650955440) (lf 128653061865496)) (node (lf 10994736881380184383498) (lf 5973385299) (lf 14020102025498287898684) (lf 2064508)) (node (lf 63225610002451) (lf 68725718605853) (lf 3424567) (lf 63225610002451))) (node (node (lf 11745239183) (lf 137451571470514) (lf 1630362445917470794) (lf 3424627)) (node (lf 12953297041) (lf 58829979623499) (lf 68727597867123) (lf 136349911810076)) (node (lf 1360113478899417102) (lf 122610110881943) (lf 16779165918) (lf 126458870415456)) (node (lf 12416622771) (lf 6510338139) (lf 3522881) (lf 12416622771))) (node (node (lf 47832446984211) (lf 35738221912093) (lf 68727060930605) (lf 3359103)) (node (lf 56628540203047) (lf 1504253957957566478) (lf 2039929) (lf 131953610063926)) (node (lf 62125695688721) (lf 53332287332377) (lf 3449251) (lf 138554572243056)) (node (lf 101167352135830) (lf 12986944728738600517712) (lf 3293523) (lf 101167352135830))) (node (node (lf 50031738724379) (lf 139101174472877) (lf 16040911023) (lf 123154966773776)) (node (lf 7046897705) (lf 62127843385361) (lf 1121530463204868280) (lf 119859653066816)) (node (lf 132503030849681) (lf 51133398278219) (lf 3326245) (lf 132503030849681)) (node (lf 66524816023577) (lf 1612345848116297766) (lf 3375457) (lf 66524816023577)))) (node (node (node (lf 2885804043) (lf 1531963) (lf 136905372803303) (lf 3178861)) (node (lf 122056126677134) (lf 6912925767) (lf 64329148555315) (lf 138548666662936)) (node (lf 4094042157) (lf 7852466261) (lf 139105067180221) (lf 128657222615126)) (node (lf 133603213615283) (lf 53332555702301) (lf 3211577) (lf 133603213615283))) (node (node (lf 14026940557) (lf 1548349) (lf 137454927315179) (lf 3309941)) (node (lf 368681) (lf 58829979607051) (lf 68727597867093) (lf 1425454)) (node (lf 131403519221927) (lf 122060287959190) (lf 8658067521) (lf 136354475212896)) (node (lf 16443187381) (lf 6376087639) (lf 3227973) (lf 16443187381))) (node (node (lf 14429659287) (lf 106115557187765) (lf 139104396091627) (lf 3473791)) (node (lf 10847144912192706764806) (lf 6510223437) (lf 13872528070710125199448) (lf 1523770)) (node (lf 35737416572945) (lf 103972048106303450790821912) (lf 3383707) (lf 35737416572945)) (node (lf 35737953558581) (lf 12987084341976316444752) (lf 3424599) (lf 35737953558581))) (node (node (lf 12550643867) (lf 9298010295745849426076) (lf 62129722499121) (lf 133050571571216)) (node (lf 12416589993) (lf 15034097808) (lf 16980598971) (lf 131954281152576)) (node (lf 132504104607889) (lf 12765570287955624935450) (lf 3244331) (lf 132504104607889)) (node (lf 101717107974297) (lf 15973810407) (lf 3490145) (lf 101717107974297)))) (node (node (node (lf 5033517067) (lf 1414163272303001642) (lf 131957033582760) (lf 3285391)) (node (lf 1843357) (lf 5436416071) (lf 1666395641519685682) (lf 1277980)) (node (lf 15906250925) (lf 48934106587207) (lf 1139548161054703804) (lf 138552827412566)) (node (lf 133053390684339) (lf 139103322218715) (lf 3506491) (lf 133053390684339))) (node (node (lf 3422773267) (lf 68723839311931) (lf 16779149547) (lf 3408249)) (node (lf 1482925) (lf 7315497035) (lf 13724936103172250435636) (lf 102266795671606)) (node (lf 1071953480082833550) (lf 66526426882133) (lf 8657969249) (lf 133056342933606)) (node (lf 1396146674501828646) (lf 15101321431) (lf 3211591) (lf 1396146674501828646))) (node (node (lf 1253401) (lf 103916399665309) (lf 131957302050988) (lf 85771570872336)) (node (lf 127005875364007) (lf 7583965257) (lf 136905641238745) (lf 126456320278586)) (node (lf 106114751783085) (lf 136903762043033) (lf 3375385) (lf 106114751783085)) (node (lf 66524816023607) (lf 15101272273) (lf 3178841) (lf 66524816023607))) (node (node (lf 1286173) (lf 1441222253865304120) (lf 13577380161132188794928) (lf 100065759117336)) (node (lf 58827026571307) (lf 63227623530515) (lf 16846250203) (lf 1753174)) (node (lf 8855301943827363070096) (lf 1126021967399051418) (lf 3440943) (lf 8855301943827363070096)) (node (lf 136902151184567) (lf 15973802150) (lf 3342691) (lf 136902151184567))))) (node (node (node (node (lf 1543626759) (lf 136902151184565) (lf 66527500755017) (lf 3211625)) (node (lf 1269903) (lf 12953559217) (lf 1085498367919587536) (lf 119856968712216)) (node (lf 58827831861259) (lf 12470404365078758055954) (lf 14020102025498824900700) (lf 1966192)) (node (lf 63225475784723) (lf 53332555817037) (lf 3326259) (lf 63225475784723))) (node (node (lf 3154255887) (lf 138001394393267) (lf 59930565173291) (lf 3506545)) (node (lf 1843345) (lf 7047159881) (lf 16376553650) (lf 128653330300956)) (node (lf 26941189316623) (lf 12617996333166656897046) (lf 2056431) (lf 133055537627226)) (node (lf 7852204085) (lf 123160135155868) (lf 3440961) (lf 7852204085))) (node (node (lf 47830433718291) (lf 68723570860061) (lf 62129722712109) (lf 3375485)) (node (lf 30239321546759) (lf 5436399631) (lf 136355885498548) (lf 123157516910646)) (node (lf 62125695688745) (lf 66526426882121) (lf 3293443) (lf 138554169589866)) (node (lf 101717107957911) (lf 1843297) (lf 3490127) (lf 101717107957911))) (node (node (lf 50029725442067) (lf 106115557138589) (lf 16175194287) (lf 1179664)) (node (lf 3825541159) (lf 62128917192781) (lf 136905573990584) (lf 138550948364346)) (node (lf 132503030849705) (lf 136354006220952) (lf 3227941) (lf 132503030849705)) (node (lf 66524279119897) (lf 1892455) (lf 3490139) (lf 66524279119897)))) (node (node (node (lf 4764917767) (lf 136901614182553) (lf 13282160193960348811304) (lf 3441003)) (node (lf 1826959) (lf 178126521466952) (lf 1085497268139327664) (lf 131951596797976)) (node (lf 3288703019) (lf 6241820755) (lf 139105067245789) (lf 119861129461846)) (node (lf 11289668611578937106450) (lf 68725987057749) (lf 3473719) (lf 11289668611578937106450))) (node (node (lf 11678122127) (lf 1126003273486450842) (lf 1630362445917470762) (lf 3506547)) (node (lf 12953264273) (lf 7181393995) (lf 66528306159701) (lf 138548935098396)) (node (lf 1360113478899384334) (lf 14899937495) (lf 8658067577) (lf 128657893703776)) (node (lf 12685058227) (lf 6510338139) (lf 3547567) (lf 12685058227))) (node (node (lf 47832446984199) (lf 68723839311917) (lf 13429734148749316948012) (lf 3383707)) (node (lf 56628003266567) (lf 1504253957957533710) (lf 66528306077753) (lf 136351656640566)) (node (lf 35737416605713) (lf 66526963769417) (lf 3482023) (lf 136355683172466)) (node (lf 101167352037526) (lf 12987084341976450695256) (lf 3342675) (lf 101167352037526))) (node (node (lf 50031738707987) (lf 139101174472861) (lf 1974385) (lf 126453501706256)) (node (lf 11879653543) (lf 62128917192721) (lf 16980599027) (lf 123158187999296)) (node (lf 106114751766673) (lf 51133398278171) (lf 3162407) (lf 106114751766673)) (node (lf 66524279021593) (lf 1612345848116068390) (lf 3408225) (lf 66524279021593)))) (node (node (node (lf 5033287691) (lf 33539064487979) (lf 132506789404841) (lf 3244397)) (node (lf 1286297) (lf 5839052807) (lf 64329148424243) (lf 100066027552796)) (node (lf 7315267629) (lf 7852499029) (lf 139104664527037) (lf 131955757547606)) (node (lf 133603213631667) (lf 68725987057693) (lf 3326265) (lf 133603213631667))) (node (node (lf 1812127763) (lf 35738222026805) (lf 137454927315179) (lf 3342709)) (node (lf 160532187676712) (lf 12175328519691929477130) (lf 68727597867061) (lf 123156980039726)) (node (lf 96768768655502) (lf 14899929238) (lf 8658034801) (lf 138553498501216)) (node (lf 16443220149) (lf 778331) (lf 3293509) (lf 16443220149))) (node (node (lf 118209782161559) (lf 106115557187757) (lf 132507057873069) (lf 3506559)) (node (lf 100617059377319) (lf 7583965261) (lf 13872528070710125199416) (lf 117660227125306)) (node (lf 62126769446953) (lf 103972048137830297449857048) (lf 3293449) (lf 62126769446953)) (node (lf 66524279136309) (lf 123709890961617) (lf 3473751) (lf 66524279136309))) (node (node (lf 14698127515) (lf 1581121) (lf 62129454063665) (lf 136349106503696)) (node (lf 15637815465) (lf 50033618231379) (lf 16846315755) (lf 133053792796736)) (node (lf 8855234388183685070992) (lf 12765570287405265141786) (lf 3309867) (lf 8855234388183685070992)) (node (lf 136901614297269) (lf 130857454854310) (lf 3514795) (lf 136901614297269)))) (node (node (node (lf 1171471) (lf 1414163272303001626) (lf 136355080093864) (lf 3375473)) (node (lf 1253521) (lf 5973286983) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 15906349229) (lf 48934106587159) (lf 1139548161054572732) (lf 123159932829786)) (node (lf 1482805) (lf 123709890977949) (lf 3522875) (lf 1482805))) (node (node (lf 5570256915) (lf 33539064504349) (lf 16779165931) (lf 3424633)) (node (lf 12081004712) (lf 6241787981) (lf 139104933028083) (lf 105565330604086)) (node (lf 130853629116558) (lf 48934106603545) (lf 8657969217) (lf 136354877866086)) (node (lf 1396146674501828630) (lf 1843423) (lf 3162443) (lf 1396146674501828630))) (node (node (lf 48932092846089) (lf 139100906021045) (lf 138554371817644) (lf 95667175669776)) (node (lf 100067236446375) (lf 5436416017) (lf 136905641238713) (lf 128655343566906)) (node (lf 97318524526737) (lf 136904298930329) (lf 3162395) (lf 97318524526737)) (node (lf 66524279136297) (lf 1013431976714764496) (lf 3211609) (lf 66524279136297))) (node (node (lf 51131384569883) (lf 1441222253865304112) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 58827831877675) (lf 63228026216531) (lf 16846250171) (lf 1785946)) (node (lf 1466419) (lf 1126021967399051418) (lf 3457327) (lf 1466419)) (node (lf 101717107875993) (lf 1908841) (lf 3408231) (lf 101717107875993))))) (node (node (node (node (lf 2617368583) (lf 136901614280857) (lf 66527500754985) (lf 3342697)) (node (lf 1826971) (lf 12953526449) (lf 1085498367919587504) (lf 123155503644696)) (node (lf 10994520702001000833034) (lf 12470512451469814947858) (lf 14020102025498824900668) (lf 1982578)) (node (lf 32439284424723) (lf 68725987057755) (lf 3359031) (lf 32439284424723))) (node (node (lf 3154239499) (lf 138001260109979) (lf 59930564976683) (lf 3359091)) (node (lf 1843393) (lf 5973286921) (lf 16779206834) (lf 131951865233436)) (node (lf 25841409253391) (lf 12617996333166656798742) (lf 2056415) (lf 136354072559706)) (node (lf 4094074901) (lf 138553499295900) (lf 3473729) (lf 4094074901))) (node (node (lf 47830433718279) (lf 35738221977629) (lf 68726792478765) (lf 3391869)) (node (lf 56628540153895) (lf 5033746447) (lf 138554908754100) (lf 126456051843126)) (node (lf 35737416622097) (lf 66526426882073) (lf 3326211) (lf 133057014022256)) (node (lf 100617327796375) (lf 53332555800657) (lf 3244369) (lf 100617327796375))) (node (node (lf 32437539397643) (lf 139101174472885) (lf 16040943847) (lf 117657408552976)) (node (lf 3825606697) (lf 53331750395921) (lf 1121530463204868280) (lf 1572928)) (node (lf 106114751783057) (lf 136354476007576) (lf 3260709) (lf 106114751783057)) (node (lf 35737953443865) (lf 57731273482279) (lf 3244381) (lf 35737953443865)))) (node (node (node (lf 9740205152083657170950) (lf 7084382990303170461848) (lf 13282196222757367775272) (lf 3457387)) (node (lf 10403111055) (lf 5839069255) (lf 1990771) (lf 133051108442136)) (node (lf 4094009387) (lf 7852433491) (lf 139105067245757) (lf 123159664394326)) (node (lf 102816619602099) (lf 53332555767837) (lf 3506487) (lf 102816619602099))) (node (node (lf 44533509398543) (lf 137451571470490) (lf 1630362445917274154) (lf 3178869)) (node (lf 15101075601) (lf 6107521035) (lf 66528306159669) (lf 100067235512366)) (node (lf 1360112928808026126) (lf 122060287959190) (lf 8658067569) (lf 131956428636256)) (node (lf 16443154611) (lf 6510338135) (lf 3178821) (lf 16443154611))) (node (node (lf 10256777027746147745798) (lf 68723839311901) (lf 13429788191944845393964) (lf 3408255)) (node (lf 56628540137479) (lf 1504253957554880526) (lf 66528305946681) (lf 138550679928886)) (node (lf 62126769446957) (lf 53332287234073) (lf 3514795) (lf 138555109113976)) (node (lf 100617260679318) (lf 12987084341976450695248) (lf 3424597) (lf 100617260679318))) (node (node (lf 50031738707979) (lf 139100905971869) (lf 62129722695761) (lf 128652524994576)) (node (lf 12416524455) (lf 101553901350691461164236816) (lf 16980599019) (lf 126456722931776)) (node (lf 132504104607917) (lf 12765570287955625001034) (lf 3326247) (lf 132504104607917)) (node (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 3440993) (lf 94300641405253634983526424)))) (node (node (node (lf 2885902347) (lf 33539064422427) (lf 136904835915945) (lf 3309933)) (node (lf 1286289) (lf 6912794631) (lf 1666395641519816786) (lf 102265050841116)) (node (lf 7315365933) (lf 102762974726248130400632852) (lf 139104664395965) (lf 133055269191766)) (node (lf 102266796671155) (lf 68725718556701) (lf 3359035) (lf 102266796671155))) (node (node (lf 3422740499) (lf 35738222026797) (lf 15973843179) (lf 3252619)) (node (lf 1417385) (lf 5436448843) (lf 13724918087124272185396) (lf 131953073193006)) (node (lf 130853696299174) (lf 1777753) (lf 8658034785) (lf 128658296356966)) (node (lf 1499191) (lf 778327) (lf 3342661) (lf 1499191))) (node (node (lf 14429905047) (lf 106115557187741) (lf 139104127639725) (lf 3539327)) (node (lf 127005338443943) (lf 5436448785) (lf 13872528070710125068344) (lf 119859250413626)) (node (lf 62126769446929) (lf 136904298930391) (lf 3490065) (lf 62126769446929)) (node (lf 35737953558569) (lf 15101305049) (lf 3490135) (lf 35737953558569))) (node (node (lf 120409073885339) (lf 35738222010417) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 15637881001) (lf 63227757764691) (lf 16846315739) (lf 136352327729216)) (node (lf 8855301943827497320592) (lf 137453853442267) (lf 3359023) (lf 8855301943827497320592)) (node (lf 106115288719529) (lf 15571148966) (lf 3539297) (lf 106115288719529)))) (node (node (node (lf 25839664226315) (lf 1414163272302936090) (lf 136355549880488) (lf 3441009)) (node (lf 1581209) (lf 7047028807) (lf 16779215091) (lf 119857237147676)) (node (lf 1062952877965025420) (lf 48934106488855) (lf 1139548160517701820) (lf 126458467762266)) (node (lf 4094074931) (lf 139103053766813) (lf 3277117) (lf 4094074931))) (node (node (lf 5570453523) (lf 68723570860085) (lf 1941613) (lf 3449251)) (node (lf 1368103) (lf 7315529805) (lf 136905641320629) (lf 1490998)) (node (lf 1450033) (lf 53332287348809) (lf 8657838145) (lf 138553901154406)) (node (lf 1396146674501730326) (lf 14967070935) (lf 3359055) (lf 1396146674501730326))) (node (node (lf 10330573028832560988180) (lf 103916399599773) (lf 138554573168812) (lf 100065222246416)) (node (lf 126455515512999) (lf 7584096337) (lf 136904835801273) (lf 131953878499386)) (node (lf 132503030849709) (lf 136354476007638) (lf 3293467) (lf 132503030849709)) (node (lf 66524279136281) (lf 63229100089443) (lf 3359067) (lf 66524279136281))) (node (node (lf 14832345243) (lf 1441222253865271344) (lf 132507057856721) (lf 105563317338136)) (node (lf 32438747488267) (lf 50033618214931) (lf 16846119099) (lf 1835104)) (node (lf 32439284441139) (lf 137453853434010) (lf 3506479) (lf 32439284441139)) (node (lf 136901614297257) (lf 66528037642343) (lf 3424615) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d46335814b0d69 0x1ac60a581570d61 0x1ac432e81490cc5 0xeac16f82c88cbb) (w 0xeae3a487330e4e 0x1ac616f83b10591 0x1cca3a9c63f0af5 0x1a223aac72b07fe)) (q (w 0x19342d1475786a2 0x1cbc1a8868c8eb3 0x15442d5475b8e92 0x1cf43ab872a8b57) (w 0x1d7631f863c8eaf 0x18fc30f45a58b4a 0x19342bb461f8c7a 0x1d7e31f85ee8aef))) (q (q (w 0x1d861e8863d8c7a 0x148a3b1c3ff09a5 0x18e23b2c5530c96 0x193432547678c9a) (w 0x1dae29185eb0ed3 0x19342cb476d87a2 0x1ce4176866c8b2f 0x1dc62a686008edf)) (q (w 0x1da431c477387de 0x161a3bac5230ed3 0x7440e547678ece 0x1de6078841e8eef) (w 0x1dee325864d0c39 0x15943bec6370c29 0x1df42d9477f889e 0x155a227c28d089e)))) (q (q (q (w 0x32c09445578bea 0x1e060a4827e8efb 0x1e0e39183890d4d 0x1aaa3c2c6550a45) (w 0x8e435347878472 0x1e2e080812a8f13 0x24a268c4d108f9 0x76c0dd478d80ae)) (q (w 0x1e4611d82788f1f 0x141a3c9c1b30991 0x1e5629684b5047e 0x5160a2840b08f1) (w 0xa342f386370b65 0x1e5e1ad84e88bcf 0x2f23ccc4530865 0x19242f6479b8406))) (q (q (w 0x154c322479d8c8e 0x1e7e2fa85f28aa7 0x1e8e1e787a18b52 0x13aa2e1c6230b85) (w 0x17d42e244eb86ba 0x162a3d2c57f0b8b 0x19342ef454b8a96 0x153c2cd45df8bd6)) (q (w 0x1ea632485988f4f 0x1cd23d3c7a70bc9 0x1e8c13e47ab8a66 0xa342a485b68f47) (w 0x194429147ad8ad6 0x826104879a8ca3 0x15f23cdc0db026d 0xedc37d47af8a9a))))) (q (q (q (q (w 0x161e32685868f63 0x168a2d2c5a509ad 0x18fc2e947b38b0e 0x174632685d08f6b) (w 0x188c32947b78c72 0x4b42bec5230afa 0x16062a885808f73 0x1b323ddc7b50b81)) (q (w 0x1b0636286c10682 0x191a3dec5d10bd5 0x3c405e47bf8c92 0x1bb40ed87328f83) (w 0x190c2b147c38d8a 0xf3a2c9c0b50b26 0x2f22a7c54f0be6 0x1f1e35c87c582b6))) (q (q (w 0x1ae63e381610d71 0x14aa3e3c5af0519 0x15242b547c9877a 0x12f42724549816a) (w 0x1f160b087c48ad7 0x1f023e5c2550455 0x1f3627284e9097e 0x1f3e09685770bd5)) (q (w 0x1bf23e8c7a104f9 0x5a414447d380f2 0x1dfe3bf80b48fab 0xf3a3ebc4f10a55) (w 0x19342df47d9875e 0x17823edc5eb0b7f 0x104c3a547dd8c92 0x14b439947df8e7e)))) (q (q (q (w 0x14ec39947e18a62 0x14dc37b47e38a6a 0x14e439947e58dda 0xfe23f2c7e50a7e) (w 0x1fa606b87e7882a 0x1fae36285370d99 0x17022c5c7530b15 0xbf438f47538c7e)) (q (w 0x8e4356473b8e76 0x1d6432547ed8476 0x93c325c52304fa 0x1b6c11c86a28eb3) (w 0x1a9412787448fdf 0x1fce1ff83ec8fe3 0x1cb22c9c59303dd 0x14dc39e47f587be))) (q (q (w 0x107424347f78e56 0x19562fa86548ff3 0x1f8c39785370e91 0x94c0c7822a8fc7) (w 0x1ff62a686208ff7 0x1a8439a838b0e39 0x10e608e84388fff 0x87a304c64d0c11)) (q (w 0x842400c2450202 0x9fa401c0b70176 0x18fc3154805828e 0x2026140822a900f) (w 0x189a405c45d090d 0x10fc243464d8c9a 0x203e07b880a901b 0x204636180cb0e3d)))))) (q (q (q (q (q (w 0x8aa409c6490b11 0x154c313481582fa 0xdfc03a83a68aa7 0x18e426c43a786ee) (w 0x6ac0d8822c8c4f 0x18ee3df863a902f 0x150240cc3b10dfd 0x42b0881b8c82)) (q (w 0x3ec081881d816a 0x207e25684d68207 0x4ba410c6490c51 0x19242fe48238202) (w 0x150400045fd8c52 0x1d9c26c45418a86 0x19242bc4543837e 0x76c34845998b32))) (q (q (w 0x9cc144462983b2 0x2e4412c1710ecf 0x8cc1174827816e 0x15462a8859c9053) (w 0x16322cec0cb07dd 0x27c343458d8a9a 0x1ccc0db87c303be 0x20b617984889057)) (q (w 0x169a417c1db04fd 0x14722a6c6210a9a 0x11f2310c4a90466 0x76c384483185da) (w 0x6f241ac6e71067 0x9740cc47b38f66 0x188c3074837845e 0x188e08c81388c1f)))) (q (q (q (w 0x38241cc0ed0271 0x20ee09c813d01da 0x8722c6c58d0c01 0x40421746018312) (w 0x182e324860a907b 0x7dc14445898b12 0x210621f851e907f 0x10ac315863f0c19)) (q (w 0x154410d462b892e 0x16bc32085c89087 0x16f632085bc8b93 0x1362422c0490d0d) (w 0x1472423c48b07fa 0x51c338484984b2 0x4840a486b78d6e 0x1ade32e86b69097))) (q (q (w 0x142a426c0bf037d 0x77c37b484f8882 0x214e220847a90a3 0x1a6242ac63f0bfd) (w 0x3d420e4857848a 0x178242cc4850912 0x6cc26345e19026 0x135a409c4e109d2)) (q (w 0x2dc0bb485b868e 0xf7c378417782f2 0x16340df41798dde 0xff4274458d87da) (w 0x139407b841a90bb 0x183c217485f89c2 0x72c07780de90c3 0xed437e4863839e))))) (q (q (q (q (w 0x440d85ae90cb 0xd5c19945af851a 0x206e1ab832c8667 0x8c2433c3fd09c5) (w 0x37c0e44869832a 0x21b612a822e90d7 0xdda3d6c7ad0169 0x14fc37c486f8736)) (q (w 0x1f441e648718a62 0x21ce17683d08fa3 0x1472312c5f50c49 0x3dc27248758736) (w 0x65425340f789c2 0x36c1fd487789f2 0x148c3b484d690f3 0xf3243dc4ab0ed3))) (q (q (w 0x1f74327487d8ed6 0x2206291836f10ff 0x220e1d68531070e 0x6241b885e10379) (w 0xabc2d745e185fa 0x169413d48858552 0x5c424345a58a72 0x2226220842a910f)) (q (w 0x16ba445c4130915 0x122a17ac2ff05ea 0x9fc26c813f07fa 0x6d411542ff83d6) (w 0x1d8426c488d835e 0x14aa3b0c3ff06a2 0x13b428c488f89f2 0x224e1c383729123)))) (q (q (q (w 0x22561b885df0799 0x179424b85f50c59 0x17ce31285f2912f 0x174e2e9875f0799) (w 0xf42312c0d90fcd 0x19542eb475f85b2 0x193c29146558a46 0x22661ca887c8fcf)) (q (w 0x193a44dc38710f9 0x191e29186470c92 0x16dc14646498a0a 0x193e32285068b6f) (w 0x195a2ebc5f50bad 0x148c110889d8aa2 0x16462d68590913f 0x16b629181bd0cae))) (q (q (w 0x872450c04903be 0xb7c23d48a3848a 0x72405c80de914b 0x1dee3bd8522914f) (w 0x13a2454c3ff07d1 0x22ae20b83f501de 0x22b625f81910941 0xfea2d9c5b30519)) (q (w 0x13823bcc3f30ef2 0x12f444848af8826 0x22c6078841a9123 0xd9a459c4a90a11) (w 0x22d6196833500aa 0x13222dac5b50519 0x22de24f84a7035e 0xa3245cc115089d))))))) (q (q (q (q (q (q (w 0x17d42f245c98b92 0x17d644e85228bcb 0x87244ec3fd07d1 0x1d4c2ff45f58bea) (w 0x1d4e02183308bff 0x21fe291887f06e1 0x1ac245dc2930591 0x104c24248bd8526)) (q (w 0x23060ec827e917f 0x1ada461c1fb09c9 0x14d43b146b784ea 0x21d627888748ec7) (w 0x512449c3ad1125 0x14ec43941458a6a 0x1f4629f87d090e7 0x225244dc3ad1135))) (q (q (w 0x14cc3ac4895875a 0x1d8629b87608eb3 0x22a2c5450001 0x158405a40018a8e) (w 0x15862b180b48a8f 0x2d22b1c5650169 0x15a405a45658ace 0xa362d8828c816b)) (q (w 0x148a18bc5cf062d 0x194c29145678cae 0xc5e31f83168a47 0x16e22b4c6410bf1) (w 0x19042ac45b18c82 0x1576320855c8ab3 0x15c22b6c6410ad9 0x190c2b045718c82)))) (q (q (q (w 0xa36321828c8ac3 0x16ca2b1c6370ac5 0x186c2b245b38c6e 0x15562f485548acb) (w 0x172a2afc5e90abd 0x17a42a245b98bd2 0x16d62f485b48a8b 0x16122b7c5a10add)) (q (w 0x16842ca45858b42 0x62d080008b2b 0x226a2d0c5330f21 0xecc2f045cb8a62) (w 0xd1419d85b48b9f 0x17a615688ba8bc3 0x46c05b841d0915 0x228a2fcc85908ba))) (q (q (w 0x8e413d461b80d6 0x101420387ac8c6f 0x19063b285a28c7f 0xc92321c77b08f5) (w 0xd92329c4d70f6e 0x1eec16743658142 0x1e46231852a8caf 0x116a3dbc60f0a45)) (q (w 0x8b242cc51d023a 0x9342a4489b80e6 0x132626484a29147 0x1eb245dc64104fd) (w 0x5f43bb48c581fa 0x231e12c851e8eef 0xcba321c4410c85 0x1841bd405580aa))))) (q (q (q (q (w 0x125c40385c09193 0x8c14b82cc8b83 0x23362d5827a9197 0x194a467c6450a11) (w 0x179430146538092 0xa4c1f4836f0c07 0x108c28248d1855a 0x108e3df836f092e)) (q (w 0x142430d849506e1 0x2356024832491a7 0x2212329c1df0ca5 0x188426b48d7851e) (w 0x17442d5863904f6 0x16d430b48d98bb2 0x237608b844d11b7 0x10362b086050819))) (q (q (w 0xc8c215860f0ba9 0xbf4156829307be 0x112c22487ac8c0b 0x112e3bd84768893) (w 0x14623bdc44108ed 0x1ac469485990b2 0x225c1b748d38716 0x237e1fe8484912f)) (q (w 0x2202183c5c9060d 0x2414c4881855a 0x23862a486188533 0xb22226c6150899) (w 0xfca14cc2cb0532 0x1416748e388ce 0x12e2472c295064e 0x239e26984d9034a)))) (q (q (q (w 0xb22474c4c10941 0x2475c2bd0572 0xb341648015000a 0xc9c01c830891db) (w 0x23be2e483098646 0xb3416480150569 0x11f416088b8856b 0x10aa23bc3ff08ee)) (q (w 0x181a45cc2c10572 0x1e741e648f18a92 0x119c21e48f38a12 0x23de25484a091eb) (w 0xfa247cc259045d 0x8e43e848df91be 0x8bc0d681988fa3 0x5f40de48fb8462))) (q (q (w 0x168c13f48fd8b22 0x240611d864a91ff 0xc8a47ac4f511e9 0x6540e449038526) (w 0x1da4310827a920b 0x158c2b981088c43 0xad42de87c68213 0x153e2a78784856b)) (q (w 0x142a2dec1fb0511 0x9141e789078f3a 0x6ac0cd4909872a 0x13920e7c1cf039a) (w 0x24360e8890b866e 0x14aa487c27b10fa 0x1184295491188ce 0x245611d827a9227)))))) (q (q (q (q (q (w 0x245e26181f509c5 0x41a48cc1990455 0x227248dc5470ae2 0x9c428f489d87be) (w 0x24760ff84e884e3 0x247e20d80b9098d 0x122a490c4fd0a55 0xbf4481492385a2)) (q (w 0xf4232ac6551207 0x47428e49258f42 0x24a610084e4924f 0x1dea495c1950459) (w 0x116428d477b85be 0x24be12a8288925b 0x106a469c24511a5 0x15842c1493181ea))) (q (q (w 0x68425d415982b2 0x146a0d0c497093a 0xd0c46a456188ae 0x12a40e884e68b07) (w 0x23562f9847a89cf 0x24ce25881810931 0xf3249ac4ab0a11 0x5542a4463d8c7a)) (q (w 0x31c1f54937829e 0x12540de4939880e 0x16d431984b69277 0x1e142f28372927b) (w 0x250601d8540927f 0xfca4a1c415110d 0x251e29489458826 0xf424a4c5b50c65)))) (q (q (q (w 0xa8c1f4494b8682 0x25060088940929b 0x18b24a7c1050861 0x834274462d8bae) (w 0x11d413f4951882e 0x1d742d183d109b2 0x1e1432887650f3e 0x25562f9847c92a7)) (q (w 0xc924abc2ed10e6 0xbf4191495985fa 0x1e9e3d3821e92b7 0x16da4aec17d0391) (w 0x13920c6c18d0b0a 0x1ac2e745858986 0x130428e45cf8092 0x25862a8821e92bf))) (q (q (w 0x138a483c9070799 0x23544394963898e 0x66c0e448d585da 0x23ce1ca88f292cb) (w 0x8aa4b3c4f51221 0x1ac1b8496989f2 0x25b616f83ce92d7 0x42e2a385710215)) (q (w 0x142a2b8c1eb0d99 0x102c224496f848a 0x92413d44098812 0x50c2a3440b83c6) (w 0x13e43c849718282 0x25d615f845092e7 0x9ea3e8c3890fa1 0x2d24bbc23503c2))))) (q (q (q (q (w 0xdfa4bcc1410286 0x6b4118497b80f2 0x5a409b497d845e 0x26061c4889492ff) (w 0x14724c1c15f0271 0x195c4814985835a 0x64c11546578526 0x1f6e3ed82ca930f)) (q (w 0x382473c94911cd 0x35c09b498981e2 0x263603588009317 0x1a1a4c7c2ad06e5) (w 0x26460ec87c306b6 0x4b246fc77111bd 0x247c42f4993817e 0x17f424b48139026))) (q (q (w 0x17f60d78198892f 0xfec1fe80bf0a85 0x57c3fc454387e6 0x187423e491f816e) (w 0x265e4448734932b 0x65a4ccc2f30915 0x65e253849f035e 0x20724cdc4470a0d)) (q (w 0x104c4c4499d821e 0x268606d81cc933f 0xfcc1fd80f101b9 0x268e11c827c81bb) (w 0x6624c8c9910d89 0x13fc117823104a6 0x269e2cc821a934b 0x1c024d4c41b09c5)))) (q (q (q (w 0x13dc0cb49ab8196 0x26be0cd81ca935b 0x73c06f80b901de 0x26c6276852a839f) (w 0x20724d9c4ef0a55 0xf4a061c0cd0186 0x1472066c8530be6 0x52c33043d3874a)) (q (w 0x26de0c4849a936b 0x4a24dcc8210935 0x6240dd49bb8b02 0x23060a488c0937b) (w 0x10f24dfc0250259 0x269c09749c188c2 0x270e27f822e934f 0x1d44e2c39f06f9))) (q (q (w 0x46c22d49c789e2 0x2fc4ae49c98a36 0x16042a881290436 0x18ee31d850692bb) (w 0x1cc24e5c0cb0e55 0x2fc09444a38946 0x2dc0768766939b 0x1d9e0e480df0172)) (q (w 0x5fe0bf823f0435 0x12624e7c3df0859 0x12f424f49d187be 0x2756171847c93a7) (w 0x1a824e5c9cb0d89 0xe541e649d7849e 0x276e16f82ca93b3 0x8ec421c8430acd)))))))) (q (q (q (q (q (q (q (w 0x41c2a2857493bb 0x231e27988c68aeb 0x277e03c84ff0461 0x4e409a846b01c1) (w 0x278e27e843c93c3 0x8bc11484f90331 0x18ee31d84d48333 0x4da3c9c7930941)) (q (w 0x18f426b49e588ca 0x1bbc14986e88c7b 0x27a60d8822a93cf 0x27ae07980ef026d) (w 0x247a4f6c2611231 0x10d248fc45908ca 0x188c11749ef88ae 0x27a60d589e893e3))) (q (q (w 0x27ce1c383890d59 0xf424fac46913c5 0xd4433c49f785be 0xd4434249f98d56) (w 0x1dc41f649fb8e4e 0x27fe02b833493fb 0xe2434b4a018786 0x280435f4a038db2)) (q (w 0x281e2298486940b 0xf8e2a485fb07c5 0xb2a2fdc2ad0591 0xac3324a09855a) (w 0x283617083d09417 0x270a44ac3871129 0x13fc1bf49c380f2 0x28460418334941f)))) (q (q (q (w 0x27cc34f83950e51 0x19dc25586729427 0x285e25e851a942b 0xbd22e9c5d312b1) (w 0x2f2154c2af0552 0x27d438142af84a6 0x286e293822e9433 0x1ffa50ec4690279)) (q (w 0x116c28d47ff9426 0x288645884e2943f 0x46c09b4a23898e 0xffc23c4a258a52) (w 0x28a612c8288944f 0xb341538003001d 0xe170803107a2 0x3e2098463090d))) (q (q (w 0x130c29081b109c5 0x125e24b83e8854f 0x112e29784410895 0x4b2515c1010859) (w 0xd1c3294a2d8f4a 0x28be0fd892e8ca7 0x1f8439a85370e9d 0x21c43d586ec8fc3)) (q (w 0x14fc0ec88ba8f57 0xf7c3b9852290e3 0x24fe035893e8ee7 0x28c634083470e11) (w 0x28ce36683470cf5 0x13a251ac11d0ff1 0xd1c3434a3783f6 0xd0c3994a398682))))) (q (q (q (q (w 0x1a0a51dca390d22 0x1c64341c70f06a2 0xab43a24a3d9476 0x29061c08378947f) (w 0x290e39683430d15 0x29160ad826b0511 0x7224d9c4691365 0x202a112c965044a)) (q (w 0x13b450b4a478832 0xcdc2748a3c942f 0x292e0c780bc9493 0x1d8a526c46b0a55) (w 0xb7c36547758eea 0x1e8e11c87a2949f 0x22fa528c0a71031 0x15c37d48bf88c6))) (q (q (w 0x1e361e1878c94a7 0x1a0a4e3c3c1138d 0x118c4a146839472 0x1fa623187e89287) (w 0x274a429c52f10a5 0x14b449a4a3989da 0x213e297884e926b 0x262a4acc3b312b1)) (q (w 0x1184503498b88d6 0x17a61da85e8940f 0x102a481c3b51205 0x9d44c8440b8a5a) (w 0x29563c686fa9323 0x25b252bc5290669 0x14fc13d496d8a76 0x1dee29d877a94b3)))) (q (q (q (w 0x1aca32ac3b50ca9 0x118c4a24a5b88ca 0x291e05b8a4694bb 0x21ea3bac5350ee9) (w 0xedc472487b8a5a 0x235629d88d491cb 0x332479c53111e5 0x14fc43e40cd8a5e)) (q (w 0x23461db88d094bf 0xbfa46cc53911b1 0xec400142ff8a72 0x23e627988f88007) (w 0x256a2c1c3af0b05 0xec44ed43b38766 0x25b61d8896c92b7 0x23023e8c3ad0fa1))) (q (q (w 0xed444048c18a7a 0x242629889089103 0x240232bc3b70cad 0x14cc4ee49018a66) (w 0x18161db860493b7 0xb3223bc53508ed 0xebc14982e1004a 0x11940b4813893bb)) (q (w 0xdee1c0837a94c3 0xa22531c3df07d5 0x35409b4a659006 0x7c4133828894cf) (w 0x29ae170867694d3 0xa22536c2e10cb5 0x29c605e8a6f83e2 0x7dc539c1f10179)))))) (q (q (q (q (q (w 0x29de06a80bc94eb 0xab432b4a79826e 0x29f6149873e94f7 0x288253fc1ad0395) (w 0x6bc0cd4a8181b6 0x9ac05e4a838396 0x2a0654081cc950b 0xfd2543c3c30669)) (q (w 0x11ac1fd4a89883e 0x1cfc1ff874e9517 0x2a3e1de86fe951b 0x19aa548c2df0e09) (w 0xe243344a9385c6 0x23ce25588f2952b 0xf0454bc4f70a55 0x103e478840e9533))) (q (q (w 0x2a6e27181af0395 0x10d254ec46b10f1 0x294c543445f88be 0x25643874a9f8df6) (w 0x2a8e3988aa18e3a 0x2a9638b84ab0e35 0x23a2553c2ad0861 0xe1c37c48e989da)) (q (w 0x267e4cf89e49553 0x1fe2555c3f301c1 0x954157445d88ba 0x28be0b78a2e855f) (w 0x131a195c32b06c1 0x20fa556c4e310ee 0x1184219483f82e2 0x1e4e0ca87928867)))) (q (q (q (w 0xdda1edc3db0919 0xe041bb43b98772 0x2ac6262892c955f 0x3b407a890512c5) (w 0xbac22449058172 0x2ace27c87928893 0x149409a81c30455 0x36c5444ab58272)) (q (w 0x2ae60ad892e956f 0x1d1a2a9c5530935 0xaba55dc74b0956 0x2afe09b8abd81aa) (w 0x167a560c10f1235 0x584144459f8aca 0x2b16234843c9587 0x1392563c3ff09a9))) (q (q (w 0x5ac09c4ac99166 0x25a60ca89689597 0x146a566c5f310a5 0x2b462628acf89e6) (w 0x2b42569c34712b1 0x116c5674ad588b6 0x10f422d4ad7958a 0x2b66316849a88b7)) (q (w 0x131e0ca818f098d 0x2b5656a811b15a1 0x117c56dc11b0869 0x2b7e17e88d095bb) (w 0x72c0e680d91495 0x14b4323893495c3 0x191447b850895c7 0x1e7449a48f78eca))))) (q (q (q (q (w 0x10644b1479d879a 0x2b9e0b0898a95cb 0x233a574c3bf0a55 0x14944a248cf8eca) (w 0x2bb60c481bc95d7 0x2bbe279825d0459 0x2bc63c285c5059d 0x732579c4f50a55)) (q (w 0x132257ac1fd01aa 0x5c41444af783f6 0x2bee22c80bc95f3 0xf2a57ec48109c5) (w 0x1f6e01282ad0fb6 0xf5c40c86ff05c2 0x139438186fd066e 0x148427784f10702))) (q (q (w 0x1acc3328afd0a36 0x2bf614481730faa 0x2f257fc4ef0f31 0x5bc57c8afd0986) (w 0x99c5424af98512 0x12f42714afd95f2 0x1b5c53d86d49603 0x1b8636e86e10db6)) (q (w 0x1b5c33083890fb5 0x206436e86970db2 0x1c941ef871e8fb7 0x182410f843100d6) (w 0x18262fb85eb0aa2 0x182630483890795 0x1c0a53dc2ad0e39 0x2bf40b88419140e)))) (q (q (q (w 0x2bf420c84e2940f 0xcdc08086089607 0x1bfc27486b3055a 0xddc37e86d30d36) (w 0x1234294846505a2 0x145428788871286 0x20645038b030a2e 0x2be413682590466)) (q (w 0x2bf420c8b0102e2 0x13a428a83da84db 0x5c420c826d09c6 0x2bea136caf915fa) (w 0xf6e136820b040a 0x9b410582051509 0xf7c56f86fa8a1f 0x1c1c19687010dfa))) (q (q (w 0x149c27783810e06 0x137c28d88750a42 0x285c1fe84dd0826 0x1494143848689bf) (w 0xa1c1ec848c8a2f 0x143c26f85170a3e 0x82c1028afb04da 0x16240dd43d984da)) (q (w 0x6241ef80cb1456 0x143e23183f289bf 0x2f228bc46115fd 0x82e13682050416) (w 0x47a2c4c259159d 0x137424682f30066 0x5bc1ec826d0a36 0xce1ed820b04d6))))))) (q (q (q (q (q (q (w 0x1632040c081023d 0x2041d2411f8196 0x5bc1ec803309e2 0xce1ed820b04d6) (w 0x148429284dd090d 0x5bc13580330a3e 0xce13683db0416 0xcc29081b30989)) (q (w 0x14dc2a7408189da 0x28ac3f587b68417 0xbce1ef881909be 0xf6629b835110f9) (w 0x1cac3ab87f710f9 0xf6434743db9032 0x1c0226fc8190e62 0x1c0c369870705e6))) (q (q (w 0xbce35981d10a1e 0x7e434083d90dfd 0xbce40c870905e6 0x1a6c37f83890df9) (w 0x163629b876c87b3 0x206434086ff06a2 0xbcc38483d90152 0x1826555813685e7)) (q (w 0x14941798a7513d6 0x282436442f3887e 0xb4405382f28f6f 0x20422c82870916) (w 0x13cc27785250066 0x121a040c4ed09e2 0x149414082f38a26 0xd4429b83c88503)))) (q (q (q (w 0x5bc4438a728a27 0xa040408511090e 0x32c4de48758a4a 0x19f4347867b0d12) (w 0x1e142c8879f0a26 0x1acc38485370ace 0x144e0e883c51032 0x32c094858b1379)) (q (w 0x1b64396872b0202 0x1b4a2c5c7310d8a 0x1bf438386fb0b9e 0x1afc340869b065a) (w 0x13cc29383d50742 0xe861c084ed09e2 0x144c1d0858b0d69 0x21d41f980bd0406))) (q (q (w 0x4fc0b4816f05a2 0x14444438487090a 0x74414080810702 0x13bc27985250066) (w 0xbcc144408189da 0xfaa101c0810a4a 0x215424c89bd099a 0x15e42bd88210a96)) (q (w 0x6241ef80cb0252 0x1b0c393871f0202 0xa0639087250dae 0xbce09587a50595) (w 0x263a1d0c0a70dfd 0x133640c859b0bca 0x8840be83f310d5 0x133608083c5099a))))) (q (q (q (q (w 0x5f42c089cd0391 0x1aac29b889f0ace 0xf1440c84cd0712 0x2b4c33c44cd8202) (w 0x24c04f869d0086 0x16043c5801d0f1a 0x14dc32885670f6a 0x18403586ab0d52)) (q (w 0x13361e28819099a 0x32c288c9bb0acd 0x1aac34a86a30a6e 0x1d32289c3c51032) (w 0x8843f585370312 0x15e43d787a90a46 0x1cf2110c3c51032 0x137a2bdc6cd0196))) (q (q (w 0x27c22883db139e 0xfc12085450c2e 0xaac1598371043e 0x227c2f287a90c16) (w 0x14dc3c287e7127e 0x1e2c09480070af6 0x144c1c4806b0442 0x11b408084cd0a1e)) (q (w 0x140438183c51032 0x13bc29285270066 0x1acc0b8813f09da 0x26410181690742) (w 0xb843ed403f8102 0x1b4a110c661078a 0x30a01fc4f3007e 0x90411e889f00c6)))) (q (q (q (w 0x21ac38f895d02fa 0x7c05f83f50502 0x159c2c0878b0252 0x1c9c34f81010a6e) (w 0xfc39086d70cd2 0x13c429280330132 0x4fc04084ed09de 0x2064359817302e2)) (q (w 0x5a427983a1078a 0x118c1fa401f8406 0x2061df8334807f 0x2672101c52f0a45) (w 0xa0609681290026 0x9f2155c19311d1 0x61c0e042b38292 0xf6e0fd81c886e3))) (q (q (w 0x1a821fac5d71545 0x27c04a86ed1346 0x137e17e89b6899b 0x1bca289c4a91215) (w 0x28aa2bdc84b0cba 0x76c45d458b8882 0x8ac0e181368b37 0x173e0158aca8387)) (q (w 0x190a30bc2930599 0xdca32ec52f05c6 0x36c512468f8f4e 0x1e3645384c88d6b) (w 0x29623d2c38d0b69 0x92445147a783d6 0x21d649b86348fb7 0x221e1c8838d0b6d)))))) (q (q (q (q (q (w 0x21d60d28875096d 0x1e923afc34d0ebd 0x123c4b247a58722 0x229e075840e9147) (w 0x4a4095800701a5 0x1ff416f88529177 0x2c06845a78b4e 0x169e2d3827c81a3)) (q (w 0x22ee2a3856d1175 0x10b2227c2c1089d 0xe1c1e748e98c1e 0x250e1ca869c927f) (w 0x13924aec41309c5 0x158c226435d86ba 0x158e1788488889b 0x2f24b0c9610acd))) (q (q (w 0x20324cec16502be 0x55c4ea480d87fa 0xe54170854e936f 0x109c1b949bb8d3a) (w 0xbb449f44278a16 0xe542a7493f8a5e 0x14bc40c870f05da 0x6b40d587d4939b)) (q (w 0x25ae1c4896a939f 0x151a25dc30f0975 0xe243d1456d8ada 0x13b425e851c8f47) (w 0x9061208546940f 0x2b1a504c46513d5 0xd842b54a258a6a 0x29ce1c4854e94b3)))) (q (q (q (w 0x243a53ac08d0271 0x1042487c5670b56 0x2aae1f583ef053e 0x1272421c1011085) (w 0xf8425dc4990976 0x151c2a485690c6a 0x3e607c812887c3 0x15a622984610911)) (q (w 0x2f2563c4f106ed 0xd4a565c1f503fe 0x169a1a9c28d0bba 0x169e29f823b0292) (w 0x86a2eec9930399 0x22cc48749938202 0x28840d78a229167 0x6cc0d8851a959f))) (q (q (w 0x2be61ef849c95bf 0x2c0257dc38110f9 0x106c48b49319262 0x2bf601282ca922f) (w 0x135426c83130971 0x238647084508973 0x12ea581c2bb08a1 0x6c40e44b058c6a)) (q (w 0x5244804b07835a 0x20f6156883c9613 0x21aa585c0d512c9 0x2c360fd841302d2) (w 0x2c3e35484ab0d59 0x1baa095c0250255 0x1c9a588c6f90b96 0x2d2589c74f070e))))) (q (q (q (q (w 0x9f40e981d7029a 0x51c417414d84f6 0x16ac414827c962b 0x4e435948298bee) (w 0x2c66170876c962f 0xd043844b1b8f56 0x2c6e3328b1b163b 0x2c6a58fc2e1079d)) (q (w 0x1dcc3a14b1b813a 0x2c6c37f4b218526 0xbf42a989349637 0x191c45945538956) (w 0x24d609d86b29167 0x4fc00e80bf024a 0x2c8e12f822e824b 0x1aca592c527094d))) (q (q (w 0x54c13f4b27826e 0x64c5924b2983ae 0x16d43ed814c964b 0xce41738b290b6e) (w 0x172c2a785a3067e 0x9420a6c3870eca 0x27c435942518b3e 0x47408c800e85cf)) (q (w 0x466535854e801f 0x22ca2cfc7ff0a9d 0x1eac34d824f072a 0x2c6e58d80950e16) (w 0x1b9a21ec5270879 0x144c24d4b1b9636 0x2cb60a3864a9657 0x1aca58dcb1b0dfd)))) (q (q (q (w 0xd0433a4b2f8faa 0x252a58fcb1f079a 0x252a598c6ab14da 0x2cc41ca874f14d6) (w 0x2b9c157494b963e 0xb8416f867095cf 0x2cd6293886c9667 0x2c6a59bc7fb0179)) (q (w 0x58409b4b1b813e 0xd043a44b3981aa 0x2cee1e783cd05da 0x19fa59ec52f0e5d) (w 0x20e409e4b3f8686 0x2d061b084e49073 0x19ea467c387119d 0x19fa2b8c6290ae2))) (q (q (w 0x19a2314c62910a2 0x524325485185c2 0x2d1606587b89687 0x23525a3c1d11009) (w 0x1c9c33487230682 0x7cc05e4b49887e 0x9841154b4b83fa 0x2d2c0e54b4d8a4e)) (q (w 0x274e29389d29697 0x2d3e29485270869 0x2d462938261045d 0x20de4e98527106d) (w 0x22025a9cb2d0cd1 0x19bc1c48b5585fa 0x19ce596865b0ce6 0x4fc35b82d10ad1))))))))) (q (q (q (q (q (q (q (q (w 0x8c22b4c64b0a9e 0x21c58d8527106e 0x2d5e29f86e6906f 0xe245984b598dfe) (w 0x249458a4b1f963e 0x1b0c334834105c2 0x1dac58f49258e4e 0x1acc492c925162b)) (q (w 0x19d40ed865e9663 0x2d761d2851e96b7 0x2c62598c7e51661 0x2cc437b86630682) (w 0x51c2cd4b198fca 0x1ccc362866b1663 0x25404e8b190dda 0x20de41b87e50d66))) (q (q (w 0x20da491c3fd1245 0x52445248378782 0x4b40128662914b 0x17dc2d5858104fa) (w 0x2664599857b07a2 0x3b407884e9066e 0x286c1198261017a 0x63c10086b30a52)) (q (w 0x943dc4b19817e 0x1bb433581470f73 0x2fc3598b1916bf 0x2740e581cd16b2) (w 0x2c6c10080870116 0x1e8458f4b19906e 0x1acc2bd8b4904fa 0x19ce3398b528af7)))) (q (q (q (w 0x19cc21a84530af5 0x72c0ca8a1b0466 0x1f9435985290a4e 0x15ee5a880bc886b) (w 0x1f9421a8b150dd5 0x7f40f9857a886b 0x10d405f8b5e8af7 0x22c04e857b039a)) (q (w 0x1acc58d8095010e 0x10d658c87e5106e 0x15ee3a68b210e79 0x25b221ac3c10869) (w 0x25b22f9c8a50be6 0x10f23a6c2df12aa 0xe1c334443d8a52 0x149c59147a18cee))) (q (q (w 0x20163208804906f 0x2556353824f0e95 0x1c341c48829079d 0x2541e080870d3a) (w 0x1ba433382e1028e 0xf0c35984350a4e 0x16da21ac6ff16ae 0xcc2414c393071e)) (q (w 0x286e0218331866e 0xf3a21ac09d0869 0x292c5a54b198702 0xf040a686d69637) (w 0x1aec36c86610dca 0x1fb44598118829b 0x4661e080950ffe 0x1cd4335823b1659))))) (q (q (q (q (w 0x1bec3d5814d0232 0x1a5c53986d68233 0x198417080950782 0x1554001414d8db2) (w 0x8dc59480b5004a 0x17143cf85ab046a 0x1e142b3864b0aae 0x12f43394003828e)) (q (w 0x8e41c4890f0ad2 0x1acc001865b0cd2 0xb840a387a28007 0xc361865f0d2a) (w 0xf04359805b012a 0x1acc37d8119029a 0x19042664003886a 0x534001866b028e))) (q (q (w 0x185a001c4350d66 0x1bfa02dc0cb145a 0x27400181198a7e 0x19ac59887328007) (w 0x53604a83c1124a 0x51c34a87d10d85 0x197c36080950782 0x1acc0a686c50d76)) (q (w 0xc3f284350df6 0x16fc4ee4003813a 0xe00186e6829b 0x1f62266c4350da5) (w 0x7341c480bf0f9e 0xf0404586970dae 0x5f42fa4555812a 0x8e43dc865a8ad3)))) (q (q (q (w 0x196c03586688c83 0x165c096821d004a 0x190413e85a30aee 0x8e403585f48aef) (w 0x15dc0a3865b0cd2 0x7340e580bf02fa 0x80404a83c10116 0x2743598003099a)) (q (w 0x4b42cc821c899b 0x165e06c89648aef 0xc222ccc3410fa1 0x16ac5a346418536) (w 0xb8401285f70aaa 0x1b5c3308b1f028e 0x155604a83c1013a 0x19d432d85990cd1))) (q (q (w 0x1c9c3d186aa8b33 0x19cc1a0876c8ce7 0x2541e0859905c2 0x1bec00184cd0aaa) (w 0xe04e84350d66 0x2541e08b150cd1 0x1acc0018147013a 0x2cb2001c4cd0df6)) (q (w 0x274350866b0472 0x1acc00186d9012a 0xe3738119086a 0x25ac166831b0795) (w 0x15fc3ee85c50f3e 0x1e6208cc3890af2 0x7321e5c5290a4e 0x4b413f80bf03a2)))))) (q (q (q (q (q (w 0xe1e18002886b 0x2372266c41309d1 0x14162828509057e 0x2f22aaca4b10d5) (w 0x114c21d4579906e 0x16660d780bc8aff 0x15ac339c0f112c9 0xa8c49e47a389d2)) (q (w 0x1ee619b89588f57 0x1f3e29c81490b35 0x17d23e8c53d1685 0xf0437e47d98312) (w 0x20de29483fa8fcb 0x1b22459c3c10d85 0x12fc27248dd887a 0xd0426c4207840e))) (q (q (w 0x2f2487c53f03b6 0xe7c28f425b84b6 0xcfc16c876c924b 0x28b611d870a92d7) (w 0x1c1a423c2d1108d 0x47440549d393a6 0x1bc2a24b15890e 0x149c4f74b1f80da)) (q (w 0x12fc27149ef8a52 0xbde17b85ae9643 0xa591c3890d31 0x32c5314003813e) (w 0x2cb61e186fa9653 0x1472598c18b0205 0x26ec38d4b43898a 0x14c438549bb8cce)))) (q (q (q (w 0x2d261a08768968f 0x2d725a5c5370e11 0x11f43384b5188b2 0x14ec298874a96a7) (w 0x1b7c080874096af 0x2d8602881cc96bf 0x5d21e9c1af07a5 0x147a5b1c0b90176)) (q (w 0x4744164b199632 0x3b40e6482d817a 0x269e08089a696cb 0x2f24dac9b50dbd) (w 0x149c4e04b6781da 0x2dae1ca896c96d3 0x28aa5b6c75513a9 0x2dc63518b6f87be))) (q (q (w 0x2d025b9c16f0511 0xbb43b64b758986 0x2de61a886e296ef 0x2c6608d8b331631) (w 0xb8433a83510cb1 0x16125bdc3cd079e 0x149c5a8458583ea 0x4fc2ee4b5184d6)) (q (w 0xf422eec2890116 0xf1451e8b511666 0x9b458c85bc96a3 0x28c04c8b5103f6) (w 0xf0c1e0852704d6 0x484001876b017a 0x28f457d4b19878a 0x2d8c0d780330a3a))))) (q (q (q (q (w 0x29bc04580a30396 0x149c58c81f104ce 0xf0c1e281210006 0x2d4608d8b5c9633) (w 0x7dc144808b16c9 0xb8454a8a6c96cb 0x1dac5bd83d116fb 0xc05180990782)) (q (w 0x1db23b5c3c50242 0x1dac1368b7f9666 0x9b658c81f70146 0x9b419b87a31479) (w 0x2e40fb8b6504b2 0x48400183c31632 0x1d3a136c6e7078a 0x1a023b5c69306a2))) (q (q (w 0x2de433e4b1986a2 0x28f41df89fa96f3 0x250c38d4b81878a 0x250e1e287ff077e) (w 0x29aa5c1c3950d55 0x2e161e883cd070e 0x28dc0b785991619 0xe543534b0d9186)) (q (w 0xe1c3b54b878e96 0xd0c38d4b8996f6 0x2e0c3a74b8b8d26 0x2e165c48b849707) (w 0x2dae33c8b6b0d19 0xd0c38a894312d9 0x24124a1cb8b16d6 0x1064556490583ee)))) (q (q (q (w 0x1d6a20cc1f70172 0xf141e683cf05be 0x1d2406687428eb7 0xf143ff887c819b) (w 0x12a41b088c2955b 0x2ab25c4c2330a12 0x1a22556c3c10132 0x191c5c44b8d8686)) (q (w 0xcdc5c58b0d0b7a 0xf0c0908003155a 0xf041e280990ffe 0x2ab651e887c8c8f) (w 0xf0c09080030c8e 0xf041e280990ffe 0x2c3601286688c8f 0x4043a2861b0d49))) (q (q (w 0x2c3456e861b8442 0x72c05f817d0252 0x22c051813f039a 0x14a429385bd0bba) (w 0x22b256ec1fb0782 0x52c0964b898a4e 0x2c363918669161a 0x886110861b0435)) (q (w 0x2fc0be8b0d169e 0x22c05181cd0396 0xf045c480bd023a 0x29fa30dc23303f6) (w 0x88253fc1fb0116 0x28c0e58b0d02fa 0x47405f8b4f0116 0x186c53f80bd12ca))))))) (q (q (q (q (q (q (w 0x16042a88add0466 0x2643ff83cd0bee 0xf040fd8647078a 0x945998b528443) (w 0x16f42ee80a3027e 0x1ff43df85090466 0x17dc2f885ed0b02 0x230c1fe89430952)) (q (w 0x88419b8a491716 0x1ffc1e181210006 0x191c1e083c50132 0x2cd4570422183f6) (w 0x5d22eec08b010e 0x16f404380a3166a 0x191c0908221055e 0x8841e18aac8443))) (q (q (w 0xc1e080990ffe 0x288a110c3c50242 0x17740e681cb032a 0x7dc05c84190116) (w 0x2dc5b28273155a 0x2643ff82210172 0xf041e281210006 0x2a9428442218786)) (q (w 0x1b9a20cc71b0e32 0x2cca110c26d0442 0x239a136c16d02de 0x13dc45b45dd862a) (w 0x186e16f876c8bdb 0x2832323c4f51225 0x2dec5c287a113f6 0xcb426d83f291cf)))) (q (q (q (w 0xfea252c525094a 0x14942528335038e 0x244e0f88af6894b 0x13e40e581fb0f25) (w 0x21ec3a34793832a 0xe5454649438e96 0x1d743b484d9161e 0x4043a24a7f8ca2)) (q (w 0x29fc4a14add8dca 0x165a53fc3cd1706 0x12ac28345978172 0x7ec517855495ef) (w 0x1fec1f889628aab 0x258a1f8c1fb0a56 0x7ec435818f0836 0x19c450a8762961f))) (q (q (w 0x2b9250ac6750ede 0x2dca5a7c1f70172 0x1d943134b5384d6 0x1484240801e8c4f) (w 0x99c53781af0a3a 0x1586135856096e7 0x24425c4c3ff0c4d 0x13142b04b8f89de)) (q (w 0x186c382456189de 0x259407880de9723 0x37e51b84e50986 0x292a501ca030dad) (w 0x28a40e581cd01da 0x2e560fb80bc9727 0x202a252c4a50f21 0x2dc0b88b97882a))))) (q (q (q (q (w 0xb9417485dc9733 0x163443e87750c72 0x12322eec3ff0eca 0x2d3c2aa448d8ce6) (w 0x36420b83f68ce7 0x5d608d817481b3 0x28da5cdc1010a21 0x2c7437d4a378826)) (q (w 0x2d8c0da85bc973b 0x2e865118964973f 0x289a5d1c19b10d5 0x19dc33786710882) (w 0x1984421866e974b 0x1b6c4218736974f 0x1d0455d89d09753 0xbb44294abb8e8e))) (q (q (w 0x255e0a589569757 0x17ac4fb8b8710f9 0x252c4dd49f78eca 0x2e1a4a5c7650bd6) (w 0x21f43b68a1505da 0x1c6a5c3c7650c72 0x199c38a869d139a 0x132c1e28b870682)) (q (w 0x5360a685ea939b 0xd825d6c76f10a5 0x2ab2252ca37094a 0x13dc04c83c50ffe) (w 0x88425289ff0f22 0x2772252c3c504ea 0x2ea45d389bb0b8a 0x8cc0be89ff0f0a)))) (q (q (q (w 0x64405e816f0b7a 0x88432380990ece 0x28de252812104ea 0x26451b89ff1295) (w 0x209251bc2750442 0x1d9c0c88a37016e 0x129609084a50132 0x1e4457580991295)) (q (w 0x8844ff82750442 0xe54536482584ea 0x21f43b68a3794d6 0x6bc4618337155b) (w 0x2643b388271746 0xe544fc47678242 0x17ac5568b7b0ed6 0x2643b388c38eca))) (q (q (w 0x1c52252c825094a 0x1a9a3b3c68d0686 0x1c4a412c65b05da 0x12944fb4a439486) (w 0xd0c5b54ba78132 0x2e2c3b289bb0bd6 0x19f41a186d49377 0x12944dd8ba696d7)) (q (w 0x9d4110809913fe 0x1db444c8824894b 0x19dc5bb874a9377 0xd0c34e4ba79376) (w 0x8844ff469d8cf2 0x2e7c2714ba984ea 0x255c3a5496392c6 0x1d2c54689578cee)))))) (q (q (q (q (q (w 0x27c05184a4973f 0x2ebe2e586fc894b 0x2ec61e28a3d16fd 0x1c2c34d83511131) (w 0x2640fd86810e12 0x1c12252c4a503f2 0x2ece38087091712 0x1db431c88471705)) (q (w 0x1f32423c76510fa 0x7ec51783db06c2 0x1e4c264805700a2 0x132627c81950ff6) (w 0x19ce3398aeb0f21 0x1c1c52985d30df9 0x9433a47938086 0x1c2456986fc945f))) (q (q (w 0x2bae230892095a7 0x1a02001c3a90005 0x1443404bb580a6 0x18962318624976f) (w 0x2ba22e7c4650b9d 0xedc30b4ae989ee 0x17ee1da85fa8c2f 0x15824dbc53d136d)) (q (w 0x7d454d45618176 0x1e0629e878083eb 0x289a1d8c3b10ebd 0xeb449f475f8a6a) (w 0x289e0198b4e927f 0x2ac254dc4f30461 0x7fc3d14ab18176 0x18ee296863a8f47)))) (q (q (q (w 0x2cea467c531119d 0xeb42e943af875e 0x2bc61da8af08ba7 0x127a08cc3b70231) (w 0x14dc1d843b789ea 0xed61da898e8763 0x22923a6c53b0e99 0x2e43d148a58a7a)) (q (w 0x166e29c859a8f47 0x233a321c52f0c85 0x14f42f943ad875a 0x28c04c88c28be7) (w 0x88425284c90ce6 0x27c1e2812104ea 0x1c24479870a8993 0xb2a339c7070d36))) (q (q (w 0x20c11848c385c2 0x244c0ca84f90396 0x1e4a467c4f9032a 0x1e4e5db8a550686) (w 0xf14599837f0b3d 0x88426480a30132 0x2aec39c459f84ea 0xbb406648f38e92)) (q (w 0xbb450a40cd8cea 0x11f41ff87369227 0x23cc066891310a6 0x17bc32687fd0eba) (w 0xf345cf85eb0be2 0x2b3c1448a3d027e 0x72c0e6817d0446 0x20c467809f0146))))) (q (q (q (q (w 0x26425280790ffe 0x3362cf84c9078a 0x3340e683f11761 0x167c041809f0146) (w 0x88425284c9119e 0x28f45d340cd84ea 0x3b40ba843a87e3 0x72c0e682230512)) (q (w 0x28c2cf8083019a 0x33609084a50992 0x16f2111c3c507e1 0x2e448280f1044a) (w 0x2641118963161e 0x1324467809f0146 0x88e25280cd0242 0x26404f80a307e1))) (q (q (w 0x110433743f1878a 0x167e23e847905da 0x13fc3ff80890f25 0xf1425288cf0132) (w 0x167c382464d819a 0xf344ab85f10ffa 0x167c3a687668b3f 0x1934570892f027e)) (q (w 0x28c1f8896307fa 0x132446784fd013e 0x33427f87ff0242 0x88c1e28099094a) (w 0x20c11381ca8447 0x33625280cd0446 0x3340fd84c907e1 0x88e1a086fa819b)))) (q (q (q (w 0x2e4a066cba90199 0x23e4041807916a2 0x13cc12c83c51452 0x2a5203cc099019a) (w 0x1db43c1882505da 0x292c22c822790fa 0x2b4451e822b1386 0x1e40fb81f103f6)) (q (w 0xf1404c80a3013e 0x1e606684f304b2 0xfc65b184c51391 0x1a92252c06b1301) (w 0x1c82264c6a916e2 0xe2438f872516de 0x1f9c30584c98992 0x2d7421f887d1406))) (q (q (w 0x4841f88791078a 0x26413a822106fe 0xf1404f8a3d0146 0xfc603c80cd0512) (w 0x167e43e861b0f05 0x1d7409684d3145d 0x159c32880bf0b02 0x2dcc29081c90952)) (q (w 0xff4240887d0702 0x2d4c0b8801f017a 0x2641f884f10b3e 0xf1404f8a3d0146) (w 0x7e0668289027e 0x21f41f8c3811685 0x7c277851716c6 0x28c06681210512)))))))) (q (q (q (q (q (q (q (w 0x7e1e2809f147a 0xb44246843f0991 0x1f9c3b68a030c16 0x18941e28a3d10fa) (w 0x1204278837e8903 0x7c1338b91050a 0x2641e2809f147a 0x9d411080cd00f2)) (q (w 0x12361ef87008903 0x9ac13384810179 0x21f200fc0cd003e 0x13bc28b822706f6) (w 0xdee06682750442 0x89c43e84f107e1 0x2ac42928488844f 0x1db416880bd08b2))) (q (q (w 0xa1c141822707e3 0xdec00f81f703e2 0x28f40518099019a 0x2dfa00fc3c5013e) (w 0x27c51e82278146 0x2e44d7437b878a 0x120603c801f0106 0x2f40e58afb16e5)) (q (w 0x20c1e2809f147a 0x3341bd8b53003e 0x2abc43e401f8902 0xa0c1f8448189e2) (w 0x7c0fb81f1050e 0xf1404f8a3d06f6 0xd8406f401f819a 0x27c0fd83c50b2e)))) (q (q (q (w 0x7c019822687e3 0x2e6c5214227819a 0xa2409f822716d6 0x259405f80bd04d6) (w 0xfc404f81fb078a 0x4840668079003e 0x99c5b18a6e844f 0x2ccc19b876c87e3)) (q (w 0xfc41138b8f01be 0x9d411081210146 0x7c01981fb00f2 0xa4c477401f819a) (w 0xaf4333866d12d6 0x1e142eb887d0eda 0x29b41c4838f05c2 0x1e44247876d10fa))) (q (q (w 0x884051809909da 0x28f4066801f04ea 0x1e61bd83c5013e 0x27c03c81fb14b1) (w 0x2804066801f078a 0x1e6220872c803f 0xe5c26984090a0d 0x2b8c0f2875d0f7e)) (q (w 0x91443d86510fce 0x7c37f40df8956 0x7b422441e5814e 0x11e423e84b50966) (w 0x108a113c4d309b2 0x21ba1c7c7dd1042 0x149421b439789e2 0x1ac35644098876))))) (q (q (q (q (w 0x2564149871e8847 0xb4430b4449864e 0x1326220875e896b 0x162c0a2879507c5) (w 0xb8c30b41458882 0x1a0c3aa862687c7 0x167e0b086b28b17 0x73409ac0890269)) (q (w 0x7942cf86b301aa 0x11ac359459f83ee 0x1d7c30f87628be3 0x35423481368c3f) (w 0xebc1768acc8c4b 0x1d3c3a487430cea 0x187a1d7c7330e32 0x1cb439584410956))) (q (q (w 0x2dfc39a87310e5e 0x187e0b3813f147a 0x1cb4395861d0991 0x27343b287350e5e) (w 0x59c09f861f0152 0x13260f286b30512 0x2e0c46a80a91475 0x1d0c33a83af0882)) (q (w 0x1ccc38c874f0e92 0xa2409f81670992 0x244a1d7c1e50d66 0x1d943b689430c72) (w 0x29fa264ca3d03a2 0x132405587650bd6 0x1bfc0fc8a3d03a2 0x2a221d7c3af0e12)))) (q (q (q (w 0xebc264c0db08d6 0xebe0f286b30b3e 0x1b6230fc4fd166d 0x1a0a326c6d50682) (w 0x2ccc4a5876d0152 0x1cbc5b6866a8d07 0x4fc3b2861d0d06 0x2a45c146a58512)) (q (w 0xbb43b6854f1476 0x1ccc38c87490cea 0x1a9614481670d4a 0x1aa639a887b0e61) (w 0x1aa434180ab13ed 0x1a940fc8a3d03a2 0x2adc38481e50d66 0x79435983af08d2))) (q (q (w 0x27d435943af8b3e 0xebe05383ae8d07 0x1a1c35080df0db1 0x273439a87310e5e) (w 0x1cca06fca3d055e 0x28c51e80df170e 0x89206fc099013e 0x11ac2958225960e)) (q (w 0x79435980df01b6 0x37e1d782830b3e 0x37a1d7ca9d0d65 0x7e459740df814e) (w 0x1a9642386a88b3f 0x264352857b0e31 0x11544f280bf147a 0x7440f887f9017a)))))) (q (q (q (q (q (w 0x1acc3ea816908ca 0x79406f859f107e 0x1acc06d897e8af7 0x1a9623181e50b3f) (w 0x167a2bdc0df0af6 0x119455f459f88c6 0xa1406f81e50d66 0x2bdc39846a98af6)) (q (w 0x1d9455686450e6a 0x2e0c48346d5887e 0x1b523a6c7330e9e 0x1fe421f874d0146) (w 0x1acc23282850466 0x1aa44138a3d03ca 0x1aa606f857b0506 0x8963c880db0449))) (q (q (w 0x1aa4132826914f1 0x1acc112828508ca 0x37c2bd828303ca 0x8cc33986fe81bf) (w 0x1bec58e86fe844b 0x15ec06f80a9044a 0x79435940df814e 0x1ae44dd86fe844b)) (q (w 0x89a132c6b302ce 0x1a1c30e86390eaa 0x1d9439a872f0cd6 0x4cc54b87ff10fa) (w 0x59c13281910392 0x79406f8a3d0d66 0x9961438099027e 0x1ccc3a48b770ce9)))) (q (q (q (w 0x1acc0b38a3d04ca 0x132404f80a703ca 0x9960f286b302c2 0x22643b780ab0d45) (w 0x162c54682878eda 0x132651e862707fe 0x2ac33a457b8e0a 0x162e43e88731706)) (q (w 0x17ac2bd87330e92 0x2bca2bdca3d0eca 0x29c2bd467388d2 0x99414481d103f2) (w 0x1b6444c869684cb 0x177439a457b8dca 0xaf417585b48bbb 0x213c2258151016a))) (q (q (w 0x1a1c396822703da 0x18740518ba70cd6 0x2643b286390c8a 0x1dd40d285dd0966) (w 0x28f411983ff0992 0x226404c86a682a3 0x1caa0f6c74b0e5e 0x1cca113c73f050e)) (q (w 0x7b411381510b16 0x1d942f5848f147a 0x7943598673014e 0x1c6a0a8c26501be) (w 0x5420f6c7350682 0x7943598a9d013e 0x2acc232878c82a3 0x89e447819509f2))))) (q (q (q (q (w 0x1f544138a3508b9 0x1a82132c46502d2 0x15ec423873512de 0x1d943228a3d0ffe) (w 0x10fc2328169014e 0x9940e881f70ff2 0x2792143c46502d2 0x1194405845d01e2)) (q (w 0x2a5c04c828685d7 0x79411386b308ca 0x167c06f81510c8e 0xbaa143c15103ca) (w 0x5a43ea826504d2 0x89e32382270d66 0x118c132c8790d65 0x54414381f9044e))) (q (q (w 0x37e4ff81e501be 0x24820a8ca4b0455 0x12c43d641e588d2 0x25bc28388b9062a) (w 0x27e43504227848a 0xbae1f38510850f 0xa2222ec0b91615 0x165a134c26902b6)) (q (w 0x17941da44b383ee 0x15ee0fb845c8993 0x2ad22c5c7fb15a9 0x96451488f9010a) (w 0x37c12c84f30b16 0x584312458b844a 0x8942c585610c3e 0x247c538456181be)))) (q (q (q (w 0x15822c5c83f02d2 0x964112858b12d2 0xa4c454456181be 0xdec37f458b87be) (w 0xd04397437b814e 0x1b8a2cbc7490e2a 0x15ec05e459f8c9a 0x187e52280bc8bbb)) (q (w 0xe244b685df0769 0x27fc1bd45df80d6 0x29a44d885dc86f7 0x8940b48465123e) (w 0x37e06f856106f6 0x37e06f86a506f5 0x8961ff88311749 0x89439f8bad0e6d))) (q (q (w 0xdee16f8616844b 0x158637381eb0d01 0x192a02ac0550dd1 0x221c3d287db12f2) (w 0xcdc02a45dd90fa 0xe242e940558682 0x191e039869a8c4b 0xd04326c8b50df5)) (q (w 0x192c08b875e8d4b 0xc542db89370a92 0x2e243ba81e903c6 0xb9417487650c3a) (w 0x1b9c352858d10fa 0xba638083c501be 0x2b12354cb230dd5 0xba438246d589de))))))) (q (q (q (q (q (q (w 0x189c11b863e85d3 0x168c0f587a712ee 0x13e4434474d8eca 0xba617487088f1b) (w 0x1a641a0838910f9 0xafc0c647938dd2 0xe3c32484990606 0x10640f68aa50492)) (q (w 0x191432888070fce 0x19fa0c6c7170eca 0x1be42e5835100aa 0xe3e2e5870a80ab) (w 0xe1c1ef818d0a9d 0x7b438887170e26 0xe3c1a08349069a 0xf1406f81b700aa))) (q (q (w 0x63617e8af880ab 0x1c0c383817d0e02 0x84c02a8a9b0df6 0x194440383c5116a) (w 0xe1c282854e80ab 0xd241a681ed154a 0x19141e2838f0682 0x15421085170eca)) (q (w 0xf1445a82e908da 0x19e202ac6fd0f1a 0x1d3437344198e9a 0x10643c94505976e) (w 0x24c0168097013a 0xe141c483830a0a 0x1c043b285eb079a 0x22d406f80550da6)))) (q (q (q (w 0xb61e286a5078a 0xd0438086550e0d 0x1561e288b50df6 0xe3a20cc1eb10b5) (w 0xba4282c4651362 0x1bec1a0802d00aa 0x18fa016c3c5116a 0x102c2698507022a)) (q (w 0xe34255823b1202 0x1d9432286390b46 0x1563b6887d057a 0x1926232816514cd) (w 0x1902016c02d0df9 0x50c4bc85dd0b72 0x21f4480838d0816 0x1d942d183410eda))) (q (q (w 0xbaa205c7850bae 0x2d242698a2b04ee 0x147428f84a9087e 0x1d9431c83410466) (w 0xbae08087e70c16 0x16e63b285a30c41 0x1a940168a4110f9 0x6bc4c2402d878a)) (q (w 0x188623287d68bbb 0x190637c83950d31 0x1c2c37d82fd1129 0x88c03086fd0e0e) (w 0x88e01683c5116a 0x93c1ca83410f39 0x1c1c38586e70df6 0x88c03b869b116a))))) (q (q (q (q (w 0x1de01683c501be 0x1c2c37380550e01 0x1dc35286d30e0e 0x193202ac3c501be) (w 0x193203bc341078a 0x1bf438387010caa 0x258203bc077078a 0x1b9c380810105d6)) (q (w 0x1da111c7030da6 0xf1435280550902 0x88a03bc87700ab 0x1842e5870b09da) (w 0x1acc37e887d0702 0xd0428286fb0682 0xba406f86fd0df6 0x22d403b8055005a))) (q (q (w 0x102c37342eb878a 0x102e1b4870b0da6 0x18443e83810445 0x1bec205834109ee) (w 0x123c17580770d66 0x22d406f802d00aa 0x18842f6402d878a 0xba41758055005a)) (q (w 0x13d44e082e8805b 0xbda016c055005a 0x1fb44c940558602 0xea44ff87b080ef) (w 0xbae1ab87088447 0xea419a808306f1 0x88c35f42f790ca 0x12ac12785a48447)))) (q (q (q (w 0xcdc383870b0d36 0xc0640c839d0736 0x1b9a205c39b0bd9 0x77c205830114a2) (w 0x206417583590d02 0x88e17b822310ca 0xcb217bc1810f1d 0x19ba111c2230752)) (q (w 0x206c1114301936e 0x88e3d888190752 0x1ca21d4c6290d79 0x1ca2205c745076a) (w 0x14bc3a444238846 0x91434744818a5a 0x1416156822300d6 0x10bc1da8217109d))) (q (q (w 0x1d9430785e50c8a 0x110429782030f0a 0x77c2a142178446 0x10bc2fc8bb2885f) (w 0x1a0402b86bf03be 0xf541ab83590a5a 0xe8c17583370086 0x13d4385832d066a)) (q (w 0x88c293852509da 0x88c2b488f680af 0x10be232852a86b3 0x22ba282c1010a09) (w 0x2bf433b4543897e 0x4ba2b4c22314d6 0x15f611180cb0afa 0x85a2d2c1d11591)))))) (q (q (q (q (q (w 0x1ac1ac4217855a 0x31c0df4359848a 0x11a429545ed83ba 0x1e603c872e8bf3) (w 0x1c8a326c0250cc9 0xab444446a585be 0x1c5e1ff89b68e27 0x88c38e89fb10f9)) (q (w 0x1e360b5813a8e9b 0x1bca3c9cb4b0dfd 0x15c413f47898f12 0xeee1dd881a8f2b) (w 0x65a1d1c8b70746 0x15c18c8213153e 0x19b4065865e8f3b 0x118c05b8b968f4b))) (q (q (w 0x1ec603c87348f4f 0x1fe639c80cb0d95 0x1fee5ab8b3d0e69 0x24c240cc22310fd) (w 0x286c3b4481b81e6 0x20d429c82230b5a 0x5f443b86bf0dce 0x1c2424f84a9094e)) (q (w 0xe940548366904b 0x20941e1832d07ae 0x1b4c1d1849f097a 0x18f202bc0570f3a) (w 0x88c19140a98446 0xd9e11183d08647 0xdca1d1c2230799 0x88c1b743738446)))) (q (q (q (w 0xf3611183ce86df 0xc9a1e4c2230791 0x88c19443278446 0xc9611183248653) (w 0xb2a1bac22306e9 0x88c16642cb8446 0xb2611182c8859b 0x1d62167c223059d)) (q (w 0x88c43e43cf8446 0xf5e111887a87a3 0x16b231ec2230ec1 0x88c45045ad8446) (w 0x1d8611187648eb3 0x159a3b2c2230ed1 0x88c32845678446 0x1da611187e68ca3))) (q (q (w 0x148a3c2c2230f09 0x88c44b45238446 0xa6611182988f3b 0x23b2329c2230ca5) (w 0x88c44f47e78446 0xc261118308904b 0x232a418c22311a5 0x88c475483f8446)) (q (w 0x21961118908908f 0x235215ac2230569 0x88c48048698446 0x1db6111876c90e7) (w 0x112a43dc22313b5 0x88c3b9444b8446 0x21f61118a5e8ee7 0x153a438c22310e1))))) (q (q (q (q (w 0x88c3ba454f8446 0x1ede11187b68eeb 0x2b8a179c22305e5 0x88c2fa487f8446) (w 0x1a3e111868e8beb 0x19722cdc2230b35 0x88c2c6465d8446 0x82e111820a8b1b)) (q (w 0x109a101c2230405 0x88c42144278446 0x190e11186429087 0x192a447c2231611) (w 0x88c539464b8446 0x14461118510912b 0x16a44bc2231689 0x88c506405b8446))) (q (q (w 0x22861118960913f 0x2e12454c22316f5 0x88c3ad48cb8446 0x1f3e11187ce8eb7) (w 0x1f42110c2230441 0x88c3ec47d18446 0x7e111801e8fb3 0x1122066c2230199)) (q (w 0x88c46144498446 0x233e11189d89187 0x189a469c22311cd 0x88c44c46278446) (w 0x37e11180de9133 0x2012016c2230059 0x88c17448058446 0x186e111861a85d3)))) (q (q (q (w 0x16e246ac22312a5 0x8c17a42238446 0x17a416782d70042 0x1aca2dcc293055a) (w 0x9458b48e7827a 0x175c19348eb803a 0x122608e848891db 0x23be38585330dcd)) (q (w 0x23de3838a39014e 0x2792347c06b0d1d 0x130c48c49019312 0x241e27989ec920b) (w 0xd2e1a5834f0b6d 0xbca484c1b3041d 0x11ea179c2ad0202 0x17ac30e83cd0582))) (q (q (w 0xe141e642c185ca 0x11944c142e585a6 0x39607281289227 0x46c445c4631115) (w 0x39445d411b917e 0x16ac2c0843481cb 0x22ee3df8768886b 0x1bb245fc1011049)) (q (w 0x17441934921967e 0x13f4118492f8c72 0x185c3dd89029287 0x88611086ec8f77) (w 0x206242dc4ab10b5 0x7cc0e5481985fa 0x149c17e84a283e7 0xa4c1fc872a8947)))))))))) (q (q (q (q (q (q (w 0xbf41ba43f98a52 0x254e0d8851c9297 0x255e373853d0e09 0x1c22316c62d0651) (w 0xef45ac49618a72 0x1c0c1ef88d092c7 0x25ae4f4891891a3 0x1bd24bbc1890dbd)) (q (w 0x1b9a37ac7310a7e 0x17524bfc7090a72 0x1814481843f11be 0x18aa46fc3df0526) (w 0x201c1b681a1062a 0xfaa0d0c42b0c1a 0x7405f82cb0bfe 0xf7c232813913ca))) (q (q (w 0x1c0c38386fd055a 0x23bc27784f109da 0x136c4b0436d85a2 0xf5447785190dce) (w 0x104c4bf43eb96b2 0xff41f5836d0e02 0x2f21b6c465090e 0x57c0b2897f054e)) (q (w 0xf54477836d0906 0xfcc38042a796b2 0x2b1c37e860506db 0x258c47b83570df6) (w 0x10fc23283d5066e 0x23bc229870308fe 0xa9e4bf8b59054e 0x1c043dd8ac70df9)))) (q (q (q (w 0x1bec332802514ba 0x1acc17882d1066e 0x14e44bf82eb054e 0xf544b188ef0dce) (w 0x25fa153c70716b2 0xa9c175c48f11ee 0x12435e42a796b2 0x15c41d442f18cfe)) (q (w 0xfbc0938aa68753 0x11943b8860f0d66 0x237c14983df0baa 0x1c0415689030cae) (w 0x1c0c37d8a5d0dfa 0xd5c38382a7066e 0x21bc093cb5912fe 0x15fc5ac88ef12c6))) (q (q (w 0x13c409342a791de 0xbac47782a709de 0x1702093c95716b2 0xa9e17e85e907be) (w 0xbae15683df0f39 0x258c1eac32d0df5 0x1bd21f5c2fd024e 0x25fc47788f71472)) (q (w 0xe6c1dc43eb87d6 0xe5c37e43b989e2 0x2d641f588ef12c6 0xfbe008854087d7) (w 0xb442fd82cb052e 0x6841c0862f07ba 0x12741ba836f0076 0x184440385c50bca))))) (q (q (q (q (w 0x132c1ef842b0c1a 0x10fc2808701055a 0xfac5ac88f714ba 0x258c477812712ae) (w 0x255c22987030dfa 0x258c477839711de 0x13bc21941a196b2 0x1bf415383978e06)) (q (w 0x12a438083d50772 0x23dc1ee82d109c2 0x1bf415383d48867 0x1e6416887030e02) (w 0xbac38142a7890a 0xa9c23087010dfa 0xe6c1c088f707d6 0x684219850d0952))) (q (q (w 0x258c093895716b2 0x143c09384e111de 0xf7c1cb42a792ae 0x1c041ea8293092e) (w 0xbae20983fd0952 0xab41f4860306e9 0x1c0c37e806b07be 0x13cc27784f10da6)) (q (w 0xf5434d82930a56 0x104c1fe809b0e02 0xfac5ac88f7054e 0x258c477812712ae) (w 0x1c0446883d4872f 0x14641c0839b0dfa 0xbac1cb852508c2 0x68415383fd0826)))) (q (q (q (w 0x49c477896311ee 0x25fc5ac83eb12ae 0x68622c8270824f 0x23fa138c4631155) (w 0xbf419442a78ec2 0x1b6431b86a085d7 0x11ea1cbc1270dda 0x1ff426843eb82ae)) (q (w 0xd62219c523054e 0x175c19443598716 0x11864dc876888a7 0x120e37d870705fa) (w 0x544242c1f71585 0x94c0a8cab90a4e 0x125e27c892a890f 0x148a268c8cd0acd))) (q (q (w 0xe1c1d144db90c2 0x96e12f825a8a1b 0x97e20a84630915 0xd82287c2051641) (w 0x242427445718006 0x183c29144e189c2 0x14bc3b0864e8aff 0x38409b45c18882)) (q (w 0x180e1de80028bff 0xd9a302c38712d9 0x12a44e8460d85be 0x2ec2618a1e8c23) (w 0x18be0ab8baa8c57 0x2aaa206c0e90819 0x17143c2464f8372 0x136e15684da8caf)))))) (q (q (q (q (w 0x1bd617e82ad06e9 0x16da3ccc8bb0a15 0x17a23cec339067e 0x18e417f45e98cae) (w 0xb542db42ff8b46 0x1ef44ac42d585b6 0x153a16dc34306ce 0x192a3ddc531072a)) (q (w 0x1ef613a8239024e 0x218614988ed0f09 0x1e62437c15710e5 0xbd419147998476) (w 0x10ee22b843a8647 0x215419b885d07d1 0xa4c1ef865110c2 0x10c62bf843090bb))) (q (q (w 0x20922bfc5ff0d65 0x52409448258312 0x19640ef86748253 0x22ee1578a709157) (w 0x70a243c1f1090d 0x149c55c815b04aa 0xc5425b41c38a52 0x191411d87990a0e)) (q (w 0x153445242558ec2 0x153623587d6896f 0x8ba25bc4b70565 0x226a452c07304c6) (w 0xb7c31e48cd84c6 0x234632e87028c7b 0x256246fcac50d65 0xdfc37e82fd1656)))) (q (q (w 0xd0c37f48ed8a4a 0x1bf43dc84e491df 0x14ac27984ff098e 0x194441087b511da) (w 0x714021817d0ed2 0x49c52981950e0e 0x11ac2468702898f 0xb7c32147b983ca)) (w 0x23de1a1876c91db 0x8ff85be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,123160269013145),(7,1121528813870096557),(15,869295341987176495),(22,74961887318280646406643809),(25,139104932995265),(31,132506722295974),(42,34759827421229969580310534),(43,133605495619799),(45,31133049948863736691679246),(59,777502512753720606170252984367),(60,8855491120847081283680),(64,14698602646),(84,38690090862204860565749816),(90,222104838832168),(97,31131758528153741401669642),(102,9298028308491601190959),(104,10847144907794660253719),(108,136904701305001),(110,130857387344046),(111,1117014766332076160),(114,6125540257300004097690147737665578),(123,136905573990569),(124,11142099159290017587238),(129,32340684347767820887670790),(132,32038452888361113923944458),(133,32038674276311596202786826),(140,750220983615765379913500303374),(141,1121528813870252205),(143,31435871654542306642878486),(146,130845172359183),(147,1572993),(148,11142342363015744405542),(149,1360113478899417105),(154,96768768655511),(162,4237642543515028428393852329292736487647207468),(166,13023865240132715405329),(168,67404735733507575009173679),(172,33851841631294956146851856),(186,8855504605810728960144),(187,1080969475564880016),(188,8634112159971199967296),(191,11585118260682304167978),(198,111829881547431942942285874),(203,137455262449846),(204,846779546498138266),(208,9335178533709792256157),(225,8228117154419162079405),(231,8929260061856581927062),(242,129207515963567),(246,9298167937122211668057),(249,824258249557745814),(250,1121523862846480534),(257,28455182449),(259,1121529912375025817),(260,106115288629401),(261,66526963794000),(267,4612194984015327617083),(272,67708074011067850603102255),(273,626473225859272253133241720888),(274,500937519657846373401418218439640974368816),(275,34714700495735221733825297156590293775344506044445),(288,14314948153214964662301),(296,37478951172067865624117276),(298,7545373322991838050063339166851124),(301,103916399558813),(303,1085494517749383337),(306,130857387352110),(308,869295894897729693),(310,869292046472192081),(312,1121528813870317737),(320,6125438744705404038538038238920710),(323,9150593952648576835612),(326,216059672625224),(332,100957333674372041076719688),(339,70373106712624),(340,3357699280217485934598),(341,139104529899701),(343,106115557187752),(345,11806492730053185994799),(346,826975986097646090927729082438),(352,15200693639617891115056),(356,183623811153990),(357,183623811153934),(358,183623811121166),(359,183623408467982),(362,224307956056145),(365,316947410253449496662817054742),(370,1585337444088897613),(371,75566645218361657575718958),(372,74962256289212361784426593),(373,12618090910408099020822),(376,7084369463005371957271),(377,32342123342433154566053902),(378,27506272503542194532073478),(379,93696215650149293718151206),(383,1020135438933372122259253633049),(384,111229809129352856005836865),(387,34457559077345613054541842),(388,846853145309220565352855535686),(395,127243722573444371188432916),(401,6936809416135599331503817682403334),(402,1540279456911474710),(403,1540279456911376406),(404,1540278906820018198),(405,1008928926641356951),(408,14429634649),(409,1121520017173307542),(421,1837521980254421017),(425,36271058496239748084465688),(428,75566829420063624148770845),(430,1121530462734844057),(434,136354543116502),(435,1585337444088873040),(438,15973810278),(439,1558296054712647754),(440,11437247068317056942099),(441,1558296054712582170),(442,1558295504352788506),(445,12322934004627232448526),(455,138544975405144),(459,96722330575308749361905720),(464,1581152),(465,1585337444088905816),(467,1135044560085041371),(468,1116998272919207993),(469,827018908498896212193383628870),(470,563013731606028348),(471,15503646766),(472,193522167455817),(473,12618090910408166268998),(474,1558304301117038618),(475,16376553707),(476,16980386011),(477,16711950551),(484,12987084341976316444752),(485,139104396075231),(486,1585337444088905808),(487,68723839205405),(488,70375254491224),(489,626473226007251566529263067292),(490,14899937366),(491,563016481593032760),(492,123159933321309),(493,1121502422369714342),(496,61479310120983581885907971940762877992),(497,12322934004626560786446),(501,111225898279994890608189457),(503,1751915099662180358),(504,76473413397076021429518480),(506,1062225701984066208323351543830),(508,70125962683387496823971911),(516,1933547),(517,104581381609640741120475162),(518,33853797224871843798065196),(519,36271648864101102147436584),(524,113643749955257344492838937),(529,9298140883638609731611),(531,63145347830456800377835441619514777626),(535,137455128527023),(536,576519582752784426),(537,38690090848689662831632432),(538,1072111387911986405949902807054),(540,1126030764498460845),(541,139105000054957),(542,1925343),(548,103371644061172647422779414),(549,563012083009781840),(550,33853944816841031007174696),(551,37480722275694266527842348),(553,1932092074401251350),(557,1126031864211808428),(558,8929061902373466005673),(559,9298285045013825806508),(560,576524531696025650),(571,61147003124512628533347499552801423432),(576,136355549028477),(577,8929187972372209819698),(578,869298094457872553),(579,8228117154419162128559),(580,8892402614601212362925),(582,126451555590243),(587,1094478076094898330),(593,604182447245213543775353888851),(594,38689205305894383349358621),(601,8929264569304701395113),(602,1504317181419773966),(603,38689795678270882381791279),(604,7627107077052457967525339045756980),(605,921139219441970303187357696050),(611,616561242031499986871073849495),(612,1932103070188789786),(614,1121528813870317752),(616,70373106745400),(621,576520133112717354),(623,111829918476942290041921591),(624,75264192533143952200892568),(627,1121523865060548665),(629,9187577554574884929689),(642,37782879880570133010571293),(646,12987084357369814802520),(647,1121529913448865973),(648,576487143736950822),(649,136901546647641),(651,16980517099),(657,3473536),(672,213856219643910),(673,9187573055923462799541),(674,222652312666118),(675,213308745809960),(676,224853617901608),(677,3449143),(678,1139537714217705647),(679,70375254491216),(680,3547451),(681,309521584070553929409848901682),(682,616566985831122729758635704488),(683,3514641),(684,3186967),(686,3186971),(687,3318043),(688,105563317805113),(689,8892402629996791070865),(690,220455571390504),(691,3539072),(692,100954603745421208274419759),(693,1139547611231617208),(694,162181455118376),(695,3350823),(696,1008928926641864878),(698,17531121683048928624328710),(699,148570638214975554762364370958),(700,8228090128972100378778),(701,8929093428670369226921),(702,4722830383870988599310),(703,8781686107067412447278),(704,3547439),(705,12618009843415447429145),(706,1139547609419407541),(707,3383607),(708,1139544861982597307),(709,108203325485551235583762519),(710,66526963761232),(712,3547447),(713,36269877760486248263516184),(714,3350841),(715,9150666047630171045977),(716,134702188298408),(717,66524816007216),(718,13208332681418425950255),(719,9150593984536695742522),(720,11806479192865622130736),(722,940909693458729988909940834361),(723,37783101309056310873382959),(725,3547457),(726,576491542320398358),(727,3099395317538511470598),(728,3187015),(729,218258695880776),(730,222656742391880),(731,224306009833544),(732,826976288808747869547623153681),(734,1121502422705299632),(735,3383631),(736,563013732679901244),(737,3481935),(738,3514703),(740,186372858675272),(741,68725987041368),(743,16174669969),(744,3383639),(745,316947410253454002462005059606),(747,3514711),(750,1139548159443640499),(751,4169446099150908645405),(752,1824024375511933004),(754,3514715),(755,191870416814152),(756,4722848424660730306640),(758,11437526317883373985814),(760,16040910894),(761,4169450602750603173935),(762,576493741612089370),(764,137454725873839),(765,1504261105521393734),(766,134706416238771),(767,8781686107067412504744),(768,11585073225236054728730),(769,14966702233),(770,1585335795895246939),(772,8781695114266667245736),(773,3416427),(774,1585337445162688600),(775,3481963),(776,13651694059682874056754),(779,1504258906229702670),(781,70376328274008),(783,9334921797192266408104),(784,1139543211775844527),(785,1071960626908471438),(786,316947410253449497213042663446),(787,576527279736946744),(788,1116998270905163831),(789,76473782584190414391574709),(790,1670883296013762582),(791,111225787599529899735916561),(795,11806492703664504242205),(797,37783396497499936803749944),(798,4464621029226963206169),(799,36573880323514957748928556),(800,9298023790046486437952),(801,563012083009585200),(803,12550627356),(804,132503433502889),(805,70373106745392),(806,9664061455),(807,59822521210098784730594229708680224808),(808,3440768),(809,38690090862199362336251929),(810,4722884453457749278807),(811,2744448),(814,563012083009323025),(825,133606435176623),(833,15772114990),(839,27808651491857247890653213),(846,7895909108658951888924),(850,1080983763846643793),(852,8043645193034236928064),(856,1504264404458881094),(858,8744797145060078903469),(859,1080959577744744497),(860,9298028306845622304814),(864,9150593984536427307062),(874,16980467887),(880,4908922549543368172693783256186894),(890,12765664871794137030682),(905,13356005721448725102683),(907,13577348635934461534225),(925,8929260079443331440723),(934,74961665939320320952074330),(936,8264925050529462878257),(937,14497275927),(938,9150621011627119288416),(939,9150621011629736509529),(940,4722911466257004249113),(941,106394622792095409355104348),(942,3449209),(943,13577348635934797389872),(944,3383424),(945,13872496542763753201752),(946,576527280542253112),(947,8855401009271242760281),(948,3408000),(949,9298275989428407902297),(950,70375254458448),(951,8855473062466563088465),(952,3481959),(953,4722884455657577693222),(954,544999334170386520),(955,100615380738099),(956,136355549921511),(957,13577366650333239771233),(958,11142297321521979711530),(959,37480722275684918531293224),(960,1441214007528063023),(961,8855419025868775497821),(962,3506304),(963,9150287688076867641403),(964,8855301932278463569979),(965,11142315338119512449038),(966,8892402596457726746766),(967,11437526296992653131814),(968,137455128600798),(969,16644833409),(970,96723215973969597569703984),(971,1121523864993988761),(972,4722929492202868973627),(973,1071983717189550255),(974,1837521980254511180),(975,3514721),(976,9298140877039728304144),(977,9335174016363987919017),(978,8486322008206566809616),(979,9298244509318174343337),(980,3416379),(981,297140974715045566830726447156),(982,3099395317540793450536),(983,3481903),(984,9298240005718076661856),(985,1445686270402904086),(986,3449175),(987,100953939833753197487767566),(988,8818543569166524112995),(989,68725986951197),(990,35738087718941),(991,3416445),(992,128105185640615),(993,9150593972441799458873),(994,106114953126063),(995,213310893555784),(996,16779165921),(997,1126006022265520301),(998,9187573042176412975271),(999,544997681681326127),(1000,62126769537071),(1001,12550627418),(1002,1085473625686343855),(1003,139104194642139),(1004,4722884429816101527578),(1005,1842040971433844776),(1006,3416411),(1007,9298280537558256320614),(1008,138555109933185),(1009,136355549806721),(1010,1826906),(1011,15090940898555117887506),(1012,132506654728361),(1013,1117015865105063990),(1014,1134992872366907451),(1015,8486340029205837258813),(1016,9298212941231439749181),(1017,13208413754460270542886),(1018,8634085096041432768608),(1019,1117019166458519654),(1020,8855473083357954695207),(1021,138554573062273),(1022,3481969),(1023,1135030266030686301),(1024,94905289007684416478355482),(1025,1116994424628682904),(1026,576496490189807633),(1027,3449203),(1028,9224241334399612108977),(1029,76171219038350535755694252),(1030,1085498363892047977),(1031,623994626362167563072124059817),(1032,8486484158686758821927),(1033,9298280542513844240600),(1034,137451571470387),(1035,1126002723596443802),(1036,4722884447410435317786),(1037,76473745663680668939722921),(1038,1918659564040838266886),(1039,113643749955256794804297784),(1040,3416435),(1041,11142315338119445266446),(1042,4722884429266077171738),(1043,76171218835662161023672476),(1044,1837521980522823709),(1045,1117015859333111863),(1046,596759038286812987256584077456),(1047,11806492734451232464944),(1048,7708172398800220013494626989596701),(1049,136343804387383),(1050,136352327213111),(1051,15503974566),(1052,130853629141134),(1053,1071983167366619278),(1054,13355929156955450859567),(1055,1504258905759424519),(1056,1139548159443697773),(1057,4722848401019082522671),(1058,8264825944947636494359),(1059,183624683593798),(1060,9335178535359059861691),(1061,1080943079768596527),(1062,1396207697464320022),(1063,14020088508102268911676),(1064,981863890114265169),(1065,13577366650333239574576),(1066,3449191),(1067,7084252354570109820987),(1068,9335178535360402374876),(1069,930969599781064652067789275161),(1070,616549754874706105499378180118),(1071,1121530463741853912),(1072,576517383058546710),(1073,1035928531555958934),(1074,4612172460518827057181),(1075,136905573728361),(1076,4169450602750334599185),(1077,8486331036855090659496),(1078,1126006022265479322),(1079,563012080190840849),(1080,436884901674221593),(1081,68723839295536),(1082,297140974715081595626671513649),(1083,16308986039),(1084,130857387352239),(1085,562985691509047338),(1086,53332488683585),(1087,563016481593065532),(1088,576519582350270546),(1089,563003285842837578),(1090,3357685765020355543046),(1091,1837537373954220104),(1092,13356005721448725102666),(1093,1121528813870252208),(1094,137455396675765),(1095,563012080190840879),(1096,1139547611231781084),(1097,12765709902292852490266),(1098,576514084724932637),(1099,4722830383871055749134),(1100,576529478290440221),(1101,1126003273486450845),(1102,13208918158718316372038),(1103,1585337444088872977),(1104,576493741612023834),(1105,6863017558368784269427),(1106,139104999661725),(1107,36271648864101102483046444),(1108,106394622395774244099989596),(1109,9150269686871960772624),(1110,1126036812349235381),(1111,1121530463808970968),(1112,131957033582759),(1113,122607761047606),(1114,1117015867790123191),(1115,138555244347635),(1116,1630361895557636173),(1117,7121285486199331717288),(1118,12322934004627232448586),(1119,4722848400468722704410),(1120,11806425149669825175577),(1121,1504255606821888014),(1122,264944558653512676857186967592),(1123,1139540462862344379),(1124,1126021967399051291),(1125,871585959133813122043715788891),(1126,1139548157229023389),(1127,12987084357369814777885),(1128,1053911039865126929),(1129,871585959134110364018242748513),(1130,38690090848694061415014456),(1131,27506272508045244336586758),(1132,849303340732224389175256293432),(1133,200666509836360),(1134,122607761178678),(1135,16779141166),(1136,37480832969660159670714408),(1137,15772483815),(1138,12619077197077225750535),(1139,130853024940078),(1140,1914089222441812010),(1141,130853695004687),(1142,563012083009724464),(1143,123151275712537),(1144,198465338834984),(1145,7505115550093248009750285254524978),(1146,16309379303),(1147,576514084456497177),(1148,139101174456474),(1149,1126032960300433562),(1150,1950157048700657686),(1151,576522881220665369),(1152,8892380108697233653935),(1154,626473226929710397091963429046),(1155,9335142475223409262765),(1157,136905573728345),(1158,136905572950073),(1159,113643491624268673533354039),(1160,137454725947614),(1161,132502896615566),(1162,11806492736650255753272),(1163,76473745650164369345388712),(1164,9224462011331243327668),(1165,17531343052985563827470346),(1166,1121523865061089449),(1167,9335169526511208620205),(1168,8265006119719191371840),(1169,1085498363892015185),(1170,9335178530960946200733),(1171,9335178535360200933549),(1172,1121530462130856089),(1174,9335178535360469106861),(1175,1697905443869343766),(1176,76473745663680668939780273),(1177,13651153627726985224245),(1178,1071953479478657070),(1179,1842034374364004401),(1180,13208413748962376736809),(1181,93696068076206599713513494),(1182,36272091640008665385730100),(1183,12987070839973862924305),(1184,1751928294405693446),(1185,129205167079578),(1186,136905372844263),(1187,136905372786911),(1188,205064556347464),(1189,12765664862997775466522),(1190,13208332681419164295238),(1191,13355924648406880313355),(1192,1121523315305160857),(1193,9335178535359059796149),(1194,9298239962829606625341),(1196,12618090910408166268950),(1197,1504264404458881038),(1198,1121530463808970936),(1199,9335178534809304006837),(1202,8929061902373466046630),(1203,133606435250398),(1204,133603280773303),(1205,9224462011331243352246),(1206,193521630584924),(1207,114852675792881974466011165),(1208,1747432393037717551),(1209,1094507216106143931),(1210,13429788193594314203180),(1211,8855274888140710928435),(1212,1819489987075645487),(1213,137453853434043),(1214,137451504312474),(1219,1126033510123397301),(1220,128108541165735),(1221,127005405601961),(1222,94905289007702009469853725),(1224,67707852753721205614714937),(1226,15200693639618360901680),(1227,896344759033901351275193958474),(1228,8892402627797700706448),(1229,114852675792886373519163437),(1230,132503232192687),(1231,9187564044322872885423),(1232,1040432681274695830),(1233,11806492703664504176669),(1234,8929210526109240049818),(1235,32340979549720044529565710),(1236,9187577558973266985128),(1237,126447528566823),(1238,133605361139894),(1241,139103993315503),(1242,8855274904080005603375),(1243,1657386792259166225),(1246,11437499272096421175334),(1247,1360113478899384337),(1248,16779190507),(1249,14698381499),(1250,9335178523264364552346),(1251,16980336797),(1253,8486511180284925698087),(1255,1085473625216540847),(1256,13651113095330943262770),(1257,139104932847730),(1258,13577380161131920097297),(1259,8264843975289668640829),(1262,12322888965331752443921),(1263,14698373298),(1264,819751900950102158),(1265,15973834939),(1266,132502963740838),(1267,1035945574924869696),(1269,130854300278953),(1271,139103993323693),(1272,75566645218362758362513550),(1273,1134992874514653275),(1274,15772115119),(1276,9150287705671201398812),(1277,9150566928848098377817),(1278,1914087023149891622),(1280,1761463),(1281,8265123232005697019962),(1282,1761334),(1283,1139547611231649980),(1284,132503567720617),(1285,11745222672),(1287,122060489056410),(1288,14899929243),(1289,1135026963334570077),(1291,1139547611231781052),(1292,12550791274),(1293,14429134871),(1294,129204361674894),(1296,9187577558973266985127),(1297,623997044361407791257462669479),(1298,13872496542763753201720),(1299,9187568552321285021865),(1300,1139516821147680944),(1301,13355929156955920621615),(1302,138542827675707),(1304,136349643120727),(1305,9150404799260976144438),(1307,9297861653862831333457),(1308,16980582643),(1309,1117015863091470423),(1310,1117015867252736089),(1311,1135035757280059467),(1313,8634085150470546735193),(1314,1139516820946280621),(1315,76171514199768713148104873),(1316,8560298174177856389209),(1318,137454457438383),(1319,1080963972637270070),(1321,12282159190),(1323,16040779926),(1325,16175194158),(1326,16712081639),(1328,132504104591502),(1329,13208386729564038815782),(1330,74960522106096258035064984),(1332,1139516820879220912),(1333,1134986279256858705),(1335,869298094457921712),(1338,130856850423983),(1339,824257699600760999),(1341,1008926170479853643),(1342,1135033558256771143),(1344,75264635363083714307678358),(1345,9039994569494434865302),(1346,1139516821281865896),(1347,1761430),(1349,15503581350),(1350,9298276032309361516649),(1351,1826912),(1352,16106922065),(1353,1008885488952279121),(1356,16309403867),(1358,15503646895),(1359,1499222),(1360,846818694760842776950768074774),(1361,846824135148410040490903928854),(1363,1630361895557619754),(1364,9298023757610624966720),(1372,869297544769167533),(1374,7121294495598079500455),(1376,18438258805648117498970122),(1379,139103120883931),(1381,136901614297260),(1383,623997044361407791257462661287),(1385,103372308143959300899020822),(1387,626473226745220408669849903276),(1388,1544798451580682290),(1389,1126030764498362541),(1390,9298212957725321977899),(1391,1139548160517415093),(1392,8523238036351483216022),(1394,76171514204273958687506601),(1395,1040437629479772335),(1396,133606636478679),(1397,132506923548859),(1398,11437499272096421175318),(1399,1139513522210095258),(1400,576510785049116686),(1401,133606636609758),(1402,824254950418882710),(1407,139104396099819),(1408,1139547611231748280),(1409,13429788193594314154028),(1410,1010270902270517682980094640178),(1414,91282754799923772919242790),(1416,9298140903428007329856),(1417,9298276025712023183453),(1418,76171219038350535755800752),(1419,130853696028718),(1420,83571004678233),(1421,6899906536868456636566),(1423,1824007880823758854),(1426,133605629583541),(1427,130853696225326),(1428,108203104088588605979025455),(1430,1826902),(1432,2332742040212997880927001661210630),(1433,131951059804241),(1434,1004408832326475930),(1435,9224241334399477842088),(1436,1071962826468614313),(1440,9187577550176100221080),(1443,16912490593),(1445,16644055137),(1446,1139533313822048429),(1449,1139543209829400749),(1450,4722884455656839667799),(1453,9150404794861318774800),(1455,8855491099955487432747),(1456,101167352037529),(1458,1004408832393666729),(1459,98967926177959),(1460,16175161567),(1461,7896044216647773003834),(1466,76473745578097979281547416),(1468,9150422813660022513722),(1470,8043483056850581823569),(1472,9150589446846235230297),(1477,9298122867041077305433),(1478,8486186877131357364311),(1479,139103993389278),(1482,869296445190471852),(1484,76171219038350535688724649),(1486,136353803935833),(1488,5111783787408652625982233968566452),(1489,599232499111769452597506064552),(1495,119855156830296),(1498,14429642776),(1499,12282159128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577046,get4 s2577046 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577046 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc0538083098d 0x20e5298bb711fe 0x49c1d0c53b0741 0x289c2aa40838106) (w 0x131c093885c898f 0x297457587010e06 0x71402180830e0a 0x20e0ca870714a6)) (q (w 0xd0c2548ad90649 0x1bf437f84e505fa 0x1c1c1e083bd0ae2 0x714021817d0106) (w 0x294c5db8a01032a 0xbf4316849c8107 0x1c04149897b0dfa 0x4f4292846b0f72))) (q (q (w 0x71c529804302fa 0x22404181950e0e 0x714294813c838b 0x20e0e380890106) (w 0x19620e2c7f50e55 0xa4c17541c78686 0x1c944e8872085d7 0x14960938784898f)) (q (w 0x131a2aac7670e5d 0x7a24dc49b05fa 0x52437c44c78a76 0x275c37645718e96) (w 0x2ccc549872e8c5b 0x1c960ff8ae48e43 0x1c940e68ae1159d 0x63c0ca80bd03fe)))) (q (q (q (w 0x21c59a41ff8106 0x1f8406686fe8e4b 0x9645b280bc8f73 0x1ee43fac725031e) (w 0x1ee40a886b28f73 0x1bfc00f86b282a3 0x1c743ff85528f73 0x1cd41e183c10e1e)) (q (w 0x14a459c80bc8aa7 0x1cc247fc18f10bb 0x1acc06687330aa6 0x544119825711fe) (w 0x1f84392819502fa 0x1c940c78b950fea 0x33639287f503fe 0x2cda0a8c48714ed))) (q (q (w 0xcac48e418f8a4e 0xc0e5818f01e2 0xf6c29387cb02a2 0x1aca078c1fb019a) (w 0x63e38286ff098e 0x1acc3848537003d 0x54407881958dfe 0x3340e485270f96)) (q (w 0x70c40488ba82a3 0x5440ca81f70a4e 0x82a066c0cd01e2 0x29a43ea81671666) (w 0x149c28f838115be 0x14a4574805681e3 0x12a429b80a882a3 0x54451e861f03a2))))) (q (q (q (q (w 0x3c4262861f03f2 0x121428d851f0702 0x99c42e40a98a4e 0x1172054c0a904d6) (w 0x99c05e81f7093e 0x3c6293826b0a2a 0x1f54294852708b5 0x3c424280bd03e2)) (q (w 0x1c12078c0cd0152 0x7e438086810c7a 0x291422c86b503a2 0x2a638480a901e2) (w 0x1e12078c19103e5 0x2c641e841518f3e 0x27c05487090fc2 0x2643ff41c38d66))) (q (q (w 0x1acc05483690386 0xa2404686228387 0x29d20fbc15b0a52 0x22dc38341ff8a52) (w 0xcae294813684af 0x1f84384834107a1 0x2b433344598152 0x82c1e882e11702)) (q (w 0x1c2437e83bf08b2 0x21e2056c0a90fc2 0x1f843c2420b8a52 0xb7c2aa44598152) (w 0x12160fd81f688b7 0x1f843ff80ab11a5 0x7e422c879f0782 0x70c05480ad03ee)))) (q (q (q (w 0x2b637f84850242 0x1ff4403822511e5 0x59c22f85230ca2 0x2a438487e3027e) (w 0x6b40c88a8114de 0x26840be89cf035e 0x2b429485270396 0x2a604581f10dfe)) (q (w 0x2a605480ad10b9 0xa24066809904e5 0xa145b240ad83f6 0x2592056c0bd015a) (w 0x1e8a076c0ed1036 0x2a400180cd06c2 0x2b605e80ad0786 0x73403580bf0aed))) (q (q (w 0x26404580250d42 0x1c74051866b0ea2 0x1cbc36c81fb0782 0x70e06680a90d66) (w 0x941798adb0e59 0x149c1e0871d1526 0x5b4335813f0a52 0x2b435982330b7a)) (q (w 0x1cbc05480cd0db2 0x5f404581ca83ef 0x70e0fd81f70386 0x10e405f89a70e59) (w 0x22c33581cd004a 0x1acc29485270146 0x8cc06686d90152 0xa24007886b02fa)))))) (q (q (q (q (q (w 0x7ec05481c302de 0x1c2a007c0ad016e 0x3c00f853116a6 0x2b40fd80a90d66) (w 0x2fc08c812c82df 0x9b40e6813f004a 0x19c435387150e46 0xf0c1e0808b0b7a)) (q (w 0x1b7c13580a30132 0x1acc00f84c70ff6 0x5bc0fd80cd0152 0x652007c0ad001e) (w 0x1a82007c00f0152 0x1c7439687350a0a 0x15a2056c7ff0db2 0x8cc2e18a6f02e6))) (q (q (w 0xab4205868f0bc6 0x1d1456e84230d5a 0x7c29886e50e52 0x3c04c87ff015a) (w 0x2b606680a90d66 0x22c04c83d30395 0x7c429380ad04ce 0x22e1e08b69001e)) (q (w 0x2ac5a083bf0749 0x99c26183f10a3a 0xc29387e30ff6 0x22c00781f10152) (w 0x2b615188a6801f 0x1cb208cca5d0e09 0x22c41ed416f89ea 0x37a0b9c1910a1e)))) (q (q (q (w 0xcc3c941918fc2 0x70e0be84a2832b 0xf6c0f8c0830399 0x2ec48341f783f6) (w 0x8961a083a283f3 0x722136c16b0915 0x5245af41f183e2 0xa161c083a284e7)) (q (w 0x8ba007c00f024d 0x13cc424422f89fa 0xd86053812685e7 0x23321dfc4f31149) (w 0x14c446743d389e6 0x102e2318b9887e3 0xaca211c5331229 0x14c428642b38a7a))) (q (q (w 0x11661e0897a8873 0x49a007c00f0441 0x14ec3064195832a 0xb629b802c8443) (w 0xb02242c52d10b5 0x14c444f42c18a76 0x128e29f84b6890f 0x235225bc5311131)) (q (w 0x14e411144c78a7e 0x9d4093827c8447 0x116627f845884fb 0x1e62016c4cb0059) (w 0x14ec30d45058a66 0xa162f582848a1b 0xbca287c8d90649 0x90c4cd452d8952))))) (q (q (q (q (w 0x14e603586a08a67 0x22c0c8819501bd 0x37c05487b88117 0x37c04587e281bf) (w 0x99c4af408b814e 0x64648986b281bf 0x2e404581fb01d9 0x65629d86fe81db)) (q (w 0x7ec20b8b010965 0x1bea076c0ed0116 0x28e44b242678776 0xe8438244b383f6) (w 0x22c0fb84b28743 0x1a8428686a68967 0x2e454589168a7b 0x2fc1fb453f8116))) (q (q (w 0x29145d143f787fa 0x24c40768917017a 0x2f22a9c08b03f6 0x14fe52280db0a7e) (w 0x15a63358751137d 0x1cbc29187af0146 0x1acc259801f017e 0x12ce53480a70742)) (q (w 0x2f42598a3908b9 0x16f45348a2904d6 0x14fa135c08b03f6 0x154c076808b03f6) (w 0x29c1d087b904d6 0x14ac099818e81db 0x7ec0f880a7019a 0x3b4279826b0116)))) (q (q (q (w 0x3b6053818e819b 0x2e842bd81af1351 0x3b454e80cd03f6 0x4ce04581f707b6) (w 0x4cc0b987c50269 0x2a7404581fb039a 0x1104432413381da 0x1c0c369869b05be)) (q (w 0x2ae437f870b0e0a 0x7ec0b980bd04d2 0x4cc06a80cd0116 0x4d607680a7153a) (w 0x110443483371025 0x1c2c38287030cca 0xa2409f81670dfe 0x33409a8a23036a))) (q (q (w 0x29c54e81fb1442 0x4d607681330116 0x2ccc52988f7176d 0x72c14481670dfe) (w 0x2bcc5d08acf036a 0x288409a81e508d2 0x3b40548a9d0266 0x29c1d0808b03f6)) (q (w 0x85c0b740a9819a 0x1b6438e86a106b2 0x3363ff872f0e6a 0x1db45c587bb0d39) (w 0x4ce32b83e281db 0x1f5209ac4fb0bf1 0x7ec0f880a9157a 0x2d1c00f41678116))))))) (q (q (q (q (q (q (w 0xcc0b386b30dfe 0x1c2a0b3c0a90116 0x5be04580a90066 0x5bc37f8531003d) (w 0x5be1498326803f 0x5ce38583f10d35 0x2a400f8a610d65 0x72c4e7882c831f)) (q (w 0x264413818f0112 0x11940b487d50146 0x7ec0b3801f0d66 0x29c04580a90066) (w 0x1db451b83d0803f 0x208424d873a8113 0xd0c2e5408b88c2 0x2e2c1c386848153))) (q (q (w 0xc641b383cd0686 0x63e2ee80bc82cf 0x14620dac1df0ec9 0x52415341cd924e) (w 0x7de51f872883cb 0x7ee01e830b060d 0x1b2c37981db0e91 0x9a65a680bc842f)) (q (w 0x2242135c1510eb5 0x108a08eca07023a 0x93c372430783b6 0x1d2a185c7ed0d2e) (w 0x1baa17fc69305fe 0xb7c37943599552 0xf6e16f86de8743 0x127a15ac2b90569)))) (q (q (q (w 0x221a15cc0bd0982 0xf8e1d1836705b2 0x86c00b810d0211 0xbf43294109843a) (w 0x940a5805a821b 0x1b24417874280b7 0x1d844ca414b8de2 0x126e50b870687e3)) (q (w 0x3da259c2ad0595 0x5c412f40f7897a 0x1a140ec86ea8983 0x14c637a87028a33) (w 0x1bac39384190d09 0xfaa20cc1270e1a 0x120c37e43eb85c6 0xccc00f812702fa))) (q (q (w 0x8ac04181cd0952 0xddc27983bd04c2 0x1ce2041c4f3077a 0x1d1c3918741031a) (w 0x20c26243338e2a 0x20e27981cd0176 0x1bea0e6c4f30875 0x1bf4381870716aa)) (q (w 0x20c0e6839b0702 0x25a4500801f024e 0x6cc4a9408384c2 0x8e445041cd8a4e) (w 0x2df43b6426180d6 0x2bd458d437787a2 0x120e14e85b68877 0x75c4b880f90a8d))))) (q (q (q (q (w 0x9c2be40f983a6 0x12c1b844c581fe 0x161c49d832486e3 0xafc215453f8ba2) (w 0x6c405e42b7856e 0x3de503856b01ee 0x6c636e83df0db5 0xb3a2a9c1010ef9)) (q (w 0x119c1fd456b8b8a 0x3de08e80f68aef 0x2a9c00b82970b5d 0xadc14d830305f2) (w 0x22041ef83b5059e 0x183c2e182ad0966 0xa6e3c285e50a46 0xd6217cc253130d))) (q (q (w 0x1db21acc4f709da 0x7144cb457b85c2 0x1da22dec72f0e5a 0x1db41fa408b8116) (w 0x223c39a43f58f0a 0x1ef22eec6d90e5e 0x11cc28245e382ae 0x1632306c8730a9e)) (q (w 0x1fca219c1490866 0x17b40638627063e 0x159c2c883ff03ba 0x13d40cb40c78a6a) (w 0x55c37841dd8e0e 0x169c37345358cde 0x163638587050e06 0xfb22d3cb8d0e55)))) (q (q (q (w 0x2dc30445ed90ce 0x1826232801f1016 0x232a205c40b1201 0xcb20a8c50102a2) (w 0xcdc51e861b8786 0x1b14399882b0c4e 0xff400f87e102a2 0x54604f85010c12)) (q (w 0x54452384130bfd 0x14043048465003e 0x7c4cf41518146 0x95631a82548c13) (w 0x10b443d89370926 0x80c307844102fe 0x8ec2e085670aa2 0x95649b82548c3f))) (q (q (w 0x187c24987ab08f1 0x1ff40bf842d10f6 0x159c2a882030c1e 0xaf411d85c1062a) (w 0x23120bfc4410a0a 0x75c15e817f0546 0x1ff42d0864308f2 0xc542b385ab0406)) (q (w 0x1104282823b0b82 0x171421482c882ff 0xb340028326857b 0xdac01e83050a8a) (w 0xa9415e849d1112 0x175c2e285b7053e 0x2084101860f0f0a 0xc5423684810ed2)))))) (q (q (q (q (q (w 0x1104282823b0b82 0x162e686e3020a 0xa2c45c83df081d 0x80c3078475000a) (w 0x110412a89370a0a 0x2d4371846d0902 0x112a002c155029e 0x624300800505aa)) (q (w 0x5fc30f893704aa 0x11b424085670aa2 0x141411d85c1062a 0x1637187430882) (w 0x16ac00281d30845 0x1b8c23684810ace 0xe0c16c85b6800b 0xb941a583d10eda))) (q (q (w 0xa9a082c7850f3e 0xc20bfc14303ce 0x20143c2805d0aae 0x9417081470af6) (w 0x17615f877e8063 0x1eea0a8c16902a1 0x8040e541e785be 0x20e04181f88407)) (q (w 0xb3212ac38107a1 0xa2e28682df063e 0x17fa15ec0511341 0x6942684305816e) (w 0xd2e49b87db0b82 0xdae3ed81db09a1 0x88a207c2d11115 0x1b9a1a3c1eb068e)))) (q (q (q (w 0xd0c1104475803e 0x61417d849c8903 0x184c30a85410b66 0x3a4238845111c2) (w 0xa7c00a8009022a 0x1604531812f0a22 0x208429187710ace 0xf7c21882bb0ed2)) (q (w 0x61632b85fa802b 0x108a15dc1570cb1 0x1c4a17dc23b0b4a 0x98c420445187be) (w 0x14bc12285f484c7 0xcdc2708a3a8927 0xe0c1c287c68a5f 0xe1416983c88a8b))) (q (q (w 0xf2651c8706870b 0x14ec34880330d19 0x2324412453b8a6e 0xbe617c80bc8aaf) (w 0x96414484f313d6 0x7c04f88028b43 0xa4c49787628b4b 0x127c38087050952)) (q (w 0x28c423584650092 0x169410485a10d02 0xa2435f8a390e12 0x964279801f0df6) (w 0x5840ad82f88413 0x2b5a104c4f30412 0x22340b4825909e6 0x5862798161017a))))) (q (q (q (q (w 0x7c0b0896b0511 0x7e4104825909e6 0x7e20b0c01f0412 0x5d453241f9803e) (w 0x96400f88c7140e 0x1d643434209816e 0x1fc4e183a485f3 0x28a45a9816d0412)) (q (w 0x27c43680a702c2 0x1fe12c84f303f2 0x27c03f8a390421 0x7c05d80b703f2) (w 0x13cc00f890480ff 0x24620b6ca3904b2 0x13cc12c801f1472 0x5d40578b4083f3))) (q (q (w 0x7e405c81ab1452 0xcc0b6858902c2 0x2be12c84f30456 0x5b634680490d95) (w 0x19640a6c14d06cd 0x1acc344853b0146 0x1bec05380af147a 0x28c32c82e102c2)) (q (w 0x197c170814c83f3 0x7e402487eb0d8e 0x29c0578a3d0d66 0x7c05181610df6) (w 0x53442286c4829b 0x536053801f0df6 0x6fc2c785d702dd 0x1cac362868703be)))) (q (q (q (w 0x28f435987331396 0x7c37d80a7015e 0x22aa0b7c14d02c2 0x16442e181bf13ba) (w 0xa4c19385d90baa 0xe0429641f98196 0x28f40fc86b28413 0x58437d80a7015e)) (q (w 0xc9e051816f029a 0xd9c11588fd0bed 0x1fdc33681df05c2 0x13cc05183270e7a) (w 0x29c0578a3d04b2 0x7e2193c16f029a 0x1a240b7814d0146 0x2bc51e86b3064e))) (q (q (w 0x5be0b086fb014e 0x53437d8a3d10c1 0x1b1c05780a70fd6 0xc5a0a6c01f02de) (w 0xc844428041095a 0x10614a828f008a 0x25ec361838905b6 0xd9c2f786fb0e0e)) (q (w 0x1edc22c86c282df 0x1b34279816f12ce 0xd9c2f585bf059a 0x238c3e0857682df) (w 0xc9402087070556 0x22cc15483890f6e 0xb34147829502de 0x17bc2df85d11186)))))))) (q (q (q (q (q (q (q (w 0x1fac17083670bd6 0xefc05386950d8a 0x1bec519814d00fe 0x9433d80af0d9a) (w 0x1060b0801f0d5e 0x197a0b0c53706cd 0x106051801f0082 0x14dc08682090ba5)) (q (w 0xbca086c6ab0d3e 0x6d4254853f050a 0x2d2c312872703be 0x1a12086c3bf021a) (w 0x43429d86790c4a 0x20540de410d877e 0x20ac55185d90b22 0x96427986fb021a))) (q (q (w 0x1c1c0578a3d0082 0x43612c89c30556 0x105414480ef007d 0x96408680bd02e2) (w 0x1db201fc14d00fe 0x43629d84c105a2 0x13cc1158255031d 0x124343853b021a)) (q (w 0x96437d8a3d007e 0x1040a680af00fe 0x5341de8790807f 0x2a8a01fc4f3007e) (w 0x1cca03fc6870092 0x8ac0be837705f2 0x13cc37d89c3077e 0x28f4051804104b2)))) (q (q (q (w 0xfc05780a70fc6 0x161c2ad403f813e 0x2be27c87068083 0x2842086c9730e0d) (w 0x129c383414d8786 0x5c60ca870482df 0x49c0198b470dfd 0x1e4c1b0817106c2)) (q (w 0x13c437e412786c2 0x65636a86b282e3 0x61202dc2e300b5 0x15cc14b85b3129a) (w 0xab421881070aea 0x41e093865110aa 0x6d608d85430179 0x2f20fcc41707e5))) (q (q (w 0x1e6a104c16302ba 0x49c3c242558a52 0xa1609383f084b3 0x1c0a154c8f50e0d) (w 0x74c08442ab93c6 0x65a073c0e70312 0x1982084c70709da 0x66a179c0250146)) (q (w 0x13dc383419b891e 0x64e0c9870685f3 0x1c1a18bc4bf0e0d 0x127c38343218942) (w 0xd8627a8706864f 0x9e213fc12704fd 0x49c1b34279824e 0xe8e09383a286cf))))) (q (q (q (q (w 0x1c1a1f8c4ed0e0d 0x49c26b4415897a 0x127e09384d8882f 0x1352250c12709a5) (w 0x49c23d44a7824e 0x12b6093850a88f7 0x141a23cc12708f1 0x49c1e644bd824e)) (q (w 0x12fe0938508879b 0x11f213dc12704f5 0x1f34383447d824e 0x134e093881e8983) (w 0x1c1a1e8c12707a1 0x49c2d644d590ee 0x1366448870689af 0x1d82276c8ad0e0d))) (q (q (w 0x49c3b244f5824e 0x13e6093856689ef 0x1da2283c1270ca1 0x49c2914509824e) (w 0x148e09388808a17 0x1952296c1271061 0x26b43834537824e 0x73e24781ce8a77)) (q (w 0x204a29fc1270ed9 0x123c4d24543891e 0x159e09389a28ab7 0x27522b9c1270ee5) (w 0x2a643834577824e 0x153e093854e8b0f 0x1c1a2c4c48f1505 0x123c3704197832e)))) (q (q (q (w 0x169609385f48b43 0x109a2d6c12715e1 0x49c4214427824e 0x1736093864a8b7f) (w 0x12e22e8ca070e0d 0x49c44a44b9824e 0x144609385108bab 0x22822ecc127112d)) (q (w 0x49c2e945f5824e 0x17ee09388a88ba7 0x89a300c1270fb1 0xedc3834227824e) (w 0x184e3398706876f 0x234a252c1270949 0x123c4794615824e 0x188e09386268c3f))) (q (q (w 0x1172312c12712dd 0x49c402445d891e 0xba609382e88c4f 0x15f202bc0570e0d) (w 0x49c3a6457d824e 0x190e09387948c7b 0x2062172c12705c9 0x49c153464b824e)) (q (w 0x10d60938434854f 0x1c1a2fec48f0bf9 0x49c4124651964a 0x18de09386368ca7) (w 0x218216dc12705b5 0x49c2184655824e 0x125e24b87068863 0x17a226dc12709b5)))))) (q (q (q (q (q (w 0x49c11245e9824e 0x59e0938166844b 0x23ea076c12701d9 0x3343834657891e) (w 0x49c04440cd824e 0x118609384608113 0x14ca099c1270265 0x123c1994533824e)) (q (w 0x47608e87068667 0x9aa1bbc12706ed 0x37c383426b824e 0x986093826081bf) (w 0xfaa268c12709a1 0x49c45f43eb824e 0xf8e09383e28ccf 0x52a15cc2b90e0d))) (q (q (w 0x49c262414b824e 0x5fe093817e898b 0xa6a0f2c12703c9 0x49c306429b824e) (w 0xc609380308c1b 0x10ca1acc3590e0d 0x49c0454433824e 0x49c082408b891e)) (q (w 0x3de07b8706820b 0xfd22bdc1270af5 0x20a1fac127091e 0x49c1a54083891e) (w 0xdae093836a8697 0x61200ac1270029 0x49c17d4185824e 0xe16093838485f7)))) (q (q (q (w 0x1fa093c1270aad 0x6d4383407f891e 0x81e1038706836b 0x1b7a078c0f10e0d) (w 0x1774376448f8f12 0x66e2c2819a8aaf 0x142a2c2c755136d 0xf0c387829313fa)) (q (w 0x1ec29680cc8bbb 0x1efc3ee87a90db2 0x33639a871d0a12 0x2a9a337c54b0a0d) (w 0x102c58a467187be 0x11940b4801f055e 0x2dc40742af93ea 0x28c05389988817))) (q (q (w 0x1822339c16908ca 0x17ec39a460982d2 0x18f427a85eb02a2 0x84440b84ff0ffe) (w 0x1f5420586730c12 0x29c051809f055e 0x5a44fa801f0132 0x95a0a8c8f908ca)) (q (w 0x16f2108c8f9015e 0x7c2ad42af94f6 0x1ffc2a786fe8ab7 0x1c842adc55b0b7b) (w 0x54404c80a30422 0x153a108c0a711f2 0x2642ad4609870e 0x8441dd80a30e42))))) (q (q (q (q (w 0xdfa2adc15111f2 0x156c2de80af0786 0xeec04c80a30e42 0x54610888f902a2) (w 0x8461c584c904b1 0xcd20a6c14d02a1 0x20ea047c3c3011e 0x23e1e1808f149a)) (q (w 0x2ed40a8c1d909a1 0x8ac119808f14ae 0x53450086bf0dce 0x2ed40ec84d68993) (w 0x23c52b855b8086 0x1afc37384c902fa 0x1c2a047c14d1402 0x1c0c04784f30422))) (q (q (w 0x18432387d313ea 0x1a6c04d86fe811f 0x84615682111126 0x1bfc3328337090d) (w 0xf0c04d8097065a 0x6ea243c4f30e16 0x246c2ba81d7018a 0x12c424884950862)) (q (w 0x12b429184bf088e 0x93c1c5806900ca 0x1c2c10884870d36 0x1b9c109812109e6) (w 0x179427a86450bd6 0x534283854b04b2 0x21341fd4069855a 0x23c0348656818b)))) (q (q (q (w 0x13fc32b4069836e 0x6dc04780690dfa 0x5f42ad833480d3 0x1a405782310786) (w 0x28640a686e7011e 0x19dc461873480d3 0x1a4502408f83ee 0x914213821e80d3)) (q (w 0x1a020fbc06b0716 0x135a108c05303b2 0x10c10886d30312 0xf7c474421180d2) (w 0xd0439342138a16 0x8ec25e421f8e3a 0x1b742b986da8463 0x106020805e866b))) (q (q (w 0x17e23d80ad08f1 0x1aea056c9371609 0x109e36e86db1652 0x1af2243c5370d8d) (w 0x18c425d44919652 0x1bbc24886f0895b 0x1b7c28686d88923 0x12f60c486668963)) (q (w 0xea2264c06b0c95 0x141a27fc0a70142 0x4ea2adc9590f6a 0x35c23581630056) (w 0x191e0be83208c7b 0x19ce36c8a030a9d 0x190a33dc3bd1499 0xf4437f46438f66))))))) (q (q (q (q (q (q (w 0x1a4617e85228d1f 0x12ea34ac4ef0e05 0x152431886070c9e 0x181e0e981d70aca) (w 0xe5a327c2390c01 0x14e438e46af8f86 0x5360a6803e8a73 0x3460de80d10375)) (q (w 0x135c2ad81890dad 0xef400186808d6b 0x191e25486468d9b 0x1a8236ac06f0ca5) (w 0x242c2ad40cd819a 0x94c11680490bfa 0x1c7436280cd0d0e 0x7c37d85270a9e))) (q (q (w 0x814043809f0786 0x1c841e080990ffe 0x2dd452e83bd0146 0x27c1de83c3040a) (w 0x1a8426486d8819b 0x14741c0854f0e3a 0xfc37d8b410506 0xfc26e83f2807f)) (q (w 0xa243e28174840b 0x2a1428f41758a2a 0x7e41d2852702ea 0xcc390803f040a) (w 0x28c2948527019a 0x2641de83c1013e 0x1fc362403f8786 0x1bec28383770f6a)))) (q (q (q (w 0xf04051801f00ff 0xf0c1de8a3d0132 0x16f201fc03f013e 0x25141de87210782) (w 0xfc29480a30132 0xfc51e807e807f 0xf0404c80a3013e 0xfe1e1801f077a)) (q (w 0x1fe2a7845b07a1 0x1322066c55b0df9 0x1a1c342867d0712 0xa9c37341758cf2) (w 0x7e609f81d1007e 0x816294841f06d9 0x7e41de81ff0005 0x9b43a541f98d02))) (q (q (w 0x7fe1688a6b0fbe 0x13d42f582210231 0x55c142422d951e 0x1bac391866904db) (w 0x1aa41e986f88507 0x153c230815702fa 0x9a21d2c609050a 0x11843d0817d0986)) (q (w 0x12a438283a50a9e 0xef4390828305fa 0xf041e186fb07fa 0x1bb4136872e84d3) (w 0x27439082690cd6 0x1394274895107fa 0x297401f822d066e 0x21c577422d877a))))) (q (q (q (q (w 0x1c22043c0bb0b32 0x1d741f983fd093e 0x9a629483a30bde 0xd0439386910e85) (w 0xf0c37d83c104d2 0x1a443964269845a 0x14741c082690e3a 0xf04293825d010e)) (q (w 0xef400187e90df6 0xd042e540878786 0x1bf438486ff0e16 0x8b437d83c104d3) (w 0x1afa136c3c3077a 0x9b40438283906a 0xc11682bd007e 0x24432b4087877a))) (q (q (w 0x149c04380bd1226 0xef400187e9057a 0x21e1de800313ea 0x21c41b80d70409) (w 0xef400183e5045a 0xf82043c1f90d02 0xff41424091846e 0xb841b68119045b)) (q (w 0x2a3c09f852907ca 0xd042bd426d8cca 0x1bec13687090cca 0x8b2136ca8f0786) (w 0x1bfc382836d05be 0x1b1432786a0845b 0x14e415ec6ed0db2 0x9b40b5822c86db)))) (q (q (q (w 0xc1f28139027e 0xaf2116c529077a 0x9b629e806b094a 0x8b215eca5d06bd) (w 0xe2403f422d811a 0xbf4136836d0d3a 0x2dac258426d8df6 0xd0c35a435f8db2)) (q (w 0x1b0c34285190092 0x1bec1af836d04da 0x104c138852e84db 0x1bf2138c6fb147a) (w 0x744524436d85b6 0x55c4db82a707fa 0x19aa1d2c4f50c3a 0x15541d281c7838e))) (q (q (w 0x11d42948a3d128a 0xfc11680b0883f 0x7ac31340b1877a 0x2f222dc66b0e66) (w 0xe0430a825f0342 0xf442f582d10e42 0x68629384f50a7e 0x68412fc45b0d0d)) (q (w 0x9421a41a188ea 0x14fc1fa866b0086 0x48439086b709f2 0x72c02180cc88b7) (w 0xe0430a818f039a 0x97c27a83d10bd6 0x25140d080b90176 0x11d4294852708b6)))))) (q (q (q (q (q (w 0xf0c59683af083e 0x2c41de822d0782 0x104c390853e8163 0x8b419580d709c2) (w 0x2e601f80b1077a 0xd0c3b383a50cfd 0x33637d8271038e 0x19dc2e983810a1d)) (q (w 0x198c17e85cb0092 0x15ec33486750cbe 0xea437d85270d02 0x8b41e080cd0172) (w 0xfc05883c3077a 0x189a05cc3bd0dfe 0x1a1c362866b03b2 0xd1c331418f8dda))) (q (q (w 0x1e8444586590cea 0xb4439082e10702 0x63c066853f07a2 0x2c437d80b90d66) (w 0x8b41e083c30a4e 0x1c82058c3bd007e 0xdb205cc2d11116 0x1afc37f86810092)) (q (w 0xd8c05c83c10df6 0xef411683c30162 0xf0422d86b28173 0x2e423a82bd153a) (w 0xef41e180b1066e 0xecc16284348163 0x14fc2ad85d70086 0x2e623a852509f2)))) (q (q (q (w 0x2e434280310cd1 0x1a12018c6ff08ea 0x2e636186eb10e2 0x175c32c85830cbd) (w 0x2e417e85250af6 0x1382018c6ff0062 0x7440798627001e 0x28f40e384cd0826)) (q (w 0x5dc5968031066e 0x8b41e083c30242 0x2c409f83bd007e 0x22bc0d980bc801f) (w 0xc60b2815f099a 0x1bec0e383a51241 0xcdc51e80310aaa 0x8b41e1803f077a))) (q (q (w 0xc600786b30162 0x9fa066c50d0dfd 0x5b42d589a103a2 0xd9c16d85f70086) (w 0x1cbc391868d0de6 0xf043908b2d019a 0x4fc1de803f045a 0xc400786b30162)) (q (w 0x7642e58692819b 0x1afc28c80bd0986 0xa9c0e883a912ba 0xbc417082da81e7) (w 0x3cc375867f0cc6 0x8b41e0820b0dfe 0xc409f83bd007e 0x1acc066815f02ca))))) (q (q (q (q (w 0xf0c37d80b1001e 0x27d43158204801f 0x18f429383e504ba 0xc6007816b0412) (w 0x3c0b5863d0409 0x10f431540b187ca 0xc4136826f0162 0xfc1de83c10a4e)) (q (w 0x5ac1e18209045a 0x25c0074031801e 0x1cd41e786a08163 0x2c43ff807f0dda) (w 0xf0409f816b0062 0x3c116803f077a 0xac29481390786 0x160c3764031801e))) (q (q (w 0x155203fc6eb05fa 0x13e42d5855b1182 0x2c637d86bf0092 0x2c438e84810e45) (w 0x1e7c35f868100fe 0xf041de85250bae 0x1acc1e186fb045a 0xfd2018c03f0062)) (q (w 0x2e41a1813f081e 0xfe203fc6fb0e3a 0x14bc524832901de 0x14942ad85d70686) (w 0x12403f86fb05fa 0x118203fc4130df6 0xbf40c480b18952 0x21c342867d12ba)))) (q (q (q (w 0xf041de807f03f2 0xfc1e186fb045a 0x160a018c6bf0062 0x1d7438e8419092a) (w 0x141c2ad84d70bae 0x1afc0248a3d0a4a 0x1fc116868080ff 0xf0c37d80310752)) (q (w 0x8b401f83c1077a 0x1fe1a387088063 0xdbc39984d311ad 0x11403f838107a2) (w 0xbf42ad83b3008e 0x1fa022c5070eba 0x11438e887d0702 0x11629285e50bae))) (q (q (w 0xb142da89790869 0xe141c18043051e 0x156c1d9887d0a7e 0x7ac0f087270e66) (w 0x13e42eb879f008a 0x1cca022ca3d0a4a 0xb4429f407f9626 0x1cd427a81e505fe)) (q (w 0x141c3ae81eb090a 0x1ccc03f887c810f 0x1bec51e8045010e 0x11842548b40808b) (w 0x256402181cb02fa 0x1a9203fc2fd0686 0xd0c29f82d10236 0x1fc37f40878e3a))))))))) (q (q (q (q (q (q (q (q (w 0x11404385250bae 0x149c29483c3045a 0xef401f803108ea 0x1cba03fcb2d0782) (w 0xc423a894703ca 0x25c3c14087877a 0x25140f2834307a2 0x3c0228b2d010e)) (q (w 0x149c29483c3045a 0xef401f803108ea 0x3e03f81d10782 0x2a8429f855b0d49) (w 0x72c2cc8b4080ff 0x364477807f0086 0x2cb452e85250bae 0x11d4022800f1596))) (q (q (w 0xf041de803f045a 0x14a41e180310a4e 0xc61058030801f 0x8b4359800f0d01) (w 0x11ac295800f8062 0x1c0a018c6b309e6 0x14c43e9403f855a 0x1f74284404580c2)) (q (w 0x76c13d4045808a 0x3c022809280ff 0x7c37d8059010f 0x8a202cc9f5013e) (w 0x8bc3d380bd139e 0x24e5738169010a 0x2e6129898b0179 0x199438289f511a1)))) (q (q (q (w 0x94c05c813f0d72 0xc402c80930056 0x8a40d582888127 0x35c09880bd010a) (w 0x164049846b07f6 0x21617e846080b3 0x1c2c50786fd0956 0x114114817d008a)) (q (w 0x4640ab865c808b 0x1c2c50586e70e06 0x3c4fa80450e12 0x11041f540458df6) (w 0xaac08c870b0cca 0x24e373850b0ffa 0x1bac34c838b10fd 0x1fc35f40b98df2))) (q (q (w 0x1c2405c84f90b56 0x96c0d689df0126 0x36c05e80450466 0x11ac0158a8b01ae) (w 0x9e2018c0590062 0x6fa022c4f90b56 0x10c05f86bf0cde 0x27d437d80870506)) (q (w 0x164018846b027a 0xc2c42b86f88063 0x213c3df850880b3 0x24e2208212810f) (w 0x2e60ed8341098d 0x1b42066c38112d9 0x96206bc6df03ca 0x7b43a740d988a6))))) (q (q (q (q (w 0x16418586d081b7 0x3be26886d080b3 0x129c24f84ab01b5 0x150411e824081b7) (w 0x62403380630b7e 0x3ce06080c9097a 0x21d208dc4a90641 0x21c26885cd062a)) (q (w 0x43c08540878b82 0x4c61f8867a8217 0x80a09ec33705f5 0x12a4486416b8b32) (w 0x5de23084d70ab6 0x127c20b84af0819 0x68616983cc831f 0xe041e28a3d07a1))) (q (q (w 0x1304046813a835b 0x23610680b70a52 0x2de29389f5032d 0x3545b041b38006) (w 0x35610680030366 0xac04784390dfd 0x17ac2e18839003a 0x14a437e84f50a16)) (q (w 0x3544e9808d066e 0x14fc37f408d8006 0x3d439084e9066e 0x834046816502c6) (w 0x1c2a046c3bd0006 0x1bec34086ff0152 0xef404686fd0786 0x149c0cb408d93a6)))) (q (q (q (w 0x5040cf8548811f 0x41426b84d102fe 0x1b7a054c1d910e2 0x1bcc3658749060e) (w 0x85c26840d58e96 0x3d627a85a30566 0x58e13a828303c9 0x59601480270a81)) (q (w 0x1cc4f983b50fe1 0x1c8c27e84f300c2 0x8cc4e1822b0452 0x26c27989548367) (w 0x1b7c0d9872f0456 0x25c40b2812f042a 0x166c0be8037033e 0x1d2410b81bf0376))) (q (q (w 0x1f740b186cb0ff2 0x1ebc283854b0a12 0x9d407a82330a16 0x3c29b873882c7) (w 0x15220d9c3c10e46 0x1cbc346810502fe 0xf24314864282ff 0x9d424b86cb02da)) (q (w 0x11c2b780d28397 0x156c08288710a22 0x1cc1e9817d0396 0x43c3a586df0d4e) (w 0x93411b81410496 0xf9434687150166 0x6f2023c7670466 0x125c365816d0082)))))) (q (q (q (q (q (w 0x1a9c36f8073010a 0x8d40cf81a70352 0x11c0bf81e1048e 0x1a3438a83c50ece) (w 0xd0c37d40418466 0x2ce1e08134808f 0x12cc0bb89410a89 0xc7c363873d06ea)) (q (w 0x17a43ee85c3052a 0xf1c284850b030a 0xcfc1a08523055a 0x10f439b40d385fa) (w 0xf1c1644135801e 0x170c442816d86de 0x142c025804d0fba 0x4d414980d90a12))) (q (q (w 0x34c17e8339067e 0x23741e186fb001e 0xf0c37d800f01a6 0x614304874481a7) (w 0x17fc4ce815d0e42 0x5bc19381af0b32 0x149c046843d0792 0xf941de83c10a52)) (q (w 0x4d61e186fb0526 0x6bc4ce89010915 0x5bc19383ab05a2 0x149c3a182ad0bd2) (w 0xf941de83c10a52 0x10f41e186fb0526 0xd0428585c3026a 0x4d606983c30df6)))) (q (q (q (w 0x1d9a0aec3c31739 0xb440da8721013a 0xef419b86b10592 0x1bec18d83c1011a) (w 0x142c2e1803f0786 0x5be2e1850a807f 0x27c42a0806d0dc9 0x740088545017a)) (q (w 0x3dc0b384b3040e 0xe041e3829500c2 0x148c441816d06ea 0x14a42938337055a) (w 0x1f741e0808d067e 0x1c0c27a85eb0a12 0xf0c37d803f02de 0x4d438080d302ba))) (q (q (w 0x8242ff403f887a 0x14a405e89130e42 0x1b61e0808d077a 0x740368317064d) (w 0x1cac14985e9059e 0x170c39682ad0a4e 0xf0c37d83bd0a16 0x13940d5832080db)) (q (w 0x2782069c527062e 0xfac335802b0412 0x274c4a2872f0f62 0x142c3fe806d01a6) (w 0xf04294808d087a 0x1c82036c3bd0dda 0xc7c0c280d3813a 0x28f441b80bf037e))))) (q (q (q (q (w 0x129a07bc3c3077a 0x2fc1fe81bb0c8e 0x149c015878d07e6 0x4d62a5875d0a52) (w 0x614167802f04fd 0x16ac28585c3055a 0xc7c062415d89f2 0x3dc09a866b02ba)) (q (w 0x152c39687330a52 0x15d2062c3bd0a0e 0xdd401d80170432 0xa5418f831b09ae) (w 0x12e201dc5090fba 0x165c03c819d08de 0x4e42e786330412 0xadc00e866b0bc2))) (q (q (w 0xec0c282cf02ba 0x14a42158aa70222 0xab439981210786 0x1d74284860b0e5a) (w 0xef428585c30a0e 0x4fc3af85968077 0x14a421281390b9e 0x11203cc3c3077a)) (q (w 0x11cc51285490352 0x171c17780c7088a 0x136c15f85b70b66 0x57400e866b00f2) (w 0x1cac14985e9059e 0x1ff42e1803b018a 0x142c156875d10aa 0xcec1a2872d0a0e)))) (q (q (q (w 0x1b1405b83bd0e66 0x1f0c1e186fb077a 0xfc376833700da 0x211c2d7403b877a) (w 0x16b41b783750022 0xbf41a2833b110a 0xdd41f785da80db 0x1e64428355059e)) (q (w 0x71405f801d1439 0xa841f483ed059a 0x170c2838855054a 0x2de39582930a16) (w 0x1cb40be89430db1 0x148c04284df00c2 0x1e418883130c96 0x12c026806d016e))) (q (q (w 0x20842e180d90092 0x142428582930fba 0xec17e800f0e56 0x1bec1de803f0d8a) (w 0xbac046403b8786 0x163c1fe85d709c2 0x272c14981bf023e 0x1bb40ec83c10e56)) (q (w 0xef436286870092 0x187201fc3c30df6 0x126c39a406d89ea 0x10fc02282330fb6) (w 0x11f423c80c105aa 0x524337806d037e 0x13841fe84130e5e 0xcf401f800f011a))))))) (q (q (q (q (q (q (w 0x1bb434381d90092 0x1acc1e083370d8a 0xec3018a3d0df6 0x1b3201fc3c3077a) (w 0x1bec01d803f0686 0x1c4201dc7e50786 0xb840e3403f8b4e 0x582022c0ed0112)) (q (w 0xd0c1b3406d8682 0x151414e818480f3 0x98c26d40b7878e 0x4403780170b42) (w 0x151439f86a30a82 0xe0429388830712 0x17944a582fd0a46 0xa3c15685c511ca))) (q (q (w 0x9642eb871f0766 0x5b2037c7110e6e 0xbf401a806f063e 0x9642f2894b0b8a) (w 0x1c441de872b055a 0xfa037c7370e3e 0x1a8c0378449012a 0x175c1de872b0712)) (q (w 0x1c4417e82590a46 0x2212037c7370e3e 0x123c26840c18672 0x191c26b40c58de6) (w 0x2bc52640c789ee 0x37e1f880de81ef 0xc2088c4690609 0xfc415c403180d2)))) (q (q (q (w 0x9ec0ab8b5a823f 0x4d627c85ab0b9a 0x1bc436e83070e85 0x209a09cc7450d92) (w 0x51c09541618816 0x298c3b8850a8257 0x1f9c423879c828f 0x253a0b3c04b063e)) (q (w 0x5c10e416d8562 0x201c30341778436 0xa9c1ef82370ee2 0x21cc2e6850b0a0e) (w 0x1aca0bfc7410b36 0xeec384419d8b9e 0x17d4122869a833f 0x9620d3c06100ea))) (q (q (w 0x1b2a0d4c2930ad6 0xa9445341ab92ee 0x9fc11081a3036b 0x6f62d185eb04fa) (w 0x88a0e3c3e70931 0x82409d41cb8702 0x11ec08b81bc8277 0x12a41d641cd88fa)) (q (w 0x7b64e5856883c3 0x1d3a0fcc0590c01 0x14343464005800a 0x13a43cb83371322) (w 0x248c311420583a2 0x242b942078a7e 0x642184009800e 0x57c3594017802e))))) (q (q (q (q (w 0x1a041e180468033 0x8260b28970808f 0x542023c0470dfd 0xef402341518476) (w 0x9ec089818e808f 0x1cf40f584c704fe 0x14dc14789e70e56 0x72c38d41138766)) (q (w 0x1ba42e583d103d6 0x149c38c870f0e1a 0x11c224420d8786 0x9642eb81128433) (w 0x3c27a86390b46 0x11c1e1801f041a 0x6b41a387288227 0x1c7439386eb0956))) (q (q (w 0x7c10681130832 0x13d431c80470a4e 0x121c36141138786 0x6b40248218835b) (w 0x11c08986fb001e 0x44e1e182590bae 0x72e29381cb07a1 0x392089c3c10225)) (q (w 0x8dc13e420d846e 0x13dc28184d08433 0x1c2a10ec1eb07a2 0x11c0f5821d0396) (w 0x72e00f87090dce 0x1bfa10ec39f0d41 0x37c05e41cb8396 0x77c29380c681bf)))) (q (q (q (w 0x12408980470e12 0xf0c0e586fb0d7e 0x13b2063c681077a 0x31a089c0c70a4e) (w 0x10545a041cb93a6 0x29f20efc0c70786 0x14342e581b30796 0xecc29b872b00de)) (q (w 0xf0c12c85d7077a 0x3c59680470dfa 0x2ec08f42238782 0x124054411f8446) (w 0x2c440ff86cf0d66 0x14a4286853f0b96 0x135a054c0c7008e 0x1240ec83250386))) (q (q (w 0x9642eb86ed0d8a 0xf9408f80a88387 0xc5c089808d0386 0xef41118b2d018e) (w 0x4fc44540a9808e 0x14fc438872305a2 0x1bac38e86c30a1a 0x31c02381130152)) (q (w 0x102054c3bd0446 0x24b412a86b30f02 0x9ec13f8233027e 0xe8c0e885f70b56) (w 0x105408e83811682 0x31c02383c30a4e 0x11c2e584750e16 0x23405e83bd0dfe)))))) (q (q (q (q (q (w 0x5f444d4041818e 0x135c36c82330c5a 0x1240ec815109a2 0xe3c37686c50e6a) (w 0x149c020820f03be 0x2a41de8b2d008e 0x1bf40638223011a 0x172418440418782)) (q (w 0x170c423838d05b2 0x142c1e8853f0f6a 0x172c38f82930a0e 0x1bec02381cb0e16) (w 0x1bfc11183c30082 0x37a020c3c1077a 0x3c1e440a9823a 0x2ac3d040df818e))) (q (q (w 0x11c1e887ff0af6 0x1bfc02080df0782 0x1243da84488157 0x2a206fc1ad0a0e) (w 0x1c2a054c3c1011a 0xf441c080a9175e 0xf0c37d80ab01be 0xf040238041003e)) (q (w 0x12432a40a9818e 0x11c05486c50e56 0xf0c020801f0df6 0x442020c3bd0156) (w 0x1a02023c01f02b6 0x9dc07340418082 0xce419f82b48093 0x22f4149896d05be)))) (q (q (q (w 0x1040fe845c8153 0x7cc0be818c8157 0x1bec1a080bd0e86 0x10400180ab0786) (w 0x31c0b58928818f 0x2ac37d8537066e 0x14428488210006 0x2ae37e80410786)) (q (w 0x104001891f04d1 0xa4c25485ec818f 0x228c0be80bf0116 0x2ec06382010406) (w 0x1bec03780510156 0xf0c28388550082 0x22e007843d0782 0xa4c30b892307d9))) (q (q (w 0x7448940ab8a52 0x1bfa055c15f0156 0x14421d408b8116 0x1c02063c0410006) (w 0x57c4f280bf0156 0x171442a8b2d018e 0x10400182590a0e 0x2142045c00f0116)) (q (w 0xec2e7853f0a6e 0x1bec21e83c100de 0x22c02080030786 0x14dc38e40ab801e) (w 0x31e37d83c10076 0x2ac39583c30116 0x143439c408b801e 0x1d0c15688bc8157))))) (q (q (q (q (w 0x37e1a08597043e 0x13a2073c50d0365 0xcdc06f82010836 0x1040018af50786) (w 0x1bc3828b2d0a1a 0x171402083c100a2 0xf0c007808b04b2 0x6bc451406f887a)) (q (w 0xff410081c909c6 0x15cc1f48733017e 0x1c3c02082930b16 0x44628388550786) (w 0x1ccc05f820103e1 0x444149858b0ae6 0x1cb4395872f038a 0x2154020806f0e1e))) (q (q (w 0xf0c007808b0a0e 0xec073406f887a 0xf0c03786fb0116 0x20840d583328117) (w 0xf0c06340e78a12 0x1bc045800f0e56 0x21cc0248422801f 0x14243d484f50b46)) (q (w 0x3a045c88f00df 0x15406c400f877a 0x3c04f804080ab 0x21e11d8086801f) (w 0x3c293820b032d 0x3c2063c0410006 0x366007804100a2 0x3c6293800f032d)))) (q (q (q (w 0x247c12b40d981b2 0x3c2938649017a 0x31c0208003011e 0x10da047c0d9001e) (w 0xd0439e80df08ae 0x31c1e186fb0a52 0xb7c2f440df811e 0x1c9c3a4873d0e86)) (q (w 0x1c043ba87048223 0x27bc19384a90222 0x14457a80bd01be 0x104001800f0a4e) (w 0x9642e280d90df6 0x65c063808f0786 0x149c12b800f0a4e 0xac09d40df801e))) (q (q (w 0x187405f85850cd6 0x1cbc1ff84f50bba 0x37c376872b0e66 0x14a4063808f01b2) (w 0x3c2001c0410006 0x3c4e98003003e 0xc9c11d81e08007 0x1b9c36986fd0e16)) (q (w 0x1bfc001800f0a4e 0x1942001c041013e 0x3c26a408f801e 0xec1ec868e818f) (w 0x95a01dc003018e 0x2340078527077e 0xec04780730af2 0x10404f8003001e)))))))) (q (q (q (q (q (q (q (w 0x3e2b680d08007 0x4b2001c3c10005 0xa01dc12f04e6 0xb0c1b94003877a) (w 0x7ac31b40418a9e 0x236071800e80e7 0x243c03682a3031d 0x1c9c0ed871d043e)) (q (w 0xb7c0de847c80db 0xb4c1c883cc811f 0x34627d89c0818f 0x3a06cc61d011d) (w 0x3e11b823502aa 0x3662d1821901b1 0x2b1a007c00f00fd 0xd241f140df8006))) (q (q (w 0x3c606383b10b6e 0x1522089c0fd0435 0x14ca08ec93d0a66 0x108c385411b8236) (w 0x76c002411f8da6 0x20a40d0412f842e 0x91c05a85490b6a 0x56e001802c8277)) (q (w 0x11da0afc00305d1 0x14344b683b10692 0x1f3c007416b85be 0x1b1c0c4859b03b6) (w 0x152c27a85a30e72 0x12ac118400f8a0e 0x3f4223842c831f 0xc016874e8343)))) (q (q (q (w 0x131c50d80da805b 0x1b3c0c481db09ae 0x1d3c3a58a8d005a 0x10c2016c4f50c72) (w 0x12ec10a842d1606 0x8dc2a486190c6a 0x36e2838807046a 0x45607e81150859)) (q (w 0x36c07480e3028d 0x38e1ef84d1054e 0x11f402ec11700b9 0x78c0f482770ebe) (w 0xd2446d411787fe 0xf4415b82a112ea 0xe6c10e41ad8a9e 0x17941c48040835f))) (q (q (w 0x18d425c404184b2 0x179c1cc41b38a92 0x70e0aa827e837b 0x72636b86090dc9) (w 0x139a0e1c1d70385 0x112c2e0842307fa 0xcdc30d41cb8476 0x786001842e83bf)) (q (w 0xf7c07181150c0d 0x7a6037874483c7 0x17320f8c87b0e7d 0x73627a861d039a) (w 0x1ce442f86110e81 0x78e0f1817e83e7 0x7f624c84a910b1 0x65a0ffc1df0961))))) (q (q (q (q (w 0xfdc2bb4197803e 0x1b7c4da8661025a 0x80600189c4825b 0x11e023846908bd) (w 0x802105c0030c25 0x8fc2df420189e2 0xd844e0420f8306 0x1b6c17586d68433)) (q (w 0x5600a859c843b 0x87e13580d30a9d 0x1aca111c3410a19 0x12c06041ed83da) (w 0xb642e58883009a 0x175c0e486e5043a 0x1a6a025c2fd04b2 0x306385870503ce))) (q (q (w 0x211c158800900a9 0xdec4b6833f02ce 0x12c41ed8293117a 0x1e7c2e286db0dbe) (w 0x54515405584b2 0x79e2d88298802b 0x1a943a581f70d4d 0x284c2a7896d07b6)) (q (w 0x154412c879f0bca 0x87627a864509f2 0xc17c81a706fd 0xc17c83a6834f) (w 0x8b61ca86248453 0x8be01f876f0a7d 0x1eea118c4410459 0x1b94330869705da)))) (q (q (q (w 0x8c433b423d8dbe 0x404093423f85da 0x26ac0e042418d66 0x26cc359832f0086) (w 0xc5c784f90b22 0x1d9c054822e848f 0x10841b482470df6 0x6245c783370f3e)) (q (w 0x14fc12c85c50da6 0xc04f80a30e42 0x1bec03c8174845f 0x14fc3cf822f03be) (w 0x1c8404c809f04b2 0x30604c80c10146 0x13bc5c785f903d9 0x13e42c080a3003e))) (q (q (w 0x11c0f641758006 0x124c29c84fb1222 0x13e42c081750e6a 0x1b6439786a10312) (w 0x28c04c801f0182 0x1f42df40478006 0xd7a060c6b3097a 0x10a4093417583fe)) (q (w 0xd3c14685bb0532 0x169c35186890726 0x171427881fd07be 0xe04283880704b2) (w 0x7b600181890622 0xc19b832d0d39 0x8be30d86fa83fb 0x7f42ef868500f2)))))) (q (q (q (q (q (w 0x9643cf817503da 0x5d629f83370a9e 0x153435982f30259 0x13e42c087210ce6) (w 0x4b600184f50c3a 0xc278854d0481 0x1e41a781e68483 0x1a7c33c82ad016e)) (q (w 0x153c12c879f0b8a 0x3cc58640b78a7e 0x177c0b88a4d0d66 0xf940968241016e) (w 0x1c0c04c809f02ea 0x153c1c084f90b02 0xc0518721008e 0x1e0c12081ec816f))) (q (q (w 0x26404f80b70dbe 0x153c1c0853f0e06 0x11e0518721008e 0x11c29f81df01d9) (w 0x28c3908099013e 0x7c0ee40478dfe 0x144c25f40b7808e 0x19141ca8245096e)) (q (w 0xfc40cb40ed89ea 0x14ec34f40f3808e 0x4b6356865b127e 0x1754118853b0e51) (w 0x4b427a8645047e 0x1c8a096c2590f3e 0x1a9c3a581f70a76 0x28c04c823d025a)))) (q (q (q (w 0x13d42f285510c8a 0x3cc00f825909f2 0x1bfc02380b70e06 0xf5205bc517008f) (w 0x2640518089066e 0x3ce00180b70632 0x27c07980450df5 0x11605b80990146)) (q (w 0x2ca4109813f1019 0x19a205bc1010aa6 0x3ce33b865b03ee 0x4b63308b790af5) (w 0x51c1c981d50c7d 0x27e418880fd0e12 0x8cc29f821b0eae 0x282424587d505a2))) (q (q (w 0x2fc0708989137a 0x1c0c00f8169026e 0x13e42a885910132 0x62412c879f0bf6) (w 0x28c0238033025a 0x1a8a070c045013e 0x12f42df80b700fa 0x26438180e10d66)) (q (w 0x141c42a84f90b02 0x62412c879f0bf6 0x28c0238033025a 0x15ea05bc045013e) (w 0xf72070c65b050e 0xc1be40fd8006 0x51e0018378826f 0x4320bac0031169))))) (q (q (q (q (w 0xc3eb410d8006 0x79e0018b8e832f 0x3da0f6c0030c41 0xc52640f78006) (w 0xe001812683ef 0x2dc0c484650181 0x9643cf85fb0e06 0x11c01980e1025a)) (q (w 0x11404f80a30132 0x1eea05bc01f0212 0x1b94330869705c2 0x1dac1ca85fa8183) (w 0x153a093c08901c2 0x86c122807d14d6 0x62427c85510ca6 0x7c0b085fe80fb))) (q (q (w 0x404359846502d2 0x22403e81fc825b 0x3cc170854e80fb 0x191427c85511426) (w 0x1f429d80c109ea 0x9642f280c1025a 0x27c0518099016e 0x1143818047003e)) (q (w 0x1f60cb89fa808b 0xe0403e80df06ed 0x1e7c07085fb0712 0x28c04f803304b2) (w 0x11c02284630132 0x9643cf81268067 0x114023803314ba 0xce04c80a3013e)))) (q (q (q (w 0x12ac4de81c7094d 0xcc37f40458312 0x11e23486b28067 0x73a015c02b0d65) (w 0x48406e407d8242 0x26641c86b28113 0x1aca04fc12110c5 0x7b435940a38c92)) (q (w 0x3760f086b2816f 0x1aca070c0f70d65 0x7dc35940f38416 0x48610886b281ef) (w 0x1aca034c0690d65 0x53435940318062 0x4b609886b2824f 0x1de2059c0b30d65))) (q (q (w 0x5f42df41318be2 0x213a08dc2430236 0x1afa0a6c1450486 0x7e053801f0066) (w 0x9617180250965 0xa9c05f813f1269 0xce27c8591137a 0x13bc0db816311bd)) (q (w 0x8dc200844e82c3 0x1242e6828508f6 0x53c11a81b28093 0x166c268863902aa) (w 0x1b9a0b1c1db09ea 0x5860b08169803e 0x5820d9c2330b99 0x19820b0c4ef1382))))))) (q (q (q (w 0xdac0a981c7812e 0x13442f5805901e2 0x7c372859b09ea 0x58438540f183b6) (w 0x8ec0ed84d082a7 0x5840b480f102a6 0x312078c7090dfe 0x26c37381db0f9e)) (q (w 0x6540788517003e 0x5a40ed811e81e3 0x1c2427a85a301e2 0xdc4026828081e3) (w 0x85408fc0cb0382 0x1df4009810a82a7 0xf82085c6db0bb2 0x42c0c48237023e))) (w 0x1f440e181e50346 0x160427a85a30292 0x141c40384f90b22 0x23f)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(1,75565981279658299894456362),(2,623996741834561727563032961079),(4,517972787932028935),(7,594280738806770214743078084667),(10,4036922185888840249218562394648995687376961574),(11,58830448975883),(12,132503030833198),(15,1581242),(18,12322934006825852723217),(21,9731956782),(22,41875712499087295967045289050376773691),(24,74961924054142260064706606),(25,589302379809481233556012720174),(29,747788327911460495553596801038),(31,8486511197880870289497),(32,436899193580371983),(34,62481221061005004897964556338986418231),(35,16040943662),(36,2256068410177738950092497929404444041611574841764863205422),(37,41875347361231766302893346529938456631),(42,39881505382409672965007238533116018743),(43,121510666362994),(44,1135012671697158205),(45,4169428079252425007121),(46,37480722275687667914407976),(47,7464223873909382567510261274902572),(52,14429937710),(54,281388759007465396295782325568666292221724128304308268),(55,37783175091511413495488558),(57,11806461178467112427545),(59,777502512753720606170252984367),(60,1585320400987488281),(62,8486340044052465868847),(63,1441218405574606903),(64,14698602646),(65,1139534413333635187),(66,522480784801194034),(67,37783359595007339110342715),(68,130857387343919),(69,37783175123059151278137399),(70,51509653781110971594074648733632790567),(71,8357263916845346266568619553325100),(72,4125806661722910743014262085153365794906062888),(73,4612203994514123972650),(76,130853226266670),(79,1035928531555762223),(81,132503433453614),(84,7140235158587696201034059651686487),(85,1080990361252012120),(86,61479310120983582144144381721146966065),(87,16845856882),(88,134697892593714),(89,15772377134),(90,222104838832168),(91,139104395943982),(92,4464621025927757307959),(96,9297996768451876364346),(97,31131758528153741401669642),(98,8855301948774091194424),(99,193522435891277),(102,193528878473313),(104,16175161563),(105,131956428972113),(106,792357796619945127609552519280),(107,8855301948767514066991),(108,1020098864315165366543146508336),(109,492749472769627473792103522737424108576808),(110,16779190318),(111,16980345051),(112,127006143299630),(113,60150082125198666234387639801687269432),(114,6125540257300004097690147737665578),(115,4868357730336064831845895062315120),(118,9187307279764779655197),(119,864793387063525432),(120,1117021915640709175),(121,15771516974),(122,74962256118053577792389167),(123,16779108398),(124,960732746783178471124440047654),(126,123709823844560),(129,32340684347767820887670790),(130,224306882371609),(131,145657968840508864789447987494046799118346),(132,139100704653426),(133,411099318318163128200900528865241664446504),(134,132506654826610),(136,614090803668837668365634642007),(137,11585037196439035723821),(138,13355924648405873598509),(139,7464233779847732975262144062267449),(140,16711999600),(141,940909992332814410859493580845),(142,4561019643068853864482938252869456751376105512),(143,313090684633481316903372031697453972906031),(144,7932780058465121263662),(146,130845172359183),(147,139101174456366),(148,11142342363015744405542),(149,1360122824748253201),(150,1139537714418171950),(151,41875712499088503712552542970529128503),(152,136355549863982),(153,508963388580306958),(154,9150404794864540065852),(155,137453719216282),(156,792357796619918106011788296298),(157,7139648366243108188824103563886621),(158,940931153109499728501597020219),(162,4237642543515028428393852329292736487647207468),(163,14765744282),(165,96723216208178772049739824),(166,4237642543515028428393852329292736489861898287),(168,562985691509088281),(169,3457026583987062247014728125781443919525273640),(172,33851841631294956146851856),(173,126456119107681),(174,3948013097827204268049),(175,1117024664419754081),(177,307045703955184263450155507767),(178,213858165866511),(179,826973266125254944301039149079),(180,1523776),(181,911230258961503497657531555937),(182,1630361895557357579),(183,335),(184,16980598874),(185,1585405617769291864),(186,136354475991223),(187,1414163272303001611),(188,8634112159971199967296),(191,4868357695575536308215592518082608),(194,58829979648070),(198,111829881547431942942285874),(199,114852565094406983063707707),(200,132502762143790),(201,102816485367922),(202,16980467758),(203,16980492507),(204,846779546498138266),(205,76473745542053789032669299),(206,16174424110),(207,15101255800),(208,13356005718149585920045),(211,986357045521768490),(212,56630687907854),(213,8855274924974552252467),(214,60150082127673639507913222190715863084),(215,1139532216457232412),(216,8634112156672665083962),(217,12684107824),(218,36271648864110448331882540),(222,37480242601796606584487964),(225,1441214007528054825),(226,8634112177563386011744),(227,102265117949968),(228,9298140900129472380986),(229,6490987632594705109214010131619899),(230,36271944012020027274829872),(238,129205100003442),(239,1761369),(241,276899940642670960994690248978943539500857620670406711),(242,62126769504303),(243,16980467943),(244,623992506203507668607664840750),(248,76170812597398444479758378),(249,7505108120034865465288298561667122),(250,1121523862846480534),(252,623979815102064580937245974554),(253,34457669766817254566592539),(255,1080987070301159482),(256,139102919041178),(257,1121496924475826326),(258,5050914272654085565462310967255064),(259,72846562074660554903584824),(260,2398310943704054120463),(262,411078048215947592297046454630857218318378),(263,4612203991212367454255),(265,517973337956999210),(267,9150666030035837517881),(268,16175161458),(270,76171182054764002409275489),(271,1117024664016396380),(272,193521630584920),(273,66528037576791),(274,1585333595798208599),(275,4237634337359640094458002761658449904707895325),(276,138553499279474),(278,14020088505352818483229),(279,1769558),(296,37478951172067865624117276),(299,138555244347506),(300,428),(304,409863304178384925),(306,130857387352110),(307,16711950422),(322,62129386946608),(325,12322934001328025952270),(333,4243233078744349106190),(339,4362534960),(340,15772475506),(343,60152678570769512973785292020720164960),(345,1441214007528095791),(347,1630361895557537869),(349,5608458778880814489624),(352,1855545175393804336),(357,183623811153934),(359,183623408467982),(362,224307956056145),(370,193520556793933),(371,75566645218361657575718958),(373,12618090917005437362198),(378,27506272503542194532073478),(379,93696215650149293718151206),(380,16846119026),(384,111229809129352856005836865),(401,6936809416135599331503817682403334),(403,16779214962),(408,14429634649),(410,70730646787462470421659686),(421,123617277250579846629040168),(425,36271058496239748084465688),(428,9261130278809323151424),(430,1121530462734844057),(434,136354543116502),(440,11437373171306787553299),(441,1558296054712582170),(442,1558295504352788506),(459,96722330575308749361905720),(464,1080969470195408960),(471,15503646766),(472,193522167455817),(474,1558304301117038618),(475,16376488050),(476,16980386011),(477,16711950551),(479,16980074653),(484,16980582514),(488,6510313560),(491,563016481593032760),(492,123159933321309),(497,1837662170403053656),(504,16980598898),(516,1933547),(529,1441220604597854264),(531,7261682063565781206096727329161263),(537,4464621025927287545903),(550,33853944816841031007174696),(552,109412398879118454434881627),(556,1794235),(572,1657386792527921200),(574,1657386792259289136),(577,1837517581872365639),(580,8892402614601212362925),(582,126451555590243),(584,7261682063566002567025611843829807),(589,1139547610761625714),(592,1693419988130267224),(593,4169450602748791193647),(595,1693419988130267192),(598,990463861641951598581708652594),(601,1504261105521393678),(602,1504317181419773966),(605,921139219441970303187357696050),(606,4243233054552609906714),(610,463903200903553035),(616,4362567736),(619,30790016974870),(620,1139547610761887858),(623,111829918476942290041921591),(629,9187577554574884929689),(634,413),(635,66528238829624),(636,432),(639,136354542829625),(642,563009333223759931),(643,420),(644,416),(645,424),(646,7584096344),(648,26391433527334),(651,16980517099),(652,8043645190834743615543),(657,58830046847058),(658,3506368),(662,940939013525403965817992208413),(665,14020088509751536082989),(666,8633940996796946661425),(667,517970588104065111),(671,6510280784),(672,213856219643910),(673,9298280541413661409395),(675,213308745809960),(676,224853617901608),(679,6510313552),(680,3547451),(681,91277847448039477437923375),(683,76171182081788900721557551),(684,3186967),(686,3186971),(687,3318043),(688,105563317805113),(689,8892402629996791070865),(690,220455571390504),(691,1441187618846277661),(696,9298239982621621100591),(697,517972787932479526),(702,463901001343385614),(703,8781686107067412447278),(704,3547439),(707,15973703794),(708,9039742366815723110515),(709,108203325485551235583762519),(710,76171182126824891022270511),(712,3547447),(713,36269877760486248263516184),(714,3350841),(717,66524816007216),(718,13208332681418425950255),(719,9150593984536695742522),(722,32989308665882),(730,222656742391880),(732,826976288808747869547623153681),(735,481918149437308975),(736,563013732679901244),(737,3481935),(738,3514703),(741,68725987041368),(742,4362567728),(744,1139547609687883890),(747,3514711),(748,463901001410535438),(753,508942495980429329),(754,3514715),(756,481941791085092944),(760,16040910894),(761,4169450602750603173935),(768,517946946456313882),(770,1585335795895246939),(771,4126125166683064173642484422395012804478689324),(772,68725987041360),(773,3416427),(774,4612194978517769265211),(775,3481963),(779,1504258906229702670),(781,1769687),(783,7505115550093174195750185911320626),(785,66527433523256),(787,35737886384145),(791,111225787599529899735916561),(795,1441187618846343197),(797,37783396497499936803749944),(800,9298023790046486437952),(806,9664061455),(807,4243043903368260198426),(809,517946396431958042),(810,56630755123222),(819,481917599077490714),(824,13355960682153648021546),(833,15772114990),(842,16980598890),(855,792356586808465621361402019936),(864,9150593984536427307062),(874,4243160996958571937803),(907,13577348635934461534225),(912,131956428898385),(937,14497275927),(952,3481959),(955,100615380738099),(956,136355549921511),(957,13577366650333239771233),(958,11142297321521979711530),(960,1441214007528063023),(963,9150287688076867641403),(965,11142315338119512449038),(967,11437526296992653131814),(974,1837521980254511180),(975,3514721),(976,9298140877039728304144),(978,8486322008206566809616),(982,3099395317540793450536),(984,9298240005718076661856),(990,35738087718941),(993,9150593972441799458873),(996,16779165921),(999,544997681681326127),(1000,62126769537071),(1015,8486340029205837258813),(1020,8855473083357954695207),(1022,3481969),(1023,1135030266030686301),(1024,94905289007684416478355482),(1027,3449203),(1032,8486484158686758821927),(1038,1918659564040838266886),(1041,11142315338119445266446),(1044,1837521980522823709),(1049,136343804387383),(1050,136352327213111),(1054,13355929156955450859567),(1055,1504258905759424519),(1061,1080943079768596527),(1065,13577366650333239574576),(1066,3449191),(1079,563012080190840849),(1081,68723839295536),(1085,562985691509047338),(1091,1837537373954220104),(1092,13356005721448725102666),(1095,563012080190840879),(1102,13208918158718316372038),(1116,1630361895557636173),(1118,12322934004627232448586),(1120,11806425149669825175577),(1121,1504255606821888014),(1136,37480832969660159670714408),(1139,130853024940078),(1141,130853695004687),(1142,563012083009724464),(1144,198465338834984),(1165,17531343052985563827470346),(1170,9335178530960946200733),(1177,13651153627726985224245),(1179,1842034374364004401),(1180,13208413748962376736809),(1188,205064556347464),(1189,12765664862997775466522),(1197,1504264404458881038),(1206,193521630584924),(1208,1747432393037717551),(1212,1819489987075645487),(1214,137451504312474),(1222,94905289007702009469853725),(1224,67707852753721205614714937),(1237,126447528566823),(1243,1657386792259166225),(1246,11437499272096421175334),(1248,16779190507),(1251,16980336797),(1253,8486511180284925698087),(1265,15973834939),(1267,1035945574924869696),(1280,1761463),(1282,1761334),(1301,13355929156955920621615),(1302,138542827675707),(1304,136349643120727),(1313,8634085150470546735193),(1315,76171514199768713148104873),(1319,1080963972637270070),(1325,16175194158),(1326,16712081639),(1329,13208386729564038815782),(1347,1761430),(1350,9298276032309361516649),(1352,16106922065),(1359,1499222),(1376,18438258805648117498970122),(1385,103372308143959300899020822),(1398,11437499272096421175318),(1407,139104396099819),(1419,130853696028718),(1423,1824007880823758854),(1427,130853696225326),(1428,108203104088588605979025455),(1432,2332742040212997880927001661210630),(1459,98967926177959),(1499,12282159128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577046 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x70419b8167045d 0x624065850d12da 0x1bbc37686f30742 0x13d42f5801f0da2) (w 0x9642e284f90b22 0xa1402e847882c3 0x14040db820507fa 0x68c0a484f50c3a)) (q (w 0x17408f86fa80bb 0x23043e881c303ca 0x13d42d185010996 0xd6c30d405d82c2) (w 0xdc4026854082cf 0x1a340b386fb039f 0x70407c84c503b2 0x1b7c3fc81ab137a))) (q (q (w 0x6dc0b0805d0e72 0xf2427c85910b02 0x17607881950842 0x132c210811f04cd) (w 0x1b9c38280f10a02 0x1760ca805d003e 0x1f440e181d30215 0x1b4436f80d70292)) (q (w 0x160427a85a3003e 0x1741e4410b89f2 0x1d4c0e0405d81e2 0x1c2a0b0c4f90b22) (w 0xac33b41ab80de 0x124153803302ae 0xb7c286896d0622 0x1bc39a873f0e96)))) (q (q (q (w 0x17ac30e85510dce 0x108400f84f509f2 0xce369804700ba 0x1bec024c35b02c1) (w 0x47c349806f8196 0x132c44788c10e7e 0x7860c484f50b46 0xcdc05481610df5)) (q (w 0xe84065850d0c12 0x62437786f30df2 0x9642e284f50bd6 0x8b41c3807082c3) (w 0x157422680350a0a 0x18040a0814303a6 0x3e40e080c7098a 0x1fe411d88730846))) (q (q (w 0x5840f0874b0e72 0x17ac32285810b22 0x13d427c81890b46 0x7c01985570216) (w 0x1740788421036e 0x5861ab85428067 0x17421081ab0da5 0x5dc2a041ed82d2)) (q (w 0x3e40e08371009a 0x1fe437d823b0846 0x6dc0f081610e96 0x16442c084f50b46) (w 0x42c0c484f90aa2 0x174210801f0dce 0xce07881ed0066 0x1be41d086090dd5))))) (q (q (q (q (w 0x6dc01981dc80bb 0x150407f86d48067 0x12437d8371009a 0x70407c81d90d26) (w 0x1cfc39480cb137a 0x62427c85910b02 0x1c7407680708217 0xe1c09e85ca80e3)) (q (w 0x3b627a86450b46 0x1df40d181d702a5 0x16442c085cd054e 0x42c37c413d89f2) (w 0x54e06880328217 0x30604a809d0181 0x724170819d0cc1 0xcc0a985170db2))) (q (q (w 0x5840d586e682c3 0xcc210801f0a2e 0x7020b0c1b703ba 0x1bea0e4c0f9039e) (w 0x1b9402585cb03be 0x3b4038404b8dae 0x25e40e080350abe 0x74c07f81230c02)) (q (w 0x21ec11d887303a2 0x12c0c4810b0846 0x164427a85a3003e 0x13437d404b89f2) (w 0x18044bc8167163e 0x21cc0e0868703a6 0x6240a884230476 0x1b6439a871d1396)))) (q (q (q (w 0x6dc0b481530096 0x13e42c884f50b46 0x584019851701e2 0x6aa025c1b703ba) (w 0xcc21086d30a2e 0x48c0e4407182d2 0x21cc43d842302ee 0x1bec0a9810b0476)) (q (w 0x1b4c0c481690776 0x168c2c085910aa2 0x1c428b84f509f2 0x12c01980f1003e) (w 0x1bca019c1b703ba 0x12e37b86ed0446 0x26f411b82350119 0x13e42c884d1054e))) (q (q (w 0x119c3bc40718312 0xff431d408d8066 0x10fc1f984ab0476 0x1c2457f84090e16) (w 0x23441a86e70da6 0x77400f803308ce 0x79c019408d836e 0x17602e86ec81e3)) (q (w 0x1f440e181d30121 0x22c385409183ca 0xcc21086d30232 0x7740b480f1011a) (w 0x7fc37d4033836e 0x1b6401986dd00aa 0x1d0c0b5873680ab 0x18742f5872d0e82)))))) (q (q (q (q (q (w 0x193c34d408d89ea 0x13c409b806100ea 0x3fe007873c81e3 0xe041cf821f0d5d) (w 0x13d42d181b701e2 0x42e00f80550dce 0x88419b80a9045d 0x17ac39687410e6e)) (q (w 0xda412c85c509ea 0xc740d28aec826f 0x186c31986fb0976 0xadc15083370b6a) (w 0xc3c1c0854f07a2 0x164424e849901e2 0x624284860b09f2 0x132c2808507100e))) (q (q (w 0x74c0564153891a 0xe7c0d783970f7a 0x54c39781c501e2 0x1b9c08584cb026e) (w 0x62427a85a3003e 0x14040198507100e 0x8d440e40ad80aa 0x13440678039029e)) (q (w 0x16444de8aed054e 0x13d42d181c309f2 0xd4c14881848073 0xe426781d90e4e) (w 0x17ac11082df02da 0x126424e830f09ea 0x22e40c48507100e 0x3fc1ef85090c16)))) (q (q (q (w 0x2e408840cf836e 0x4543d640b9819e 0x5fc49c84af0762 0x87c45c80b90e92) (w 0x182c42a84f50bd6 0x126424e830f0a12 0x201c0db80ff07be 0xe205cc1890a0e)) (q (w 0x1f0c39780cf82da 0x3fc1ef849d0172 0x141c40381b7011a 0x2360c485090c16) (w 0x252205cc0970e41 0x74c37d84bb067e 0xcdc45c80390c36 0xc3c110896d02da))) (q (q (w 0x17ac1ef849d0932 0x624284860b09ea 0x3c62658507100e 0xb940c283830905) (w 0x74c16f896d126e 0x1c405580d90e3e 0x132c27a85eb01e2 0x78c39c40f18e06)) (q (w 0x201c284860b10aa 0x264430d410b8a0e 0x12740b686fb0072 0x1cac38e81c5031a) (w 0x132c381810b01e2 0x140405686e7011a 0x141c40381b7003e 0x62401985090c16))))) (q (q (q (q (w 0x1d40fc408d80aa 0x51a056c01f00c2 0x1bcc4b680f18702 0x42e27a85eb0dda) (w 0xb407f80450009 0x6dc00f861f025e 0x13e42c884f50c72 0x6240198507100e)) (q (w 0xe40e884e4805b 0x17ac110816d066e 0x1274284860b09ea 0x201c1ef84990952) (w 0x6d2022c1890a0e 0x3640e9877b029e 0x11403880ab0e7e 0x132c0f484f50c3a))) (q (q (w 0xf8c150883e808b 0xf43d681590a82 0x75c2a38549061e 0x12640b6860103a6) (w 0x108c08a80c7093a 0x1d2c0bf83df0476 0x168c01680450e72 0x9642e284f50bd6)) (q (w 0x141c40385090c16 0x624056810b03d2 0x154019808d003e 0x1cd40788504805b) (w 0x2b4085802d0f62 0x23402a8033003e 0x1e8404b87fe805b 0x1874385862f0c1a)))) (q (q (q (w 0xb402e81e909ea 0x154019808d003e 0x87405c8608808b 0x7a4022874b0e46) (w 0x23400f802d00ba 0x7a415780550066 0x154046802d00ba 0xcc284860b003e)) (q (w 0x2b02022c3b9005b 0x53c48d40558492 0x15407785cd03a6 0x1b9404988890036) (w 0x1b4436f81c3008a 0x7c36d81b10dba 0x142430584f50b46 0x21bc336401b8066))) (q (q (w 0x76401c40558e7e 0x1424305869302da 0x141c40383df093a 0xaec439405d8312) (w 0x154050805d02a2 0xb405286e703d2 0xcc0228055803e 0x284346405d8036)) (q (w 0x1b9c02e874b02a2 0xb400f801b008a 0x11cc0d985208037 0x4c1da82cb0702) (w 0xc0c2548107002e 0x171424e8499061e 0x141c40382590bca 0x110c222843f0ce2))))))) (q (q (q (q (q (q (w 0x142430582ad0856 0xb2c18682d4808b 0x5c00983b506ea 0x1140c0891b0a92) (w 0x19c4156842b088a 0x182c12c85e50b8a 0x1b740d886db0a12 0x1b7c0e1801b0dae)) (q (w 0x1b4401984f50b46 0x11443724013803e 0x1b7436f86d70026 0xcc284860b0db6) (w 0xcc38140138036 0x12ec0ed80ce802f 0x142430585650c62 0x127427a85a30386))) (q (q (w 0x624283880707be 0x1c22022c237046a 0x17627a85a300fe 0x1160db80ff008a) (w 0x74428c83fd09d5 0x5b4149803907d2 0x12a41dd86fb031a 0x21541ef849d0932)) (q (w 0x14243058507100e 0x28434440398312 0x11401c807103b2 0x4c3738501002e) (w 0x1c1400f802d0036 0x4c01980550073 0x3541ab81f2808b 0x62401c804501ce)))) (q (q (q (w 0x6dc00f801b0026 0x141c40384f50b46 0x12b2009c02d0066 0x2408185650316) (w 0x74c01d8129021e 0x32c1ff84030566 0x1b7436886df01ae 0x7c36d81b1084e)) (q (w 0x160427a85a3036e 0x141c403885509f2 0x28aa004c0130066 0x5e4248855308e2) (w 0x6dc37786f30de2 0x1a2c08f806e8037 0x6c0c487410e6e 0x142430580130012))) (q (q (w 0x13e42c0850710aa 0x1d0c265801f0066 0x168c3a087cf1182 0x4c004801b09ea) (w 0x141c42a85090c16 0x7c01984f90b02 0x154c13b89bc805b 0xe60c485bf0196)) (q (w 0x2c7c40881711249 0x17c05a80c9087e 0x5240f281c30252 0xe439c800f0fde) (w 0x16fc1198235046e 0x6c0168101097a 0x6dc00f80090312 0x160427a861d0b46))))) (q (q (q (q (w 0x141c42a84f90b22 0x4c01985090c16 0x6c36840098a02 0x215427c8581003e) (w 0xcc284860b0a0e 0xb1c01d400f8026 0x1b94065859d1112 0x1b6c0d886dd0dbe)) (q (w 0x141c42a84f90b02 0x4c01985090c16 0x4e200dc009001e 0x6dc00f874103c2) (w 0x4c01984f50b46 0xb600d8009001e 0x624080803903e1 0x3c004801b005a))) (q (q (w 0x13e42c085910026 0xf9441980708013 0x17ac1988220801f 0x1a1c04e866a8027) (w 0x18744db80130037 0xff403881d909ea 0x4c0b3868c8027 0x7640db8121040a)) (q (w 0x6a009c3e500e2 0x14fa00dc9b70442 0x6c397868d01a6 0x138c27283fd066e) (w 0x4c37d84df0952 0x18742f580f702e2 0x744283880709ea 0x3c1f2807103b2)))) (q (q (q (w 0x4e00481690da6 0xff434689b70cb1 0x12a4271835d014a 0x5c40cf86fb09be) (w 0x764007801301ee 0x1b4c03881d103b6 0x13d4283861d100e 0x4e0b4800907ca)) (q (w 0x19aa00dc121150d 0x7401581c10516 0x55c5938b17017e 0x16443858873027e) (w 0x62412c85c509f2 0x1b9c00d86fb0e0a 0x4c00485f1003e 0xd7432c401b8da6))) (q (q (w 0x1c142e081570952 0x294385823b10e6 0x7a400781d103b2 0x1b4c00d816900e2) (w 0x4c00483e50066 0x13c41cd80028027 0x1d040a4814a8007 0x1f3c04787c28037)) (q (w 0x168c1f281490f02 0x3d411b84f50c3a 0x25c425402b836e 0xac35387490b36) (w 0xae0db80f50472 0x13d42d180910e81 0xb628388070312 0x5c401e80b10a35)))))) (q (q (q (q (q (w 0x4421f8b1f0a82 0x2d42a3805f0192 0x70c3c081290f16 0x13d430e85a30292) (w 0x12f408084f90b02 0x16fc11b82350466 0x4638287cf0312 0x13d42d181b70036)) (q (w 0x132c008802c8037 0x7c28081690036 0xcc009800907ca 0x22c3a240118da6) (w 0x132c047401b8e82 0x241f285570056 0x8dc27a874b0c3a 0x40443d85710b7e))) (q (q (w 0x5a400d801f0312 0x4c01986d30022 0x2405086928013 0x40443d874b1182) (w 0x62400881690036 0x4c27a85a30da6 0x461e480098066 0x10fc3cf80cd09b1)) (q (w 0x4e15984a30b52 0x126c1c0843f0be5 0x4e00982330ba2 0x55c33683ff02c5) (w 0x6dc084401b8b36 0x58a016c0090057 0x4bc0028423151a 0x13d42d180d50012)))) (q (q (q (w 0x7c3698033036e 0x1bdc1ff877a800b 0x1437786f90dda 0x168c30e80d50272) (w 0xcc01681b709ea 0xee0988005803e 0x5340a283590235 0x79201ec6f90dee)) (q (w 0x141f2803d025e 0x191430580d50272 0x13d428485a30c3a 0x240db803b0aae) (w 0x7c019802d0da6 0xee016870a800b 0x1e7419f83390239 0x1160438702807b))) (q (q (w 0x182439140558996 0x27402987210102 0xf4548853e80a7 0x1a3406380530df6) (w 0x74c0eb80550e82 0x54426885eb0c8a 0x132c019800909ea 0x1b4c01d823b000a)) (q (w 0x26c002c6ff02d2 0x6c3c381348077 0x85c062401b836e 0x140401d80a50036) (w 0x6dc369816901ee 0x241f88005003e 0x28b426840118022 0x4400f81b7025e))))) (q (q (q (q (w 0x6e01986d302d2 0x54434580870d19 0x1436980a10e16 0x132c019801102d2) (w 0x1c22002c0090036 0x140b487050f9e 0x1d0444787448023 0x1c2c04387048037)) (q (w 0x132c01681690036 0x1436980090022 0xd0402740058066 0x4fc2a382070ab2) (w 0x2c02e859b046e 0x135c27c85910f1e 0x2c9a004c0050312 0x166c005c0bf027e))) (q (q (w 0x460028a5b0f1e 0x1cf41ef860701c5 0x17411b80110e86 0x16440b4850108da) (w 0x1424305885509f2 0x1b4c0c48507100e 0x5a400780050066 0x374002400f8da6)) (q (w 0xbda007c00f07e2 0x4636d82510196 0x444de80970f49 0x13443138501036e) (w 0x50427c859103b6 0x5a4007859b0286 0x271c036401180f6 0x194c58f8a870df6)))) (q (q (q (w 0x10c0648123016a 0x71c11a8aed137a 0x189c236801107ca 0x18e400f85250f3e) (w 0x50427c859109ea 0x1344007859b0286 0x460b481db000a 0x20a408181ad0425)) (q (w 0x6042a48405001a 0x1a5c2138335006e 0x6fc3c786dd0362 0x6dc3f780cb137a) (w 0x1344002846d0066 0x215427c859103b6 0x504284860b0a0e 0x1a5a006c59b0286))) (q (q (w 0xd4004401b8276 0x6c11a8aed097a 0x1c0c1a88349069a 0xe5c0068463040e) (w 0x134428080330022 0x7c292879f03b6 0x13e42c884f50b46 0x50c0a0813f000a)) (q (w 0xac0b4800f0b36 0x6e40b288228013 0x17342df8971030e 0x360e984f90b02) (w 0x19a2004c0090e11 0xc3298b1f014a 0x26f40648123016a 0x8d408484f90b22)))))))) (q (q (q (q (q (q (q (w 0x13440a081430da6 0x24007859b0c4e 0x1c240b481db036e 0x2647884108007) (w 0xa9a007c1130c0d 0x13e42c889bd0016 0x3a005c00514b6 0x13e42a883df01b6)) (q (w 0x624284860b10aa 0x1c040eb8507100e 0xc265850108da 0x5a400b800b000a) (w 0x29740db81090da6 0x52005c003000a 0x1bbc0bc81010196 0x142430588550de2))) (q (q (w 0x26ac4de400f8a0e 0x1b4c00584f90b22 0x150413b81768023 0x1bec0268371027a) (w 0x70434580f90092 0x16442c080cb0072 0x7640c484f90aa2 0x2c7c100871e802b)) (q (w 0x2d43c58511000e 0x18411b82770fde 0x1cdc08086670b7e 0x440e981d7002a) (w 0xcc00f8189001e 0x1b4c27c85810a02 0xc1e4800b0006 0xc002846d0232)))) (q (q (q (w 0x1b9c516805c8007 0x1e001801f0da6 0x1c2a005ca470afd 0x2c003400f8006) (w 0x21cc09f800514b6 0x3c0198003036e 0x1c0a001c1690da6 0x3c11d8423001a)) (q (w 0x168c369800302d2 0x1a001c03309ea 0x14001846d0232 0x1d1429a88728007) (w 0x10c5698bb6800b 0x160411a820c800f 0x52427c87d103ca 0x1ddc1eb400b8202))) (q (q (w 0x1bfa006c4ab010a 0x223c367400f8b1a 0x4600186bb0d96 0x3e00f800f0da5) (w 0x1afa00ac88f0e15 0xebc0af40178006 0x280400b401b802e 0x182405487008057)) (q (w 0x13d42f5853f0e16 0x994016c2590b8a 0x65401586fb05be 0xce00b8421008e) (w 0xd6028819b0405 0xfc2f480df0d09 0x1bec1d780351486 0xd2a01ac33705be))))) (q (q (q (q (w 0x1c2c476888702aa 0xcfc1c08035005a 0xb7c286896d00f2 0x1bec1d784f50bd6) (w 0x6c0b480330056 0xce37f8705002e 0x80c0cd80950c81 0xcdc1a1867f00a2)) (q (w 0xe84286804b0a9e 0xac37d8017003e 0xd0c11b8592806b 0xa1407581a30b3e) (w 0x7943e8850d0866 0xac37d800305be 0xcc01a80378292 0x100c2ca81ee8073))) (q (q (w 0xa1403c81cd0f3a 0x68c16082df0a1a 0x52427a81e50fa2 0x132c01dc5250f3e) (w 0xac37d80350072 0x1c140198003003e 0x30433e40338dfe 0x1e419b870b0396)) (q (w 0x168c2f5853f005a 0x1bec0b484f505be 0xcc015801b0792 0x1b0200dc017075e) (w 0x293c29f80110026 0xcc001801f0d7a 0x460af802b0036 0x5a4001801f0075)))) (q (q (q (w 0xac37d80110996 0xdc0b440118036 0x4c007402d8036 0x440b4802d0552) (w 0x1bfc38280330036 0x173408b82a6801f 0x11c092401190e6 0x11f42c583ed0de2)) (q (w 0xb8c099861d0ee2 0x279c27a850b07fe 0x7c37786f70cc6 0x1982009c0a50df6) (w 0x6e37186db0e2e 0x4628587fd0021 0x108400881570cc9 0x442c583008023))) (q (q (w 0x142c3b887fd07fe 0x1ef404d86aa8023 0x294008867502ae 0x1ff4052801b0e02) (w 0xac37d80130a16 0x3a008c705001e 0x89a009c0110776 0x196c33b840108e2)) (q (w 0x5540a7815707d2 0x16400285cd07be 0x294149809b0772 0x7c36980b302d2) (w 0x183c3b886fb001e 0x4c27a86450a16 0x29400740058e02 0xff40e884e88027)))))) (q (q (q (q (q (w 0x55c4db8337054e 0x1b4436b86610a6e 0x6e27a861d003e 0x65434c852d0df1) (w 0xb8c2f486f10136 0xae00f86eb0cc6 0x1ac31b87770b49 0xb6334865b0472)) (q (w 0xff40e8858909c5 0xb40ab89b7054e 0x6c27a861d0b46 0x1a7c2f18668805b) (w 0x26c016804305d6 0x280437d801b0056 0x175c2f280170026 0x13e412c86450aa2))) (q (q (w 0x14007801109ea 0x1c2a002c7050e02 0xee412b4011808a 0x4e007800505f2) (w 0x1b9c36983b90021 0x1c1405984cb003e 0x46002800f0026 0xb8c009c0a50cc9)) (q (w 0x1c0437e87030bd2 0x3c0798a9f0e0a 0x1600280170022 0x8e4008c09b0d35) (w 0x1b9c36987050fa2 0x16007801f000a 0x52005c00b0e05 0xebc00583af03ce)))) (q (q (q (w 0x1afc37386d30e0a 0xc00f800507ca 0x1d41ce8146800b 0x3e23f80fc8017) (w 0x4ac33482610cb5 0x195200ac4f90b02 0x5e34087010686 0x4fc17088eb0c2d)) (q (w 0x67454f85cd0cca 0x2dc2e1870b0476 0x296c1d787010a16 0x1b9c00186bf000a) (w 0x6e37f86d3003e 0x1bec0218051002d 0x5e00186bf1402 0x5c03e83c90451))) (q (q (w 0x6c37f815b0e12 0x5ca00dc0030d7e 0x13d42b085eb012a 0x1c241fe83410c46) (w 0x118c52e83f3032e 0x1450086fb0036 0x1bfc00f80030d7e 0x1c2c0c286948037)) (q (w 0x37433280ed05c2 0x1b4c00f86e7033a 0x1c04149801b0dfa 0x1c240028a010df6) (w 0xc35f86ff02b6 0x1c2c080887a8057 0x8641e4817d0e06 0x1c24015807d013e))))) (q (q (q (q (w 0x1b9c002815b002e 0x1afc37f86d3003e 0x3438540178006 0x2edc37e83b70a2e) (w 0x7c373862303d6 0x13d431c84a10952 0x118c1f983fd0036 0x297438486ff0682)) (q (w 0x280437d8005002e 0x52006c0030d7e 0x1c0c0808095013a 0xd043118561001a) (w 0xebc1f9870907fa 0x1bec00b846314ba 0x1437f801b1402 0x7c37380030d7e))) (q (q (w 0x23ac25a400d8da6 0x1ef42e1813f0916 0x1b9c005869b0a16 0x3400286d3003e) (w 0x1afc50086fb0e02 0x28451840158006 0x1c0400680f30a6e 0x5437e8a010df6)) (q (w 0x28c20e819d0cca 0x1452d80030d7e 0x5740508560802f 0x5437e80170e06) (w 0x28c0ce841d0cca 0x7c373800514b6 0x280437d8293001a 0x1c2438080030d7e)))) (q (q (q (w 0x1cc0508680802f 0x2c34d84f50b46 0x34369801f0dce 0x1c03e401b8e12) (w 0x280437d80050432 0x175c00b80030d7e 0x42003c01b04b2 0x1c381810104c2)) (q (w 0x1b9c00b801b0dfa 0x1e00686d3003e 0x161c00a889d0e05 0x280437d829301a2) (w 0x142c3b880030d7e 0x6743328a5b0e02 0x3c0fa4015800a 0x141402183370702))) (q (q (w 0xbac29b870b017a 0x3cc28b8455087e 0x1b4c00f86e70812 0x9642eb8a010df6) (w 0x28c380800d000e 0x1bf400280030d7e 0xc440de400f802a 0xc8c2b388730a46)) (q (w 0xbc01080230b72 0x17a40d482d705ba 0x1bf40078703055a 0x140ce8665002a) (w 0xf14369801f0dce 0x1afc50086fb0526 0x170c27a85a30006 0x3412c85d70a16))))))) (q (q (q (q (q (q (w 0x684061400f8e02 0x69c0c183df0ae6 0x40403b806700c6 0x1c2c381869b1002) (w 0x141dc80d10016 0xa4c369801f0dce 0xc35f8a010df6 0x142c30784f90aa2)) (q (w 0x560078701001a 0x1bec175804300f9 0x175c00186bf1402 0x1bf4007870104b2) (w 0x26340084017802a 0x8641e487030e16 0x3c00a86fd002e 0x1400384f90aa2))) (q (q (w 0x822003c00d0da6 0x14cc25380e500c6 0x83c40081011046 0x1c2c34d87030956) (w 0xee400584fb0b0e 0x2fc1f286d30dce 0x18e41f983fd07f6 0x15442c084f50c8a)) (q (w 0x118c00687c909f2 0xc35f801f075e 0x140038a5d0e12 0x10fc0c7870a8017) (w 0x1b9c20482a90a2e 0x7c27a86450da6 0x140038a5d0e12 0x193409f8562801f)))) (q (q (q (w 0x20f44118511087e 0x1bf400787030202 0x142c2c0860f0016 0xebc1fd80bf09f2) (w 0x1b4c006800708c6 0xe00180050d7e 0x13f400140058326 0x2e2798002800f)) (q (w 0xa006c0af0005 0x664001400f821a 0x5617380028023 0xa00bc9e30005) (w 0xefc001401b8456 0xae22c8002803f 0xa016c0e10005 0x25f4001402f8106))) (q (q (w 0xd634180028067 0xa01bc0690005 0x49c00140318062 0x2c5c5b388e68007) (w 0x122200ac033002a 0x7540dd40198032 0x3ec00440338302 0x262ec857d01d2)) (q (w 0x12ac49c8b310931 0x201c499857d0012 0x32c2b9829f0a0e 0x2628587711652) (w 0x1c2c38286050dfd 0x118c04440398dfa 0x5e23380168077 0x1c0c156816f12b5))))) (q (q (q (q (w 0x29c373403d802e 0x1c1437d819f0f9e 0x17140128012807f 0x1c1401e86ff04b2) (w 0xac37e80170e06 0xf600986fe804b 0x153c01c801f07b1 0x1e7c38286ff05be)) (q (w 0x29401cc02b04b2 0x5ea012c0250c9a 0x1c2c001812d005e 0x23ac04c813f10a6) (w 0x199417184b3003a 0x17143fe8039014a 0x942f882590a16 0xac37e80170e06))) (q (q (w 0xfc01c40038e0a 0x5c02d8012802f 0xc38080390e0a 0x4e0998012802f) (w 0x4c012c0a50c99 0xe400b8a050df6 0x4e00187010e0a 0x171445e82e30079)) (q (w 0x1bec12c82ad0bd2 0x4c01a80370e06 0xc380802b0dfa 0x5d404440038e0a) (w 0x2702009ca5d08c6 0x7ec1e84007800e 0xf6414d852306e6 0x1bec00980970e02)))) (q (q (q (w 0x12cc16982d90bca 0x9642e288c30cca 0x1c0c01586fd055a 0x4e37f8003000e) (w 0x172c1ec801f0e15 0x1e7c01586fd044a 0x5e37f834104b2 0x6a43808a5d0e12)) (q (w 0xac37e82ad0026 0x4e00180070e06 0x41402080650001 0x27404b86810d36) (w 0x637f802b0dfa 0xbd419183c70a45 0x1c0414985e905b2 0xb9400b870914ba))) (q (q (w 0x1e7c2eb802b0dfa 0xc003870304b2 0xa400040178dfe 0x6009864d004e) (w 0x2421582b711c1 0x298c1ef8033080e 0x215427c859108da 0x12cc284860b0a0e)) (q (w 0xb3c14b8001033e 0x171401586fd055a 0x15f407d80cb04b2 0x2814500803b0e02) (w 0x2600180070e06 0x12a419b84ff09ed 0x3402b832701fa 0x67c50084cb0012)))))) (q (q (q (w 0x1bf425982d10002 0x1c0c12c85c50056 0x3f2004c003000e 0xbf4291838106ca) (w 0x6a43808a5d001e 0x12cc16880090df6 0x171401586fd055a 0x4003870304b2)) (q (w 0x600080250006 0x230c0118021002d 0xac37e82ad0dfe 0x9642e2819d0cca) (w 0x1c0c00080370df6 0x42004c003000e 0x252c05d801900c2 0x29741d7802d0062))) (q (q (w 0x12cc0d482d10e02 0x296c01586fd055a 0x1bec12c85e50b8a 0x1c3818001006e) (w 0x252c002400d8006 0x2c00a801b00c2 0x1734119824f0e16 0x26c09f80bd0d36)) (q (w 0x7447581910132 0x2405386e7001a 0x199437d82590bca 0x452d819d006e) (w 0x1c0c01586fd055a 0x3000e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h59 h61 h67 h79 h80 h85 h95 h97 h101 h103 h105 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u16 := (R u80 Z777 80)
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
  have good : Claims4 f s2577046 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1430,Z2653,Z3789⟩,⟨(R u80 Z712 80),Z1643,Z2898,(R u97 Z3927 97)⟩,⟨Z1038,Z2080,Z3177,(R u97 Z4092 97)⟩,⟨Z1239,Z2329,Z3543,Z1239⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1473 u31 31) u61 61),Z2700,Z3829⟩,⟨(R u80 (R u79 Z810 79) 80),(R u34 Z1810 34),(R (R Z2960 u113 113) u123 123),Z3952⟩,⟨Z1129,Z2185,(R Z3229 u128 128),Z4128⟩,⟨(R u18 Z1297 18),Z2371,Z3613,(R u18 Z1297 18)⟩⟩,⟨⟨Z472,Z1508,Z2755,Z3866⟩,⟨Z922,(R u34 Z1922 34),Z2998,Z4039⟩,⟨Z1184,Z2229,Z3317,Z4158⟩,⟨(R (R Z1367 u31 31) u59 59),(R u127 (R u79 Z2424 79) 127),Z3683,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z618,Z1535,(R u127 Z2834 127),Z3902⟩,⟨(R (R Z967 u67 67) u81 81),(R u39 Z2020 39),(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨Z1213,(R (R Z2271 u100 100) u106 106),Z3488,Z1213⟩,⟨Z1406,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3735,Z1406⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1437,Z2664,Z3801⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z1654 u95 95) u128 128),(R Z2909 u128 128),Z3934⟩,⟨(R Z1046 u17 17),(R Z2089 u33 33),(R Z3200 u61 61),(R u97 Z4100 97)⟩,⟨Z1248,Z2333,Z3574,Z1248⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z1494 u85 85) u95 95),Z2719,Z3835⟩,⟨(R u80 Z815 80),(R u39 Z1854 39),Z2965,Z3958⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2196 u59 59),(R u127 Z3260 127),Z4132⟩,⟨(R u18 Z1306 18),Z2382,Z3618,(R u18 Z1306 18)⟩⟩,⟨⟨Z522,Z1513,Z2767,Z3875⟩,⟨Z934,(R (R u39 Z1979 39) u55 55),(R (R Z3017 u106 106) u114 114),Z4045⟩,⟨Z1191,Z2235,Z3328,Z4163⟩,⟨(R (R Z1389 u95 95) u123 123),Z2456,Z3697,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z627,Z1540,(R u127 Z2847 127),Z3908⟩,⟨(R u18 Z983 18),Z2028,(R (R Z3122 u123 123) u128 128),Z4068⟩,⟨Z1217,Z2276,Z3495,Z1217⟩,⟨Z1412,(R (R Z2615 u55 55) u59 59),Z3756,Z1412⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1444,(R Z2673 u50 50),Z3808⟩,⟨(R u79 Z765 79),(R u39 Z1752 39),Z2920,Z3938⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),Z3211,Z4118⟩,⟨Z1265,Z2343,Z3579,Z1265⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z1499 u85 85) u95 95),(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨(R u80 Z829 80),(R u39 Z1868 39),Z2972,Z4019⟩,⟨Z1161,(R (R (R Z2220 u99 99) u105 105) u123 123),(R u63 Z3267 63),Z4138⟩,⟨(R u82 Z1325 82),(R u63 (R u39 Z2390 39) 63),Z3633,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z544 79),Z1525,(R Z2779 u50 50),Z3883⟩,⟨(R Z940 u17 17),Z2011,Z3091,Z4050⟩,⟨Z1198,Z2242,Z3339,Z1198⟩,⟨Z1394,(R Z2460 u16 16),Z3716,Z1394⟩⟩,⟨⟨(R Z640 u15 15),Z1546,Z2872,Z3914⟩,⟨(R u82 Z1000 82),Z2057,(R u127 Z3153 127),Z4074⟩,⟨Z1226,(R Z2299 u61 61),Z3517,Z1226⟩,⟨Z1421,Z2627,Z3761,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1464,Z2691,Z3817⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1770 u33 33),(R (R Z2934 u59 59) u61 61),Z3946⟩,⟨(R u82 Z1113 82),Z2170,(R Z3224 u128 128),Z4122⟩,⟨(R (R Z1285 u73 73) u81 81),Z2355,Z3591,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),Z1503,(R (R Z2750 u85 85) u101 101),Z3858⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R Z2990 u50 50),Z4033⟩,⟨(R (R Z1179 u85 85) u95 95),Z2224,(R u63 Z3271 63),Z4154⟩,⟨Z1343,(R u127 Z2411 127),Z3642,Z1343⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1530,Z2794,Z3895⟩,⟨Z952,(R u39 Z2016 39),(R Z3096 u59 59),Z4056⟩,⟨Z1205,Z2256,Z3422,Z1205⟩,⟨Z1400,(R u80 Z2476 80),Z3724,Z1400⟩⟩,⟨⟨(R u79 Z660 79),(R Z1628 u31 31),(R Z2881 u55 55),Z3918⟩,⟨Z1025,Z2070,(R u127 Z3163 127),Z4078⟩,⟨Z1233,(R (R Z2324 u101 101) u105 105),Z3538,Z1233⟩,⟨Z1426,(R (R Z2645 u99 99) u123 123),Z3765,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1432,Z2654,Z3791⟩,⟨(R u80 (R u79 Z751 79) 80),(R u80 Z1644 80),Z2904,Z3929⟩,⟨Z1039,Z2083,Z3196,(R u97 Z4094 97)⟩,⟨Z1242,Z2330,Z3546,Z1242⟩⟩,⟨⟨(R u39 Z307 39),Z1479,Z2706,Z3830⟩,⟨(R u80 (R u79 Z811 79) 80),(R u34 Z1811 34),(R (R Z2961 u105 105) u123 123),Z3955⟩,⟨Z1130,(R Z2191 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4129⟩,⟨(R u18 Z1299 18),(R (R Z2376 u102 102) u106 106),Z3614,(R u18 Z1299 18)⟩⟩,⟨⟨Z512,Z1509,Z2756,Z3868⟩,⟨Z924,(R u39 Z1962 39),Z3004,Z4040⟩,⟨Z1187,Z2230,Z3318,Z4160⟩,⟨Z1369,(R u127 (R u79 Z2427 79) 127),Z3684,Z1369⟩⟩,⟨⟨Z624,Z1536,(R u127 Z2837 127),Z3903⟩,⟨(R u18 Z971 18),(R u39 Z2021 39),(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨Z1214,(R Z2272 u106 106),Z3489,Z1214⟩,⟨Z1407,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3738,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1438,Z2665,Z3803⟩,⟨(R u80 (R u79 Z757 79) 80),(R u34 Z1719 34),(R Z2910 u128 128),Z3935⟩,⟨(R Z1048 u17 17),(R u34 Z2119 34),(R Z3201 u61 61),(R u97 Z4102 97)⟩,⟨Z1251,Z2339,Z3575,Z1251⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1495 u85 85) u95 95),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u80 Z817 80),Z1860,Z2966,Z3959⟩,⟨(R (R Z1153 u31 31) u55 55),Z2203,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4135⟩,⟨(R u82 Z1316 82),(R u39 Z2384 39),Z3619,(R u82 Z1316 82)⟩⟩,⟨⟨Z528,Z1514,Z2768,Z3880⟩,⟨Z935,(R (R u39 Z1982 39) u55 55),Z3071,Z4046⟩,⟨Z1192,Z2236,Z3333,Z4164⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2457 u16 16),Z3704,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z628,Z1541,(R u127 Z2850 127),Z3909⟩,⟨(R u18 Z985 18),Z2030,(R Z3123 u128 128),Z4069⟩,⟨Z1218,Z2281,Z3496,Z1218⟩,⟨Z1413,(R (R Z2616 u55 55) u59 59),Z3758,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1447,Z2678,Z3810⟩,⟨(R (R u79 Z776 79) u95 95),(R u39 Z1763 39),Z2921,Z3939⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),Z3212,Z4119⟩,⟨Z1268,Z2344,Z3582,Z1268⟩⟩,⟨⟨(R u80 Z394 80),Z1500,(R (R Z2747 u101 101) u113 113),Z3848⟩,⟨(R u18 Z890 18),Z1872,Z2977,(R u97 Z4021 97)⟩,⟨Z1162,(R (R Z2221 u99 99) u123 123),(R u63 Z3268 63),Z4139⟩,⟨(R u82 Z1329 82),(R u63 Z2394 63),Z3635,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z545 79),Z1527,Z2781,Z3884⟩,⟨(R Z941 u17 17),(R u39 Z2013 39),(R Z3092 u59 59),(R u97 Z4052 97)⟩,⟨Z1199,Z2247,Z3341,Z1199⟩,⟨Z1395,(R Z2461 u16 16),Z3719,Z1395⟩⟩,⟨⟨(R u79 Z647 79),Z1551,Z2875,Z3915⟩,⟨(R u82 Z1007 82),(R (R (R Z2059 u100 100) u102 102) u103 103),(R u127 Z3154 127),Z4075⟩,⟨Z1228,(R Z2300 u61 61),Z3521,Z1228⟩,⟨Z1423,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3762,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1469 u31 31) u61 61),(R (R Z2696 u100 100) u114 114),Z3823⟩,⟨(R u80 (R u79 Z807 79) 80),(R u34 Z1800 34),(R (R Z2935 u59 59) u61 61),(R u97 Z3948 97)⟩,⟨(R u82 Z1115 82),Z2172,(R Z3225 u128 128),Z4123⟩,⟨(R (R Z1286 u73 73) u81 81),Z2358,Z3595,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z423 1),Z1504,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3859⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R Z2991 u50 50),Z4034⟩,⟨(R Z1180 u95 95),Z2226,(R u63 Z3272 63),Z4155⟩,⟨(R (R Z1363 u31 31) u59 59),(R u127 Z2414 127),Z3644,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z565,Z1532,(R (R Z2802 u102 102) u114 114),Z3896⟩,⟨Z961,(R u39 Z2017 39),Z3111,Z4059⟩,⟨Z1210,Z2259,Z3432,Z1210⟩,⟨Z1401,(R u80 Z2479 80),Z3725,Z1401⟩⟩,⟨⟨Z671,(R (R Z1629 u16 16) u31 31),(R Z2883 u55 55),Z3923⟩,⟨Z1027,Z2074,(R u127 Z3164 127),(R u97 Z4082 97)⟩,⟨Z1234,(R Z2325 u105 105),Z3539,Z1234⟩,⟨Z1427,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3774,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1433,Z2655,Z3794⟩,⟨(R u80 (R u79 Z752 79) 80),(R u80 Z1646 80),(R Z2906 u128 128),Z3930⟩,⟨Z1043,(R Z2086 u33 33),(R Z3198 u61 61),(R u97 Z4096 97)⟩,⟨Z1245,Z2331,Z3561,Z1245⟩⟩,⟨⟨(R u39 Z310 39),Z1480,Z2707,Z3831⟩,⟨(R u80 (R u79 Z812 79) 80),(R u34 Z1813 34),(R (R (R Z2962 u105 105) u113 113) u123 123),Z3956⟩,⟨Z1135,(R Z2193 u59 59),(R u127 Z3254 127),Z4130⟩,⟨(R u18 Z1303 18),(R (R Z2377 u102 102) u106 106),Z3616,(R u18 Z1303 18)⟩⟩,⟨⟨Z516,Z1510,Z2757,Z3873⟩,⟨Z925,(R u39 Z1965 39),(R (R Z3015 u106 106) u114 114),Z4041⟩,⟨Z1189,Z2231,Z3325,Z4161⟩,⟨Z1370,Z2435,Z3686,Z1370⟩⟩,⟨⟨Z625,Z1538,(R u127 Z2841 127),(R u97 Z3905 97)⟩,⟨(R u18 Z972 18),Z2025,(R (R Z3120 u123 123) u128 128),Z4064⟩,⟨Z1215,(R (R Z2273 u100 100) u106 106),Z3491,Z1215⟩,⟨Z1410,Z2594,Z3739,Z1410⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1440,(R Z2670 u50 50),Z3805⟩,⟨(R u80 (R u79 Z759 79) 80),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2911 u128 128),Z3936⟩,⟨(R u18 Z1077 18),(R u34 Z2122 34),Z3209,Z4114⟩,⟨(R Z1256 u17 17),Z2341,Z3577,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z1496 u95 95),(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨(R u80 Z820 80),(R u39 Z1866 39),Z2968,Z3960⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u63 Z3265 63),Z4136⟩,⟨(R u82 Z1319 82),(R u63 Z2385 63),Z3620,(R u82 Z1319 82)⟩⟩,⟨⟨Z532,Z1515,(R Z2776 u50 50),Z3881⟩,⟨Z936,(R (R u39 Z1983 39) u55 55),Z3086,Z4048⟩,⟨Z1196,Z2240,Z3335,Z4165⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2458 u16 16),Z3706,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z637,Z1542,Z2859,Z3912⟩,⟨(R u82 Z997 82),Z2031,(R u127 Z3151 127),Z4070⟩,⟨Z1222,Z2283,Z3498,Z1222⟩,⟨Z1414,(R (R Z2619 u55 55) u59 59),Z3759,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1452,Z2680,Z3813⟩,⟨(R u80 (R u79 Z804 79) 80),(R u39 Z1764 39),Z2922,Z3944⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),Z3221,Z4120⟩,⟨Z1274,Z2345,Z3587,Z1274⟩⟩,⟨⟨(R u1 Z417 1),Z1501,(R (R Z2748 u85 85) u113 113),Z3849⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1877 u33 33),Z2978,Z4025⟩,⟨(R (R Z1176 u85 85) u95 95),(R (R (R Z2222 u99 99) u105 105) u123 123),(R u63 Z3269 63),Z4140⟩,⟨(R u82 Z1332 82),(R u63 (R u39 Z2396 39) 63),Z3639,(R u82 Z1332 82)⟩⟩,⟨⟨Z548,Z1528,Z2783,Z3885⟩,⟨Z948,(R u39 Z2014 39),(R Z3093 u59 59),Z4054⟩,⟨Z1200,Z2249,Z3357,Z1200⟩,⟨Z1398,Z2472,Z3721,Z1398⟩⟩,⟨⟨(R u79 Z648 79),Z1606,Z2878,Z3916⟩,⟨(R u82 Z1009 82),Z2065,(R u127 Z3161 127),Z4076⟩,⟨Z1231,(R Z2302 u61 61),Z3524,Z1231⟩,⟨Z1424,(R (R Z2642 u113 113) u123 123),Z3763,Z1424⟩⟩⟩,⟨⟨⟨Z300,(R (R Z1470 u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3826⟩,⟨(R u80 (R u79 Z808 79) 80),(R u34 Z1801 34),(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨(R u82 Z1120 82),Z2174,(R Z3226 u128 128),Z4124⟩,⟨Z1288,Z2359,Z3596,Z1288⟩⟩,⟨⟨(R u1 Z424 1),Z1506,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3860⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1916 34),Z2992,Z4035⟩,⟨(R (R Z1181 u85 85) u95 95),Z2227,(R u63 Z3273 63),Z4156⟩,⟨(R (R Z1364 u31 31) u59 59),(R u127 (R u79 Z2418 79) 127),Z3661,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z585,Z1533,(R (R Z2804 u102 102) u114 114),Z3900⟩,⟨(R (R Z964 u67 67) u81 81),(R u39 Z2018 39),Z3112,Z4060⟩,⟨Z1211,Z2268,Z3441,Z1211⟩,⟨Z1403,(R Z2482 u128 128),Z3726,Z1403⟩⟩,⟨⟨Z681,(R (R Z1630 u16 16) u31 31),(R Z2884 u55 55),Z3924⟩,⟨Z1032,Z2076,(R u127 Z3165 127),(R u97 Z4084 97)⟩,⟨Z1235,(R Z2326 u101 101),Z3540,Z1235⟩,⟨Z1428,Z2647,Z3786,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1436,Z2656,Z3800⟩,⟨(R u80 (R u79 Z754 79) 80),(R u80 Z1649 80),(R Z2907 u128 128),Z3931⟩,⟨(R Z1044 u17 17),(R Z2088 u33 33),(R Z3199 u61 61),(R u97 Z4098 97)⟩,⟨Z1247,Z2332,Z3572,Z1247⟩⟩,⟨⟨(R u39 Z316 39),Z1492,Z2710,Z3833⟩,⟨(R u80 (R u79 Z813 79) 80),(R u34 Z1814 34),(R (R (R Z2964 u105 105) u113 113) u123 123),Z3957⟩,⟨Z1141,(R Z2195 u59 59),(R u127 Z3255 127),Z4131⟩,⟨(R u18 Z1305 18),(R (R Z2381 u102 102) u106 106),Z3617,(R u18 Z1305 18)⟩⟩,⟨⟨Z521,Z1512,Z2762,Z3874⟩,⟨Z926,(R u39 Z1971 39),(R (R Z3016 u106 106) u114 114),Z4044⟩,⟨Z1190,Z2233,Z3327,Z4162⟩,⟨Z1381,Z2446,Z3691,Z1381⟩⟩,⟨⟨Z626,Z1539,(R u127 Z2843 127),Z3907⟩,⟨(R u18 Z981 18),Z2026,(R Z3121 u123 123),(R u97 Z4066 97)⟩,⟨Z1216,(R (R Z2275 u100 100) u106 106),Z3493,Z1216⟩,⟨Z1411,Z2598,Z3745,Z1411⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1441,(R Z2671 u50 50),Z3806⟩,⟨(R u79 Z761 79),(R u39 Z1751 39),Z2912,Z3937⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),Z3210,Z4115⟩,⟨Z1262,Z2342,Z3578,Z1262⟩⟩,⟨⟨Z363,(R (R Z1497 u85 85) u95 95),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨(R u80 Z823 80),(R u39 Z1867 39),Z2969,Z4017⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2219 u105 105) u123 123),(R u63 Z3266 63),Z4137⟩,⟨(R u82 Z1323 82),(R u63 Z2388 63),Z3632,(R u82 Z1323 82)⟩⟩,⟨⟨(R Z534 u15 15),Z1516,(R Z2778 u50 50),Z3882⟩,⟨Z937,(R (R u39 Z1984 39) u55 55),Z3087,Z4049⟩,⟨Z1197,Z2241,Z3337,Z4167⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2459 u16 16),Z3710,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z638,Z1545,Z2871,Z3913⟩,⟨(R u82 Z998 82),Z2037,(R u127 Z3152 127),Z4073⟩,⟨Z1223,(R Z2297 u61 61),Z3506,Z1223⟩,⟨Z1418,(R (R Z2620 u55 55) u59 59),Z3760,Z1418⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1455,Z2682,Z3816⟩,⟨(R u80 (R u79 Z805 79) 80),(R u39 Z1765 39),(R (R Z2933 u59 59) u61 61),Z3945⟩,⟨(R u18 Z1094 18),Z2140,Z3222,Z4121⟩,⟨(R (R Z1282 u73 73) u81 81),Z2348,Z3589,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z420 1),Z1502,(R (R (R Z2749 u85 85) u101 101) u113 113),Z3854⟩,⟨(R u82 Z906 82),(R u34 Z1906 34),(R Z2989 u50 50),Z4030⟩,⟨(R (R Z1177 u85 85) u95 95),Z2223,(R u63 Z3270 63),Z4153⟩,⟨Z1341,(R u63 (R u39 Z2399 39) 63),Z3641,Z1341⟩⟩,⟨⟨(R u79 Z557 79),Z1529,Z2788,Z3886⟩,⟨Z950,(R u39 Z2015 39),(R Z3094 u59 59),Z4055⟩,⟨Z1202,Z2255,Z3397,Z1202⟩,⟨Z1399,(R u80 Z2474 80),Z3722,Z1399⟩⟩,⟨⟨Z654,Z1617,(R Z2880 u55 55),Z3917⟩,⟨(R u82 Z1011 82),Z2067,(R u127 Z3162 127),Z4077⟩,⟨Z1232,(R (R Z2323 u101 101) u105 105),Z3536,Z1232⟩,⟨Z1425,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3764,Z1425⟩⟩⟩,⟨⟨⟨Z303,(R (R Z1471 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3828⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1802 34),(R (R (R Z2959 u105 105) u113 113) u123 123),Z3951⟩,⟨(R Z1126 u85 85),Z2179,(R Z3227 u128 128),Z4127⟩,⟨(R u18 Z1293 18),Z2365,Z3602,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z426 1),Z1507,Z2753,Z3861⟩,⟨Z917,(R u34 Z1917 34),Z2995,(R u97 Z4037 97)⟩,⟨Z1182,Z2228,(R u63 Z3274 63),Z4157⟩,⟨(R (R Z1366 u31 31) u59 59),(R u127 Z2420 127),Z3680,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z588 u16 16),Z1534,(R (R Z2805 u102 102) u114 114),Z3901⟩,⟨(R (R Z966 u67 67) u81 81),(R u39 Z2019 39),Z3117,Z4061⟩,⟨Z1212,(R (R Z2270 u100 100) u106 106),Z3447,Z1212⟩,⟨Z1404,Z2499,Z3733,Z1404⟩⟩,⟨⟨(R u80 Z701 80),(R (R Z1631 u16 16) u31 31),Z2897,Z3925⟩,⟨Z1037,Z2077,(R u127 Z3166 127),(R u97 Z4086 97)⟩,⟨Z1236,(R (R Z2328 u101 101) u105 105),Z3542,Z1236⟩,⟨Z1429,Z2652,Z3787,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
