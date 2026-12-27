import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2076577 : Store4 := (node (node (node (node (node (lf 90119) (lf 1414162721943142426) (lf 64329148424243) (lf 704547)) (node (lf 10537312403) (lf 13490512007) (lf 3547567) (lf 737347)) (node (lf 19193389078) (lf 1540279456911376406) (lf 3293511) (lf 19193389078)) (node (lf 11289920813158002606098) (lf 6913024039) (lf 3391869) (lf 11289920813158002606098))) (node (node (lf 4764917767) (lf 68723839311901) (lf 13724936101522781798484) (lf 11677769774)) (node (lf 100615582834823) (lf 6241755211) (lf 3473695) (lf 16912449603)) (node (lf 88859811120682653817520134) (lf 119311240331416) (lf 3490139) (lf 88859811120682653817520134)) (node (lf 1548473) (lf 136905372803273) (lf 10201333784) (lf 1548473))) (node (node (lf 13624254603) (lf 21475369020) (lf 1693419988130267192) (lf 128655075131446)) (node (lf 17044376608779) (lf 1728595) (lf 3162419) (lf 16241279066)) (node (lf 90068884478223274941366282) (lf 68725718605909) (lf 3178857) (lf 90068884478223274941366282)) (node (lf 101167352135830) (lf 129758144512202) (lf 10469687324) (lf 101167352135830))) (node (node (lf 5570224147) (lf 1663171) (lf 139104127525053) (lf 136351925076026)) (node (lf 10478164998020038606868) (lf 6241853525) (lf 3277117) (lf 128658296356966)) (node (lf 97318524510375) (lf 6510321753) (lf 3424627) (lf 97318524510375)) (node (lf 12416639129) (lf 925803) (lf 1597470) (lf 12416639129)))) (node (node (node (lf 9518817198302440800262) (lf 103366643826858) (lf 1666395090623021106) (lf 15704342563)) (node (lf 1237015) (lf 15638012103) (lf 3178773) (lf 827459)) (node (lf 12886220956) (lf 66526426882133) (lf 3162451) (lf 12886220956)) (node (lf 16308953267) (lf 128108608413863) (lf 3383707) (lf 16308953267))) (node (node (lf 13355835527) (lf 139101174472891) (lf 16712114419) (lf 133052584837166)) (node (lf 100065692762246) (lf 14832738507) (lf 3195173) (lf 827478)) (node (lf 127005875298439) (lf 51133398278171) (lf 3342685) (lf 127005875298439)) (node (lf 1098981675520901268) (lf 1925227) (lf 131951596797976) (lf 1098981675520901268))) (node (node (lf 11476885643) (lf 106115557171361) (lf 136904835801273) (lf 138550679928886)) (node (lf 32437673615379) (lf 63228026216531) (lf 3408183) (lf 15435874400)) (node (lf 129205167022219) (lf 53332555767837) (lf 3457387) (lf 129205167022219)) (node (lf 35737953558569) (lf 1941613) (lf 126454307012636) (lf 35737953558569))) (node (node (lf 10403094675) (lf 1459221260487196738) (lf 139104060407996) (lf 12885606464)) (node (lf 121506840682651) (lf 7852433429) (lf 3440961) (lf 138553901154406)) (node (lf 96768768688294) (lf 133606435250403) (lf 3309941) (lf 96768768688294)) (node (lf 136901614297241) (lf 876591) (lf 827422) (lf 136901614297241)))) (node (node (node (lf 1204363) (lf 1548349) (lf 134156727894194) (lf 100067235512366)) (node (lf 30238650327059) (lf 50032947060747) (lf 3522841) (lf 15704342595)) (node (lf 417827) (lf 66526426882073) (lf 3408215) (lf 417827)) (node (lf 102816619585683) (lf 1044962122311188646) (lf 95667712540696) (lf 102816619585683))) (node (node (lf 891803995751956615) (lf 12953559197) (lf 139104933028053) (lf 105565330604086)) (node (lf 88520954929301) (lf 15906480269) (lf 3326245) (lf 16241279062)) (node (lf 3825541159) (lf 1558296054712647706) (lf 3440993) (lf 3825541159)) (node (lf 31339772698647) (lf 7181459531) (lf 10469228572) (lf 31339772698647))) (node (node (lf 11745222795) (lf 106115489988768) (lf 136904768684216) (lf 12482953274)) (node (lf 50031738740763) (lf 102158438020455122562727954) (lf 3211577) (lf 16643981408)) (node (lf 128655344099466) (lf 105181121517887267174711324) (lf 3162479) (lf 128655344099466)) (node (lf 66524279136297) (lf 110016382146554406048989228) (lf 136349911810076) (lf 66524279136297))) (node (node (lf 14161207443) (lf 1679561) (lf 3227907) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 14295916693) (lf 3178821) (lf 138554169589866)) (node (lf 132504104607919) (lf 827491) (lf 3408249) (lf 132504104607919)) (node (lf 136902151184537) (lf 925805) (lf 16241279006) (lf 136902151184537)))) (node (node (node (lf 1105927) (lf 68723570860077) (lf 2007157) (lf 13087653934)) (node (lf 47830836371463) (lf 15772246155) (lf 3522845) (lf 16241279043)) (node (lf 30239724216359) (lf 12691900403601495457816) (lf 3293529) (lf 30239724216359)) (node (lf 1515699) (lf 13282160193960349040680) (lf 10201096216) (lf 1515699))) (node (node (lf 1138699) (lf 1581121) (lf 1135043461982863572) (lf 12214550582)) (node (lf 7969822190145161576596) (lf 13557612686) (lf 3440943) (lf 827482)) (node (lf 1400875) (lf 53332555817045) (lf 3162467) (lf 1400875)) (node (lf 1396146124410372118) (lf 130307900334283) (lf 102265050841116) (lf 1396146124410372118))) (node (node (lf 1812111379) (lf 614467) (lf 1711436585663037500) (lf 126456320278586)) (node (lf 85772310036618) (lf 5973385299) (lf 3440955) (lf 16107044965)) (node (lf 7315365933) (lf 138553297895628) (lf 3309935) (lf 7315365933)) (node (lf 66524816023577) (lf 139104396091597) (lf 12214255646) (lf 66524816023577))) (node (node (lf 1220629) (lf 1630279) (lf 3350935) (lf 136352327729216)) (node (lf 157232243359766) (lf 16443482325) (lf 3293509) (lf 136355683172466)) (node (lf 1466419) (lf 1892455) (lf 3539321) (lf 1466419)) (node (lf 33539064422427) (lf 132506990739632) (lf 12214255651) (lf 33539064422427))))) (node (node (node (node (lf 548871) (lf 103916399648939) (lf 1666395641519816786) (lf 737315)) (node (lf 10537345173) (lf 15503777927) (lf 3383707) (lf 1597530)) (node (lf 157232243359766) (lf 1540278906820018198) (lf 3342663) (lf 157232243359766)) (node (lf 11289920815357025861650) (lf 6912794663) (lf 3416479) (lf 11289920815357025861650))) (node (node (lf 4765048839) (lf 11658900734477227884572) (lf 13724936103172250566740) (lf 126455514972206)) (node (lf 83573018345606) (lf 7315497035) (lf 3490079) (lf 16913031292)) (node (lf 100617059360903) (lf 136354006204568) (lf 3539291) (lf 100617059360903)) (node (lf 2007225) (lf 131957033582792) (lf 10201374744) (lf 2007225))) (node (node (lf 10403045515) (lf 21475369016) (lf 1693419988130136120) (lf 131953610063926)) (node (lf 32437673631771) (lf 50033618231379) (lf 3277107) (lf 16643981402)) (node (lf 102816082649227) (lf 68725718605901) (lf 3211625) (lf 102816082649227)) (node (lf 101167352037526) (lf 129758144512170) (lf 10469720092) (lf 101167352037526))) (node (node (lf 5570256915) (lf 1728707) (lf 139104597410012) (lf 138550948364346)) (node (lf 1279072875734867994) (lf 7852466261) (lf 3350935) (lf 131956831289446)) (node (lf 97318524510351) (lf 193520556802136) (lf 3506547) (lf 97318524510351)) (node (lf 16711622839) (lf 925799) (lf 704542) (lf 16711622839)))) (node (node (node (lf 1138823) (lf 103366643826842) (lf 134706483716307) (lf 16107044899)) (node (lf 30238650343447) (lf 15638143177) (lf 3277077) (lf 1597541)) (node (lf 12886220952) (lf 48934106603545) (lf 3277139) (lf 12886220952)) (node (lf 12550824083) (lf 127008828350631) (lf 85772107743256) (lf 12550824083))) (node (node (lf 11208417415) (lf 12685107357) (lf 139104664576213) (lf 136351119769646)) (node (lf 1253401) (lf 15906480331) (lf 3227941) (lf 15435874390)) (node (lf 100067236438150) (lf 51133398212635) (lf 3318163) (lf 100067236438150)) (node (lf 1499191) (lf 7315742795) (lf 133051108442136) (lf 1499191))) (node (node (lf 13624369291) (lf 106115557105825) (lf 136905574121688) (lf 105565599039546)) (node (lf 50029859659795) (lf 50033618214931) (lf 3424567) (lf 15704342624)) (node (lf 102266259726474) (lf 68725987057741) (lf 3244397) (lf 102266259726474)) (node (lf 35737953558553) (lf 68727060930637) (lf 128653330300956) (lf 35737953558553))) (node (node (lf 14161191059) (lf 1646787) (lf 1139544861982818492) (lf 12885639232)) (node (lf 121506572230805) (lf 14564368595) (lf 3506497) (lf 131957099724906)) (node (lf 96768768688270) (lf 128658297348290) (lf 3342709) (lf 96768768688270)) (node (lf 12953526425) (lf 843823) (lf 15435874334) (lf 12953526425)))) (node (node (node (lf 1597579) (lf 35738222026797) (lf 134156727763122) (lf 102266258800686)) (node (lf 47830836371475) (lf 58829979607051) (lf 3244315) (lf 15705071722)) (node (lf 811043) (lf 66526963769429) (lf 3424599) (lf 811043)) (node (lf 133603213631667) (lf 127558852591782) (lf 100065759117336) (lf 133603213631667))) (node (node (lf 204807) (lf 16980123837) (lf 16980582645) (lf 12214362166)) (node (lf 119307817394327) (lf 1663175) (lf 3162407) (lf 16643981398)) (node (lf 7046766631) (lf 1558296054712582170) (lf 3490145) (lf 7046766631)) (node (lf 1396146674501828646) (lf 7181459499) (lf 10469269532) (lf 1396146674501828646))) (node (node (lf 11745222791) (lf 106115221553312) (lf 2072701) (lf 12482986042)) (node (lf 85231410240267290920763402) (lf 133604958691475) (lf 3277113) (lf 16912449632)) (node (lf 1053944579064422538) (lf 105181121531399715324264476) (lf 3211631) (lf 1053944579064422538)) (node (lf 66524279136281) (lf 139104396091627) (lf 138548935098396) (lf 66524279136281))) (node (node (lf 12013756563) (lf 1745097) (lf 3260675) (lf 128655746220096)) (node (lf 8117414157133615939732) (lf 14832836821) (lf 3195205) (lf 133057014022256)) (node (lf 12886352046) (lf 860261) (lf 3424633) (lf 12886352046)) (node (lf 1531963) (lf 925801) (lf 16643981342) (lf 1531963)))) (node (node (node (lf 319495) (lf 68723570860061) (lf 68727597867123) (lf 11677646894)) (node (lf 47832447049751) (lf 1053954476615417994) (lf 3359007) (lf 16241942642)) (node (lf 30239724199943) (lf 136903762026649) (lf 3359067) (lf 30239724199943)) (node (lf 1548467) (lf 136905372803303) (lf 13087473688) (lf 1548467))) (node (node (lf 5033385995) (lf 175926223011896) (lf 2039929) (lf 12214599734)) (node (lf 972878684850667668) (lf 7584096333) (lf 3457327) (lf 15435874394)) (node (lf 32438747504683) (lf 53332555817037) (lf 3195235) (lf 32438747504683)) (node (lf 101717107957911) (lf 130307900334251) (lf 105563585773596) (lf 101717107957911))) (node (node (lf 3422724115) (lf 680003) (lf 1711436585662906428) (lf 128655343566906)) (node (lf 102264984453258) (lf 6241820755) (lf 3473723) (lf 16241279077)) (node (lf 1433647) (lf 121510263619740) (lf 3482023) (lf 1433647)) (node (lf 66524279021593) (lf 131957302051020) (lf 12482723870) (lf 66524279021593))) (node (node (lf 1243039678521843730) (lf 56630687883271) (lf 3449251) (lf 138551351017536)) (node (lf 157232243359766) (lf 48934106587159) (lf 3342661) (lf 138554706460786)) (node (lf 32439284424723) (lf 7047274567) (lf 3187075) (lf 32439284424723)) (node (lf 1414163272303001642) (lf 16175169712) (lf 12482723875) (lf 1414163272303001642))))) (node (node (node (node (lf 155659) (lf 103916399648923) (lf 1666395641519816754) (lf 786467)) (node (lf 117108525703317) (lf 1035937878814244998) (lf 3178761) (lf 786499)) (node (lf 106113677893785) (lf 1777753) (lf 3162443) (lf 106113677893785)) (node (lf 12550856883) (lf 128108608643271) (lf 3506557) (lf 12550856883))) (node (node (lf 10134610055) (lf 12953559227) (lf 139104933028083) (lf 128654538260526)) (node (lf 100065759912082) (lf 761933) (lf 3522847) (lf 737366)) (node (lf 127005875364007) (lf 136354006106264) (lf 3244381) (lf 127005875364007)) (node (lf 2007229) (lf 136355080093896) (lf 126454038577176) (lf 2007229))) (node (node (lf 11476787339) (lf 175926223011896) (lf 1693419987324829752) (lf 133053121708086)) (node (lf 50029859676187) (lf 63227757764691) (lf 3326259) (lf 16912449626)) (node (lf 129205167055019) (lf 68725718605853) (lf 3309929) (lf 129205167055019)) (node (lf 100617260679318) (lf 129758144315562) (lf 10469769244) (lf 100617260679318))) (node (node (lf 5570453523) (lf 1859779) (lf 139104597409980) (lf 12885450816)) (node (lf 88521223397525) (lf 7852499029) (lf 3375425) (lf 133056342933606)) (node (lf 97318524477583) (lf 1859683) (lf 3539315) (lf 97318524477583)) (node (lf 106115288719513) (lf 925743) (lf 737310) (lf 106115288719513)))) (node (node (node (lf 1204359) (lf 103366643761306) (lf 134706483716275) (lf 16643981347)) (node (lf 47830836387863) (lf 127557845983430) (lf 3375385) (lf 15435874371)) (node (lf 319523) (lf 66526963769431) (lf 3342675) (lf 319523)) (node (lf 16308986035) (lf 127558852821190) (lf 10200793112) (lf 16308986035))) (node (node (lf 13355901063) (lf 16980091067) (lf 16980549875) (lf 138550143057966)) (node (lf 48929945346069) (lf 13758980237) (lf 3260709) (lf 15704342614)) (node (lf 126455515504774) (lf 1558296054712647754) (lf 3375457) (lf 126455515504774)) (node (lf 31339772796967) (lf 7315742763) (lf 136349643374616) (lf 31339772796967))) (node (node (lf 13624500363) (lf 106115490054320) (lf 136905574121656) (lf 12482797626)) (node (lf 32437673615371) (lf 102157552558725185994768402) (lf 3506487) (lf 16107044960)) (node (lf 128655344124075) (lf 53332555702301) (lf 3309933) (lf 128655344124075)) (node (lf 66524816023607) (lf 68727060930605) (lf 131951865233436) (lf 66524816023607))) (node (node (lf 10403111059) (lf 1679555) (lf 3162371) (lf 12885688384)) (node (lf 121506840682645) (lf 14832804051) (lf 3522881) (lf 133056611369066)) (node (lf 96768768655502) (lf 133056343859394) (lf 3252619) (lf 96768768655502)) (node (lf 16711688377) (lf 1648379043383132206) (lf 15704342558) (lf 16711688377)))) (node (node (node (lf 1597587) (lf 35738222026781) (lf 1099011914909499570) (lf 105564793733166)) (node (lf 47832446984211) (lf 12175328511995280900106) (lf 3391773) (lf 16107044931)) (node (lf 1315106069726691362) (lf 53332287332377) (lf 3490135) (lf 1315106069726691362)) (node (lf 133602945163411) (lf 127008761233574) (lf 102264782405656) (lf 133602945163411))) (node (node (lf 335897) (lf 139101174472861) (lf 16712114389) (lf 13087719478)) (node (lf 119309428072601) (lf 1663119) (lf 3309863) (lf 16912449622)) (node (lf 7046897705) (lf 1558295504352788506) (lf 3514795) (lf 7046897705)) (node (lf 1396146674501828630) (lf 7181262891) (lf 95667980976156) (lf 1396146674501828630))) (node (node (lf 95667109314694) (lf 1597507) (lf 68727329235005) (lf 12483035194)) (node (lf 102814874558611) (lf 116562394103954) (lf 3359035) (lf 15435874405)) (node (lf 4094009387) (lf 139103053717661) (lf 3244399) (lf 4094009387)) (node (lf 35737953443865) (lf 132507057873101) (lf 286750) (lf 35737953443865))) (node (node (lf 14161240211) (lf 1745101) (lf 3293443) (lf 131954281152576)) (node (lf 8117414155484147122316) (lf 16443449557) (lf 3227973) (lf 136355548954736)) (node (lf 16107577518) (lf 893029) (lf 3449251) (lf 16107577518)) (node (lf 33539064487979) (lf 132507057856689) (lf 16912449566) (lf 33539064487979)))) (node (node (node (lf 581639) (lf 35738221912093) (lf 68727329415253) (lf 11677679662)) (node (lf 47832446984199) (lf 1679437) (lf 3408159) (lf 16643981379)) (node (lf 56628540203047) (lf 136903761928345) (lf 3391835) (lf 56628540203047)) (node (lf 1466517) (lf 132506789404873) (lf 10201251864) (lf 1466517))) (node (node (lf 5033517067) (lf 175926223011896) (lf 66528305946681) (lf 12214640694)) (node (lf 972878685320454292) (lf 794701) (lf 3506479) (lf 15704342618)) (node (lf 32438747488267) (lf 68725987057755) (lf 3309923) (lf 32438747488267)) (node (lf 100617327796375) (lf 130307900137643) (lf 10469531676) (lf 100617327796375))) (node (node (lf 1812127763) (lf 811075) (lf 1711436585126035516) (lf 131953878499386)) (node (lf 1286173) (lf 7852433491) (lf 3506491) (lf 16643981413)) (node (lf 3154468903) (lf 138553297895580) (lf 3359091) (lf 3154468903)) (node (lf 11511308769138242289688) (lf 138554371817676) (lf 12885426206) (lf 11511308769138242289688))) (node (node (lf 86321931657363) (lf 1468229558381068294) (lf 3482023) (lf 704579)) (node (lf 157232243359766) (lf 1540279456911474758) (lf 3162439) (lf 138555109113976)) (node (lf 63225878470707) (lf 7047274535) (lf 3219847) (lf 63225878470707)) (node (lf 1414163272303001626) (lf 16175136944) (lf 12885426211) (lf 1414163272303001626))))) (node (node (node (node (lf 548875) (lf 102816351084699) (lf 1666395641519685682) (lf 15435874339)) (node (lf 14295441557) (lf 14564270279) (lf 3293449) (lf 1597536)) (node (lf 10805805208) (lf 53332287348821) (lf 3342667) (lf 10805805208)) (node (lf 12282388627) (lf 128108608643239) (lf 3539325) (lf 12282388627))) (node (node (lf 11208351879) (lf 106115557187741) (lf 136905641320661) (lf 131953073193006)) (node (lf 100065759912070) (lf 893005) (lf 3178789) (lf 786518)) (node (lf 127005338427527) (lf 51133398278219) (lf 3277149) (lf 127005338427527)) (node (lf 2007189) (lf 136355549880520) (lf 128653061865496) (lf 2007189))) (node (node (lf 13624270987) (lf 106115557171377) (lf 136905641238745) (lf 136351656640566)) (node (lf 50031738724379) (lf 63228026200147) (lf 3359031) (lf 827488)) (node (lf 129204361715851) (lf 68725987057749) (lf 3342697) (lf 129204361715851)) (node (lf 1515577) (lf 129207784521898) (lf 10469810204) (lf 1515577))) (node (node (lf 10134659219) (lf 630851) (lf 139104597278908) (lf 13087801408)) (node (lf 103914654638235) (lf 6241820693) (lf 3408193) (lf 136354877866086)) (node (lf 96218744414351) (lf 106993846205060452603936802) (lf 3277173) (lf 96218744414351)) (node (lf 136902151184567) (lf 876647) (lf 786462) (lf 136902151184567)))) (node (node (node (lf 1597575) (lf 102816283967642) (lf 134156727894226) (lf 16912449571)) (node (lf 47832447000599) (lf 1663051) (lf 3424537) (lf 15436636262)) (node (lf 352291) (lf 53332287348761) (lf 3359063) (lf 352291)) (node (lf 16308920467) (lf 127558852821158) (lf 10200834072) (lf 16308920467))) (node (node (lf 13356032135) (lf 139100906021021) (lf 16443662549) (lf 102266795671606)) (node (lf 10330573028832560988180) (lf 15906611405) (lf 3309861) (lf 16107044950)) (node (lf 126456052375686) (lf 12765561280206010400794) (lf 3408225) (lf 126456052375686)) (node (lf 31339772796951) (lf 59930565173323) (lf 138548666662936) (lf 31339772796951))) (node (node (lf 13691363466) (lf 106115490054304) (lf 136905573990584) (lf 13087752250)) (node (lf 50029859659787) (lf 102158438002440724053245970) (lf 3522871) (lf 16241279072)) (node (lf 128654538793098) (lf 68725987057693) (lf 3342701) (lf 128654538793098)) (node (lf 31339772715033) (lf 68726792233005) (lf 133051376877596) (lf 31339772715033))) (node (node (lf 12013723795) (lf 1745091) (lf 3187075) (lf 12885729344)) (node (lf 121508719763613) (lf 16443416787) (lf 3547567) (lf 136355146301546)) (node (lf 96218677297294) (lf 133056612294850) (lf 3375481) (lf 96218677297294)) (node (lf 16711622809) (lf 1974385) (lf 16107044894) (lf 16711622809)))) (node (node (node (lf 106662426919046) (lf 68723839311931) (lf 133605831098546) (lf 11677491246)) (node (lf 30238650327047) (lf 15772262603) (lf 3490077) (lf 16107724912)) (node (lf 1368103) (lf 66526963769369) (lf 3539287) (lf 1368103)) (node (lf 133603213598867) (lf 1908841) (lf 105563317338136) (lf 133603213598867))) (node (node (lf 145138219417606) (lf 16980091037) (lf 16980549845) (lf 12214517814)) (node (lf 828750302635278484) (lf 1630351) (lf 3326251) (lf 786522)) (node (lf 860201) (lf 1810525) (lf 3539297) (lf 860201)) (node (lf 1396146674501730326) (lf 13355929156955920744490) (lf 100066027552796) (lf 1396146674501730326))) (node (node (lf 1204243) (lf 581699) (lf 1711436585663037532) (lf 12483076154)) (node (lf 102814874558603) (lf 133055068520594) (lf 3391803) (lf 15704342629)) (node (lf 7315234859) (lf 139103053652125) (lf 3285391) (lf 7315234859)) (node (lf 66524816023593) (lf 139104127639757) (lf 11677319198) (lf 66524816023593))) (node (node (lf 14161436819) (lf 116561924391106) (lf 3326211) (lf 133053792796736)) (node (lf 8117414157133615890572) (lf 14564368533) (lf 3260741) (lf 138554572243056)) (node (lf 16107700401) (lf 958565) (lf 3506553) (lf 16107700401)) (node (lf 33539064487963) (lf 16175169768) (lf 11677319203) (lf 33539064487963)))) (node (node (node (lf 2617434119) (lf 68723839311917) (lf 13724918087124272316500) (lf 11677728814)) (node (lf 100615582834835) (lf 630859) (lf 3440927) (lf 16644595832)) (node (lf 88859811084653856798556166) (lf 136354006204616) (lf 3440987) (lf 88859811084653856798556166)) (node (lf 2007219) (lf 136904835915977) (lf 10201284632) (lf 2007219))) (node (node (lf 10403029131) (lf 175926223011896) (lf 1693419988130267224) (lf 126456051843126)) (node (lf 1269787) (lf 925793) (lf 3522863) (lf 16107044954)) (node (lf 58827831894059) (lf 53332555816989) (lf 3342691) (lf 58827831894059)) (node (lf 101167352135846) (lf 129207851638955) (lf 13087506460) (lf 101167352135846))) (node (node (lf 3422740499) (lf 1630403) (lf 139104664527069) (lf 133053390143546)) (node (lf 51131384569883) (lf 5704933397) (lf 3522875) (lf 16912449637)) (node (lf 166029410254886) (lf 138553297830044) (lf 3391859) (lf 166029410254886)) (node (lf 12953526455) (lf 138554573168844) (lf 548894) (lf 12953526455))) (node (node (lf 10268876947) (lf 15503794375) (lf 3514795) (lf 1597526)) (node (lf 19193389082) (lf 1540279456911474710) (lf 3211591) (lf 19193389082)) (node (lf 11289668611578869858322) (lf 6913024071) (lf 3375485) (lf 11289668611578869858322)) (node (lf 1414163272302936090) (lf 1990771) (lf 548899) (lf 1414163272302936090))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfe37183e50c45 0x1bfc1f183eb0c4d 0x1c062c4849a8dff 0x1c1607e870389ca) (w 0x139225cc5750971 0x1c0c12047078b12 0x1c2e06880fc8e13 0x1c3636185f30cc2)) (q (w 0x90c276c48109d9 0x90c23f84ea8e1f 0x2fc10547118946 0x1c562ba85728e27) (w 0x1c66220871789d2 0x34432a471b8486 0x1c7e1b4838c8e3b 0x1c8608087010add))) (q (q (w 0x15cc391c5750a61 0x1c96380852c8ae7 0x16242b747278202 0x1cae2c4852c8e53) (w 0x17ba26ac58909a9 0x1ca4263472d857e 0x98413283c08e53 0x1cc60e381c08e5f)) (q (w 0x1292399c2bf0dd5 0x5140b744a58902 0x1cde0c981c08e6b 0x1ce605081230385) (w 0x82239dc2bf0d7d 0xcfc2e6473d8326 0x26c385473f8d7e 0x8fc10a85c28e83)))) (q (q (q (w 0x175c0a285da8e87 0x1d1e15f865c8e8b 0x7023a4c09f0381 0xafc33a474b8112) (w 0xf841f386e28e9b 0x1d3e06880fe8dc7 0x13023a8c197002d 0x7340d944c18af6)) (q (w 0xa241c483a48ea7 0x1d5e10b823c8eab 0x402389c2110e25 0x135427247598116) (w 0x1d7611f81fb0eb7 0xfda3afc49f0201 0x4941c7476187a6 0x18c4338839b0ec7))) (q (q (w 0x1d9633c86750c2a 0x4023b3c3d30781 0x1dae12087698e06 0x5a3b6c22f0415) (w 0x120c2bf476f8cfe 0x1dce29a85328ee3 0x11ec265477589d6 0x16042c184e688f7)) (q (w 0x146a3bcc2410eef 0x1dee296851b8b12 0x135a3bec47f09b9 0x1dfe24e84d78b06) (w 0x5a3bec77d0a41 0x35406b87818d06 0x146c2bf47838ca6 0x1e1e35180168f0b))))) (q (q (q (q (w 0x5a3c4c667002d 0x193c00b478b8d0e 0x9a423c84fa8f1b 0x11f425d478f8962) (w 0x12ee2c484c688fb 0x13923c8c7170885 0x7f23c9c1b70976 0x11fc266479582f2)) (q (w 0x1e6625181b70f2f 0x127c3cdc5750a25 0x143a3cfc3010f3b 0x1e8e2b787a18b12) (w 0x2a23d2c47b093d 0x18d400b47a780da 0x12fe24084be8f53 0x19a431b81cd0d65))) (q (q (w 0x1eb609281c48f57 0x18ec31b830d0c8d 0x1ec63d0852c8f5f 0x128a3d9c5830b01) (w 0x1c1c287447f88fe 0x19b40e686d08e0f 0x15f425447b58c76 0x3ea254c11509a2)) (q (w 0x13c413444d18f3e 0xf941f583988f6f 0x45423c84b08f73 0x50c028816e88f3) (w 0x1eee021816e8963 0x113a3dec50f0601 0x12410447bf884a 0x9023e1c20b0f83)))) (q (q (q (w 0x50c3c547c58eea 0x5141e247c78c3e 0x1f2e0b8824c8f93 0xf0a3e6c4d70991) (w 0x160c28e47cf86d2 0xcc43e9c5110fa3 0x1f5e1b484168fab 0x1f66374839b0ded)) (q (w 0x1f6e31681710ded 0x1f76357839b0d55 0x1f7e26585750ebd 0xa1225cc4b90995) (w 0x66c0df44cb84be 0x1f8e3cf81008fc3 0x1f9634783e30d2d 0x17b23f0c1250fc1))) (q (q (w 0xe4a3f3c5ef07c2 0x4940b747e9824a 0x1fb616486ba8fd7 0x8542e947ef8dca) (w 0x8542e447f1842e 0x85432f47f38cb2 0x50c0b747f58b9e 0x176c25880168fef)) (q (w 0x9941ca44b18bc2 0x1c4408047f984be 0x50c3dd820c8ff7 0x1ff630c80168f77) (w 0x1ffe2e280c50d6d 0x2006028814302d5 0x200e1f383e30dd5 0x702402c1850411)))))) (q (q (q (q (q (w 0xff2403c09f0322 0xfa431348098516 0xf84312480b8dd6 0x18aa405c80b07ca) (w 0x1b2a406c61b061a 0x204630f880f87d2 0x171436983450d6d 0xa361ce828c9027)) (q (w 0x90a40ac20b0ca9 0x2066241881789ca 0x13642b0c5750ac1 0x20762c4855c9037) (w 0x207e22d8777047d 0x1572410c5830991 0xafc35747718ee2 0x6640d0820a9047))) (q (q (w 0x209e3d98570904b 0x11b225cc4b90365 0x2425388298af6 0xe5c220482b822a) (w 0x20be18b8442905b 0x82a418c41b0be5 0x160c2af48338422 0x120c2ae84048abf)) (q (w 0xfda241c4e502f2 0x11fc07c455d8792 0x20d6272824081f3 0x22418c8310be9) (w 0x208a236c46f08da 0x5c41fe446f82e2 0x6dc3948444906f 0x20ee10b82409073)))) (q (q (q (w 0x5ba41ec77908b5 0x2064263483f82a2 0x72c0e685ac9033 0x1d6e3ad81fe9083) (w 0x210e30881cd0c29 0x211636687cb0c3d 0x116a240c48109bd 0x74c41744df8836)) (q (w 0x211e26a857e905f 0x11e0228047078d 0x1112424c1cd0485 0xf4c1e1484b8ae6) (w 0x10641088466909b 0x21461e98462909f 0x1772429c2bf0b51 0x73434f4855839a))) (q (q (w 0x67c23348578cce 0xcdc20c846690b3 0x1f363e681fa90b7 0x7f22a4c55b0a91) (w 0xe741fb455b82fa 0x217e15f86f290bb 0x13c4284c57b0a11 0x218e20c844290c3)) (q (w 0x1112282c57b0a09 0x8a42334865872e 0x21a608b81b690cf 0xe32435c1d30cf1) (w 0x86c2dd486d84fe 0x21c61d283f690df 0x1142410c8210a39 0x110a439c44b0346))))) (q (q (q (q (w 0x21de20d88758622 0x5ba43cc3a30895 0x166c00b487b828e 0x94c0d0825090fb) (w 0x13c2440c17510ff 0x20a613480091052 0x118a3c7c78f0229 0x12040fe488385ea)) (q (w 0x1a9406385c0910b 0x1f163e28362910f 0xd761ae827506bd 0x7021afc1930389) (w 0x64c10588898342 0x223617c840e9117 0xd8a447c4670c59 0x224e07e88918e4a))) (q (q (w 0x105a44ac08d01f9 0x61c0e048978326 0x226e2c1849c9133 0x6d244ec77f03fd) (w 0x88411f489f8fbe 0x1e463c8823e9143 0x93a451c39b07f9 0x226c28e48a5820a)) (q (w 0x344199870b1137 0xb2c1618828914f 0x22ae0ec82429153 0x22b60cf81a50411) (w 0x1e7a457c0c301f9 0x1e7e44a808d061e 0xd8a458c33d0665 0x22ce198877b8ef6)))) (q (q (q (w 0x148420185350ac5 0x11dc2718506916b 0x184a45bc009052a 0x64c20848b98326) (w 0x22f614c83c69177 0xda445fc42f081d 0x1e5e3cb85149183 0x6d2461c20b0c25)) (q (w 0x1e940da48c582f2 0x231e1e9862c8f4b 0xd8a464c199089d 0x6e2289c5130e46) (w 0x14cc29a84cd0706 0x1e7408045338136 0xae2465c2ff0e47 0x26c2684285850a))) (q (q (w 0x13ee27d8268919b 0xd8c19e88c70dfd 0x1c2c24d85890a5a 0x187c04d880d0937) (w 0x231e30d861d0bae 0x16042c1852f06c5 0x233e19e84570b03 0x126e2eb849b0c25)) (q (w 0x18b4468c22f0b69 0x1ef2469c33d067e 0x14ce29685330b12 0x1ef619e88d3111d) (w 0x64c308853306c6 0x18742eb808d0936 0x187c2c8862302f2 0x2324182831b05e6))))))) (q (q (q (q (q (q (w 0x223e21384130c36 0x18b246ac1c70f21 0x10ae20c842b119e 0x10ac46bc1890825) (w 0x1ef246cc61d0792 0x14cc1b147bd866e 0x89c45245338136 0x5e43de853291b7)) (q (w 0x231c309842b0826 0x187c40688d90c22 0xf2430d861d0bae 0xcdc1b1442b8c46) (w 0x231e11a88a48f7b 0x10ae460888f0855 0x131a447c70b0c25 0x131e0da83630e56))) (q (q (w 0x1ddc22e472b8116 0x184442184c69183 0x14d42518100898f 0x145629a85148947) (w 0x210e29b84ed1141 0x113a267c4ef099d 0x34444248d983d2 0x237e10d81fc91bb)) (q (w 0xd8a470c4cf0371 0xac09648e3860a 0x1bfa472c1bf0382 0x1864215827707aa) (w 0x103c0cf84168857 0x10ac474c36911cf 0x189c15f861e8857 0x23b604d80fc91d7)))) (q (q (q (w 0x9a429c857b09e1 0x23be445861089e3 0x108427c852b0ad1 0x1e6c17f48f184d2) (w 0x126a47ac53111e7 0xeec187808d0412 0x6840f784110b22 0xbbc175844f1192)) (q (w 0xf5413b861b0c3a 0x175c21586190dfe 0x26c477449b8c3e 0x162428782ff0112) (w 0x2fc068852d0c26 0x126c40688b306c6 0xb042eb861f067a 0x186c1e9862d0c3a))) (q (q (w 0x70224dc42b0dfe 0x62420848ef80e2 0x13d413448f78852 0x23e63bd832c89eb) (w 0xe3247dc2830729 0x69410548fd874e 0x24061cd844a91ff 0xbf417f80210011)) (q (w 0x16242b6850f08e2 0x14b406780cb0aaa 0x20341b188b307da 0x24042eb861f067a) (w 0xbac177861d0c36 0xf4c1ea862d04ee 0x17dc30b88eb07de 0x10ac16083a90c32))))) (q (q (q (q (w 0x118a215c49b06f2 0x10a446b449b884a 0x155606883328a1f 0x185227cc4f904d1) (w 0x66c23245898482 0x232246bc4250826 0x18440bc8533060a 0x175c214850f0826)) (q (w 0x18b419e86230c36 0x1cda46bc42b11ae 0x235c30f490383d2 0x314468861291af) (w 0x235c43848d181a2 0x9a246bc6ff0856 0x235c30e486190c2 0x24161cb83f691af))) (q (q (w 0x6d2290c5350a41 0x210c1b149078136 0x2426108824c9087 0x9da485c2270415) (w 0xe5c21f490d852e 0x235e47488d6921f 0x3fa488c39b07ed 0xcc428e8583093a)) (q (w 0x244e06280fe8a3b 0x24560e0802b037d 0xdb248bc1e7089d 0x98c16a436d84ca) (w 0xb5e13182d685ab 0x50214dc2610535 0xdcc1cc410f821e 0xe661bb84208283)))) (q (q (q (w 0x108a14ac2590529 0xddc20f442186ee 0x60e0888182883f 0x5fa0c0c1110301) (w 0xdd41e841118222 0xb4612d82d082ff 0xb3a166c25b0599 0x43409042cf84b6)) (q (w 0x47e086811e8243 0xd9a13ec25704f9 0xdcc3dc41138226 0xa3613f828c86cf) (w 0x22da123c2470fc1 0x96c45443d184b2 0x11d623a80088847 0x2223bc4770011))) (q (q (w 0x11cc004447188e2 0x11ce25381148013 0x452253c4ab0229 0x12bc08a44ab895a) (w 0x12b62798268822b 0xfb2134c4f704d1 0x15641f644af8aa6 0xfb62a883ec89e7)) (q (w 0x123a24ac5830929 0x14d424b448f8aea 0x12462778490892f 0x14e224cc4ef0931) (w 0x15ec27e44ef8af6 0x12ce2bd84b289ef 0x14ea1f6c57b07d9 0x15f425644fd8afa)))))) (q (q (q (q (q (w 0x11c62b68470895b 0x13d2253c56d094d 0x155c00444f58ada 0x12ae2ab84aa8013) (w 0x121a134c55704d1 0x14ac28044878a56 0x146629585188a03 0x13e223ac52b08e9)) (q (w 0x138c25b44f98a56 0x131627184c4896f 0x44a23bc4e308ed 0xdaa089c37104ba) (w 0x99400b436b84ca 0x14ae12a801689c7 0x5a29ac68b002d 0x1a3c00b45398bc2))) (q (q (w 0x154634d80168a77 0x5a2a9c697002d 0x1a7c00b45578b7e 0x15b634980168ab3) (w 0x7f22bac4ed0481 0x31c46f457b89ae 0x160e252870a8afb 0x103c16a80770821)) (q (w 0x1a2e06888948b7f 0x188a3dcc215047d 0x22c44f47e187ce 0x22de024814e9153) (w 0x237e22187a305fd 0x127248cc08d0201 0x1c54222457b8af6 0x247606288ec9237)))) (q (q (q (w 0x223248fc5b50bae 0xbbc20b488d85da 0x26c44f49218822 0x24961ee83f69247) (w 0x40404c809308ed 0x24a610f8478924f 0x31c22e87850665 0x1172495c21b068a)) (q (w 0x1c416a47798ef2 0x24be23b853e925b 0x1394498c70101fd 0x111249ac23f1267) (w 0xe5c38bc2430e2e 0x13943ab493787ee 0x24ee16084129273 0x1de2398c1790e61))) (q (q (w 0x1de61cd83f70792 0x23ce24f831111e5 0x242249ec22908d1 0x26c3fd4909838e) (w 0x25061e48456927f 0x93a46fc08f11bd 0x226c1984943838e 0x100c1d78456928b)) (q (w 0xcc21d7c7b3065a 0x251e22d857d0802 0x1c1e17f87070485 0x23ca4a4c22f08cd) (w 0x23c17f48f3811a 0x253601380169297 0x237a4a7c1790e95 0x106420148df83a6))))) (q (q (q (q (w 0x254e27c854492a3 0x2556188808d1195 0x110a4abc08d05fd 0x13b42b7823f109e) (w 0x15324acc5170f42 0x44a4adc17f09f2 0xdfc201492f925e 0x110a4afc2fd12bb)) (q (w 0x22aa4b0c1b50802 0x2596380896389ca 0x1e3a4b3c0c301fd 0x94a1e5c3cd0796) (w 0x140c13e43cd82ea 0xf6c231450388ee 0x25ae05f88ec92d3 0x251a4b6c419089d))) (q (q (w 0xcc24a3c345018e 0x11a24b7c0c5068a 0x22d41964971834a 0x25ce4b88462916b) (w 0x21c24bac2a90781 0x1f1430a497786d2 0xf6423282110466 0x218643082ce92f3)) (q (w 0x234e19b88d308d1 0x9da4bdc1350281 0x11a44bec35506ae 0x186406288d10b6a) (w 0x2606160832c92ff 0xb041e0828f0659 0x220a4c1c8d706d2 0x1dcc1b1488385e6)))) (q (q (q (w 0x116c0ac817e930b 0x152c0bf498788ae 0x115c1cb855c8a97 0x67c105455d887e) (w 0x262e27881129313 0x10124c6c2c10661 0x90c30a498f8226 0x264e1b483c09323)) (q (w 0x16221ccc399087d 0x10422c4c211046a 0x1841684995885a 0x1e3a030c2fd0602) (w 0x25ec22142d1843e 0x6bc088497b887e 0x13d42928350835f 0x266610f8240932f))) (q (q (w 0x116a4cdc51305f9 0x1dd41b1499d8b02 0x15344c3499f847e 0x224080454d89f2) (w 0x10ac13883de930f 0xa241c749a19326 0x8a41064289872a 0x269639383629347)) (q (w 0xd8a4d3c09b0201 0x8543e248f591ea 0x26ae1a783629353 0x8324d6c1c710c9) (w 0x1d824d7c20f0336 0x74c0da49b18516 0x26ce0bc81930c22 0x5244dac0d70419)))))))) (q (q (q (q (q (q (q (w 0x26e613c838c936f 0x2684474828f1301 0x25064a083f69303 0xf024ddc21108b5) (w 0xe7449249bd87be 0x1c542ae49bf84e2 0x44c201455d8f66 0x25ce1ec89729383)) (q (w 0x1cda4e1c193037d 0xf4c49b4737838e 0x271e20c844c938b 0x4aa4e4c3d31221) (w 0xf6423149cb805e 0xe3c4e5838c939b 0x7140cc81c29397 0x2746182844e939f))) (q (q (w 0xf024e9c1c70485 0xe8413b49d587aa 0x27661cf838c93af 0x276e18e831b04ed) (w 0x21ca4eec39b10e5 0x7c422849df8742 0x10cc0f1844c93c3 0x2796116846693c7)) (q (w 0x1da411f49e78866 0x27a60c881c48ed3 0x10d44f5c1e3089d 0x27be0c2820a93db) (w 0x44c4a849f18456 0x27ce1b683c092a3 0x27aa4fac2170f89 0x85c3bc49f78852)))) (q (q (q (w 0x119c11b85b493f3 0x14da4fdc337067e 0x22c07e49fd8e1e 0x28064fe836293ff) (w 0x104a501c1930415 0x2502502c429031a 0x112a4a0c33d0afe 0x86c4a34a078852)) (q (w 0x202c1cd8622928f 0x140a504c62507ce 0x8401d805d80ba 0xbfc17e832d0662) (w 0x282e38087588a07 0x14163db85050529 0x100a096c39b0259 0x10c413b4a0d8842))) (q (q (w 0x71c0f889908863 0x283e20c844f1323 0x2542508c3f108ae 0x189c257890109fa) (w 0x44c506495186f2 0x13e42b3853d141b 0x8402e453d84d2 0x17601d82fd05fe)) (q (w 0x185c3108a0f0a99 0x252a507c3a9057a 0x7a44e5494b861e 0xec2824a1388a2) (w 0x3fc0608926942b 0x249e0cf88fe8183 0x2ea48fc8a5123d 0x9f250bc4cb005a))))) (q (q (q (q (w 0x286617f82fd0042 0x2502281c2c90a05 0x1574298490f921e 0x25061b1855d8a5e) (w 0x153622b82a70a99 0xf4c4d88883063d 0x243e2b7890e9437 0x243c3d0881d12bd)) (q (w 0x27024afc2c90836 0x243c257881d09fa 0xb241f7841b12be 0xa3c1bc89f2895f) (w 0x257e14b89d489fb 0x13fa2b9c57306c5 0x9cc1ad49c1895a 0x2876114820893ab))) (q (q (w 0xfcc22b8827087d 0x3fa413c41b07e2 0xa3c4f94a1f817e 0x140c27e832c93e7) (w 0x13f628d87a10592 0x107a215c42b1305 0x22924c1c4f90ad2 0x22e42094a2183e2)) (q (w 0x9fc2154a238e16 0xe4a512c3970e3e 0xe7c46b4a27872e 0x28a6196871f0582) (w 0x28ae22b82e31305 0x9e40e388690725 0x23c2138301089a 0x21a630d85910642)))) (q (q (q (w 0x1d3a4ddc4191375 0x10a44804a2d9122 0x26c44418276945f 0x9d418f4a3187a6) (w 0x6941274a3384e2 0x22e645c8610946b 0xda4436c39d10d9 0x28e644d8102946f)) (q (w 0x14b43d0851b0a05 0x15fc508450386c6 0xcb4291851b09da 0x141401d851c9423) (w 0xc1c2eb86210576 0x203418785911422 0xea41bc8503060a 0x186c16486170bee))) (q (q (w 0x33c2824a3b8c3a 0x187c51d86fe947b 0x202c31386290c5a 0x102426181109477) (w 0x841bf809b0012 0x1e8440e82fd05fe 0x32c06780d10a5a 0xb2445983630a06)) (q (w 0x33c14f83d08013 0x3fc19680990126 0x446380851b0202 0xfbc272857f141d) (w 0xc1c18785910222 0x185c2fb8009060a 0x18a430d82c90752 0x187c2eb861d0c5a)))))) (q (q (q (q (q (w 0x26e417e44c39476 0xf9c50487a10c46 0x189416483630a5a 0x283e1cd8a129373) (w 0x28fe18785910fc2 0x18941b789b9060a 0x18a430f86190986 0x130e51d861b0c3a)) (q (w 0x207419683b10805 0x106c48784af0a36 0x187c261862b101a 0x187431482c90c5a) (w 0x28a2257ca3b0c36 0x1bfc4d0828f0566 0x18741b1852d0a36 0x284416088d68987))) (q (q (w 0x2684509828f073e 0x1bfc313862d06d2 0x130c182830f0b22 0x130e405861d0c36) (w 0x202c37f851b1301 0x130c40683630a5a 0x28dc21544c38c3a 0x104c0c686128857)) (q (w 0x115c04684190e16 0xfdc18e83c90b22 0x129446b83a1140e 0x243e29787b30a6e) (w 0x184c30889030b21 0x344044809b011a 0x243c16088b305fe 0x18b41b1852d0f42)))) (q (q (q (w 0xcc414f8a3c9207 0x257c13b490f865a 0x113c213840b1303 0xb0408884e51322) (w 0x164450383a111ae 0xea44818305061e 0x1842088c5f70c32 0x21a404684271446)) (q (w 0x102e30d85910642 0xf244c889c708ad 0x102a434c62d07ee 0x26fc434832105d6) (w 0x14dc26784a509da 0x14bc3d9852d0f42 0xf9c3118a0906c6 0x12bc26181110c4a))) (q (q (w 0x187c30d85d70c3a 0x18941f38623145e 0x187425784c30222 0x102e30f861b0bae) (w 0x18941f38a2f0c45 0x186c088840b060a 0x12bc261861d0bae 0x1d3c30941118c3e)) (q (w 0x5e429986110326 0xb042ae84190826 0x10ac3118537094a 0x102e1b1852d0a36) (w 0x184c30887370889 0x344044809b06f6 0x102c45982ff05fa 0x146c3d0842b0c46))))) (q (q (q (q (w 0xd8c29887150a5a 0x71c113891e8817 0x184404d81b5098e 0x31430985b50326) (w 0x104a215c17901a2 0x26ca263c20b1376 0x131c2158591011a 0x3fc05f80d10c26)) (q (w 0x14dc26784a50582 0x131e1b1852f0f66 0x184422e81931065 0x34404d83ab0c26) (w 0x22cc17f832d017e 0x1ecc2058625098e 0x14b429787a10a36 0x444315880d06c6))) (q (q (w 0x175c30d861f0986 0x446257861d0c5a 0x14f2205c3e30a05 0x243c28f856107c6) (w 0xea420583070576 0x114c2fb86170c42 0xaee21d86270592 0x202c15d880d0815)) (q (w 0x186c2fb86170c4e 0xd8c27e852c8577 0xcb44a889f28817 0xea4314851b103a) (w 0x257c218844e895f 0xe6c1d0836d1322 0x186425784e50ec2 0x164440683d307de)))) (q (q (q (w 0xf4c2058305061e 0x18a416485f70c2e 0x5e420444318c36 0x184c196820b0762) (w 0x2344068851b103a 0xd8c459852d017e 0x130e27c8568895f 0x12bc1828a3f1019)) (q (w 0xaec218862506de 0x186c30c86290592 0xcb215dc61d0bae 0x103c16088b300ba) (w 0x1e8437f83e306d2 0x1761b1852d0a36 0x189c2fb8617084a 0x1064512843e8863))) (q (q (w 0x17dc30b805d0dfe 0x1c54296851b0c4e 0x10c431583630a62 0x17615d861d0c36) (w 0x1644218c1ef089d 0xc14406830f084a 0x44415d861b00ba 0x235a02ec80b0c3e)) (q (w 0x26c4441819505aa 0x2240f4844f0382 0x225407e86110b22 0x109423288d111da) (w 0x12be1e9861d0c36 0x2144232823706b5 0x1d841cb843f0832 0x131e1e9827104e6))))))) (q (q (q (q (q (q (w 0xcbc14789770781 0x131c46b897f0582 0x146c38a84af0c56 0x14dc2968531094a) (w 0xf4c30e85d706c6 0x44430f82bb00ba 0x1c042728990865f 0x10942578591089e)) (q (w 0xcbc182880d061e 0x44415d85d70c36 0x22e2197c05d0c3e 0x5e4046872b0e16) (w 0x12bc49d82fe895f 0x71c4ed8591011a 0x1e84225844d12f2 0x14dc2968a09094a))) (q (q (w 0x12be212861906c6 0x12bc1828a090895 0x26cc44744af884a 0x80430944c7811a) (w 0xccc30883b50326 0x131c2c8842b11da 0x344461442b82f2 0x218a263c0bf11a2)) (q (w 0xb040e08413038e 0x3f419886110112 0x1c5421584c711da 0x129426784810a36) (w 0xd8c29b852d0a62 0x1894257862b101a 0x187c15d805d065e 0x44430e85d70c36)))) (q (q (q (w 0x44609488fa80bb 0x4a415dc2830725 0x18b419e861c865f 0x52a215c05d0c3e) (w 0x12be1e083c30532 0x158a263c3d311a6 0x106420344fd8a2a 0x159427685888a67)) (q (w 0xd9423484190806 0x23ac26383d310a2 0x17419f85b5066e 0x18a430d82c90c3e) (w 0x9da263c42b0c3a 0x15764fd853d886e 0x15722b4c619073a 0x25cc2b4838d04fe))) (q (q (w 0x17421583371016 0x131c1b7861d0c3e 0x131c31287e10c32 0x157613f89d8898f) (w 0x21c22b4c2150481 0x162613b83d90936 0x10ac263842d13f5 0x17630e861f00ba)) (q (w 0xbf2215c2c905fd 0x106c3c844c78592 0x16d63a8820a8b23 0x2342fbc2c91195) (w 0xcb43e983028c27 0x18763be81fe8c33 0x119a310c433089d 0x10b423346238866))))) (q (q (q (q (w 0x189e21684648c4b 0x18ae13b82af07ed 0xf64231844707ed 0x1cae1a7899c8c5b) (w 0x13a39bc3690821 0x31c19842ad855a 0xac03880168f23 0x203615f863a8fc3)) (q (w 0xcfc324822f0b6d 0xafc3214863867a 0x223e19e89f490d3 0x26a245cc1470789) (w 0x50c10648c3867e 0x210e1a7884291a3 0x1f12469c4130c89 0x190a46bc221069e))) (q (q (w 0x764323480d901a 0x243e0a2820e9207 0xf1a48fc049002d 0x86c22e495186d2) (w 0x2306460883a92ef 0x234e20c841b11a5 0x25e618b81d9133d 0x11da4bfc70901fd)) (q (w 0x20ea4c8c0c9019a 0x9023adc2170eb6 0x33c23a499f8422 0xcf431c44758196) (w 0x66c16a84129343 0x10b414d84670022 0xe4c1b781650572 0x18fc3b08635071a)))) (q (q (q (w 0x20241f483e70c22 0x9cc13887610c82 0x21a4404c2870516 0x268619b89a10c92) (w 0x26c601381650255 0xe4c4d883fd10d1 0x102c31c49b38c7e 0x26cc15c83b90c6e)) (q (w 0x17e4319871f0c8a 0xa2c1c689a1060a 0x18ba205c63f050e 0x14b4106851b0aaa) (w 0xa3c14d83630096 0x5940b084610572 0xfdc2ec86391012 0x9c4182892507fa))) (q (q (w 0x18444d082870516 0x19041f0864307d2 0xa1c14583930816 0x287c106440b8c7e) (w 0x14dc31784a5028a 0x1f141b18211042e 0xff42ec81710c62 0x190430887610c92)) (q (w 0xf8c1f383eb0c86 0xa2c18289a10816 0x26c41c9440b8c76 0x18fc1f0864307fa) (w 0xae2404c64107ce 0xe6c40483f70556 0x18fc1f086431466 0x2492404c64107ce)))))) (q (q (q (q (q (w 0x5bc1c3819b08ce 0x268615a829b009a 0x14c028818f0f51 0x104c20789a10572) (w 0xf8432183e90c22 0x268632083e70c7e 0x250620d833d1281 0x3444d9c33f1165)) (q (w 0x8b411b862f0b6e 0x191c4a0864908ce 0xdbc164838d0736 0xbd417589a10c8a) (w 0x18e4404827705e6 0x18fc2ec863b0c6e 0x19041f083e70c86 0x202620583050c6a))) (q (q (w 0xcf42ec80090c6d 0xc142fc86330c76 0x21424d0c6390c8a 0xe6c223836d12ea) (w 0x1d841e98a311436 0x202431a89a10c92 0xbd4175840e92eb 0x15540c6862e9343)) (q (w 0xcf41b1852d0a36 0xbd417586490826 0xa3c14b82771462 0x18ec20583050c6a) (w 0x28b431749b98bb2 0x104c3248751067a 0x9d417a82eb1462 0xf124ddc3050c6a)))) (q (q (q (w 0x9dc1ea83fb02c6 0xae402880531376 0x18442ec863b1372 0x102c31a863f07d6) (w 0x26e64ba86391012 0x26ee1b489a11301 0x102c31a89751372 0x140a404c80d1012)) (q (w 0x5141064975867a 0x271e1b489a09373 0x5ba4ecc2eb05a9 0x15d428b49f3825e) (w 0x191423384c70422 0xbcc17a89a1124a 0x202413c830504ea 0x22b44fc862e8aeb))) (q (q (w 0x7bc324844d067a 0x9dc18f832107b2 0x18c41e383f70aea 0x5bc0b8838b0712) (w 0x2024205863502d6 0x19222bac63b0c6e 0xf644fac6310eb6 0xe6c45183f702e2)) (q (w 0x102c31a8277063e 0xe144d0864493f7 0xc1432489251282 0xeda503c2751012) (w 0x191419389a106ca 0x1dcc17e84c706c6 0x136c26e85490a2a 0x119c1e4821103fe))))) (q (q (q (q (w 0xc6c3238a071106 0x164c4fd82f305ea 0x190431780d10f3e 0x15d409c81470286) (w 0xa1431c8279060a 0x14431a800b0816 0x18ec2ec88090c6e 0xf1c1c5816e864f)) (q (w 0xf843208147076f 0x18d414283270c86 0x14400588090816 0x28c2193c8090566) (w 0xcdc19e864912e6 0x18cc31a86450a06 0x26ec32083050bf2 0x102c31a86390c76))) (q (q (w 0xfa432083e50c86 0x18441f5863f0c6e 0xd5c2c44327864e 0x230c3ad85b70c92) (w 0x18c431d863901a2 0x1764317813902e2 0xdb43e483c507f6 0x190c308895f07aa)) (q (w 0x18d431f83e307d6 0xfda2a4c29704ea 0x15d64af83d5070a 0xcf420c846b0c91) (w 0xcc42018211066e 0x12043e8855f03fe 0x131c16485170a22 0x18bc31c863b01a2)))) (q (q (q (w 0x1f241b286450272 0x9e41e08993078a 0x5ba2c4c5d90c6e 0x220e1dd838b056e) (w 0x1f5626382c90fa9 0x1f5432284290b7d 0x18ec51980d1067a 0x9d413c83050c72)) (q (w 0x51431788090c6e 0xf5c3248883078e 0x184414b85d90b12 0x15242ba864307ca) (w 0x152640483050816 0x18cc31d833d0011 0x191431c83050bf2 0x26438540098c6e))) (q (q (w 0x7fc150803d07a2 0x18bc06887d5066a 0x129416485f9045e 0x14443e885170902) (w 0xf461088649098e 0x3143ea833f0c75 0x1ea402b83d10b6e 0x190c1f1863f0506)) (q (w 0x243248a3108ce 0x202413c83050c6e 0xbd417983a9064e 0x102c2a482770c72) (w 0x262ec86450c6a 0x191a1e8c33d06c5 0x9340e38449088a 0xe5c1e4845d0422))))))))) (q (q (q (q (q (q (q (q (w 0xc140b883fd07f6 0xa4017816e8893 0x8440a282090ea2 0x18c441d82410c5e) (w 0xcf440486350892 0x14bc3d9853709da 0xc141e885310e2a 0x190c5188649064e)) (q (w 0x18fc1f5861107c6 0x9dc31c8009138e 0x18ec2a486350816 0xabc488831e8013) (w 0x102c31a82f304ee 0xf9c31f83e10c86 0x22aa224c0090c82 0x8dc233454989da))) (q (q (w 0x65c0fe862e8aeb 0x1914194841302f2 0x1dcc26382fd06c6 0x139427584d50f42) (w 0x9e4182863b0482 0x18fc14187a90c6e 0x2024004864107ce 0xbac17a8639064e)) (q (w 0x162631a840b04ee 0xff41c482b702d9 0x119c1ee438982e2 0x102c13b82f50892) (w 0x19123a8c0090c6a 0x19240d48941031e 0x1d4449b846b038e 0xc142c4863b0422)))) (q (q (q (w 0x112431c82830f52 0x102c13b82f505ee 0x18fc1c486310c6a 0x18441f0864307ce) (w 0xc9c004864107d2 0xbd63238a331012 0x10cc22681a10ea1 0x18fc1cd891107b2)) (q (w 0xf8432182f507ce 0x3d217bc0090c82 0x1fc31785b701aa 0xc844fc82110442) (w 0x1ea4205833d0ef2 0xa0c2248639064e 0xac413a86491012 0x18c448882f7124a))) (q (q (w 0x18fc1cd83fd02e2 0xfa430882f507ce 0x2432083e10c86 0x1fe04687e28013) (w 0x115a004c0090c75 0xbac49642f5867a 0xcd43e982fc85ef 0xe260c68208864f)) (q (w 0xc8e19182730649 0x93a192c4c30731 0x102e118839983d6 0x93a224c1970415) (w 0xf7c4c944c38462 0x63421484108b13 0x83403982088ea3 0x20261cd83928fc7))))) (q (q (q (q (w 0x179a07cc0f909b9 0x1012441c5ef057e 0x45c41c48ab82fa 0x24961c68395072e) (w 0x5a3c9c7930485 0x72c3c9494180de 0x25ce38a84408f27 0x20da4ddc143135d)) (q (w 0x4940e149fb8736 0x28260958394940f 0xe4a508c14b078d 0x125c0714a138516) (w 0x288e0fe84dd092f 0x119c23282af06b5 0x28a60be8406944b 0x6ca519c3c90789))) (q (q (w 0x12ec0d94a3782fa 0xa41ca4a3b89ca 0x4e45194029804e 0x28f620986ce9467) (w 0x284a51fc39b071d 0xe841fb4a1384fe 0x268421285be9483 0x290e21284111192)) (q (w 0x29161e182ab078d 0x1daa523c08b0ff5 0x26c17f4a498136 0x29364d085be9497) (w 0x1042527c3e50ce9 0x294652688c99192 0x179a529c2bf0cd9 0x10c4a64a559246)))) (q (q (q (w 0x22ca4a6c16b02d2 0x1f8c4a64a578592 0x2840e2494d841a 0x104252dc12314b3) (w 0x15cc2214a5d8346 0xc614180308ae7 0x82252fc3690729 0x9e41ca4a618342)) (q (w 0x299617682d494c7 0x2982533c2b1009d 0xcfc2e94a618332 0xcfc2dc4a69867a) (w 0xcfc2db4a6b8caa 0xfe61e983f894db 0x1922537c73b0d6d 0xd3c3624a71867a))) (q (q (w 0x10aa534ca690b86 0xafc2d045138a26 0x29d615783da94e7 0x29de2338465028a) (w 0x83253cc1a314c2 0x5141e34a7b82c6 0x24ee20c893a94fb 0x104a409ca691025)) (q (w 0x119a53fc44900ea 0x93a53ac46514ea 0x5b253cc22514f2 0x28ec11e4a81824e) (w 0x94015816c9477 0x70c0df8a839282 0x17ac1f585d6950b 0x17aa543c1290246)))))) (q (q (q (q (q (w 0xfa41f3805d024a 0x113c14583a29513 0x1241054a8b889a 0x2a360cf81a5115a) (w 0x2a3e0b6804502a1 0x93202fc05f035d 0x25c442841af8452 0x8b4232497187a6)) (q (w 0x17aa549c4331523 0xd6c179890107ce 0x22dc4124a958bda 0xe844be8a94952f) (w 0xabc21985e107fa 0x2a5654983d313ce 0x71c0f68a010bb9 0x10cc225844d060a))) (q (q (w 0xfd454cc5e7066e 0x2a564f38a93152a 0x214454dc3e70bd9 0x112e219844a953b) (w 0x139c54fc49501c5 0x16c410a80c7047e 0x119c19b897d0bca 0x71c0d081ed0bba)) (q (w 0x2a861d084330bc2 0x113a551c3d308c9 0x176c219844b1542 0x111c54e4aa1952a) (w 0x177254ec39b0bd6 0xf6423282331186 0xbcc2f285b104ee 0x111c2f38a9d12fa)))) (q (q (q (w 0x2a542ed85e10742 0x2a6454acaa1060a 0x119c0d0844c9533 0x2a5654a8a990866) (w 0x17aa2a4c5490a6d 0xcf42f24a998736 0x1c7a550c363153b 0xc7a552c28b050e)) (q (w 0x14e40c784110852 0x17bc1f285d7028e 0x17844e38277148a 0x111c1c7802f06d2) (w 0x271c13b895f149a 0x111e13f83690bc2 0x29361b482750b7d 0xa645268a430b11))) (q (q (w 0x104448080770a72 0xa0c1b484470852 0x111c214840e888f 0xc2450a444786d2) (w 0x146c17e832d0662 0xd1422b857f0f42 0x1d42f280f50b62 0xb042f185e90bbe)) (q (w 0x1ac2df8419034a 0xf5c2fa88e705aa 0x264c1e482af0562 0xea413a829d052e) (w 0x266a035c5f306d2 0x17d42f3833d061a 0x266e1f285ee87af 0x51c2eb83d707a6))))) (q (q (q (q (w 0x14e414c8993078e 0x178c16082d30bca 0x1ac13b88bf06d2 0xa0c13f84470be6) (w 0x1ae13c83690bc2 0x9da1ebc31111bd 0x22fe1ea8447873a 0x22fc1d382710b11)) (q (w 0x24842148589885a 0x264c50481890822 0x1784005804d028e 0x237e035871f06d2) (w 0x52c03b81270a71 0x10a43a8840f0822 0x14e4093814a942b 0x103c2088077031a))) (q (q (w 0x29342178588949b 0xe542f083bd142a 0x237c035871f06d2 0xcb419e85e68b13) (w 0x10fc18685e6954f 0x178c553851f0e2a 0x239c2fa82c10bca 0x29342f98419085a)) (q (w 0xe5c1b48395142a 0xa3c46f806b0e3e 0x11a22c4c5891326 0xa6429c48df866e) (w 0x17bc1f285d7024e 0xf1c035839507a6 0x28561b485890786 0x293652283df0785)))) (q (q (q (w 0x2a9e50a83690b12 0xc340e9808f1249 0xac05d85e70b1a 0x178c2ec83951412) (w 0x10402580f49553 0x16c455481270a72 0x6742ed85e51256 0x6240c6819b0332)) (q (w 0x17cc44689c71242 0x17d4553839b117e 0x1c7c1ca85e1142a 0xf241e3828f00d6) (w 0x24ae1b485890786 0x178445f818f1241 0x16241e1806b0e3e 0x24aa035c92b06d2))) (q (q (w 0x10b41ef492b831e 0x2914035892b0822 0x1ae1b485890786 0x17ca2c4c04b01b5) (w 0x24ae182830d08a2 0x164a50ac2c90c31 0x1142553c6470622 0xc442d04aa983ce)) (q (w 0xc3c3684aab861a 0x1672556caab0b5a 0x1acc557c6a7062e 0x67c0df4aad955a) (w 0x11663b884589563 0x1dc6365830f0b4d 0x2ace2d5830f0d9d 0x5a255ac7cb0e59))))))) (q (q (q (q (q (q (w 0x299a55bc16d008a 0x3cc07b8469007e 0x2aee03585f09573 0x13f42044abd8bd6) (w 0x82a27ec2c90856 0x1ebc1b14abf8316 0x8340a189409583 0x12dc2834ac38416)) (q (w 0x7c4113824e896f 0x2b160a288ac8a0f 0x6a2563c0830179 0x116c03c81790832) (w 0x135c3d980e103fa 0x13a03cc21b092a 0xfe07980f7007e 0x3de13882750641))) (q (q (w 0x1f821b7c26506dd 0x10415647e184c6 0xab6082840a8083 0x141a205caab155d) (w 0x96c4304507820a 0x260e1bb898290c3 0xf2a282c2590a09 0x3405343cb86ea)) (q (w 0x65c53f40a5814a 0x65e09189ce814f 0x93253fc221103d 0x542555c1df0466) (w 0x5a2557c3bd009a 0x77c1264a8f951e 0xf7613883dc9593 0xe92565c71510c9)))) (q (q (q (w 0xa241d343a587ba 0x9e43f443dd871e 0x22342df47e9872e 0x264c026814a911b) (w 0x69422647cf8f9e 0x11340cf81c0959b 0x2b460c481be959f 0x2b4e35b842b0d4d)) (q (w 0x106c35a4ad58d9e 0x25c433d4ad78d62 0x25bc3c2845a95b3 0x2b6e07481068f0b) (w 0x82a56ec06d0415 0xf4c49e4adf916e 0x2b8e1e983fa95c3 0x1b02572c2c90805))) (q (q (w 0x932573c5cf068a 0x12ac2704ae982c2 0x138620d86468957 0x1f8c106804b01b1) (w 0x2bae046842a8097 0xae2576c1451299 0x1ce429c438b8716 0x6141074aef900e)) (q (w 0x2bce1828aa895e3 0x70257ac02d0385 0x270e0c989c30056 0xac57bc1850381) (w 0x2bee188842a95f3 0xf6a57ec3f508c9 0x41c1274aff878e 0x9c01281c29603))))) (q (q (q (q (w 0xa0614082b89607 0x83a582c12302dd 0x2c1e0c881c100da 0x6fa584c1910411) (w 0x2c360918b0b830a 0x6fa1d2c3a507f9 0x1e842154b0f824a 0xcc449d845a9623)) (q (w 0x2c4e1f185ea9277 0x2c562f8806b0bd9 0x74c188808f1071 0x2c5e0be81b49073) (w 0x82a22cc4590809 0xe6c4e54b19845a 0x2c761f486929637 0x1b8258fc187037d))) (q (q (w 0x170a590c3eb07d2 0x3fc3a78b238186 0x2c9e1fa844c964b 0x8cc219824d08ca) (w 0x2cae212844c9653 0x2ca2591c0d11645 0xfac29d4b2983da 0x2cbe1148464965b)) (q (w 0x2cc62ce88a90c6d 0x2cce04d808b0b39 0x2c013815102d5 0x31c06885b0966b) (w 0x2ce606285b8966f 0x16542ed808d0ca1 0x164c04686369677 0x8cc1274b339666)))) (q (q (q (w 0x4c00a80da967b 0x2d06120866c967f 0x26525a1c09b036d 0x72c11f4b45831a) (w 0x2d2615883de968f 0x1b2c5a5c3e10d99 0x18ec3da8b42969b 0x1fac2f386a7022e)) (q (w 0xf94364861f02de 0x21744be4b4f87c6 0xdb4154835b16a3 0xf4c4268971078a) (w 0xd9457242a98d0e 0x2d3c15a83c70d4e 0x10dc20c82a90d9a 0xaa621686cf0866))) (q (q (w 0xfdc14c83870781 0x6fc15483d30296 0x13340d1819f11ca 0xf9436688110ac6) (w 0x2d02154c61f0d6e 0x13ac15486d3042e 0x5a154c6550cda 0xac0d28a8d15ba)) (q (w 0x67c0d181bf0382 0xaa634382a9169f 0x10a41cd8af315a9 0xcd4150850495e7) (w 0x2b5416483090662 0x1adc35386c70d9e 0x10bc49688e88613 0x4f457986d10612)))))) (q (q (q (q (q (w 0xf941f486cd02be 0x127c3e8879b1022 0x1adc068870b093a 0x187c25e82a90bce) (w 0x2240df811711ca 0x19540d1819f0382 0x1ada154c687169e 0x70404485e70e16)) (q (w 0xaa423f819f0346 0xaa63438b4f0caa 0x3f4184c89b12dd 0x1adc45285c50ffe) (w 0x2fc0688814897b 0x6da40ac6b70bce 0x135c23d81ff02ba 0x111a579c49d093e))) (q (q (w 0x1b241b489cb12be 0x20441f283eb0d9a 0xaa4217861f0d0e 0x44c17084f0888f) (w 0x1e6c150840315aa 0x28e419883350abe 0x23b4164849d093e 0xfa435386b70136)) (q (w 0x111c367881507d6 0x67c20c86c70d0a 0x694154863b0c3e 0xf544ed42a98bce) (w 0xb2451442e19222 0xf8c1f58844888f 0xf843e586cc89e3 0x10e240ac6cb1022)))) (q (q (q (w 0xca422d48458ec2 0x157c3d981fd080e 0x13142b54a2989ae 0x2742262c181083e) (w 0x274622d83630832 0x239e132826311cd 0x1e1611083450f09 0xcca5a9c1930825)) (q (w 0xa941a8461d8c3a 0x30c06889910a52 0xbfc18082db003a 0x280419b86c512b2) (w 0x3443408603011a 0x14a410b87688a53 0x34435286b7011a 0x119a294c0ab0816))) (q (q (w 0xd8c19b87698346 0x1ad412184eb0ee6 0x24d40e38211042e 0x14a4055840b0d4e) (w 0x1c4444a4935838e 0x14a60e38529126a 0x1d3a49ac7010e9d 0xafc3534b55894a)) (q (w 0xd2c1a384fa96af 0x2d6e153845696b3 0x4a45aec0a10385 0x2d8609388fa96bf) (w 0x1aba5b1c7ab0485 0x74423c4b6596ae 0x2da606a876e96cf 0x22ae3588ad71155))))) (q (q (q (q (w 0x47a5b5c0ff0bc5 0x7c239811f8966 0x11c0a3816a8967 0x2db608285c0808f) (w 0x1dba5b7c11702bd 0x206c0fd4b7180a2 0x3443ad481b880a 0x3443524b738d4a)) (q (w 0x2dde26a81ff16eb 0x2dca5bcc39b0899 0x2dee3348b738272 0x178a253c4a70a95) (w 0x1f741fe454b96f6 0x19425bdc3790d5e 0xf9c355454b8a96 0x2dfe0b0838e96fb))) (q (q (w 0xa3c35280d11161 0x2e0e19e86a49703 0xf141e48b8588ba 0x139c28d87b31702) (w 0x1a9c10b823f09ca 0x19a43d585e3170f 0xf5414b83c49713 0x114421389d69717)) (q (w 0x16745c589db089e 0x1abc5c381c70396 0x178c355867f07c6 0x157413b44278d5a) (w 0x109c1b48a451242 0x19a431b867f1712 0x264429f44278d5a 0x7f4455801f0226)))) (q (q (q (w 0x135440e8753162e 0x114c300867d0976 0x24e4358817d042e 0x18dc33486b30f56) (w 0x13545ba81fc803f 0x24e63348217106a 0x178c31b86b102fa 0xeb45bb4427884e)) (q (w 0x1ecc10b8b85042e 0x19a410b823f09ce 0x85c11f84e50d4e 0x10a45bc43ad8cd2) (w 0xeb40e387ab13af 0xf841f386af0d56 0xb321d6c4270bc6 0x1014204850d083a))) (q (q (w 0x25c1d980d11322 0x2c5c0fd81fd0122 0x139425d84d5103a 0xb360be8217047e) (w 0x1eac3538b830ef1 0x19f41f086af059a 0x1ac433482170c02 0x109c1d68b7d0c6e)) (q (w 0xb362f186510a96 0x85c1d6c9351069 0x137423f874e8767 0xb5220ec0d103fa) (w 0x6e2213c4171242 0xb8c430450d822e 0xd8c15e833108b6 0x5ec35486a7067a)))))))) (q (q (q (q (q (q (q (w 0x1f443d9852d03fa 0x1d3c24e870109ae 0x178c35280d107fe 0x152e0a383c682f7) (w 0x5ee31b817b0ca1 0x24d619e88910e15 0xaf43d9895b1455 0x24d424e840b062a)) (q (w 0x4142ce8b330e16 0x1a9c0b8833d04a2 0x1aac1f383e30d5e 0x218218ac6a90cfa) (w 0xcc41b1829f05b2 0x15c3e8852d1162 0x1d3c3b7849d0e02 0x344354805100a6))) (q (q (w 0x29744524057867a 0x148c252870b1666 0x34420b82c10662 0x29161c383fc90c3) (w 0xf84357817102da 0x15c43083690d5a 0xc541ff86a7067a 0x17042f183ff0d4a)) (q (w 0x5ec108821b0432 0x24ea02bc2cd0ca2 0x14120bdc7b30fa2 0xf41da829f058e) (w 0x1f4410088b10662 0xcf43a7849d09ae 0x34431b817d0d52 0x1a9a166c6510d4e)))) (q (q (q (w 0xb34352431588de 0x15e02b85e30d62 0x113a07cc0f903fd 0x1a92166c42903da) (w 0xf9c3ee43b5868a 0x21860cc8ac688df 0x6d249cc1791271 0x24e402b493b8396)) (q (w 0x288a49cc5e30ca2 0x288e10d80c3069e 0x227a20ec41d0d49 0x84418a824d038e) (w 0xab45998637083a 0x5e42f18a230b82 0x1a9c49c865100ae 0x66c0cc87ca80af))) (q (q (w 0x24c65ba89309273 0x2b1e0b682b70729 0x139428d898d0825 0x71c352824301a2) (w 0x20c23381a9066e 0x1ad43288237085a 0x2dd62f1866900ae 0x30c334821512fd)) (q (w 0x19445ba85e30b82 0x2dde013812e96eb 0x1c045c2c70b0d49 0x18dc0e5824309ca) (w 0x8ee382823a970f 0x178a5c4c2150186 0x16742f18b33170e 0x2dd6328866916ea))))) (q (q (q (q (w 0x12725c3c33f0f21 0xb742104a9f953e 0xdf409984b28843 0x1eac2208753162e) (w 0x5f430086a90d66 0x19a410986370d62 0x20d2099c4190866 0x19a432884b39262)) (q (w 0x1c5409984669263 0x56c27284e90976 0x84432880570d6a 0x10cc5b186688267) (w 0x4cc23380570d6a 0x24c410880570d6a 0x2d8e4ed84508267 0x4ce5ba81330bc5))) (q (q (w 0x2162498c9310bc5 0x299c07a4b8d8336 0x24c4108885894cf 0x4ce02b86b50266) (w 0x5e40be8b750d61 0x227a42cc6370ca2 0x10742f149319666 0x2e3e068893296eb)) (q (w 0xcc41b182c70631 0x127438087d10a5a 0x14643df86b10e9e 0x7340e4831d022a) (w 0x180435481c70f56 0x19a406880ab0c6e 0x1a943538b8f0486 0x84c10a85c112fa)))) (q (q (q (w 0x178c334867f16ea 0x2e3c12142c7866e 0x16740e586a50633 0x194442c8133058e) (w 0x19a402b86b50c6e 0x109423341338bc6 0x8cc3b4824c858f 0x146609980570d6a)) (q (w 0xd8c29b84a51709 0x1a9c19b8b33155a 0x21660be86b08ed3 0x146609983150a31) (w 0x118623083fb1045 0x1da423081eb0499 0x1ad40998519062a 0x178c353865100ae))) (q (q (w 0x1a9c5948822862b 0x15c35a8133062a 0x4ce061849680af 0x2e041b48b73078d) (w 0x146c35686ab003e 0x8fc27283e907d6 0x7e33482170f56 0x27e218ac3691635)) (q (w 0xfac35786ab1706 0xc14480446187ca 0x118400f44978832 0x1ad4334861b0d4e) (w 0x7e02b86510bc6 0x7fc099c13309b9 0x6da230c0c3069e 0x17040828b330fbe)))))) (q (q (q (q (q (w 0x1466353863708c2 0x28d23b4c7cd0365 0x1f361b4841114ba 0x1da40bc817d0d62) (w 0x1ab435a86370a32 0x14661f586ab07d2 0x2ab459989350d49 0x11842e08769820a)) (q (w 0x11723efc6a70d6a 0xf2401c847716b2 0x6d44c98a110122 0x148423d857f1702) (w 0x7ec26e84d909aa 0x19f41b487cd02f2 0x194431b86010d52 0xfa435686b5003e))) (q (q (w 0x15c30d83eb0d56 0x20b638a882c88ef 0x7ec1b284d9071e 0x1ac456b817d1036) (w 0x194431b87df08ee 0xfac35586a7003e 0x46c35980570c36 0x194431b8519022e)) (q (w 0x11de02b861b003e 0x2e042918b550d49 0x288c5b68b3089b3 0x13644a886b102fa) (w 0x6ca28cc6a70c6e 0x25440bc8b811042 0x1a923efc6b50f9a 0x5f451b84c91452)))) (q (q (q (w 0x1ad43ef86b115ae 0x4e40ae85190d66 0x7c328863708ee 0xfa435686b50d4e) (w 0x15c30d83eb0d56 0x41423085c088ef 0x11f40af44618d4e 0x5e426dc1fb09b6)) (q (w 0xfa435686510f9a 0x146630d83eb0d56 0x1464358817d09b5 0x186c00f86510c6e) (w 0x128c26e44db80ae 0x136c0d681b103f6 0x7c32886b508c2 0x178c23b81d30b3a))) (q (q (w 0x288a0d8c6370d66 0x13642e0895110b2 0x237435241fb820a 0x25440bc8b810a46) (w 0x116a230c6b50f9a 0x20740bf857f0696 0x2b5c455817d08b2 0x44c0fd84610d62)) (q (w 0x4ec5b3853f0a9e 0x74c2ce81b10272 0x18dc30086a908ee 0x1a9c2f1801f0ca2) (w 0xfa435683e50d6a 0x15c30d83eb0d56 0x1da435a413b8d66 0x12e40af417f8d4e))))) (q (q (q (q (w 0x271c43089308363 0x6c408b828904ee 0x257c2f186370cfe 0x1abc1f586ab06d2) (w 0x5e41f486ad07ca 0x1aac1f486ad0f9a 0x86c2e0817f07d6 0x7c2f186b50276)) (q (w 0x7ee32880570c36 0x20742b783670881 0x14fc2a381131156 0xfa430086a908f2) (w 0x2b5c35a821907d6 0xa2408c81b08513 0x19440fd86b102fa 0x1acc02b861b0c6e))) (q (q (w 0xfd44e541198276 0x4620d8c3690f9e 0x17040bf82111286 0x178c35a813b0436) (w 0x254208cc651003e 0x24ba0bfc6b509b2 0x40c4558091012e 0x1334264847f0abe)) (q (w 0x20aa081c6010cfa 0x28dc048809703a2 0x5fc35881030372 0x57409e81f903ea) (w 0x4ec10c81190272 0x194430086a90cfa 0x1a9c2f186b50c6e 0xfac35583e90d5a)))) (q (q (q (w 0x40e35980570c36 0xc54358817d0839 0x18dc1f486ad0d56 0x186c1f286af07d6) (w 0x14fc20c898e8233 0x127423c8b790abe 0x2cc43ac81cf038e 0x84410c8a210b3a)) (q (w 0x5f43538a230b82 0x1ab435583150d62 0x1aa430086b50c6e 0xfac35781030232) (w 0x186c32883e507d2 0x7e2f1801f00ae 0x22c2081c1ed049d 0xf9435741198a36))) (q (q (w 0x4f61f5861a8277 0xf4c3e7417f80ae 0xfa435786ad039f 0x7c02b861b07ca) (w 0x1ac40be8a3a83a3 0x7d631b865103a2 0x1d720fcc1d10d55 0x1ac40be81fb82ba)) (q (w 0x18dc32881f503f2 0x1eac35580570c36 0x1aba0fac17f0cd2 0xa2635583e51392) (w 0x44c20284210811 0x11cc23c84ef0ad6 0x1ab2210c1c9083b 0x186c144c3e90512))))))) (q (q (q (q (q (q (w 0x290a22cc01f00ae 0x11640fa446186d2 0xfac0fc41f582fe 0x21120fcc0570c36) (w 0x11941aa897d073a 0x1abc35683d308d2 0xd5633f83e507d2 0x186c1f586ab03f2)) (q (w 0x1704108801f00ae 0x19a432881f5042a 0x7e61f486ac83eb 0x7d422cc3eb0511) (w 0x7d600f80570c36 0x156a23bc23506a9 0xcdc2f188870266 0x11dc2e0823308d2))) (q (q (w 0x1abc35686b107a6 0x19441f283e903a2 0x7c02b861b0c6e 0x186c1f586ab03ea) (w 0xf9430d413380ae 0x4cc59486af00ae 0xae2099c1f5003e 0x1160a58045070a)) (q (w 0xd6c5c5895f052e 0x11a423282f9108a 0xd5435786ad07a6 0x186c1f283e903a2) (w 0x4cc108801f00ae 0xa22099c17f0d56 0x4cc02b861b02fe 0x7ec51d401f803e)))) (q (q (q (w 0x4ce59985e280af 0x5fe19e80d102f5 0x260a0e8c0d10f2a 0x117422d82a705c6) (w 0x90444784e70f66 0x12ca0fac33d042e 0x178c32886b5042e 0x6fc55b8a8283f7)) (q (w 0x19a2144c125140e 0x7842ce41fb83f6 0x1acc00f86510a52 0xb8e3908444854f) (w 0x7f2153c2a70bc5 0x1c0426a870b129e 0xe16068824109ca 0x11de1e982110c4d))) (q (q (w 0x11dc251c3850d49 0x194223bc01f0ca2 0x2132251c01f0946 0x2c3c0df836d02c2) (w 0x128c1088465033e 0x7c1e983fb08ee 0xdbc57e876288ef 0x6fc0c4819f0336)) (q (w 0xf9c35581250512 0x19fc15384770d5a 0x1192153c5e3003e 0x24b223bc1a30342) (w 0x10b420981c105da 0x2adc54244a38312 0x19a415386ae8967 0x78c00f42a783f6))))) (q (q (q (q (w 0xc144d485c08973 0xe84227833712fa 0x19fc4f1843312e2 0x12e625c801f0ca2) (w 0x1ab400f846f13c5 0x1a9c15386af0972 0x1dba153c1fb0cd2 0x2d5c153446f813e)) (q (w 0xa2c4be42a78c36 0x12e63df8b2b058e 0x56c26cc17307f5 0x7ee15381fb07a6) (w 0x136e1b481891329 0x2d9228cc0890175 0x1ef423441fb83f6 0xa9c0fd81f88a53))) (q (q (w 0x66c0d081be83f7 0x14fe276883a854f 0x28b22a3c4590c35 0x5c4472454f867a) (w 0x1b82390c1e70736 0x8fa371c6e31006 0x7342db475d839a 0x1e5610887c48ed3)) (q (w 0x13343e6c47f134d 0x1b0a3efc1cd1686 0x208637e881b867a 0x15bc11f84550885) (w 0x14b440d8362908b 0x191c2f989a70e02 0xcf4448481b8dfa 0x2a82430c9a710b3)))) (q (q (q (w 0x13ac3808773134e 0x2184335488789ca 0x221e44388490bba 0x17d4455c1cd127d) (w 0xb4246ec67b0c92 0x1fec3b582bd0392 0x1bf42f982d18136 0x1a7436e860d0cf2)) (q (w 0x24b618683070f5e 0x269a497c2c9080d 0x2644154931894a 0x4040eb80cf0196) (w 0x13b4252824301fe 0xd8c3e28537043e 0x176431c882b867a 0x18f42fc86330c62))) (q (q (w 0x206e40d88dd110e 0x22457b492d925a 0x2c343c049358202 0x1c042968363067a) (w 0x250e4038801126a 0x8340e1813916dd 0x40410880bf0112 0x12fc252824101fe)) (q (w 0xfac13e495189da 0x1154030876b0042 0x142c27f843f0836 0xff413484ad072e) (w 0xcf435f86b90d02 0xd8c15f834b068e 0x254428b85370af2 0x2bba010c94300ba)))))) (q (q (q (q (w 0x140c55e40619002 0x142e1f483eb0bda 0x179419e806100ba 0x15b2030c5d50bbe) (w 0x1822b6c53b07ce 0x64c33b40218042 0x2241f581c10a06 0x17f44a1810100ba)) (q (w 0xd8c29b84a50cca 0x842ee866b067a 0x250c4a8805c8043 0x1b0c19e83630a6e) (w 0x8601086790be6 0x18600781230965 0x50c259c0d715e1 0x1844c7c7871287))) (q (q (w 0x28641bf84089353 0xb2421584c700be 0x1edc19284f70982 0xe5c36284450672) (w 0xafc37b82a507fa 0x14dc2b2857906c6 0x26a402e89510a2e 0x1b7c33d86fd0bea)) (q (w 0x201c0f980210d42 0x1e0c0b08af08043 0xcf40c28a5b037e 0x26d202fc1f306c6) (w 0x24d457749a98286 0x14dc252822b1352 0x201c39c898f00be 0x179419e850a80bf)))) (q (q (q (w 0x5ca285c5df0baa 0x1562010c02100be 0x186030805f9286 0xcc41f4803b0a09) (w 0xf2451582c9065a 0xafc37a82bd07f6 0x1a7418386c3067a 0x161c291830d0dba)) (q (w 0x18402e8951126b 0x17a030c30d0be6 0x1840b988070e72 0x8418686790dfa) (w 0x17e084892d100e 0xb42030c45506c5 0x1834496c6dd0d3a 0x2094380896a9287))) (q (q (w 0x25ae0e3824309ca 0xc1c3d789430be5 0x17d24a1c81b061a 0x250e4a1864912d6) (w 0x250c33c830d1035 0x14c0b7481b80be 0x17c0f0881a9287 0xd8c06f823e80bf)) (w 0x11fc3b984e511da 0x6fc4cd0976 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14564114486),(15,12483739734),(16,343045835818860992656294993683955946553431),(20,127008760782983),(24,1040422783455182983),(31,8117486230121018007700),(32,1663117),(34,70428452410742381810663595),(35,1058470169058599051),(37,914334090999971996),(43,19647258443769737267003439),(46,1425454),(47,623996740285039751513730981975),(48,12987070842172886155325),(53,133606435250206),(60,1032498819066493856497111638042),(63,396364600662286361),(82,12215058583),(83,1099011912359174291),(96,123623216985055448724135965),(111,6308069573702868923376358681468957),(123,14564303000),(124,2213875024314985824278),(129,136902151209120),(135,10994736874783114616842),(136,127008761110663),(137,194620672491619),(138,1819509227992186914),(140,15237573608169932406810),(143,14352026281799475060742),(144,10847144912192706764806),(150,9187564044322335940742),(153,100065759379479),(157,16106831919),(158,11677786198),(160,1621357445551800360),(189,1032515441575152628765896966170),(191,8458366497383650357368226083987487),(192,1378164161762451474),(193,1378164162030886930),(203,100617059221639),(215,1139516821147680944),(216,601711705544336743432958910638),(231,76473524293741836458475694),(232,8458542304514273450104985848602655),(250,309521281802228055601863729211),(252,15704178735),(253,12886425686),(285,2398346976348290105366),(291,8523265060698026549423),(308,1805998431794724930),(318,179227241013254),(320,111064164450439),(322,8486412110995305644166),(324,8523269561548874842287),(326,132506655064265),(330,1486246156249423882),(333,128656552321162),(339,12685074598),(340,16443097184),(342,12953297049),(349,127558852329607),(355,1139547611231649980),(358,136905506881729),(359,12470512451469814947858),(360,20771215915286340538455049253419237407),(362,14228807826),(363,16242073746),(368,75264524660127114718625945),(369,4464580488581227995158),(378,14020088509751603503195),(379,14564352151),(388,10588994098295986184221),(394,75264598474127207283736750),(396,409863304178499615),(401,16644776088),(402,62476231120297846563905720427876024386),(403,27506309415048039130251290),(407,127558852468871),(426,626472622208483092661764014127),(430,16913244316),(431,1094477526070509718),(435,197919139815464),(437,15705358563),(438,16242229475),(439,16242262243),(450,55617339620467223978008607),(452,133603280773290),(453,1040456322049695886),(460,106115489857689),(466,76171477306280015973630128),(470,409863304245633055),(471,69293514628534381390676508779802746962),(473,562999985562935327),(474,68725718564893),(475,71032915207958055708082318),(485,37783101318056363369496610),(486,1080970025790455968),(488,1585335794821455960),(491,4464634531228745654297),(494,1117024664487215270),(502,1751961834812653614),(508,1139543212648366256),(517,10201538649),(526,503638508511097502809358322311511610294306),(527,1675405039932162132),(528,33798608172834084806772845579824859166915435003938),(529,247615514129579597171806781446),(531,133605830836370),(533,12618090910408166268950),(536,136905573990553),(547,111829918476942290041921591),(548,1094478076094660755),(549,139104932921560),(556,139104931725359),(560,1139547611231772903),(566,14351864145614343323654),(567,6752197464743073595478),(568,14647012050793696149510),(569,1747451633954258978),(570,122407096840658888262115334),(571,16980476089),(572,1842027226129039394),(573,3449143),(574,3481903),(575,3514655),(576,3547451),(577,1445753894462185570),(579,3318025),(583,3449113),(584,3547417),(586,3416349),(587,1121528813869506649),(588,3547421),(589,1139547611231781084),(593,1139544311220076727),(594,3547423),(595,277331515939669825595971534882),(596,1409681661901471778),(597,1427696060410953762),(598,1769969634775760962),(599,1062978719843827886),(600,6457108103609828458526),(601,842273747042017419),(603,2711851),(604,76473745663655377353769117),(605,3383607),(606,3914970574575776663767414210813974),(607,3547439),(608,3186995),(609,106115221422237),(610,36272091640008663909163026),(611,12618090910408166268998),(613,126457260597382),(615,3547447),(616,3247018808625449877526),(618,3383611),(619,3416379),(620,132506990411950),(621,1139544312159985847),(623,14020088512500852293692),(624,9150404784419448447030),(625,124804368777350),(630,3547457),(631,3187043),(632,869298094524391520),(633,1819515829223211054),(634,1787984033285242946),(635,3187015),(636,1824012830304206914),(637,1837523629186318402),(638,34760233285634986286137366),(640,3318087),(641,2332729673507802052770283804704802),(642,3911160149773751246858),(643,1121502422637977753),(644,3187027),(645,4612122915975593320478),(646,1396207697397170198),(647,136905506832567),(649,34760196396652087829258262),(650,3514711),(652,972878684850651159),(653,3383643),(654,414381199000330266),(656,3514715),(660,12987647368352238411864),(661,80273610948675),(665,1666466560019677234),(666,80273610948709),(668,80273610948638),(669,1035908187906162790),(670,1139545409590984898),(671,238052656554043),(675,139104932446294),(676,194071923007513),(677,1058470170803429515),(678,7707625169460437423101979533148226),(679,4612122917624927969311),(680,1089951383434608754),(681,1080944184179867760),(682,12765561280205473407007),(683,702641815480746012),(684,1116972981198831736),(685,11585073225236054728730),(686,136904701657289),(687,3416435),(688,3449203),(692,175926223003677),(694,1053968766440915078),(697,4464634536726975152184),(698,139104597278877),(701,1292566082363998234),(702,11585118278274758623261),(704,209463475404888),(705,1950108670390165526),(708,111612913737874),(712,37783396492985339442855992),(730,73449401725068866288173190),(735,134156727894228),(763,4243161012903637934102),(777,4243161012903637934105),(780,27808651550416138681237526),(782,27808651491857247890653210),(784,139104932790456),(785,139104932823228),(786,139104530170044),(787,139104530301116),(789,8892375600151817420994),(790,9335174030110165246157),(837,10551947485560669724697),(881,16108044518),(895,16108011694),(896,3383583),(897,2629919),(898,176473696845846),(899,3247018815224801591318),(900,19260776508),(901,1288079525166702614),(902,1288165845353037846),(903,29058670648),(904,19260776504),(905,102816283074587),(906,3449209),(907,544992735422586936),(908,1445722008624889912),(909,544999333566095416),(910,837722313356206107),(911,1094503917638443206),(912,75264524651099022461124785),(913,23018594326),(914,2892063),(915,23689682966),(916,3088695),(917,4612208489316382900253),(918,16106922014),(919,15839617219),(920,100615380738099),(921,131957099675745),(922,1058448728514674830),(923,1099011915513651378),(924,828762948495417479),(925,16106922074),(926,1094478076094898346),(927,1080949679992873053),(928,10551947485560669921311),(929,11806618818198368641080),(930,1058439924568932382),(931,131953878376506),(932,828762948696744083),(933,101167352135703),(934,131954281029696),(935,157236270161951),(936,136905506963643),(937,11437526296992653131814),(938,136355079839911),(939,1441220604597854264),(940,157233854013465),(941,562985691508981786),(942,1441218405574606903),(943,28185976854),(944,139104396075240),(945,1044962122311065775),(946,559606930624056423382736355374),(947,1139543212648317130),(948,6715317470896962609180),(949,35738154688534),(950,1139513522008596634),(951,80273610948694),(952,1053925882802675799),(953,3514721),(954,2892097),(955,3121473),(956,75264524642054433703206972),(957,190771777732696),(958,2842939),(959,2580767),(960,80273610948698),(961,707150362641645626),(962,37783211917454912755327005),(963,1134987379708313724),(964,864771402066083904),(965,80273610948704),(966,837749804301860922),(967,30226244885679971089317922),(968,12765561280206010277917),(969,292764214899187734),(970,851233662061707329),(971,2810167),(972,1292563883072208918),(973,3449175),(974,2810143),(975,3579060201952221806617),(976,3383639),(977,3088727),(978,1292563883072307222),(979,100065961238662),(980,819735405792378934),(981,1116998272918667321),(982,1040432131183337622),(983,136351656386614),(984,2892119),(985,3416445),(986,1116998272918749241),(987,1747451636638908482),(988,1441187618846343197),(989,846779546028261515),(990,193528878342232),(991,1139547611231617208),(992,846779546229497995),(993,103366643826827),(994,436899747295928380),(995,6899852479376994861102),(996,1062978718233223343),(997,1085473625686343855),(998,235851083079711),(999,8966180598543021457582),(1000,3416411),(1001,2842967),(1002,34760011924706101771681818),(1003,1094503917571162290),(1004,9298280537558256320614),(1005,9298028305192797995054),(1006,1121524407836917846),(1007,4464503914743111925791),(1008,116009685147786),(1009,103366643761299),(1010,16108011715),(1011,16108044318),(1012,1040432130981437511),(1013,1040432130981970062),(1014,1035891143059628115),(1015,1089997560506671187),(1016,1134992872366907451),(1017,8486340029205837258813),(1018,8929061886975671803965),(1019,842269348726947979),(1020,15503745190),(1021,35737886253078),(1022,783706608773414958),(1023,85768349671451),(1024,102816149790859),(1025,16108044391),(1026,103366643867818),(1027,842274297670213779),(1028,1121528813870170278),(1029,16108044462),(1030,16107618358),(1031,15704260655),(1032,15704899680),(1033,16912711773),(1034,1053948428294750304),(1035,27649384504),(1036,20871389240),(1038,3383667),(1039,4612208486566060326968),(1040,1135043453593067613),(1041,16106922070),(1042,12550873242),(1043,4612231017211802386520),(1044,247613398103490317664657686534),(1045,170161290062386626823362795004968837595167),(1046,1896143544348737592),(1047,13872496542762679066649),(1048,1135043453391888414),(1049,102816283836477),(1050,27649384508),(1051,132506721984687),(1052,4464580488031405129753),(1053,175930249584699),(1054,563013731270271036),(1055,8633913992245169733770),(1056,1116976274834137143),(1057,4612122915974116999197),(1058,1020159311048953521966351392824),(1059,3121467),(1060,175929981149239),(1061,1589837195895308344),(1062,1139543212648317098),(1063,139102985822269),(1064,1139544862318485724),(1065,131951596675096),(1066,864757652734271518),(1067,1116999922856960055),(1068,1292601819042373720),(1069,139100838338653),(1070,132506990731465),(1071,133057014022241),(1072,37782510941183411803840543),(1073,57128644878783260614418486),(1074,1693481561116835896),(1075,1139544860908855483),(1076,131953609941046),(1077,9150449786876590481433),(1078,132506655146185),(1079,7084252354570109820987),(1080,1117025214578606280),(1081,16712007896),(1082,13872496542762007986201),(1083,113643639274792352479641625),(1084,9187577558973267247304),(1085,1058442130840731787),(1086,684627416971264024),(1087,12953452704),(1088,131954348769440),(1089,1966110),(1090,1950091627960090650),(1091,58033051572509514905870391),(1092,103916131205270),(1093,1094477526070411414),(1094,134156727894237),(1095,4612122917624928018491),(1096,157786428899416),(1097,3579082729845963309078),(1098,1288077324264357913),(1099,1094498968359362743),(1100,101167351906451),(1101,2842911),(1102,1292566082363932698),(1103,252231819058208790),(1104,1441220604597829661),(1105,136905372786864),(1106,869298094524833945),(1107,3394610777814538117142),(1108,252231819058208793),(1109,544983388030165023),(1110,16443203754),(1111,1288061931101593622),(1112,12765709902292852490266),(1113,3579082731499056414746),(1114,35063091961364546388115530),(1115,128654538793115),(1116,1062978718233125003),(1117,1099011914909311159),(1118,129207784259723),(1119,72846525446946367144100034),(1120,4612172457769041363003),(1121,3579078226248617910301),(1122,1396214294534086678),(1123,1139516820946133145),(1124,1121530463943147736),(1125,396364601467592726),(1126,3247018808627060531226),(1127,4612208495364301086808),(1128,846779546028163211),(1129,63475320946320323218677814),(1130,6825840306605026451516),(1131,563003285641371677),(1132,1121530462130856089),(1133,869297544769020057),(1134,9298023804341949767767),(1135,139104060145757),(1136,1950088878576943126),(1137,193528609906780),(1138,1035929081647349934),(1139,1990851),(1140,133606435250386),(1141,16107552814),(1142,1288077325875011610),(1143,950360688727310483),(1144,37481017459632091190362178),(1145,10588976081698453446681),(1146,3579082729849721864214),(1147,136905506963639),(1148,3579082731499056414794),(1149,127008760971399),(1150,9150666051479267770566),(1151,134702725218458),(1152,1121530463808970968),(1153,9150404751430072582169),(1154,16175169641),(1155,11437373169657520209951),(1156,106114683740217),(1157,869297544366366874),(1158,1058462474289348802),(1159,1058448728716075162),(1160,136905372827879),(1161,157236269932573),(1162,101167352135815),(1163,1121530462130938039),(1164,157236001497113),(1165,1896081970556502072),(1166,10551947485560401289245),(1167,873792346357121158),(1168,133605831123122),(1169,391843957598208031),(1170,571996609764109550677930729494),(1171,16443203738),(1172,123617277192009961460531234),(1173,8560117965864955469854),(1174,41208603467667777608549739940358144031),(1175,13651113095329869389874),(1176,238050106335263),(1177,21542199322),(1178,1069655153837201581753145942063),(1179,8892393559566422908984),(1180,132504104624303),(1181,11437274089915626496022),(1182,1139540462862344379),(1183,391848905467682847),(1184,873796744135131270),(1185,96218677297287),(1186,1292583676697788442),(1187,940939013525403965817992208413),(1188,1139544860908806301),(1189,12618009843415447429145),(1190,7158183480145401471146),(1191,101167351095319),(1192,130873119884330116646821919),(1193,1625854446699905090),(1194,544983389170819097),(1195,12617969311018800898073),(1196,103674724075314193145274424),(1197,277331515939669829996165742636),(1198,13651113095330674655303),(1199,132506923581645),(1200,7626953570371634206016490371997718),(1201,226507516026905),(1202,157788039290905),(1203,157234122448925),(1204,9335151511563212128460),(1206,136903694680181),(1207,12765709898993713274909),(1208,139104396075228),(1209,1896081971361939512),(1210,2535585957496681918855927258693666),(1211,14020088505352482938909),(1212,4464548965583463874585),(1213,113652309244507547402813528),(1214,1139532215182966941),(1215,35738154688538),(1216,8892389113699478601922),(1217,4427745561524495286338),(1218,235851754471512),(1219,19194372127),(1220,134702792401050),(1221,32040297805993104078635074),(1222,1558361475721682970),(1224,123615100291544634567647238),(1225,1094504467595583690),(1226,139104530219186),(1227,307039356319764441765379588124),(1228,175930249584685),(1229,16106512414),(1230,4612208489316651565116),(1231,21476384833),(1232,133605831155925),(1233,1139516821147566234),(1234,436899747295649814),(1235,157236001693727),(1236,846779546028187787),(1237,1585335794821431325),(1238,1693481565412073560),(1239,12550750362),(1240,100067437764751),(1241,3579078226249758515226),(1243,1058449279075721355),(1244,1058449279075868826),(1245,102816082509963),(1246,9298240006267967471818),(1247,1135039612953878729),(1248,1472732059369308226),(1249,1094477526137757831),(1250,76473450479681262095704120),(1251,1094503917571219669),(1252,1139547611097555175),(1253,1044962122311057582),(1254,1139544862318362829),(1255,12282282134),(1256,940940824516322376055488479292),(1257,21476352065),(1258,121509726724252),(1259,1121529914053157048),(1260,14564352146),(1261,1121515617918664857),(1262,136905372786904),(1263,136905372664009),(1264,1121523865061171353),(1265,139104932921527),(1266,139104597278907),(1267,139104932823227),(1268,842273746773524627),(1269,136905573990583),(1270,136903694917815),(1271,103366643867802),(1272,102816619405466),(1273,8486322025257252274310),(1274,76169411005133513872982042),(1275,136905506881719),(1276,75264524642054433703206971),(1277,1121528813870129327),(1278,23689961528),(1279,1288059732078313497),(1280,436899747295928376),(1281,1094478076094898330),(1282,136905506832571),(1283,1040432681274695830),(1284,8523413684433464967302),(1285,227052842377241),(1286,61816607172050968150277726847409750098),(1287,75264524642109967362801817),(1288,8670987639222433071242),(1289,127008157278374),(1290,34760011924705551143452694),(1291,69521204522110359302250644),(1292,12619041175976855396434),(1293,1139547061341741273),(1294,1139516821147631786),(1295,19194404895),(1297,4612122900030191558685),(1298,1139544860371943580),(1299,127006881923177),(1301,63140865398124028221031242144504447042),(1303,1121529914053157080),(1304,9335137998014409965762),(1305,129206173147179),(1308,190767348006934),(1310,1098993769745629280),(1311,1121528813870399654),(1312,136905372827849),(1314,1085494519024451751),(1315,292764765795901465),(1316,391848905736118303),(1317,12617969311018801094687),(1318,1135039063265132714),(1319,131954280759343),(1320,136905574211810),(1321,12885827648),(1322,432393396741922866),(1323,34760196396652087829258266),(1324,824256599484997767),(1325,824256600088977543),(1327,1094503917571063974),(1328,12550873258),(1329,127008760971335),(1330,14832787602),(1331,71636972226322262748463242),(1332,138548934877277),(1333,837755298839748666),(1334,6715317457704702402614),(1335,1966170),(1336,9297978721614351261750),(1337,10201473048),(1338,1139544862251368636),(1339,76473561182700542774075563),(1340,9335133471323024908448),(1341,6936818042163634061455),(1342,1058470170803527855),(1343,4612208486566060294173),(1344,1040428282691043463),(1347,100616522227742),(1348,100616521998366),(1349,1121530463741853880),(1350,16443203723),(1351,1053944579198673062),(1352,139104597409979),(1353,139104932954299),(1354,139104932995102),(1355,1053945129558458539),(1356,1121528814003601438),(1357,15704317982),(1358,68725987057694),(1359,1292583674616979482),(1361,1139544862318485692),(1362,1094503917571219657),(1363,9150404799260976144438),(1364,1121523865061171383),(1365,139101174423728),(1366,16644243545),(1367,130305752514731),(1368,134702523932838),(1369,1089954680358510679),(1370,7121289990348647178270),(1371,96768768655499),(1372,9335043396579886342292),(1373,129208119345182),(1375,103366643630227),(1376,12987624820661180661814),(1377,58639839069350577686372486),(1378,134705946517679),(1379,1040455770549117094),(1380,106115490046128),(1381,1896143544348508216),(1382,136904768463032),(1383,1121523862913605782),(1384,133603012305062),(1385,1540294300922478614),(1386,1540364119910842390),(1387,1135040155125456982),(1388,8892389110399600918592),(1389,121506840666264),(1390,846779546229465235),(1391,8633923006042299809963),(1392,9335137998014611202235),(1393,139104396075184),(1394,13651113095330339184727),(1395,1089956880120168541),(1396,7121289990348647784615),(1397,103367400738063698075312153),(1398,8670843516337842946223),(1401,710595718614070529746301829142),(1402,896317493198766215),(1403,102816686727318),(1404,842274297670328455),(1405,103367622207080622914215958),(1407,8855504632750777385130),(1408,869298094524825752),(1409,101167351849095),(1410,824254950485901447),(1411,842274297670353043),(1412,846779546565165203),(1413,102816686727334),(1415,1040432681274720431),(1416,15237528568874922598422),(1417,15435964446),(1418,127001244287006),(1419,11437499272096421175318),(1420,139100771729562),(1421,9187564043226314096814),(1422,15705071663),(1423,101167352037523),(1424,15705358383),(1425,85765866643483),(1426,157240632238111),(1427,9187577559523492561073),(1428,139104932995265),(1430,1035908187906162735),(1431,1139544861982597307),(1433,100065758928919),(1434,8633913992795529732231),(1435,85768014356507),(1436,6862891406993494630427),(1437,102264782405655),(1438,139101174431904),(1439,13087752347),(1440,175934746132540),(1441,11437373169657520111647),(1442,139104530219195),(1443,1441187618913443865),(1444,138554573168781),(1445,16107004000),(1446,16108044384),(1447,134703195054263),(1448,76473450484245343789138077),(1449,1099011913835569335),(1451,925782),(1452,15053106169082507141186),(1453,1711436585662906445),(1454,828762947891437703),(1455,1040432681274515591),(1456,127008761045127),(1457,9187523495984113320089),(1460,6899789433930282745942),(1461,19193839642),(1463,166037463359530),(1464,788210208736329814),(1467,126456052375695),(1468,1121530463808970936),(1469,1121523312620339286),(1470,15435915350),(1471,8560329705971848175787),(1473,68725987057750),(1475,12765583798204147130397),(1476,2398342472748662759446),(1477,132506923409578),(1478,16980345011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076577,get4 s2076577 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076577 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba40dc2c116a5 0x1c044d3496b87ce 0x84411f898f89ca 0x29540bc85e70416) (w 0x2fc38888ec936b 0x179c31d87b5136a 0x8ac10549b58cda 0x101c16486b69443)) (q (w 0xda516c81d1453 0x45424381010132 0x2ac0eb8835043e 0x106c51686050d8e) (w 0x28840bc81930d9e 0x5e451684e50486 0x28840c986cf0836 0x12742af8a28890f))) (q (q (w 0x64c367841b090e 0x179c3688a2102f2 0x25442b244878cda 0x187c20d82c9080e) (w 0x270c39c81790d9e 0x90a514c0a10382 0x28a4499c1c71266 0x35c06a878b0d6e)) (q (w 0x179c4da8487017e 0x17c36986d10cda 0x5ec367405f8212 0x113c18287c4890f) (w 0x28a420c883c9453 0xcf44d38638907b 0x1ecc4e8483d907a 0x2746380852d093a)))) (q (q (q (w 0x28a612b825b0605 0x82c10887091079 0x28b60298a80907b 0xb4251ac2790571) (w 0x4341a3833d0d72 0x14b40dc8a2906c6 0x127c380847b0f36 0x113c182809b134e)) (q (w 0x5e402f82d1833e 0x113a51bc05f107a 0x290e0048a3b833e 0x20f602f883d146e) (w 0x28de18382bd09f5 0x202a52acb5906c5 0x2d6c27d4a5d949a 0xb42540c30716b2))) (q (q (w 0x72412142d182f2 0x11e45408a549507 0x2a1635c86031506 0xdd41d583f112b5) (w 0xd8c22b829f060e 0x2664542833d1162 0xb440d484191333 0x1ecc3e880e701ca)) (q (w 0x1c0429684e5093a 0x23b424f879b1452 0x256a168c09b017e 0x115c1618aa18756) (w 0x1f443d988b10662 0x3f424e82bd057e 0x87c4e84abd867a 0x2af619e80fd157a))))) (q (q (q (q (w 0x2422784190a32 0xb4431e86330c72 0x17c41e80bf01ca 0x14661f5805c85a3) (w 0x1f9c2f7806b1625 0xb2418288b2907b 0x6340cf85f1089e 0x116c4948a8095df)) (q (w 0x146c276857f1506 0xb2445983310a46 0x6a420c84290be2 0x39c2f2833d15de) (w 0x177c2ea80bf01ca 0x172577c5d90bd2 0xf9c54c4af187d2 0x142c3a285ed0fce))) (q (q (w 0x67c227844d060a 0x2bbc115820d0416 0xb46168805f03e6 0x1d1604d87a511d9) (w 0x28a416489831331 0x1e6c272852d0662 0x1c0415e87d10f66 0x26c476849d093e)) (q (w 0xb423d2c33d060e 0x88a168c05f03de 0x270413e42238956 0xa7419c83830957) (w 0xc144ed83630602 0x640078a3b1333 0x1b7c35081790372 0x127c3cd847b0136)))) (q (q (q (w 0x2fc47687010a5a 0xec44c549c18c92 0xc0c183833b06fe 0x10ac19883350806) (w 0x106421486fb0592 0x1b7c35089c10352 0x12742af87d10136 0x2fc476849f0f36)) (q (w 0x1c0427289d30c92 0x39c47687870d8a 0x2fc06b80d501ca 0x2922072c6490bea) (w 0x8c4cc43b18422 0x1e6c29681b90602 0x26c24f870108f6 0x8443b5498b860a))) (q (q (w 0xafc1c087d89333 0x13f428b84cf0372 0x113416483051496 0x6340cf86fb089e) (w 0xe062fa809b02f2 0x1b141c083b10415 0xb4407286490bea 0x39602f81ef00be)) (q (w 0x17409483eb0d75 0x1e0405087390386 0x260c55e42d1900e 0xb2417d82bd0db6) (w 0xcc41b182590586 0x1c043e8852d1162 0xe0619e843b093a 0x64c05f81e905a2)))))) (q (q (q (q (q (w 0x106455e42d1943e 0x113c3c1852b0a6a 0x70404480b30142 0x7cc05f80d705a2) (w 0x116a168c1e9100e 0xb444f844fd867a 0x70a168c0e500be 0x35c29c80a1150e)) (q (w 0x7a416889f1100e 0x1ba2168c05f01ca 0x174094852b87d6 0x1e1c05087390386) (w 0x14d60f4880701ae 0x17c07282d113e2 0xb4625288ec81cb 0x11424c1c07513b1))) (q (q (w 0xbec4b749c18fb2 0x1394380851b01fa 0x16dc31c88431142 0xdd423c8a809533) (w 0x1ecc4e88457043e 0xc142278419093a 0x2af6380852d06c6 0x23d2577c9d1134d)) (q (w 0x281422782c1060a 0x204c47ac09b0852 0x2a040e4892895fb 0x133c2bf81b508b6) (w 0x2a062038565103a 0x1064540817911fd 0xb242898305089e 0x171c2d985cf0b86)))) (q (q (q (w 0x88457748ff8b7a 0x204c57e809b11fe 0x2a063d08a4a91ff 0x1e142c282fb1309) (w 0x24227841908b6 0x274431c80c501fa 0xbee2db834f0442 0x114420c83050e55)) (q (w 0x1de42f74585889a 0x1cae1f583e50bd6 0x16c2072c0e50211 0x22444d3434f869e) (w 0x113c2b08532930b 0x22cc19883050a3e 0x19da299c0c50592 0xcc416082c9140a))) (q (q (w 0x19ac24e833d0fa2 0x19d2577c0bf01fa 0x2bc43394afd87c2 0x23d647a8630961b) (w 0x144c51dc3051475 0x26c33588f50cee 0x248a47ac6310bba 0x5e447a8631038e)) (q (w 0xcf433548f58bba 0x288433d88f51657 0x1774318809b15de 0x39402f81090cf6) (w 0x113c546878891eb 0x201c0e080b30142 0x23d402f818503d2 0xfc425340e581ca))))) (q (q (q (q (w 0x107c148829308ae 0xb2c16182c908da 0xa4623983310666 0xfac364828314bd) (w 0x1b3a149c61f1022 0x11544a18293125e 0x6e42b581170522 0x1ecc23d8929043e)) (q (w 0x1c2400c87d10abe 0x1adc24e849f0392 0x81c07e87450f16 0x1b1c05f80d701aa) (w 0x179c04d86850c0a 0x11ec286429182f2 0x101c20c8b788527 0xf942af86c90d9a))) (q (q (w 0x227c24e81c707d6 0x1b22203c09b134e 0x1b2c15c83e70506 0x83407a81450082) (w 0x1e2c115808300a6 0x107e1d887e28083 0x115636689110d91 0x13c1f083e70562)) (q (w 0x80c0a280f50d96 0x18ec020807d083e 0xb24203805d1376 0x179c35b818d0d9e) (w 0x10ec14881790c76 0xa0c40440418c76 0x57c36486cd022e 0xaea03ec3eb07ca)))) (q (q (q (w 0x1b34364839b024e 0x51436583e107ce 0x4e423e807d00ba 0x3f43c582090942) (w 0x2fc06b80d501ce 0x1f44cc820a80fb 0x42404d80410bce 0x1b4c336805f0bce)) (q (w 0x1432020c0e50c76 0xb24367407d82f2 0x1f440bd896f01cf 0x1adc3ff891d093a) (w 0xa462e286d31026 0x70406b80a10f15 0x61415dc8071442 0x10402f81e901ca))) (q (q (w 0xf1459040418212 0x5d42268b7907ea 0x814126804b033e 0x17e02e81f1040e) (w 0x83410889d10201 0x1aec28986e4880f 0x5d42278b79060a 0x101c101824d033e)) (q (w 0x101e02e83eb03e2 0x16dc31c85330c89 0x17c0c684070136 0x1bda02fc1f102f2) (w 0xf9437886e9062a 0x14cc37d83e907d6 0x204c02f85d30d8a 0x17e02e81f102f2))))))) (q (q (q (q (q (q (w 0x3f43dd8293093d 0x2fc039820501b2 0x92c0b5420582f2 0xf8435f4293841a) (w 0x5c1b788fa880f 0x5843fc818d0316 0x50c12687cb0dc6 0x80e1498203028a)) (q (w 0x27441088a7b0499 0x26c1028203134e 0x80e0f881051486 0x1b14299818d0df5) (w 0x204c10181790ba6 0x17e0f8810500be 0xf8c101c5030be1 0x1743e585ef107a))) (q (q (w 0x8942f28a3b0a16 0x17d41a785df0baa 0x17e08281f100be 0x816361830d1309) (w 0xa4e18688911239 0x1be220fc6f50b9a 0x25bc0c6850d8592 0x14b41b1830d0ba2)) (q (w 0x1bf424e87010fa2 0x1c042968363061a 0x14ce4098205134e 0x15ae1b187251225) (w 0x1eee3d785b70c72 0xd8a299c8130a66 0x4142994809861a 0x209c2f848f580be)))) (q (q (q (w 0x175a413c5ef107a 0xc3441389390a16 0x23d42fa85f3069e 0x278202fc10500be) (w 0x1afc1b1839b060a 0xfac1f2852d0d76 0xa1247ac9a70e02 0xa3c006801500aa)) (q (w 0x22c406c839b0742 0x93405f804902ea 0x2744108820b0412 0x278424e87d103e2) (w 0x1c042968363060a 0xc144f087d900ab 0x14b41b183eb07ca 0x17447a89a70e02))) (q (q (w 0x15602a891291eb 0x23d42db86490c72 0x1b405d48f59026 0x12422780d9034e) (w 0xd8c1058209060a 0x1c044e8852d0422 0x4144d388fb83e2 0x1bdc11287ca9253)) (q (w 0x24a60f88929057e 0x192431c88fb1225 0x204c08289290b6e 0x23d6082805f11ea) (w 0xc1403680690175 0x17247dc50b01b2 0x82402488fb156a 0x23d42fa82250416))))) (q (q (q (q (w 0x23d602f810503e2 0xb0416487d70df1 0x1b9c37e85d112de 0xfa41f5830d0dde) (w 0x1c043e8852d06c6 0x1eec10289a7093a 0x2a8247dc05d1026 0x1be4515817b02b2)) (q (w 0xafc15e88b10592 0x1b742e880c512de 0x28a41b1830d060e 0x1f443d9879b0a5a) (w 0x24a624e849f0e02 0x266604d8205134e 0x5641d582a3094d 0x115c22d81350796))) (q (q (w 0x22c44698443087e 0x1ecc38a82c10586 0x14bc29888b30a36 0x18e41b180c50a5a) (w 0x18cc3d785b70c8e 0x204c4cc863d0bf2 0x192414986c4826b 0x204c09a86fd0ba6)) (q (w 0x5c44d683fc826b 0x1c54285805d0f96 0xc341b188270a62 0x17d411285f3069e) (w 0x41402f88f5026a 0x364112820a80bf 0x7040598917151a 0x6140f28807020a)))) (q (q (q (w 0xa4e020805f026b 0x1b0c062892901f9 0x2244d2830d0ba2 0xa8e0c288130382) (w 0xc341a7c0c51125 0xa8c2e986fd0d8a 0x6140e080891026 0x17c0f281050526)) (q (w 0x28448f42938082 0x6140e0820b0412 0x201c14982250bc2 0xa4e020805f03ca) (w 0x25bc164818d0d9d 0x1adc48e849d0fa2 0x179c31d85c50da6 0xb043eb86c88547))) (q (q (w 0x84440a84bd09e2 0xf2e04d86d30522 0xa4416482110979 0x1b3c369809b0d6e) (w 0xa8c2f3863b0796 0x7ac02081050526 0x8943e142a38082 0x201c0e080a10f16)) (q (w 0xa4c151818503ca 0x261400440418082 0xaf44144293860a 0xf2e18686c28547) (w 0x67c5bc44a786c6 0xe6c495850a89e3 0xfac1f285eb0bde 0x3bc074820a8faf)))))) (q (q (q (q (q (w 0x2122449c109102b 0xc3401048d389da 0xfa433948f58dfa 0xd76082835c923f) (w 0x1b32072c04101ca 0xf94494c6c909e2 0x127c23d81b9023a 0x26c0bc861f134e)) (q (w 0xf841f38928930b 0x8344c281450d96 0x3942f380ef01d2 0x42407488250082) (w 0x61431d40ef8082 0x26d2077c0e501de 0x224c077818501ca 0x106020835d0082))) (q (q (w 0x1134179828b0641 0xcf428940e5889e 0x1afc5bc86ba81df 0x224e1f286be86bb) (w 0x240e42089030b25 0x2106420886b0b2d 0x21ae599808f0b19 0x10c2494c0e913cd)) (q (w 0x24a408444318866 0xc1421849298082 0x53c1e983a2930b 0x3c12f80131412) (w 0x10cc4be844d04ca 0xc7405a89e71526 0x424117820d0862 0x2242494c9290082)))) (q (q (q (w 0x279a448c91d067e 0x9844864999902a 0x614494490d8782 0x24a608480411332) (w 0x13c635784f10d55 0x106440e84050d61 0x24042728365081a 0x71c05a8243141e)) (q (w 0x1abc1f586ab09e2 0x19a402e8179057e 0x2dba05ac9290d4e 0xa0c250839308fa) (w 0x35409c801701fe 0x82c10487c3017e 0x1f7435587790422 0x19fc15f83eb0d5e))) (q (q (w 0x424352833d0bc6 0x17435a86690d4e 0x24a42a380b51252 0x10360e68922816b) (w 0x179436186390cd6 0x103620686e69253 0xf4c4cccb5108d1 0x73442b86f50dde)) (q (w 0xfac1f4840d0ff6 0x8bc206c09b07ca 0xf4c0cf846490af 0xfa43218641134b) (w 0x17442b822f07ca 0x13fc13e49ad82f2 0xb0c15e84aa89ff 0xbfc180811b023a))))) (q (q (q (q (w 0x127c23d879b0372 0x18c4186809b134e 0x26b433786650cf2 0xd8a255c17900ba) (w 0x1c543b9844310b6 0x73442484e909d6 0x176442dc5f3061a 0x10411784ab0bba)) (q (w 0x12ae05a81791252 0x9040eb821d0229 0xc3444841158486 0x12ae25581089253) (w 0xfa444983d30d79 0x13b44e98950935b 0x26d64d6805c92a3 0x28ee37a83d30ddd))) (q (q (w 0x2862521c3e507d2 0x150c27b84ad04b6 0x10fc4bd83730a82 0xcec19c84670832) (w 0x14dc2bc8363066e 0xf941f589510a2e 0xf4c3394541861a 0x29ee1f283e90cea)) (q (w 0xfa42f783d30bd9 0xa641e24aa187ca 0x182419f8502878b 0x2bbe37685cb0d22) (w 0x2492255c1850955 0x26c18681cd0506 0x1bfc32186f50aa6 0x2cc61f28a7b1542)))) (q (q (q (w 0x2cc25aac2bf1475 0x3540a783d30776 0x11a410582090f86 0x2cc602e8815045e) (w 0x1734321833f083d 0xacc0068a08883f 0xace1b48993084e 0x289a4c9c41f0bdd)) (q (w 0x15e4180844504f2 0x47435d870f0a2e 0x73406f8b43022e 0x19ac2e1809b061a) (w 0x37e2f286c30c72 0x10405a8b310211 0x26d42344a278956 0xf124dac815045e))) (q (q (w 0x24543c041498292 0x26d408443c5900e 0x2a824dac4ab0082 0x1d3452185418a82) (w 0x1f0c234814f07a6 0x17440a822f0412 0x8b45a784648e9b 0x2d0e0f081c09663)) (q (w 0x15ca1a7c33f069d 0x11942348419066e 0x26d43a6810896b7 0x10405a84ab144e) (w 0x18ec3da893e8957 0x1b324dac66d0e9b 0x289e40883e507a6 0x61415dc1e10575)))))))) (q (q (q (q (q (q (q (w 0x12ac2f389b50212 0xc4c15144ab816a 0x1dcc07f8363019e 0x13ac04b80910e02) (w 0xa8e42487fb09ca 0x1aa433e86370f56 0xcf435986690c02 0xda445d4b658d6a)) (q (w 0x256a5b3c41915ae 0x2d9c22d8457043e 0xfac1f486ab0d5a 0xaf435a86a90cfa) (w 0x161c15f83630626 0x1ad419e89510a6e 0x1acc3348b6516cf 0x3fc067882896cb))) (q (q (w 0xce404b80910e02 0xa8c3fd84e50676 0x1804354867d1092 0x1eac2f186690d4e) (w 0x12ac35286b30c6e 0x64c40a4091816a 0x1ab41e9835508d2 0xfac1f486af0d56)) (q (w 0x2d94084822f07ca 0x12ac35386a50bc6 0x246048805d016a 0x82204bc79d134d) (w 0x25ac37340b595be 0x205611089d08957 0x1bda4b5ca9d0be9 0x36254ec5cd0442)))) (q (q (q (w 0x31435f4adf8086 0x8ac4c44b658b9a 0xa8e0e682a29313 0x1ae44cb4b6d867a) (w 0xd341a484fa96df 0xd360c28b428693 0x1b14524c2171491 0x7d25b9c6530c72)) (q (w 0x7d632e86f70d2a 0x2dd632c83150cb5 0x1a3436a82651315 0x2de4528844f0c7e) (w 0x2dd43a781ef033e 0x5e402e83e907d6 0xb0421484129317 0x1d3c24e87d10662))) (q (q (w 0xfac5ba898b01a2 0x1bc24c5c05d07d2 0x262c19e86e9062a 0x2dcc21d83ff03ea) (w 0x1741f483eb07ca 0x3443d2854e83eb 0x197c32286fb16eb 0x2dd437b4b8196e6)) (q (w 0xf945b9865d0c86 0x1fec0e3845096eb 0x18bc32c809b0736 0x3444a2874e970b) (w 0x25161f58293170a 0x157c210c2130841 0x5f424e87fb0ed6 0x183c324874f0136))))) (q (q (q (q (w 0x251419e86df0cc6 0x7d45c082c916ea 0xfa41f58b730876 0x292432a41f580ba) (w 0x7d44a2c6d30c76 0x244435d4a498122 0x2dd61f589ad1126 0xc1432f879b0855)) (q (w 0x269c5c28461093e 0x197432c865b0136 0x11844054b818c5e 0x262e4c58b858dfe) (w 0x2c8434989db1201 0xcdc24d885107b2 0xfa42128b851316 0x5f4210449b80ba))) (q (q (w 0x182c36c82410486 0x1bb2210c6f30c86 0x8024c5c6e51392 0x5f40aec1b902ba) (w 0x242184b858136 0x126c210898b170a 0x135c2af847b09ca 0x1d3c24e849f0e02)) (q (w 0xfa45ba8b8101a2 0x10ec02e83e507d6 0x1152210c1fb08a6 0x11561f583e5144e) (w 0x7ec524805d0842 0x85c395449b8122 0x17aa395c5f512d6 0xfac55085ef1222)))) (q (q (q (w 0x1cae3958a4987ca 0x17424d85e70bb6 0x27e435d449b8122 0xfac32986c51126) (w 0x8843bc4b8180ba 0x198c2dc865d0cb2 0x198c1868886971f 0x1bf25c8c62f0cc2)) (q (w 0x139438482171092 0x26c5b9870b0e02 0x17d4186850a9727 0x1ebc2a74b958be6) (w 0x2e545b98b930c92 0x179a5b9c1fb1722 0x25160fd8b73128a 0x19825b9c1cd0ff5))) (q (q (w 0x18bc2ed88ab9156 0x2dce5b986c29723 0x1be415981790819 0xfac52186e70dde) (w 0x8445c2884907d2 0x127426b80d10e12 0x1c04272849f08f6 0xace04d8b730e82)) (q (w 0xf9455089370bdd 0xacc2f9830d039a 0x103619c878e8567 0xd8c10981d70676) (w 0x139429682410486 0x191c3d7874f0e02 0x17e431986390bb2 0x179a159c2b30c7a)))))) (q (q (q (q (q (w 0x25145c882b3136a 0x7ec24d805d0212 0x24a42dc449b8122 0xc5433b49b58cc2) (w 0x2e1433a86710ce6 0x11ec1f283eb07d2 0x1d0424e849f09ae 0x18c433585dd01a2)) (q (w 0x19cc3e786769723 0xfa453d8b850ce2 0x127c26b847b07d6 0x3443a0867b093a) (w 0x17433588870bba 0x2e4433c830d0c96 0x7ec325863100ba 0x126e048849b0cda))) (q (q (w 0x1f3e22880b3159d 0xfac32e86590736 0x196a443c1e907ca 0xfa432e86591392) (w 0x1725c2c3e507d6 0x221e048849b110e 0x2e3e1f283eb171d 0xfac449839b0d75)) (q (w 0x1f6410b83ad1723 0x7a43e783eb07ca 0xcdc31147cf80ba 0x1c04108852d06c6) (w 0x2e4e449874f070a 0x2e5e4d68b9107ed 0x11a44ed83d30d25 0x14b41b183370c5a)))) (q (q (q (w 0x1d3c1c287010422 0x10c41828b93172e 0x7a402e83e90f9e 0xc6c13285be8f9f) (w 0x12e63df84250972 0x1f3e44387cf0935 0x204c3f883851701 0x5e43a588ae9703)) (q (w 0x2c542f5474b93a2 0x221c3e7872a962b 0x85c1c2472b80ba 0x115435b81e90da6) (w 0x1cac32a849b00ba 0x115639585e70122 0x17ec395c30d1055 0x25c23e7c6570c9a))) (q (q (w 0x221e281882b866e 0x198c5c9c1cf0cbe 0x197432c865b0f9e 0x1741f283eb07d2) (w 0xc34329864d0bf6 0x115404881fb0cc2 0xd8c0eb840c8f9f 0x139429682bd0486)) (q (w 0x1036186874f0e02 0x1b7c30786fd0d8a 0x2e5e10b82130d42 0x1b144c8830d14a9) (w 0x1b0c35c86030d02 0x1c043b9874f01fe 0x90404c84e509d6 0xfe252acb970ed6))))) (q (q (q (q (w 0x12bc0b981bf070e 0xfe611b8465033e 0x26b435d86bd03c2 0x2e5e1f483eb1126) (w 0x182c36c86950819 0x1bba206c2130dea 0xfac52186e707f2 0x1b5c3c74a4387d2)) (q (w 0x11a41e986910c12 0xd8c19b833b0672 0x90c521830d03ae 0x1d3c38084e50a5a) (w 0xe141088213081a 0x103602e83e907ca 0x2e5c20681c70631 0x295424d81090633))) (q (q (w 0x1740fd84550f9e 0xcdc281440d8122 0xc341e987f508d2 0x16cc2e885cb039e) (w 0x84410a87f30b7a 0x71c40b41cf8b9a 0x4243a783f90e02 0x1b2451386b70caa)) (q (w 0xf94366881107d6 0xecc369809100ba 0x24420686550d6e 0xdcc21f440d8936) (w 0x23541fc47cf86ee 0x11a42d884190422 0x140c19b833f10a2 0x17ac2f6806b0be2)))) (q (q (q (w 0xfac1f48aa10bde 0x177c2ea85e507ca 0x2e543f9c5f3061a 0x126c04881fb00ba) (w 0x10342f3840d08aa 0x2cc0968450881b 0x7a40e081bf122a 0x276c09c8b8a825b)) (q (w 0xe6c0bc84510402 0xfac33a8671025a 0x19cc0f4866707ca 0x127426b80d107d2) (w 0x126c02e866b0e9e 0x4b6048840d0c96 0xcdc33a89710ce5 0x14b41b182bf07d2))) (q (q (w 0x1d3c2a787010cf6 0x192c02e866b0cda 0x7ec0968679061a 0x1774206866d0122) (w 0x10645424091881a 0x1ecc272852d16f2 0x1274380821f038e 0x269c362876b0ff6)) (q (w 0x1a0431c8b750136 0x1741f586bb1126 0xf1400989da825b 0x1144488818507aa) (w 0x1aec35e812d03d2 0xfac35288931722 0x20ca096c05d07d2 0x13940dc824102f2))))))) (q (q (q (q (q (q (w 0xf1624f870108f6 0xcc2206c33d1579 0x1bcc164842b06c2 0x26c20686f708c2) (w 0x1bfc405860b0d2a 0x12743e883e50d5e 0x90c0e3849f0f36 0x1c042728a8300ba)) (q (w 0x1e944e0436181fe 0x14b421d83630526 0x1bea206c0ff0e02 0x233421582790e3e) (w 0x1f643788451060a 0x26c206833d0dd2 0x115607f849f0f36 0x1ad4228833d11c5))) (q (q (w 0x1c0429684550fba 0x2614215445581fe 0x116425c809b1316 0xfac1f2836108aa) (w 0x71c24f879b07d2 0x3fc38084e50486 0xe6c228436180ba 0x18fc004864308ab)) (q (w 0xf9412181c706c2 0x1c04272805d07d6 0x904096821101fe 0xd8607f870109ca) (w 0x28a42368485006d 0xf143cd810d0236 0x2fc04d89a7093e 0x13c454180cb019e)))) (q (q (q (w 0xfac1f28243038e 0x2fc108820b00ba 0x269c0f784f0806f 0x82c01b84e50e02) (w 0xfac1f280ab0422 0x1de201bc0bf00ba 0x1abc35586b5067a 0xdc3b5809b08b2)) (q (w 0xde02e83eb07ca 0x32e1cd81ef08a1 0xf9431f80090c86 0xd8401b805d07d6) (w 0x1f0c2714037825a 0x46e0c989c3084e 0x904108853513dd 0xd8607f870109ca))) (q (q (w 0x202c4db8b5f0aa5 0xcc21e2c8070dfe 0x1b843f783d311be 0xe6c0b983fc88b3) (w 0xe041b0845908c3 0x254429183e907d6 0x13941208211078a 0xf940f480ff0e02)) (q (w 0x2d3c226436180ba 0x46c1b0867f0fba 0x1c0427282410422 0x4b41f583e501fe) (w 0xd8602e81e9100e 0xdc1b080bf13e1 0x1a9404d8638806f 0xe0631c8b7306c3))))) (q (q (q (q (w 0xd8c18687a50f5d 0x237437e43c5867a 0x3fc39283c488b3 0x1ebc183892c878b) (w 0x57c1b1810d061a 0x1284380847d0a5a 0x1cac323410d867a 0x269c31e85f90c66)) (q (w 0x2fc1068139021a 0x237a086c381078a 0x190c320836307a6 0x5540af43c58f5e) (w 0x1b743068223035a 0xf144248a8310ae 0x139429682430482 0x7cc250870108fa))) (q (q (w 0x11641f483e501ba 0x4840af41ad821a 0x12fc09c84b503ae 0x14dc106847516b6) (w 0xf1405f809907a6 0x1ebc32386430c82 0x3fc08085f90c66 0x43422c81ad134e)) (q (w 0xe041f483eb07ca 0x4861e98468821b 0xa8c19b833d0d6a 0x18dc35986af0d5a) (w 0x43433e86a90c02 0x4361c083e907ca 0x116404d833d1581 0x1acc5b686b482bf)))) (q (q (q (w 0x19f435486010c6e 0x904275877302be 0x434108822f0ed6 0x2241a6410d8702) (w 0xc3401081c70ff6 0x5cc49a40218d86 0x254429b833d06c6 0x78447a415f80ba)) (q (w 0x237a010c02102be 0x1b9a0afc4a7135a 0x1a7c37a8a3b1332 0x150429441ad845e) (w 0x8bc0af81ad061a 0xfa41f583e50042 0x8602e89510a6e 0x1ab45b383d31661))) (q (q (w 0x19fc35286b30d5e 0x4341f483e50042 0x23fa010c05d006e 0x1f6417d840d017e) (w 0xde534829308a2 0x16dc32480c51531 0xdc0e387fb0136 0x172a01bc3eb07ca)) (q (w 0x224419b85cd0242 0x43618280090526 0x13942db87011225 0x4863fd82430136) (w 0x10c400483b10219 0xf941f4812d006e 0x1ad201bc02100ba 0x139412082210a8e)))))) (q (q (q (q (q (w 0x1a942e089130e02 0x1eea01bc021006e 0x28da086c5b7067e 0x174410e889108f2) (w 0x1dac34e86dd0c1a 0x48404d81cd0392 0x170419f82a28243 0x19f435486010d66)) (q (w 0xdc1c0810d0242 0x16f44ad40378042 0x116c1ba81590442 0x113c3ec841908ae) (w 0xc1418382bd08a2 0x172a0d6ca6906c6 0xcfc2e685c91392 0x6b4218830506c6))) (q (q (w 0x1741f283eb07d2 0x14dc09681ad83d2 0x4b602e89510b0e 0x205418284310d69) (w 0x170419f891306c6 0x14dc0f4812d0d4a 0x57a096c05d12a2 0x1c0427282410422)) (q (w 0x129c40983490182 0x1ae430186810b86 0x20ac2e940c180ba 0x172c186872b06c6) (w 0x171c2d985d10b9a 0x57e1f483e50b7a 0x1b9c3778369112d 0xb04164830d0df2)))) (q (q (q (w 0x31419f833106c6 0x148c1f583e902be 0x30402e89510a6e 0x57e02e89510a6e) (w 0xaf427284f90229 0x244c1b187010626 0x1a9435985c1067e 0x57c33e86a90c02)) (q (w 0x1744a88537025a 0xe32010c021006e 0x145a01bc26504be 0x2624227411591c2) (w 0x57e0c680b4825b 0x109a111c3051121 0x7840c989c309c6 0x64c51080d701aa))) (q (q (w 0xa8e06b8b688527 0xbee005800d01b1 0x2bba05bc19d016d 0xd2637786bd061a) (w 0x2de05080b71229 0xe06005800d01b5 0xec637f83691015 0x224c32e83b30ded)) (q (w 0x7d40fd43c587ca 0xecc3c341f58042 0x1082206c7810f1a 0x11420fac1f50042) (w 0x10864ed82770742 0x17222cc08301e1 0x21405e43c5878a 0x2160f489db0842))))) (q (q (q (q (w 0xa1205ec0730e91 0xf14042827108c2 0x10c2c48381167e 0x2440f480bd01b6) (w 0x103205ec1f50042 0x10360078013002a 0x136415782b108b1 0x2f420683c5010a)) (q (w 0x2160fa80210122 0x4c1308a111639 0x276c21840bd84ca 0x20c11b8ab88563) (w 0x17405e82b106ae 0x2160108091010a 0x1745c08a69171d 0x15a42e140bd83d2))) (q (q (w 0x1ecc272852d035a 0x2e14592849d0e02 0x2140fa80bd00ba 0x172042c02103f6) (w 0x22ac31740bd928a 0x17405e81fb0566 0x37c090810c817b 0x2f605e81fb00ba)) (q (w 0x198c329872b0cc1 0x29542fd864d0cae 0x196c1868b9281bf 0x194c330865d0cb2) (w 0x172086c5fb0c9a 0x73c06041218632 0x139429685690482 0x4340908b250e02)))) (q (q (q (w 0xf941f583e901be 0x7ec04280bd00ba 0xaa45bc40218042 0x1b243fd81c7010b) (w 0x1741f283eb0d9a 0x1a9c31d809b0da2 0x21436440bd8042 0x7a41f283eb0d9a)) (q (w 0x1b4405e805d0042 0x843a640858042 0x5e415d40bd8876 0xa4c367841b125e) (w 0x25442b286b70da6 0x289c59840c18d4e 0x30602e86870182 0x2dc51381490f15))) (q (q (w 0x8840e386d3100e 0x1c042728b410486 0x204406085c51226 0x2f435b805d0122) (w 0x21601086a7010a 0x24606b80d50f15 0x119205bc3b30d6d 0x109a05eca270552)) (q (w 0x1b4a060c1c1013e 0x195402e80b7017a 0x1ada05bc021010a 0x195405b8211075a) (w 0x21ca010c021010a 0xe6c2fa850b060a 0xfac2f583e50bde 0x34a042c0210bae))))))))) (q (q (q (q (q (q (q (q (w 0x2e5205bc4710926 0x842eb85e3010a 0x178c524885a810b 0x2232069c0210bae) (w 0x37e23284670776 0x21401080d30bb1 0x7a43eb85e281a7 0x2e542f1410d8bea)) (q (w 0x14e2086c10d0243 0x2cc20d6c0a1013e 0x175c08685e11542 0x8406985db0042) (w 0x7bc214844e821b 0x7d619e86e8839f 0xa4e0e6830d0889 0x1742158c3eb0bd5))) (q (q (w 0xc343e242b38ed2 0x16c454a833f0be6 0x175c4cd85e50bc6 0x176c11782110042) (w 0x436042810d0042 0x1e3a15dc3d51221 0xc6635c86030d02 0x842eb8a490fe5)) (q (w 0x34c08681f303f6 0xcf435e40d3810a 0x5f402b43578de2 0x1fcc2ec4057839a) (w 0x17cc03585f100ae 0xfa452485eb0bda 0x34c10881f307d6 0x21408681f303f6)))) (q (q (q (w 0x284202bc0210bae 0x216132801304c2 0x179a069c81308b9 0x1082010c02100ae) (w 0x12a40ee405792be 0x18541f58670821b 0x8458643ad8042 0xe5403e8416878b)) (q (w 0x1036214844c80fb 0x298a22cc9a70cd1 0xc545274471822e 0x257c4ed44758cee) (w 0x18541f28675141e 0x11642ee447d8cce 0x100c24b82fe88b3 0x127424f855f0f36))) (q (q (w 0xd941f2867508b2 0x19ac30a82c908fa 0x177431886690136 0x11d401083ad078a) (w 0x841d683c50c2a 0x19ac04b842a8807 0xc342ee86310136 0x19b433484030cf2)) (q (w 0x116431844758042 0xb0413c807c88b3 0x11ec3cd82ff0602 0x19dc1b48459093e) (w 0x100c33c830d08ea 0x19b41e286690136 0xeb401085dd0c62 0x100e19f85ba80fb))))) (q (q (q (q (w 0x7a41cd82e108a1 0x18541e28a4f08b3 0xeb403e80210cce 0x1e2440384ae88eb) (w 0x185453d83c10532 0x253c204447d96be 0xb243cd85610856 0x2e1c1fc85ba890b)) (q (w 0x19dc33482c90c96 0x5243c443f98cd6 0x29ec33a83f9100e 0xd94242851f07ca) (w 0xc3430a8b5f08fa 0x19ac33b86790cd2 0x25d433d414983c2 0x19942fe86770292))) (q (q (w 0x19a4186866b06f2 0x19e403e83ad078a 0x86010866d08ea 0x7841b481890181) (w 0x1f41d683c50042 0x194c59285e48043 0x1bac59486ee80fb 0x8cc53a40c18de2)) (q (w 0x66c0d284108293 0xe661128398875b 0xf1621684a308cd 0x1420d8509059d) (w 0xb64282854d0f6e 0x14b4458833106c6 0x127438087d10f66 0x1648980c5057a)))) (q (q (q (w 0x70448a809f002d 0x404061857a859f 0x23ec5ca43f98436 0x24a42e5447580ba) (w 0x1af42f686410182 0x7c02e82ad07d2 0x203c010845307de 0x744376447d80ba)) (q (w 0x288c24e817d09ae 0x172c04d821b115e 0x17b4320865b0de2 0x7c15683e90d7a) (w 0x171410d80f8890b 0x4fc04d80d1055a 0x19542f386b70da6 0x11f424286cb0c76))) (q (q (w 0x202c00f802100ba 0xa5c0228b8a827f 0xab4216835b06da 0x119417c8761095e) (w 0x1161e9823308d2 0x17ac0f8839b1255 0x11f62fa8b950a16 0xd742e482230c7d)) (q (w 0x88e1f78b79089e 0x6840d2819b08ea 0x1741f582ad08fa 0x8409f8045003e) (w 0xab40cd829086bb 0x8441ae863b0bce 0x8409f8045003e 0xd7615680208523)))))) (q (q (q (q (q (w 0x15c21082bb06d9 0x15e11184350852 0x127c26b847b02b9 0x26d40688741093a) (w 0x1eec0bc809b040a 0x7c23e805711f6 0x1141ae83eb1026 0x8402e813f010a)) (q (w 0x39a02bc02103d6 0x1adc12684bd0362 0x1c2a073c63b0136 0x1b2407381c715e6) (w 0x171404d821b07d6 0x179c35b86d30ffe 0xd7402b863b0caa 0x8402e80450522))) (q (q (w 0x154a02bc13f003e 0x8cc01040e787ca 0x5760ba824c827f 0xf9405e89931125) (w 0x4fc1ae815d03e2 0x15c00f802100ba 0x107c0f889d0817b 0x1bdc04d821b115e)) (q (w 0x197432185cd0bde 0x204c1f288930d9a 0x7c02b80bd06ba 0x236a02bc02100ba) (w 0x8a40af40bd83d6 0x1ab41a480570042 0xfac02b80bd1652 0x4fe010805d07d2)))) (q (q (q (w 0x69c17d87a70175 0x269423281eb0416 0x2ca411483d31436 0x4fc36540bd817a) (w 0x8402e83e9017a 0x10b453a40bd80ae 0x8a40f5815c827f 0x2f602b8021017a)) (q (w 0x7c4127804103f1 0x17402b80bd044a 0x24a4377415f8042 0x17b435e86410b96) (w 0xd740af83e90d5a 0x104411415f80ba 0x2e5429988fa834f 0x6c605e805700ba))) (q (q (w 0x1ad435284f100a9 0xe6402085c10bc6 0xab440983ef03e2 0x15c05e805d07d6) (w 0x1435940558042 0x1ad433e86a90d4a 0x1540d885c10bc6 0x841f782ad1026)) (q (w 0x160af83a9017a 0xf94357805f0731 0x15c010805d000a 0xf943664005817a) (w 0x106020839880ab 0x15c05e80050d4e 0x1f0c06c40058042 0x269440380578416))))) (q (q (q (q (w 0x7944638233008a 0x1141a486ac808b 0x1741e283eb07d2 0x79446382331652) (w 0x8cc0ae8021000a 0x17e010800503ca 0x204205ec7251649 0x17c0108005008a)) (q (w 0x11602f861f00aa 0xac202fc2311149 0x86c09085850736 0x17d42f180410bb6) (w 0x79402f85b1008a 0x17e3968021000a 0x19443a7821b13a1 0x11620aec5c10d6a))) (q (q (w 0x2162e485cb010a 0x1f6420c86d50a99 0xc144f0844f0736 0xcc41b182590586) (w 0x1f443d9852d0666 0x314489849d0e02 0x5741f583e9010a 0x2c92042c1e507de)) (q (w 0x170c362821b13a2 0x2160f280850ca6 0xab404281350731 0x1744186854e810b) (w 0x74209ac5d30b72 0x1be437e86610436 0xcc41b182c9061a 0x1c0426b87d10a5a)))) (q (q (q (w 0x4d40628913093a 0x1ecc56b854c82bb 0x5e424e831302fe 0x288c10d874f0a9e) (w 0x19f435486510d66 0xfa40ae85c10d6a 0x1a9405e84a682bf 0x5ea05ec15f0ca6)) (q (w 0x46e0c9811b0422 0x46c56b83e90a99 0x14b4198836305b2 0x127438087d10f66) (w 0x1ad42e080c501fe 0x1a9435986a90cfa 0x21405e88070082 0x204c02f81e507de))) (q (q (w 0x1140108005055a 0x288c10d874a810b 0xf9437b85cd0cba 0xab4409805f03ca) (w 0x2140228021000a 0x2f40d38398817b 0x2f60428021008a 0x4ec44982ad02b9)) (q (w 0x84156881300be 0x17e05e8085008a 0x21402f81a70799 0x114010800503ca) (w 0x251c0bc8486800b 0x135c3e887b30afa 0x12743a7405f8436 0x10432a405f80be))))))) (q (q (q (q (q (q (w 0x1ffc40986a700be 0x1adc36982ad0b8a 0x11402e80050bce 0x39423340058042) (w 0x10611b84330043 0x19cc33a8b5112e1 0xfa41f28a7b0ce2 0xc3c1a785bb07d6)) (q (w 0x165c3348667011a 0x56c002866b0bba 0xa9416d8b6e808b 0x404380852d06c6) (w 0x1b0c340808d12aa 0x8cc0ef8b0080bf 0x5d2042c15b000a 0x14b43de40bd82b6))) (q (q (w 0x404376870112e2 0x2ab41e2808d0c26 0x114c02f815b000a 0x17e0ad8005155a) (w 0x167c2d388870b55 0x2ab402f858f0b32 0x17e1e2815b000a 0xf1402f83550d55)) (q (w 0xfa41f5824d017a 0x2140ef823501ba 0x1060f3804080bf 0x11a403583370405) (w 0x2a842ea85eb0bda 0x17c2f285e30bbe 0x56c0028041155a 0x21411a83e907d6)))) (q (q (q (w 0x24643344041808a 0x17e0f18620808b 0x1ad2035c74f0241 0x1c042968363067a) (w 0x402035c65100d6 0x1bf2042c74f1676 0x194205ec5af062e 0x14dc25281210e9e)) (q (w 0x14dc252807c8237 0x22ba03ec81306c6 0x2ab403e413b811a 0xd9a03ec15b000a) (w 0x2bec19280350a86 0x1b7c37e808d095a 0xce419e85af0d42 0x1e6c2968363054a))) (q (q (w 0x21424f87010e2a 0x56c002806b0242 0x1ae0ad8005155a 0x576328874f0bc5) (w 0x17d42c6830f0a15 0x14dc252815d010a 0x1c82042c15b000a 0x57648b8aa9033e)) (q (w 0x153c15f83050d5e 0x57e32885e30d6a 0x23dc0c4836911c9 0x184c1ab86fb02ff) (w 0xcf44b585af07d2 0x214a0d3c15b06c6 0x69c182830f02ba 0x14035808502be))))) (q (q (q (q (w 0x2464352406b82b6 0x1294042c5e50b3e 0x56c002853702bb 0xc04019827c82bf) (w 0x1edc3cd84f707d6 0x4041528347093e 0x1a94187808d06c6 0x1b142cf86810d72)) (q (w 0x14035815f0bca 0xce0ef824d02b6 0x1ae2d7830f0d69 0x28a0afcacb07f9) (w 0x61406a81c1122a 0x56c002810713e2 0xce01981df049e 0x11345bc838714b9))) (q (q (w 0xd3c09a41a782b6 0x2ab41b1807d0236 0x440a581a70242 0x239448a80890146) (w 0x69415388130382 0x56c00282310336 0x77c01982250066 0x1f618785a48067)) (q (w 0x192c33d854f0cd5 0xc3c334411b8bba 0x56c00285970236 0x19e208dc0410066) (w 0xd8c182831713d6 0x2cac02287010a5a 0x199c2cb867b169e 0x1402080330bba)))) (q (q (q (w 0xc82019c11b02b6 0x8e40194041886a 0x46e3ce870a808b 0x941af41218856) (w 0x198c06886c4826b 0x1bf451185d08297 0x27c44c41a78cc2 0x79e1f585a48363)) (q (w 0x80e457870b0b85 0x8161308299002d 0x88e2d4830f0d5d 0x1942148c7710d59) (w 0x1702158c595061e 0xc8215dc58b061e 0x6ac4354313873e 0xd56513861e8693))) (q (q (w 0x2b721aec1e3159d 0xdd44ad439980de 0xc963e7832486eb 0x95c34c84c70cf9) (w 0x1aec1f186be878b 0x107e06389b2879b 0x1b22210c1df1679 0x157c1d7445987c6)) (q (w 0x98c20743af8fa2 0x11f6022805488eb 0x16bc331868b0d89 0x28a433e44858bea) (w 0x124e1f186e6890f 0xf7224bc191002d 0x1164366449b824a 0x194418686548943)))))) (q (q (q (q (q (w 0x1b440d385f28947 0x1be03780a2894f 0x12a609287f90511 0x12d637883e70dd1) (w 0x1b9225cca890bd9 0x1ab225ec6ed07ce 0xe941fd44bf96fa 0xdb41e186e2874b)) (q (w 0x14260b8887e89e3 0xc3435a450b80ba 0xf9c32c45298da6 0xf9c2e545338cb6) (w 0xf9c35e45358b92 0xf8c32e45418d76 0xf9402e45438cb2 0x86c06181fc8a8f))) (q (q (w 0x1616590805c8af7 0x1b32261c1df0985 0x161e37a86af061a 0x25522c4c4a30cc1) (w 0xcfc36145b38582 0x2cdc59185e48b8f 0x175e0368ac28b93 0x6fc300c1610411)) (q (w 0xdec48d460b830a 0x21f2375c49f0c3f 0x19d2390c78903b2 0x14ea395c67107c6) (w 0x13f23a4c55307c6 0x144a2c0c33d0b02 0x125c105474b867e 0x1d3645e86e2892f)))) (q (q (q (w 0x1da60a28191041d 0x19aa38bc3f30e2d 0x67407a44038806 0x19c41f386728ef3) (w 0xf1c13080168f1f 0x1c2a3b4c769028a 0x42c07947a592ca 0x1e9e468849681e7)) (q (w 0xfea03bc07711dd 0x2a6c2f547bb82c6 0xfe085803e8f7b 0x1f5e26b821703a1) (w 0x137411f873103f9 0x14c41f473189d6 0x53c53047f38246 0x4ce1a481328fff))) (q (q (w 0xbe420a4349836e 0x50c4f9441585da 0x203e4208630900f 0x226c40ac0d10661) (w 0x86c30e48238e16 0x22c382461d818e 0x9cc1ac4705968e 0x139c41d435984e2)) (q (w 0x7343ab47d78fae 0x113c0e387569067 0x742420c45b0832 0x240c12141d189ae) (w 0x1e663cc80fc90a7 0x14da42bc27113a9 0x2cdc0fe485b910a 0x22160e6893690d7))))) (q (q (q (q (w 0x221e32d83e10cb9 0x16d244cc0c513fd 0x63410545b59352 0x22ae06a8016914b) (w 0x12445548af81ae 0x138a45ec73d1406 0x26a42da88d181aa 0x26a445585b491ab)) (q (w 0x22ae06b88d08b6b 0x1e4a468c143002d 0x25cc24f47938116 0x23760f587ca91b7) (w 0x12439e48e18452 0x211c26f40499406 0x29840e044df83fa 0x940b74847830a))) (q (q (w 0x238e0c881bd002e 0x1bea477c0251609 0x99423a48f59652 0x2ccc09985d888eb) (w 0xd161a2861c8267 0xc0a30ec02f15e9 0x1e7418148fb8e46 0x244e0cd88e491ff)) (q (w 0x5aa3bec77d0f21 0x2ce23c8c16916ee 0x11e248cc0fd0e16 0x2ac4227491b83aa) (w 0x2243fd492983c6 0x24b615f86ce9257 0xdbc49ac3bf0571 0x2ac45bc4945872a)))) (q (q (q (w 0x44051494f83c6 0x18c41449518016 0x164414406385b6 0xe5c149405985ce) (w 0x9e418042938e2a 0x20a618b836285cf 0x25160b181611289 0xcb247ac8f50df1)) (q (w 0x48c39a495b867a 0x25d6215866a92e7 0x26164a18051002d 0x21d24c5c8ef0145) (w 0x264e57d841b0f46 0xcb628887d10659 0xe5240dc4191035 0xcc3364999824a))) (q (q (w 0x266e47f80fc8067 0x1e6c0dc84710605 0xb2451e447188f6 0xf9c36449a58582) (w 0x26ce0d08466935b 0x26d62198477089d 0x7ea4e0ca950be5 0x226c19a49d593ce)) (q (w 0x27860be89229137 0xbfa4f5c1790401 0xe6c01b49ef8f3a 0x5640ab81fe93e7) (w 0x566481880e82af 0x1d3a407c72f0d25 0x24023a7c0d11136 0xb241984a0f8866)))))))) (q (q (q (q (q (q (w 0x12f42a084bf0fa2 0x4cc05f8101093a 0xdac20a820b152a 0xcdc4be83d3144a) (w 0x112c1d089e71526 0x78c0d081990862 0x161220ac433089e 0x113c0f1812f151e)) (q (w 0xf4c22583f50866 0x1e442c24a1b882a 0x544219844f03c6 0xfd450d800b082a) (w 0x283c22589b507a6 0x4c007856c882b 0xf4c397444b802a 0x105650784150896))) (q (q (w 0x112e10189190ca5 0x113a48cc3e70d95 0xb0c50c49b594c2 0xb9e3d082e6941f) (w 0x43a4abc31112ad 0xf41508295096e 0x7f440a833502aa 0x158c24085210402)) (q (w 0xf606884090aca 0x129411f87131129 0x66c209410f89da 0x182c1264155834a) (w 0x8944a64295844a 0x29fa25bc14502e2 0xed435a460b876a 0x1704273849501c6)))) (q (q (q (w 0x844115822d047a 0x5144878209017e 0x2afa071c1710cd2 0x3f211ec76f0546) (w 0x68456644958e12 0x10360f6840c8e13 0x2484389c07505a9 0x6341d6820b082e)) (q (w 0x286605f8824882f 0x2daa50dc1271285 0x62c58c8a21817e 0x5e40a18208944f) (w 0x45c09387530ede 0x5bc4a18b708ea7 0xe441fa816c946f 0x50c3b7828300a6))) (q (q (w 0x8b45138753146e 0x106448284408ea7 0x13a438a822d08ca 0x139438084bb0ea6) (w 0x11923a9c1cd0486 0x1aba482c22d115a 0x18dc00f8b570ea6 0x289e0a2884c8ea7)) (q (w 0x1abc5138753097d 0x178a3a9c01f16ae 0xd8c29b84a513fe 0x219c19b86a70816) (w 0x167441281a3017e 0x5c44708229049a 0x1abc31b87530cd2 0xff23a9c01f16ae))))) (q (q (q (q (w 0xbcc19047558eaa 0x113448081ef050e 0xe6c1c689d50866 0x1d4c3598b29097e) (w 0x2d5c357801f144e 0x19a43c985e2850f 0x7bc2ce811703da 0x1acc1cd838f089a)) (q (w 0x67c30083fc8ea7 0x18dc00f8753034a 0x1abc359839b071e 0x26a411e438f96ae) (w 0x182c2e0423d8456 0x1eac50d8601847a 0x2d5c35781710cd2 0x1c6a305c43b003e))) (q (q (w 0x8941cb86690f56 0x19fc305894d07fa 0x10ec5ab86af003e 0xa0c300460b8d6a) (w 0x1c5422083970722 0x19a43d5824309d2 0x1abc00f817102c2 0x22821c8c43b16ae)) (q (w 0x10ec33487ab0e32 0x71c46d8a208c03 0x180411287cb0416 0x1ad400f8b570d5e) (w 0x62c1cb823d0b82 0x50c00f8a2d0ede 0x7c5ab86af07fa 0xe3c56b860b0722)))) (q (q (q (w 0x12fa11ec2870d6a 0x5c43c8438f828a 0x2d5c357801f071e 0x1a9c17a86a48723) (w 0x139c1e482f58f66 0x12fc12181450786 0x10ec1c886690f56 0x8f414386b5003e)) (q (w 0x29844568b268723 0x180625f81450786 0x1e42305c6b30d5e 0x7c3058719871e) (w 0xe461c8823d16ae 0x1acc3008719003d 0x1ad411e83910836 0x2d5c357801f050e))) (q (q (w 0x120c071423d8d62 0x5c433487ab0486 0x7c1b28b570d5e 0x17041da881e850f) (w 0x89411586690f56 0x2b5c143894d0422 0x1acc358867f0d6a 0xdb453088ad16f2)) (q (w 0xdbc0a28b570d5e 0x2412143c01f047a 0xdbc0a2828707a6 0x2d5c357801f047a) (w 0xa1e1cb871a847b 0xe461fb86b30f56 0xe42143c28707ed 0x119420c86690866)))))) (q (q (q (q (w 0x8b45ab86af07a6 0x41a1c8c36f003e 0x2c6407483b5800a 0x2cbc23b824f033e) (w 0xf4c1c88229127a 0x1abc1b7823d003e 0x74c2b9439196ae 0x1a9c002859d155a)) (q (w 0xfde3538b830d66 0x18dc48886b315ae 0xdb45ab86af047a 0x2daa241c3910d6a) (w 0x2b5c2028565094a 0x2de405f81790d66 0x29841068209115a 0x1ac45ab86af0776))) (q (q (w 0xe441b7836d06ca 0x7c1128483003e 0xdb45ab8b7a880b 0x120e202823d02e6) (w 0x21241fe882d09d1 0x120c35987ab15ae 0x1abc11e863702e6 0x1014334839116ae)) (q (w 0x6bc54b8a6082e7 0x5cc11e89ca8723 0x90c17a84e6880b 0x1ad43598ad70f56) (w 0x101435544838cd2 0x101611e861b07d6 0xa1c20c8a9115ad 0x186c1e981f88c03)))) (q (w 0x1eac30083c90906 0x1acc11e801f0cd2 0x2d5c35784050736 0x110417a85708907) (w 0x1acc1cb86b515ae 0x71c1fd83c90736 0x1abc2028225049a 0x17ac01f16ae))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425561),(4,14564114486),(15,12483739734),(16,9335174031757284933784),(20,127008760782983),(24,1040422783455182983),(25,105565397712943),(27,15571148995),(30,2332739577330310856679650824142879),(31,66498447215181171191382164),(32,1121531011953918104),(34,106115153797167),(35,1058470169058599051),(36,1094478076094898315),(37,914334090999971996),(42,16106913839),(43,846779546229506194),(44,2028471240184499819158772492877830),(46,1425454),(47,139104932790455),(48,12987070842172886155325),(49,2028471242300489082484884508852230),(53,1134990677303369817),(55,98416492470406),(59,116010826260627),(60,1032498819066493856497111638042),(62,8486186877131357364311),(63,396364600662286361),(66,19194380378),(72,842259452384034912),(75,188572083085343),(82,12215058583),(83,1099011912359174291),(90,1053945679448522926),(91,1338782645162543749576811622776838),(94,9298275989428407902297),(96,8633945489401927565418),(101,1121528813870317721),(105,14020660488895653052476),(111,9335151513212546416811),(113,596758130227339673584959930424),(114,1121530462466408600),(115,1080944184179867695),(119,37783175050993312446734358),(121,66498004475291961021104276),(123,14564303000),(124,2213875024314985824278),(129,136902151209120),(134,297135834935421602510680637464),(135,1072112597870639041122626953241),(136,127008761110663),(137,194620672491619),(138,1544764912113598486),(140,15237573608169932406810),(141,1544784703926820886),(143,14352026281799475060742),(144,34759975017706603835285526),(150,9187451429043555246234),(153,12215058455),(154,8965959893569615552647),(157,10551929455767118389273),(158,11677786198),(159,1139544312495554748),(160,1621357445551800360),(164,1139544862251368641),(165,1135009369000501275),(170,16309174461),(171,1414190210337841178),(172,1116998272919207993),(174,29059383386),(175,15533243974338782887992),(185,133056142164054),(189,1032515441575152628765896966170),(191,9187573052621773529262),(192,1378164161762451474),(193,1378164162030886930),(203,100617059221639),(211,623996740063539188497021026335),(214,824242854582894622),(215,1139516821147680944),(216,101167351931027),(231,136905506881689),(232,1032515439619671655611281924127),(243,126454038126616),(250,9298194897145512566875),(252,15704178735),(253,12886425686),(257,1288115259294605334),(258,129206240559238),(273,1080947480969617497),(285,2398346976348290105366),(286,133053122207830),(291,8523265060698026549423),(308,1805998431794724930),(318,179227241013254),(320,111064164450439),(322,8486412110995305644166),(323,8892393559568301957176),(324,8523269561548874842287),(326,132506655064265),(328,128653061865561),(329,127248039242166956353658935),(330,869297544769233071),(333,128656552321162),(337,842259452384034902),(339,12685074598),(340,16443097184),(342,12953297049),(344,837753100084912186),(345,9150404801458388541468),(349,702645111263797276),(355,1139547611231649980),(358,136905506881729),(359,7158165463548002771082),(360,1950106471098474522),(362,14228807826),(363,16242073746),(368,75264524660127114718625945),(369,4464580488581227995158),(371,1860096053417271318),(378,76171255900290942439391318),(379,14564352151),(381,10470252679),(388,10588994098295986184221),(393,9187528014428691398808),(394,75264598474127207283736750),(396,405370151052345384),(401,16644776088),(402,7626493056676983223126425174900802),(403,27506309415048039130251290),(406,1544785255830536266),(407,127558852468871),(418,4612095886679368613917),(420,11437801064398745690150),(422,102816619372694),(423,3579078226246335963158),(426,139104127139936),(427,1135035756072149085),(428,16913244361),(430,136904768413846),(431,1094477526070509718),(432,100061598179351),(435,197919139815464),(437,15705358563),(438,16242229475),(439,16242262243),(442,33853944816845430664478764),(448,12483518599),(450,55617339620467223978008607),(452,133603280773290),(453,1040456322049695886),(455,1035930730377863254),(456,9335106449725260693678),(460,103366643605651),(466,9298276038364058402992),(470,16309305533),(471,1032479775976032704315389599826),(472,133606770761902),(473,562999985562935327),(474,11678261404),(475,71032915207958055708082318),(482,1540364119575298115),(485,1116946039942357079),(486,16108011610),(488,1585335794821455960),(491,4464634531228745654297),(494,1117024664487215270),(502,1751961834812653614),(507,9150368755622362136631),(508,4611951758295274070038),(513,864776896872423488),(514,133056477708374),(515,16107003994),(517,10201538649),(518,136905507012801),(522,139104932995288),(523,16309305531),(526,503638508511097502809358322311511610294306),(527,3579078226249758760989),(528,139101174423712),(529,247615514129579597171806781446),(531,133605830836370),(533,12618090910408166268950),(536,139104932790425),(547,111829918476942290041921591),(548,1094478076094660755),(549,1288131758478581782),(554,1121528813870317752),(556,15435964512),(560,1121528813870121134),(566,14351864145614343323654),(567,6752197464743073595478),(568,1042415336882693115867868577814),(569,1747451633954258978),(570,16376553667),(571,16980476089),(572,1842027226129039394),(573,3449143),(574,131954348843055),(575,3514655),(576,3547451),(577,1089998116303061078),(578,10552672619532743835735),(579,22951780374),(583,3449113),(584,3547417),(585,136354877866097),(586,292766963208503318),(587,58639839069354975732777094),(588,3547421),(589,9150666051479267631279),(592,16108011616),(593,102262702284858),(594,3547423),(595,9298276008122253246514),(596,1040432681274704047),(597,136355147202680),(598,1769969634775760962),(599,1062978719843827886),(600,6457108103609828458526),(601,842273747042017419),(602,138554170458236),(603,8892389096106017382575),(604,128655142739998),(605,3383607),(606,133056612319346),(607,15705358422),(608,3186995),(609,106115154313373),(610,36272091640008663909163026),(611,12618090910408166268998),(613,126457260597382),(615,3547447),(616,3247018808625449877526),(618,3383611),(619,3416379),(620,132506990411950),(621,1139544312159985847),(623,309521584070553912365539541018),(624,9150404784419448447030),(625,124804368777350),(630,3547457),(631,3187043),(632,1090003067058569386),(633,1819515829223211054),(634,1787984033285242946),(635,3187015),(636,1824012830304206914),(637,1837523629186318402),(638,14020088509750865256508),(639,215511124729862),(640,3318087),(641,2332729673507802052770283804704802),(642,3911160149773751246858),(643,1121502422637977753),(644,132504104591520),(645,132504104468526),(646,9150674997646566547539),(647,136905506832567),(649,34760196396652087829258262),(650,3514711),(652,1425511),(653,3383643),(654,414381199000330266),(656,3514715),(660,138546787590233),(661,138553901154351),(665,128658297012282),(666,128658296766492),(668,80273610948638),(669,1035908187906162790),(670,1139545409590984898),(671,238052656554043),(672,15705358426),(673,131956831895610),(675,1425521),(676,194071923007513),(677,1058470170803429515),(678,7707625169460437423101979533148226),(679,4612122917624927969311),(680,1089951383434608754),(681,1080944184179867760),(682,12765561280205473407007),(683,702641815480746012),(684,1116972981198831736),(685,11585073225236054728730),(686,136904701657289),(687,3416435),(688,3449203),(692,175926223003677),(693,3579082731499055996957),(694,1053968766440915078),(697,4464634536726975152184),(698,139104597278877),(701,11585118260681968443421),(702,11585118278274758623261),(704,4612208489316584456252),(705,1950108670390165526),(706,15705358510),(707,136355548889177),(708,136351924822074),(712,37783396492985339442855992),(729,950326047667380249),(730,73449401725068867697614982),(735,134156727894228),(739,1116958684795871261),(740,10469466139),(747,58639839069350577485013126),(763,4243161012903637934102),(768,599235825502461276906404192312),(777,4243161012903637934105),(780,27808651550416138681237526),(782,109413756493959),(783,15532703502249109282872),(784,139104932790456),(785,139104932823228),(786,139104530170044),(787,139104530301116),(789,8892375600151817420994),(790,9335174030110165246157),(837,10551947485560669724697),(881,16108044518),(885,10588976090494949449784),(895,16108011694),(896,3383583),(897,2629919),(898,2398346975798534291481),(899,3247018815224801591318),(900,16712007869),(901,1288079525166702614),(902,1288165845353037846),(903,29058670648),(904,19260776504),(905,14228807835),(906,3449209),(907,544997683224911928),(910,837722313356206107),(911,1094503917638443206),(912,58034047809302028981575737),(913,23018594326),(914,2892063),(915,23689682966),(916,3088695),(917,131956831944768),(918,16106922014),(919,15839617219),(920,129361814882671981649944602),(921,131957099675745),(922,1058448728514674830),(923,1099011915513651378),(924,828762948495417479),(925,16106922074),(926,1094478076094898346),(927,1080949679992873053),(928,10551947485560669921311),(929,11806618818198368641080),(930,3209985700644520189978),(931,131953878376506),(932,1080990364205138054),(933,34760196392146838866862102),(934,1080990369574109323),(935,409872651033993247),(936,136905506963643),(938,1117025212095135911),(939,1441220604597854264),(940,157233854013465),(941,562985691508981786),(942,1441218405574606903),(943,28185976854),(944,139104396075240),(945,1044962122311065775),(946,559606930624056423382736355374),(947,1139543212648317130),(948,581900129672843494267743715462),(949,35738154688534),(950,1139513522008596634),(951,80273610948694),(952,1053925882802675799),(953,3514721),(954,2892097),(955,3121473),(956,8117414167578976403596),(957,190771777732696),(958,11621863147636018077725),(959,2580767),(960,80273610948698),(961,707150362641645626),(962,37783211917454912755327005),(963,1134987379708313724),(964,864771402066083904),(965,80273610948704),(966,837749804301860922),(967,128658297061440),(968,1035927981665935530),(970,851233662061707329),(971,2810167),(972,2066283055127776673814),(973,3449175),(974,2810143),(975,3579060201952221806617),(976,3383639),(977,3088727),(978,36573363643530361125937174),(979,58639839069354977142194310),(980,819735405792378934),(981,1116998272918667321),(982,1040432131183337622),(983,136351656386614),(984,2892119),(985,3416445),(986,1116998272918749241),(987,1747451636638908482),(988,1441187618846343197),(989,1085497264313819279),(990,15705358366),(991,1139547611231617208),(992,846779546229497995),(993,103366643826827),(994,436899747295928380),(995,6899852479376994861102),(996,1062978718233223343),(997,1085473625686343855),(998,235851083079711),(999,206716307021912),(1000,3416411),(1001,2842967),(1002,34760011924706101771681818),(1003,73446855664506345747865631),(1004,9298280537558256320614),(1005,9298028305192797995054),(1006,1121524407836917846),(1007,4464503914743111925791),(1008,116009685147786),(1009,103366643761299),(1010,16108011715),(1011,16108044318),(1012,1040432130981437511),(1013,1040432130981970062),(1014,1035891143059628115),(1015,1089997560506671187),(1016,1134992872366907451),(1017,8633913996643820191879),(1018,8929061886975671803965),(1019,842269348726947979),(1020,15503745190),(1021,35737886253078),(1022,783706608773414958),(1023,1053945129558458506),(1024,102816149790859),(1025,16108044391),(1026,103366643867818),(1027,69520134529876093897367686),(1028,1585333595798208599),(1029,16108044462),(1030,16107618358),(1031,15839289450),(1032,15704899680),(1033,16912711773),(1034,12765561280206010277919),(1035,27649384504),(1036,20871389240),(1037,1094477526070108243),(1038,3383667),(1040,1135043453593067613),(1041,3394610782212584628246),(1042,12550873242),(1043,8855000171860634304542),(1044,1585333595798208537),(1045,139104396075101),(1047,13872496542762679066649),(1048,1135043453391888414),(1049,11806479223652350386231),(1050,27649384508),(1051,132506721984687),(1052,4464580488031405129753),(1053,175930249584699),(1054,16309420062),(1055,8633913992245169733770),(1056,7708108006276379231926934898704443),(1057,4612122915974116999197),(1058,1020159311048953521966351392824),(1059,102816619511958),(1060,175929981149239),(1061,1589837195895308344),(1062,1139543212648317098),(1063,139102985822269),(1064,1139544862318485724),(1065,1441288232415461441),(1066,864757652734271518),(1067,14832705692),(1068,1292601819042373720),(1069,1589803657770450970),(1070,132506990731465),(1071,133057014022241),(1072,37782510941183411803840543),(1073,57128644878783260614418486),(1074,1693481561116835896),(1075,1139544860908855483),(1076,131953609941046),(1077,11585257889863274291250),(1078,132506655146185),(1079,7084252354570109820987),(1080,1117025214578606280),(1081,16712007896),(1082,13872496542762007986201),(1083,113643639274792352479641625),(1084,9187577558973267247304),(1085,1058442130840731787),(1086,684627416971264024),(1087,12953452704),(1088,131954348769440),(1089,1966110),(1090,8892393559566422908983),(1091,131957100331066),(1092,103916131205270),(1093,1094477526070411414),(1094,134156727894237),(1095,4612122917624928018491),(1096,29319808829440772280672285),(1097,16106864687),(1098,1288077324264357913),(1099,1094498968359362743),(1100,10551947467966604615705),(1101,1292583126337929242),(1102,1292566082363932698),(1103,252231819058208790),(1104,1441220604597829661),(1105,136905372786864),(1106,133603280773274),(1107,3394610777814538117142),(1108,252231819058208793),(1109,1022419930287661190),(1110,16443203754),(1111,873801142584434822),(1112,12765709902292852490266),(1113,3579082731499056414746),(1114,35063091961364546388115530),(1115,128654538793115),(1116,1062978718233125003),(1117,1099011914909311159),(1118,73449401725068868234485894),(1119,72846525446946367144100034),(1120,4612172457769041363003),(1121,3579078226248617910301),(1122,1396214294534086678),(1123,1139516820946133145),(1124,1121530463943147736),(1125,396364601467592726),(1126,3247018808627060531226),(1127,4612208495364301086808),(1128,7158178969948368552070),(1129,238052388118583),(1130,601707472791141423951973163142),(1131,563003285641371677),(1132,1121530462130856089),(1134,1085473625686270105),(1135,139104060145757),(1137,480377259277109102104450097290),(1138,1035929081647349934),(1139,1990851),(1140,133606435250386),(1141,16107552814),(1142,1288077325875011610),(1143,824254950485975175),(1144,37481017459632091190362178),(1145,10588976081698453446681),(1146,8929309605296813834354),(1147,136905506963639),(1148,3579082731499056414794),(1149,391858252255846422),(1150,9150666051479267770566),(1151,1292580927314640918),(1152,1121530463808970968),(1153,1116992773347090489),(1155,11437373169657520209951),(1156,106114683740217),(1157,869297544366366874),(1158,1062978719844040904),(1159,1058448728716075162),(1161,1035931830493569198),(1162,101167352135815),(1163,1121530462130938039),(1164,15704318048),(1165,123616354697175889837572121),(1166,10551947485560401289245),(1167,128655745876015),(1168,133605831123122),(1169,391843957598208031),(1170,571996609764109550677930729494),(1171,16443203738),(1172,136903694672038),(1173,83017490432031),(1174,16241279089),(1175,13651113095329869389874),(1176,238050106335263),(1177,101709187899418),(1178,1058470720290775182),(1179,8892393559566422908984),(1180,132504104624303),(1181,11437274089915626496022),(1183,391848905467682847),(1184,873796744135131270),(1185,96218677297287),(1186,8929264572052876419243),(1187,940939013525403965817992208413),(1188,1139544860908806301),(1189,12618009843415447429145),(1190,7158183480145401471146),(1191,1121528813870047398),(1192,10201784459),(1193,1625854446699905090),(1194,544983389170819097),(1195,12618117929806504124441),(1196,103674724075314193145274424),(1197,12765709902292852555850),(1198,13651113095330674655303),(1199,132506923581645),(1200,7626953570371634206016490371997718),(1201,226507516026905),(1202,157788039290905),(1203,157234122448925),(1204,9335151511563212128460),(1205,138544975421470),(1206,136903694680181),(1207,12765709898993713274909),(1208,139104396075228),(1209,8670811988390866698375),(1210,103370241644737440403423254),(1211,14020088505352482938909),(1212,4464548965583463874585),(1213,113652309244507547402813528),(1214,1139532215182966941),(1215,35738154688538),(1216,8892389113699478601922),(1217,14564352155),(1218,7158124924003725492367),(1219,19194372127),(1220,134702725046426),(1221,6752296554381175873682),(1222,1558361475721682970),(1223,176477455179807),(1224,123615100291544634567647238),(1225,309521584070549423609117614102),(1226,139104530219186),(1227,307039356319764441765379588124),(1228,1040455772025577647),(1229,3210102802479893921814),(1230,4612208489316651565116),(1231,21476384833),(1232,133605831155925),(1233,1139516821147566234),(1234,9002812801486598889555),(1235,157236001693727),(1236,846779546028187787),(1237,1585335794821431325),(1238,15435915360),(1239,12550750362),(1240,100067437764751),(1241,139104597278905),(1242,1121530462130888874),(1243,1058449279075721355),(1244,1058449279075868826),(1245,102816082509963),(1246,9298240006267967471818),(1247,1135039612953878729),(1248,139104395132958),(1249,1094477526137757831),(1250,76473450479681262095704120),(1251,1094503917571219669),(1252,1139547611097555175),(1253,1044962122311057582),(1254,1139544862318362829),(1255,12282282134),(1256,86749614864629408065093692),(1257,21476352065),(1259,1121529914053157048),(1260,14564352146),(1261,1121515617918664857),(1262,136905372786904),(1263,136905372664009),(1264,4243142982560129671199),(1265,139104932921527),(1266,139104597278907),(1267,139104932823227),(1268,842273746773524627),(1269,1414228693244788762),(1270,136903694917815),(1271,1292581477406097430),(1272,102816619405466),(1273,136905372786883),(1274,76169411005133513872982042),(1275,136905506881719),(1276,75264524642054433703206971),(1277,1121528813870129327),(1278,23689961528),(1280,436899747295928376),(1281,1094478076094898330),(1282,136905506832571),(1283,1040432681274695830),(1284,8523413684433464967302),(1285,227052842377241),(1286,61816607172050968150277726847409750098),(1287,103375185313604048742178901),(1288,8670987639222433071242),(1289,127008157278374),(1290,34760011924705551143452694),(1291,69521204522110359302250644),(1292,12550873115),(1294,1139516821147631786),(1295,19194404895),(1297,4612122900030191558685),(1298,1139544860371943580),(1299,9335137998015013806255),(1300,188022327369750),(1301,63140865398124028221031242144504447042),(1302,127005405601927),(1303,1121529914053157080),(1304,9335137998014409965762),(1305,129206173147179),(1306,13557153863),(1308,190767348006934),(1311,1121528813870399654),(1312,136905372827849),(1314,1085494519024451751),(1315,292764765795901465),(1317,12617969311018801094687),(1318,1135039063265132714),(1320,136905574211810),(1321,12885827648),(1323,34760196396652087829258266),(1324,824256599484997767),(1325,824256600088977543),(1327,1094503917571063974),(1328,12550873258),(1330,14832787602),(1331,71636972226322262748463242),(1332,138548934877277),(1333,837755298839748666),(1334,6715317457704702402614),(1335,1966170),(1336,9297978721614351261750),(1337,10201473048),(1338,1139544862251368636),(1339,76473561182700542774075563),(1340,9335133471323024908448),(1342,1058470170803527855),(1344,15237406969485557424159),(1347,100616522227742),(1349,1121530463741853880),(1350,16443203723),(1351,1053944579198673062),(1353,139104932954299),(1354,139104932995102),(1358,9298239962829606625341),(1359,1292583674616979482),(1360,139104126099486),(1361,1139544862318485692),(1362,1094503917571219657),(1363,9150404799260976144438),(1365,139101174423728),(1366,16644243545),(1367,130305752514731),(1368,134702523932838),(1369,1089954680358510679),(1370,7121289990348647178270),(1371,96768768655499),(1373,129208119345182),(1375,103366643630227),(1378,134705946517679),(1379,1040455770549117094),(1380,106115490046128),(1384,133603012305062),(1385,1540294300922478614),(1386,1540364119910842390),(1387,1135040155125456982),(1388,8892389110399600918592),(1389,121506840666264),(1391,85772310036623),(1392,9335137998014611202235),(1393,139104396075184),(1394,13651113095330339184727),(1395,1089956880120168541),(1396,7121289990348647784615),(1397,103367400738063698075312153),(1398,8670843516337842946223),(1400,1425515),(1403,102816686727318),(1404,842274297670328455),(1406,131954281111616),(1407,8855504632750777385130),(1409,101167351849095),(1411,842274297670353043),(1412,846779546565165203),(1413,102816686727334),(1414,128655746777152),(1415,1040432681274720431),(1416,15237528568874922598422),(1417,15435964446),(1418,62679277158430),(1419,11437499272096421175318),(1420,139100771729562),(1421,9187564043226314096814),(1423,101167352037523),(1424,15705358383),(1425,85765866643483),(1426,157240632238111),(1428,139104932995265),(1430,1035908187906162735),(1431,1139544861982597307),(1433,100065758928919),(1434,8633913992795529732231),(1435,85768014356507),(1437,102264782405655),(1441,100617260572822),(1442,139104530219195),(1443,1441187618913443865),(1444,138554573168781),(1445,16107004000),(1446,16108044384),(1447,134703195054263),(1449,1099011913835569335),(1450,9335169524304802824289),(1451,925782),(1452,15053106169082507141186),(1454,828762947891437703),(1455,1040432681274515591),(1456,127008761045127),(1457,9187523495984113320089),(1458,1080949679992332315),(1468,1121530463808970936),(1471,8560329705971848175787),(1475,12765583798204147130397),(1476,2398342472748662759446),(1477,132506923409578),(1478,16980345011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076577 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec17a83d30721 0x8f45ab86af003e 0xe4621b8b2e85eb 0xe4435a839b07ed) (w 0xe441cd86b315ae 0x101424182f507ea 0x18dc5ab86af047a 0x24340fc4391803e)) (q (w 0x8f430d82f507ea 0x1abc202839d02e6 0x7e20b9c39116ae 0x19a43d58601117e) (w 0xe6c359839102e6 0x2d5c357867f003e 0x5ce202823d0c36 0x8f40b9813d0d55))) (q (q (w 0x20941e988b682e7 0x186a0fcc47714c2 0x29c532423d87d2 0x10b417ac8670826) (w 0x104a1c8c229031a 0xfde053818d14ca 0x7c0b9842d08ce 0x1c4a202c01f045a)) (q (w 0x1cdc356448385da 0x15c61f583e90d56 0x1aac1b4819b0821 0x5cc1f486ad07d6) (w 0x182e112801e8c03 0x1c4e22e83ab0665 0x1a9440985e3018a 0x1394273851b0f66)))) (q (q (q (w 0x904273c5c10d6a 0x84420287198456 0x1c6e3058669003e 0x113c18289ab0d4d) (w 0x1d4e20286b50f56 0x104c16083350d49 0x243c05f828f02e6 0x1f24272851b003e)) (q (w 0x1e441fa819b0482 0x19a41088b570d5e 0x1c6c35681450c16 0x180600f860100ba) (w 0x5cc30083690759 0x18060d2871b0d5a 0x127c38a8aad0889 0x4cc41280bf01fa))) (q (q (w 0x9340e385e303d6 0x1acc3008397003e 0x15c62b881728c17 0x18dc22088d30af1) (w 0x15c2220c669072e 0x5cc2208419031a 0x11063d586b3003e 0x22842e08a2d0b69)) (q (w 0x178c07f870109ca 0x22940a280bf074a 0x1eac220805d129a 0x5cc33f860b0cd2) (w 0x2d5c35784050d6a 0x1f72220c601003e 0x15c62208b5707d6 0x174576836b0ea1))))) (q (q (q (q (w 0x19fc220839b0ae2 0x7c0b98b570d5e 0x5141b544418c02 0x6343a885718412) (w 0x5cc1cd87dd027a 0x2d5c3578601003e 0x1aac1b48416827b 0x56c0c680b507d6)) (q (w 0x182e300801f02e6 0x1a9c352833d0661 0x106428d84130582 0x1eac121828709ca) (w 0x5c40c680bf0cd2 0x1acc305805d114a 0x180422083f5027a 0x1abc20286b502e6))) (q (q (w 0x139a09ec01f16ae 0xa0c46a85c10442 0x7c33f87ab0486 0x5cc1b486ad0cd2) (w 0x2762220c4050d6a 0x28bc2148a05014e 0x8240b083930882 0x105c0c68171027a)) (q (w 0x7c0b98b570d5e 0x110410887188883 0x5cc20b83690d5a 0x5c4334801f080a) (w 0x38a220cb570d5e 0x5cc27386ad031a 0x90427587730ea6 0x69420286690422)))) (q (q (q (w 0x68400f822b0b82 0x38e5ab86af02e2 0x1104071838f0411 0x7e00f8173031a) (w 0x272a071c6ad047a 0x4f40b986ab06d2 0x186c1f580e3003e 0xff4357401f803e)) (q (w 0x7e00f813d16ae 0x292c58b843d088d 0x1e6c29184cf0136 0x38e164851f0ac2) (w 0x7fa09ec7430cd5 0x5ce10d89771466 0xbf211ec9710c91 0xaf43db438f8846))) (q (q (w 0x108e0a286e2880b 0x222221eca4d0dc5 0x1a5c3d34441830a 0x154a273c4410246) (w 0x2c2206bc0d501ae 0x6143e085530846 0x48c2738441024a 0xa601487ea8847)) (q (w 0x108c0e2c1850389 0x139e188807e8847 0x108c0e3892b0bdd 0x19d22a9c1df0cea) (w 0x17bc1088225092a 0x108c044820f017e 0x10c471420f830a 0x82410681bd02de)))))) (q (q (q (q (q (w 0x10e2118697041e 0x1b8a107c5531615 0x10c0a2820f024a 0x131c164832c8087) (w 0xc041b085e4841f 0x734325432d898e 0x4f432944238cc2 0x1afc068865c827b)) (q (w 0x154e4d686ca892b 0xa52184c3091131 0x1e5c58b429583be 0x180651884148ac3) (w 0x16ac37c89db08a9 0x1a6c0e381cb039a 0x186e04d86b08c17 0x18de0e688a30df1))) (q (q (w 0x1bca2a5c2990a95 0xdb425e83e3109a 0x68c12746978dca 0x1c6e0e58a468e33) (w 0x11ba3a1c8ad08cd 0x1cc56f446f8142 0x1e4e3d0894a8ea7 0x15b41f383d3101d)) (q (w 0xae229dc53b0fca 0xf9437947978536 0x9043bb84fc8f4f 0x1dde4ba866889fb) (w 0x1ac36947ab8cee 0x88e11186cc8f83 0x1f2633a8a9d0481 0x28a3eec96b0bcd)))) (q (q (q (w 0x184c35b480f800a 0x179c36785a10d4e 0x11f623e88ea903f 0x1ff2416c1450785) (w 0x1f0c1cc878b008a 0x8940c289150382 0x13c214ac1df052a 0x6fc58787cb02c2)) (q (w 0x10b423b8aab033e 0x25f2278c23308ca 0x2c0c08383bd0502 0x10840e180a111de) (w 0x8cc3e5819f0292 0x77c0df8b8d09e2 0x5c028887a8503 0x67c0a48b1f0502))) (q (q (w 0x77c0df82330f96 0x4c3fc853a8293 0x77c58f8149001e 0x9841368afe8293) (w 0x117c533428184ca 0x41c03680670352 0x5c0c381b10382 0x9c41558284877b)) (q (w 0xa040b281250246 0x1f2c555814902c2 0xaae278823303be 0x10b43fec36d0a95) (w 0x2c4083484d88ce 0x213422f81a901da 0x6243fe40b18382 0x49415583db0162))))) (q (q (q (q (w 0x1f2c0b08281077a 0x77c55581490246 0x2c627882330842 0x12942f9868b0d85) (w 0x17ca076c3630a6e 0x2ab4076414981fa 0x130c08285ad0d66 0xa5433086c3067a)) (q (w 0x1412076c0b10dfa 0x208c1f382bd0586 0x1acc04486e7114e 0xb3c0e08b0f0072) (w 0x69c083817903ca 0x3b419e869f0dba 0x198405886fd0d86 0x1312082c5f3052a))) (q (q (w 0x267403282dd0802 0x69e10d833d083e 0x3840f280ad0b59 0x148c04484990382) (w 0x2b60638b871046 0x93c0aa850d0d65 0x2b455682c103ca 0xcf42f984a702f2)) (q (w 0x19842e886fd0436 0x69c42d40ad852a 0x86c0d580ad1356 0x19842e880c70dfa) (w 0x1b0c0768105052a 0xb6428240ad8162 0x208c1a783e7053e 0x2c3c04486ab114e)))) (q (q (q (w 0xe451181790382 0x1dbc2f186a90b82 0x15f42e740c783be 0x5ea070c1790312) (w 0x3f42d885f10436 0x120407081c10112 0x14dc29782c9094a 0x31c18683631166)) (q (w 0x2d0a063cb3703be 0x22437d80e18312 0x1ad4459834f0592 0x31c29485f50ba6) (w 0xab439c81b1166e 0x31e0ef80b1015a 0x14dc252868b0be9 0x16bc05e86b506c6))) (q (q (w 0x4e43a6874881db 0x624091820106da 0x281c0bc8939030e 0x1c2c04481c10386) (w 0x120425281df01a2 0x178c082c3630a6e 0x5ee06380ad0816 0x251c16081550be1)) (q (w 0x2cdc2d888b300f2 0x14b428d85370902 0x1e61b1852f0f66 0x1e411887cb104d) (w 0x3b40bd830d020a 0x2c405681df018e 0xafc3ed407980ba 0xcf44098231049a))))))) (q (q (q (q (q (q (w 0x17405881df00f2 0x8c43e5874680f3 0xa5402e807903be 0x704044844a818f) (w 0x3b60ef82950312 0x3b432f82c90ca1 0x129406385b912de 0xd8c296851b0a6e)) (q (w 0x2c403c8663067a 0x1e42ed829500ba 0xa5403c8589052a 0x4e4147834480f3) (w 0xdb448c83c30782 0x1adc36485c50da6 0x1f8410288b8818f 0xeb40aa836b00e2))) (q (q (w 0x2c3c48a81c1018e 0x8cc118819b054e 0x31e14a81df0caa 0x34410081391315) (w 0x15ec2e282ad0d6e 0x1b4c080849d09ae 0x67c04484650bce 0x2c3c5038b1f02f2)) (q (w 0x31c3e584a1024a 0x31e14a865503be 0x1b4c108823101a5 0x34e0ef8aab049a) (w 0x21ec0c4836f0935 0x77c0928b0f1252 0x1e2c028845901db 0x77c39c81b10166)))) (q (q (q (w 0xabc07a41058d9a 0x20403683df1692 0x254408380a3077a 0x245409c89ea8103) (w 0x20207ac1231286 0xf24069824b020a 0x34407a87b3018e 0x40424e84d70d6e)) (q (w 0x1a1c0ef85e70112 0x25ba040c2950caa 0x69436985c5134a 0x24e43e58aab0462) (w 0x1adc353808102e2 0x40424e87d103be 0x1162040c5e70112 0x94c12786cd048e))) (q (q (w 0x31e0ef815b0a16 0x70450389390941 0x2060ef80c70102 0xdb405881610879) (w 0x24e40cd81891592 0x77c0e181c1140e 0x56c03c83cc8163 0x208a063c1710102)) (q (w 0x1abc069c2c9067a 0x1f6c35f85ef0de6 0x27da07ac747057e 0xa5407a850f05ee) (w 0x5c4044808102b6 0x8207ac0c70162 0x3d402f84330166 0x2c40ef824b018e))))) (q (q (q (q (w 0x14b44d585c281eb 0xc342f282030e02 0x1e432986a50d8a 0x2040ad8295015a) (w 0x3d4555824d0462 0x1e60ef80b10112 0x1e448b80b3020d 0x9340d282310162)) (q (w 0x3b203cc1df01ea 0x1ce4059801700a2 0xa240b88b1f0162 0x77c03c81250ff2) (w 0x262c01689448103 0x2c3c0c48b1f0146 0x1fe414480b10102 0x1e60ef8079024a))) (q (q (w 0x6941238a8b018d 0x1e42858253049e 0x21aa03cc15b03be 0x179c35b813b0efe) (w 0x19542d086a70b8a 0x2b603c847c8103 0x2042058c04500b9 0x1e402e804500f2)) (q (w 0x2c603c80b0808b 0x244c25783f51591 0x5fc5bc844d06da 0x184c35340b383be) (w 0x1e400285a1155a 0x2cc35b85e70d9e 0xa5403c80b10552 0x1cdc47240b3808a)))) (q (q (q (w 0x2c415480b30312 0x11602281df00f2 0xc0203cc1e313ad 0x2ce18780b1811e) (w 0x268c5c680e90095 0x29d2063c229143a 0x9c414d40ed884a 0x11602280ac81eb)) (q (w 0x2b6017802d06bd 0x225a082c0270269 0x4d600b84e304c6 0x73440b413b8732) (w 0x12409d417b8e02 0x5fe119813e8277 0x6c20d3c2c11501 0x3c29d41b183c2))) (q (q (w 0x18e12d806283bf 0x7a009c01303bd 0x256417f41df91da 0x80e498857883cb) (w 0x15ca102c22905e9 0x21542ec421b861a 0x92e3ba8808848f 0x94e2ee85e7047e)) (q (w 0x1892140c41910cd 0x2c4c2f742898466 0xaae42583d0852b 0x1bf42d7882f0c91) (w 0x8bc2da42af8da6 0xb6623f8758859f 0xb76591889d1649 0x18ba17ac2470be5)))))) (q (q (q (q (q (w 0x73437a43458846 0x1e421afc6430cea 0x26321dec3fb0776 0x29c02b43c1817e) (w 0xf7e0c6822507b7 0x6340d181a107b5 0x16e4110866287b7 0x10b42ba44218fe2)) (q (w 0x10f64b185ae8847 0x291222cc98502dd 0x85c460445f82ca 0x25040a3845888fb) (w 0x281c5878125013e 0x12b400084fe8933 0x1e6c19a83030a0a 0x127c1a083430fa2))) (q (q (w 0x3443858823093a 0xcf4428867a8003 0x1ce400b4335866e 0x1bea1a0c1e10362) (w 0x26c2f544ad95ce 0xbcc31544af8c7e 0x7ec022801e8987 0x13162148a5083f7)) (q (w 0x13c617f879d0895 0x13fe2c681d90be5 0x126024814f0e79 0xa1a1ebc2c907ad) (w 0x37c1044287839a 0x142e116818d027e 0x822286c39900ad 0x16e229dc20d0ea6)))) (q (q (q (w 0x2c8c32980c5166e 0xcc651c83308aeb 0x135c58b89090ab5 0x189624f847b093a) (w 0x135c2ad884f088d 0x72c335462b8abe 0xbec4d746518b3e 0x17cc188858c85f7)) (q (w 0x9f427b84888d17 0x123c05782df00f6 0x4044aa849f00ca 0x22c454801d0622) (w 0x7a45af401d83a6 0xb7e0d189b280cb 0x1cde16381a10f7d 0x1d1e31d87450bcd))) (q (q (w 0xe223a4c7910009 0x7a45ae4389844a 0xb2407188148e9b 0x271c552827681c7) (w 0x6fc0728b8c8ea7 0x1f6e02280328f3b 0x1723f0c045123d 0x1143c487e10fe6)) (q (w 0x11406885dc8fc3 0x165c0bc8a588fe3 0x129424088950402 0x2b623fec139008a) (w 0x19da40bc337067a 0xb2433c830513ee 0x205c40a880906c6 0x14dc02281770cda))))) (q (q (q (q (w 0x14c0b6864b0ffa 0x1143c481231286 0x17743fe85230fc2 0x48c4a1864b0cd6) (w 0x19aa3f0c0450f12 0x192c3f080450fe2 0x1f6c02e47e1808a 0x25ca3f0c7e10fe3)) (q (w 0x1e243f887fd80a6 0x1fc602286690fc2 0x1e3a40bc045161a 0x209e022836f0222) (w 0xf6c1538275007d 0x296c16a82ed05e2 0x1144e1819316a6 0x212e4e181a30246))) (q (q (w 0x1f843f88817104e 0x1f8602286690f12 0x1ab42f688950b4d 0x1b6c57286a88fe3) (w 0xdc61bb83710d72 0x16121bbc30d05f9 0x16160e281230252 0xac354c1e31615)) (q (w 0x1ffc4e145858b0a 0x2c84005811106de 0x61448a47ff80ba 0x12fc58884e4902f) (w 0x90c21384bd0a82 0x22440b81c70376 0x714556836b001a 0x3c00583410246)))) (q (q (q (w 0x444425836e8377 0x1f842c287ff0376 0x13620ddc00b001a 0x184c2f744d9808a) (w 0xf942d486af0de6 0x2ab402e84d90e76 0x9415c83b9000a 0x14556881f038a)) (q (w 0x4a41418a5f0ffa 0x4a435481110376 0x1aa40f18af8838b 0x109c49a8a6089b3) (w 0x4144e18193015a 0x1692056c00d0376 0x1aac37285eb0c26 0x2b455683eb0d76))) (q (q (w 0x17400281c509b2 0x17ca056c1bb0ffa 0x1be436185ad15d6 0x1f1404041058d66) (w 0x3ca0ddc8130842 0x67c153804501ca 0x48c1c081bf033a 0x1632079c0ad03c6)) (q (w 0xaec18782b107f2 0x10840dd808100d6 0x340fd87e101e6 0x6fc0bc81c30112) (w 0x2c09180ad03c6 0x78c0df819f0f3a 0x206091874d0246 0x22542d440f3800a)))))))) (q (q (q (q (q (q (q (w 0xcba0ddc5ef092a 0x197432c81c58736 0xec215dc3e507d6 0x4460e281110102) (w 0x27ba197c0810a8d 0x16a40dd82c9011a 0x88c37986bf0bde 0x7ec08880f3065e)) (q (w 0x1c2a088c1c5015a 0x4820ddc7570e06 0xe1435d41c5860a 0x14ac10b83eb150e) (w 0xfe61d986ba865f 0x3945c6832f0575 0x343f08111033e 0x20402e80ad0016))) (q (q (w 0x2197c91501e6 0x1b542f586bb0fde 0xa6c1d483eb0d1a 0xc8415d82750a56) (w 0x113c3ce844d0516 0x7ec0058111033e 0x3cc040805d015a 0x2b440e18089122a)) (q (w 0x187458182b9065e 0x14ac1fc85ea8003 0x78c000408187d6 0x3ce00587f28003) (w 0x109c03a80711115 0x22e2088c193112e 0x14440342bb8532 0x4bc55b432f8016)))) (q (q (q (w 0x5c43c881510016 0x136615f85c487f3 0x2112295c8ed0b61 0x151e28b87a109da) (w 0x1d5a0cbc0a1032d 0x22c38545858eea 0x1aa60cd87788c3b 0x1faa03ec07d0d91)) (q (w 0xc3c47c47038286 0x1dd60c484268e9b 0x6da3bcc22511b9 0x49c43e87a90116) (w 0x20a42ac479d822e 0x14c06a809110fa 0x11ec296879d02da 0x35450f849f0e02))) (q (q (w 0x1fbe51685388f3b 0x3543f781c70f39 0x28b43e3479d874a 0x26a406a879d067a) (w 0xe940ad890b0412 0x1f2c02287791272 0xaaa3cec453044e 0x1e7408342ab862e)) (q (w 0x7b43e5479d8ef2 0x1e7643f879d044a 0x15623e3c3e10ddd 0x51452647ef80a2) (w 0x1ff600285aa8fe7 0x4743728b7902e9 0x18a424f847b0372 0x191208ec0450c8a))))) (q (q (q (q (w 0x4023ffc0451152 0x934045819f023a 0x17c43ff81d30df2 0x6640cd864502f2) (w 0xa0c2a8411d808a 0x47608e87fc8fff 0x219a3d3c7a70c51 0xcdc25682290e32)) (q (w 0x1ff655986b0895b 0x3a457086fb07a2 0x1c04376852d1216 0x17c4367875907d2) (w 0x16ac0228645076a 0x47400287a70d82 0x287c2f840e98c52 0xd8c29b890b094a))) (q (q (w 0x93c0f686f9062e 0x47400285ab044e 0xd3a08ec6cf01d2 0x114322808b0ffa) (w 0x17c436786c10b56 0x476002811d0b9e 0x1bec11387191291 0x47419b833d095a)) (q (w 0x3a607486c10d9e 0x153c448801d11e9 0x16ac3588ab30f3e 0x3440228645000a) (w 0x1b3c1f286f307d6 0x17c4074865f0d82 0x118437c40e98c52 0x1b94074867703b2)))) (q (q (q (w 0xd9a08ec62907d6 0x110c22282e512a6 0x1dcc1b184610df2 0x90c27484eb0e2a) (w 0x1a6415e87fd023a 0x3a433b85ab0db6 0xfac37282bf0de6 0x1b3c2d580350c52)) (q (w 0xc5c38b4035800a 0x29f40638a7881d3 0x90433b40c7828a 0xaf60b8879c823b) (w 0xb9601580250e69 0x15444a0806d121d 0xd9e01a82e50d36 0x2d8a1dac1d3036d))) (q (q (w 0x22b422643e983de 0x259a256c14514c2 0x4722bdc57b0efe 0xc44058411d82e2) (w 0x20bc18b80608163 0x7ac37c85ab0d9e 0x1143e5864503da 0x7fc10882170cee)) (q (w 0x1c0426b87150a5a 0x18601a849d093e 0x1912314c0ff0be1 0x3f2254c4a90c6e) (w 0x184314461b8c36 0x17c2030c92d0de6 0x12a425e461b8c36 0xd411f81c715c6)))))) (q (q (q (q (q (w 0x191423f861a847f 0x8fe11f8677008a 0x8fc08ec11d0069 0x7fc26e84d509ca) (w 0x191211fc0610df6 0x2a3c25e81250c36 0x119a254c03515c6 0xe7413b897d086e)) (q (w 0xfec1fe84bd07b2 0x84434d87f515c6 0x7ac23d8348886f 0x2a3c2548117093e) (w 0x71c022864515c6 0x10dc33b80350f96 0xa1c32243498422 0x67c58786f9050f))) (q (q (w 0x12f420c81a30866 0x10de01a897108d6 0x10640cf81bf050d 0x1be40b08aa308ee) (w 0x21745208697097a 0x19dc34d843712fa 0x186a143c03502e2 0x182c12184e50e02)) (q (w 0xdbc25e87630c8a 0xa1c1fa83d307b2 0xd240b886770fea 0x7cc01a823f0422) (w 0x217c030c0610df6 0x7a40e0423f8d9e 0x173c115865e850f 0x15421a4c0c501a2)))) (q (q (q (w 0x82c25e8a2d0316 0xd4400869b15da 0x34432f80bf0692 0x78450343498d82) (w 0x23404d85ab0c8a 0x2dfa21bc0350112 0x11ae4dc820d06de 0x62c1b787ff0729)) (q (w 0x82c4dd89b902c2 0x173c32f822b041a 0x2fc01a80c501a2 0x26e21a4c6c10692) (w 0x3442e7865f0456 0xd2425e86c1018a 0x1be21a4c035017e 0x12b432281170fbe))) (q (q (w 0xad41fa88470e6a 0x51453e882d06ce 0x5c433b86b10a96 0xd437283e30de6) (w 0x11f21b3c36d097a 0x1a5c1e486fb067a 0x197c03081390786 0xd40b8867706ce)) (q (w 0x1bcc25e836d0692 0x1b9436786c107c6 0x5ac15a83c686cf 0x514030865e88fb) (w 0x1bcc1b3847d0272 0x1b941b684bd07c6 0x197a030c349006a 0xd2401a8145047e))))) (q (q (q (q (w 0x117c42f423f8272 0x8fc0b5816908fa 0x5ae3678061006a 0xf4419c833b0649) (w 0x1be41cb830d1012 0x14b434c88a307fa 0x23b424f87010e2a 0xf8409286f30c8a)) (q (w 0x5ac1b786ed158e 0xd436786c10d62 0x1be20b5c0610692 0xc14559830d0196) (w 0x10143cd8a0e8197 0x10dc06580fd093e 0xfb428086c10d62 0x1a641d486cf09e6))) (q (q (w 0xde41a4815b0db6 0xd601a83ef00c2 0xfd410888df0df5 0xe3408e83d106c6) (w 0x1c0413c84e50a5a 0x10dc06580fd09a2 0xdbc36786c10d62 0x5ac0308349006a)) (q (w 0xd449686f2806b 0x6643d640358be2 0x1f141a3840480c3 0xfd43c840cb842e) (w 0x9c41ec8870823b 0x8fe5308b0e82d7 0x4940c8866708b1 0x51411f8045028a)))) (q (q (q (w 0x8fe0f089508323 0x1143c48b0f0f5a 0x19ac08d87aa868f 0x19e420983110693) (w 0x19a42cb81e30346 0xd1c038809f0bba 0x2c3c02281910c96 0x19b21a3c7ad0112)) (q (w 0xc441714367861e 0x19a41cb81e30cf2 0x2841c985dd0b2e 0x2240e38347005a) (w 0x49402287ad161e 0x1774046834885c7 0x1140c886690c96 0x646022866906ce))) (q (q (w 0x65c33381e10931 0x11430a81910b2e 0x6440c482e28323 0x1d920c8c0450c2a) (w 0x6ac171c43b07c2 0x6441b7867306f2 0xc342684347808a 0x177433680d10693)) (q (w 0xd9e33c86690cd6 0x192c4e78089068e 0xdbc4cc8279024a 0x61402286150322) (w 0x5c15385d6880b 0x10de02286670286 0x10dc325808906cd 0x9e420287ad005a))))))) (q (q (q (q (q (q (w 0x4940c8836f1332 0xd1e1a380450c2a 0x18541a380510fd5 0x139c2ee4367808a) (w 0x5c04f86690b2e 0x9e4333867906ce 0x6441b780291332 0xb8c0228615068e)) (q (w 0xdbc33983790356 0x281a014c0450322 0x1854014806180c2 0xf843394029808a) (w 0xc02171c0450322 0x19e418884450fd2 0x1e6c171867500f2 0x165c080849f0e2a))) (q (q (w 0x19a4044809f038e 0x1e240ca87ad161e 0x185402980510bba 0x2c3a171c029008a) (w 0x11452943478312 0xd1a1b3c0450cea 0xa40c487ad047e 0x19a211fc0450c2a)) (q (w 0x20fc5a985dd0b66 0x78433c8597047e 0xd9c1a380790346 0x64430a812505c6) (w 0x104a014c0450052 0x169a03cc2f905da 0x85c420419187c2 0xb8e1158398847f)))) (q (q (q (w 0x1eda176ca5f0069 0xd217cc3390676 0x10b410241d183a2 0x8a41268825040e) (w 0x10b453b42058712 0x8a410281710712 0x9941308a7c840b 0x11640b2838a840f)) (q (w 0xee41b68207028a 0x29d40a287e3018e 0x5c41028229165e 0x5841ee86e2818f) (w 0x2b14456843306de 0x31e1028171018e 0x9444128adb05bd 0x31c114824d03d6))) (q (q (w 0x6640ba81ae818f 0x40a0b2cb29018e 0x8a40b2820b15b6 0xfac31f410393ce) (w 0x59602280c700ba 0x8a412781f90dfd 0x79c02e4175818e 0x7600e807e835f)) (q (w 0x3741f585eb0dce 0x2ab40ba805d020e 0x31c022801f0206 0x5d619b828080ff) (w 0x31c02e807f03cd 0x2e3405a407f82ca 0xd8c321833715c2 0x404380852d057e))))) (q (q (q (q (w 0x2a9c06382290bb2 0x18ec0818045003e 0x2d60228133008a 0x144a0b2c1f91101) (w 0x179c2f283d702ea 0x1b0a0bac58d1382 0x167a00ec01d0c26 0x5d400ec01d0bee)) (q (w 0x11400f810701ba 0x2ab405a807f06f2 0x4cc1c880350206 0xc443614175808a) (w 0xc0418182c90b3e 0x16840478ad483cf 0x5d60ba888283f3 0x7c1c8801d0069))) (q (q (w 0x40c556807f06f2 0x37405a80451666 0x59200ec175020e 0x8a400e824f018e) (w 0x266a00ec0c7000a 0x10341b7407f81a2 0x2d6022839b1636 0xd2081c62501f9)) (q (w 0x5f444f40ed81da 0x5d601b868e82cb 0x81631583371045 0xd2114c3370c55) (w 0x267c3f1424f9192 0xf8c37a81710cf2 0x5a407f870109ca 0x944423812e84a3)))) (q (q (q (w 0x23b2128c00d06f2 0x1b9c3d68647153e 0x1cc03680bf04a2 0x1f8c10886b30be6) (w 0x3542e886d1067e 0x90433c40738d86 0x5e41048211044a 0x1c0423d84e50372)) (q (w 0x1dac2f94209893e 0x94611286790422 0x9441064281900a 0x45c104814884a3) (w 0x94405f82810c8e 0x250c3f7816e8293 0x1ce12880730292 0x211c323809b0d65))) (q (q (w 0x1ce2f980730112 0x5262dd88910cd5 0x19e42cb8305039d 0x18c40a4830d061e) (w 0x19e20a4c66d0cd2 0x19a4182830d13ee 0x52433584030ad6 0x5262ee866d0b76)) (q (w 0x8263e887b30e25 0x15e44ab881b10e9 0xd40c9810f0a2e 0xa061b484c484a3) (w 0xd20c4c1890069 0x63c01a418d831a 0xafe2148034831f 0xd216fc42f0069)))))) (q (q (q (q (q (w 0x104401a4311885a 0xe2e207803486cf 0xd21c8c4130069 0xffc21c436986d2) (w 0xdbe1ff836e8733 0xd2201c4250069 0xffc16b42d385a6 0x64e0c9803485af)) (q (w 0xdb20cac1950069 0x143c01a436d87fe 0x103e38f8034880b 0xd2208c9210069) (w 0x27dc01a44138b7e 0x10a64d08034884b 0xd2216c7510069 0x29c01a442f8892))) (q (q (w 0x10de45d8034814f 0xd221cc73d0069 0x239c01a4449932a 0x12b65a980348953) (w 0xd225eca050069 0xb1c01a44c5968a 0x13563df8034858f 0xd226dc4db0069)) (q (w 0x109c01a44e791ee 0xc5618a8034884f 0xd2279c83d0069 0xeb401a43b18762) (w 0x37e06f8034875b 0xf1209fc13f0069 0x16d401a43c587fe 0x143e45e80348a03)))) (q (q (q (w 0xd22a8c8a50069 0xb3401a447588ea 0x105e20b8034859b 0xd2206c40d0069) (w 0x280c01a43f787ee 0x5560aa80348ad7 0xd22d5c88d0069 0x222c01a4135826a)) (q (w 0x4ee09d80348b67 0xd2285c50b0069 0xa2401a42cf859e 0x108e21180348513) (w 0xd21edc3db0069 0xf7c01a40498092 0x16d63eb803487bf 0xd21c4c3890069))) (q (q (w 0x1d4c01a45bb8eea 0xdc61ff83708b7f 0xd2082c3ff0209 0x44401a45cf8e6e) (w 0x11ae1ff846a8223 0xd21a3c3470069 0xffc0fc407980f2 0xffe313803483f3)) (q (w 0xd20bfc17f0069 0x73c01a45d7945e 0x3860708034839f 0xd20a4c1490069) (w 0xa0401a45f191d2 0xa060d18ab0806b 0x1b4a2e3c5c70da1 0x234410640bd817a))))) (q (q (q (q (w 0x1df42be442f885e 0x5445c6820a8afb 0x119c1ec853c82a3 0xf2c35b453d88d2) (w 0x20243d884c68797 0x1af2305c33f061a 0xf843214407880e 0xb2447946158c82)) (q (w 0x74324461b912a 0x189e1b485aa8c4b 0x18fc314c3e30c85 0x18de0e387fa8c57) (w 0x18443f983690c7d 0x190c1f2861507c6 0x19161b487f28c23 0x198432a83450435))) (q (q (w 0x128c44885da8cbf 0x7c2dc86530caa 0x171c2e844a38356 0xf3e1e7845c8b8f) (w 0xd6233bc2370c45 0x821acc4c30ec2 0x5d234bc4330466 0x140a0bac26b074e)) (q (w 0x84c20e4699861a 0x111e4b68446883b 0xa234dc8a3063d 0xcdc0f240338066) (w 0x1dcc1b181f88d63 0x208436845158a2a 0xc3c154844e8d83 0xf8411142a9860a)))) (q (q (q (w 0x81e1038aec8d9f 0x19ea1cfc39f10e5 0x8fa36dc42110de 0x1d7211fc4ed0afe) (w 0xc3438b424b8496 0x54051457f839a 0x434546e5801e 0x25e20d6c539035a)) (q (w 0x7942fa87dd042e 0x2b42f984ff0bb6 0x28c2c681ad0002 0x1774160808912a2) (w 0x29942f385e3008a 0x7840df41ad80e2 0x17d44288b8d0972 0x1e8429684f307a2))) (q (q (w 0x178c2f9830d05fe 0xbbc0d688d90bce 0x276453282d505ae 0x1c416080890bca) (w 0xbfc3d18444835b 0x17cc27f80e8837f 0x1c2c068889a81d3 0x1bb6596805c8d17)) (q (w 0x42c55680f109e1 0x2b41c0804f03f6 0xb0404480a30002 0x9d453281ad008a) (w 0x3c603882d505e2 0x2842718941084d 0x1c413182d701e2 0x6f41b584268143))))))))) (q (q (q (q (q (q (q (q (w 0x1402882b881e3 0x5ba085c0a112a2 0xa6402687eb01e2 0x254400280510216) (w 0x13603882d70142 0x28635b868b0ca9 0x7ec13c82c111f5 0xadc381800481e3)) (q (w 0xb5413984cb01e2 0xb405181ad0112 0x1e32078c04d00e2 0x1e04177843700fe) (w 0xb0404482d505ae 0x1dbc2718279035a 0x1c4026802d01e2 0x1fe29486fc809b))) (q (q (w 0x3c636d84210c95 0x112c050830d13dd 0x5e43548883094e 0x36c027841108c6) (w 0x250c17283bf155e 0xa6c176800510f2 0xb0404482b9051e 0xac00580a5003e)) (q (w 0x1340548025005a 0x9cc16b8a6513b2 0x1c416a82ef04ea 0x2abc1278870809f) (w 0xbb401282b9077e 0xac4a1802d0056 0x9cc052800505ca 0xb54177804f13b2)))) (q (q (q (w 0x13403880a905ae 0xb400587968057 0x134054802b004a 0x2e03882d504ea) (w 0x18e433586510ff5 0x18e4345862e804b 0xb613a82d48057 0x1a4430483570a05)) (q (w 0xed2026caf10d7a 0x228c097404f811e 0x14245a64071808a 0x15ec0be83668143) (w 0x77a054c169070e 0x4e40ff84dd08fe 0x6942e280c30152 0x89432a819b0462))) (q (q (w 0x179c31d86d307fa 0x1f2c108804502e2 0x2a63e582330aa6 0x45c3cc80d10d6d) (w 0x23742d0808b151e 0x71c0b885e70caa 0x18ec05080a90492 0x2a606380a1808a)) (q (w 0x2a436982bd0d6d 0x2863658b4b0142 0x1d72054c4190721 0x5e41058211131e) (w 0x2e22061c819120e 0x16405740c78136 0xfac58a4059854a 0x126206dc05d15e2))))) (q (q (q (q (w 0x177412384ff032e 0x42e0e3843b0bc2 0x66e3de828d0fcd 0x8942f381ed1569) (w 0x279c3ee41ad8bb6 0x25c51441bd866e 0x7dc48340978136 0x77e0e58b47112a)) (q (w 0x16fa04bc0970cf9 0x81a0ffc36912be 0x25c2ef4247844a 0x96c12c895a812f) (w 0x5c412186648493 0x15bc222839707fa 0xbf428b87a109da 0x93e12d8257061a))) (q (q (w 0x1a42131c7a112c5 0x95c1bb427387ce 0xf9430b427584b6 0x1314322428d8d2a) (w 0x2bc434842d586d2 0xbb6044828685af 0xbbe12487d304e9 0xd9e35082f18d0a)) (q (w 0xb5c1a381c7049d 0x19f404b86330d0a 0xd9a127c5d70d3a 0x1a7433e824f09b6) (w 0x1a0404b86330bae 0x93c12a81fe849f 0x534220804883ff 0x5321b3c1890f5a)))) (q (q (q (w 0x68c0d283470092 0x6241b382f70722 0x7fc12780970c66 0x146c12486848093) (w 0x2984326875709ca 0x1143328347038e 0x1a8434080970c66 0x7fc348804915e2)) (q (w 0xbdc3d68af08093 0x93c0c483110722 0x25c31984db0d22 0x23642cc40498092) (w 0x25c3198305061e 0x7fe2148412829b 0xd6a127c2730d19 0x11940c4823700f2))) (q (q (w 0x93c1e9831108c6 0x93e04b86330092 0x16f4326814d083d 0x11944be822d02d6) (w 0x1a0412d8255139a 0x9c4342867d0092 0x5aa138c24f07b2 0x12412782710806)) (q (w 0xbbc15f869c8093 0xe3a0b5c6810d0a 0x147c34e879b029a 0x5ac342824905de) (w 0x99c12b80490d42 0x1c00185ff0d12 0x2792001c67d0d02 0x100c0a688f9066e)))))) (q (q (q (q (q (w 0x19f4340825b04b2 0xbb42cc40078d0a 0x1a8419e874d0c32 0x95c33e8685000e) (w 0x64c340825b04b2 0x1a72003c0970c66 0x19f4340800705e2 0x8bc2de40498d42)) (q (w 0x2b4186813b069e 0x18cc34285df0cfa 0x1c34e8681012e 0xc9a024c0890092) (w 0x2fc342867d061a 0x1c34e80490b66 0x18cc12d825904ae 0x177a003c681012e))) (q (q (w 0x95c186832701a2 0x1c326825b04b2 0x139a003c6850d02 0xf84346869106d2) (w 0x1a5404b863307c6 0x19f4003869d0006 0x96c12c874e8007 0x1264e981c0800f)) (q (w 0x7a450384550519 0xc14187869d0b32 0x121c17e82750112 0x18cc12d82570cfa) (w 0x67c143416b812e 0x23434e8599029a 0x19f424383c504ea 0xc2ef86850d02)))) (q (q (q (w 0x19920a6c0970c66 0x25c31980450092 0x13b42af840902f2 0x9740a685170a22) (w 0x1a82024c00304b6 0x285419e864d144e 0x224340867d0d16 0x1a5434886170092)) (q (w 0x95c1f183e707d6 0x1a142ef825b04b2 0x126001836d0d1a 0x193434080070bbd) (w 0xf944e48694800f 0x26dc24b414d8092 0xc9c11780bf033f 0x1a74305830d0b7a))) (q (q (w 0x95412c8257029a 0x2b4340868504b6 0x1c33e80970c66 0x1f4c0b540078006) (w 0x1a0400386a10492 0x56c16b80490d0a 0x177c4c38a06800f 0x274c02480970c66)) (q (w 0x25c31980450cca 0x13b425280070c2e 0x9740bc84090aca 0x18da001c00304b6) (w 0xc3d68b0f0112 0x18cc02286650bbe 0x1240038617012e 0xc9420186788007))))) (q (q (q (q (w 0xb0c19d83350cf6 0xbfc1b183d106f6 0x19a418784d10eee 0x1c0438a879b0a5a) (w 0x1c2c3c7872b093e 0xc338866b01a2 0x1261158abe800f 0x14c02884e31156)) (q (w 0x23b442c867a812f 0x19a433c83ff061a 0xe4c1cd83f50cda 0x82c28080bf0506) (w 0x199c0b6818d0456 0x19ac0ad80290c62 0x22ac115842e8053 0x25c3338029024e))) (q (q (w 0x17741b4867315fa 0x25e11585508053 0x19720a6c22b0871 0x10d413b40438086) (w 0x4be097873482d7 0x1e4409c823105b9 0x7b41268211008a 0x172444e844a82db)) (q (w 0xb4c13b424983e6 0x113c1d089d9049f 0xafc0d0870902aa 0x2240e1813284ab) (w 0x95e1e886488387 0x23c212cc21709f9 0x96e001833b0672 0x1b4c05e82af06c6)))) (q (q (q (w 0x2f621d80ab0dbe 0xfac37883150dd1 0x1fc212ec15b15e2 0x129405f88b10756) (w 0x99e296851b0a6e 0x2bc41a381c70e1d 0xf0425642718cb6 0x85c20c82710ad6)) (q (w 0x14dc22e84570422 0x14bc3d9852d0a36 0x106400584ac84e7 0x16cc108845b04eb) (w 0x14bc3d982670ad6 0xcf4022803304e6 0x99c41d827084cf 0x14dc27680450066))) (q (q (w 0x2ab42eb86ce84cf 0x99c1b183050522 0x1f43554267867a 0xc142128aac80fb) (w 0x1c0427287c884e3 0x3fe2f7823901fe 0x110a139c7251011 0x5dc3c842778e52)) (q (w 0xa363f986e2850f 0x3fe2f78b6501fd 0x96a104c2090939 0x14b4221836307a2) (w 0xabe24f87010e2a 0x1b641af82d391da 0x3f216bc6f50c86 0x1c1433a42af855e))))))) (q (q (q (q (q (q (w 0x1bdc1638211046a 0x14b41b183d1066e 0x3f41a787010b9a 0xc4cb40fd8116) (w 0xbb600184f485bb 0x13e2134c00304d1 0xc3db42ef8006 0xbde00184fa85e3)) (q (w 0x28aa18ac00308d9 0xc28143278006 0xd6e0018990866b 0xdd2192c0030649) (w 0xc5ac435f8006 0xdd6001854c86cf 0x32a05bc003016d 0xc17c40cb8006))) (q (q (w 0xdde001869885f3 0xae2001c00300b1 0x7ea013c02f004e 0xa8c0fd402f83e6) (w 0xce022803280b3 0x142a151cb35151d 0xef41b543818622 0x7e60fc86a6871f)) (q (w 0x23b21dac04507f1 0x17ca1dec09b11fe 0x1852129c2f504a6 0x172a1dfc7e70136) (w 0x74c00143c187c2 0x78c03b89d88007 0x10aa03bc425080a 0x121424f879b0f82)))) (q (q (q (w 0xdb4044806d0ed2 0x61c0d88b0f0382 0x1ad4362800d0022 0x1443f5836c801b) (w 0x253a008c1470a96 0x4403b4147824a 0xf140008016878b 0x78c3518077001a)) (q (w 0xf660e68960878b 0x7bc227839f02d5 0x55c22e439f93b6 0x100445941578432) (w 0x9a40c180cf0676 0x122424584c1062a 0x6c02d82e900f6 0x282c246405b815e))) (q (q (w 0x133441781b700b6 0x22c45482d90aee 0x184c357405b862e 0x442045c5ef062e) (w 0x1254021808b0762 0x3ea021c5ef01a2 0x17bc021808b8e22 0x5a021c0450cea)) (q (w 0x97c1ca41838952 0x804068868285d3 0x26c0dc84c909ae 0x4e417481170a72) (w 0x60c0be801709c6 0xba60d5878d0f52 0x7ea0a9ca1102a5 0x26640a942e985d2))))) (q (q (q (q (w 0x97c27182e90c6a 0x2bc20a9c01704c2 0x1e1429c42e99332 0x1d9c34f87870836) (w 0x39c13084e313e6 0x155c3b786830592 0x1740228789026a 0x97c4cc814f02a6)) (q (w 0x6a2073c01709c6 0x1a1a18bc08303c2 0xc5c43e87210556 0x1d9c34f83990f0e) (w 0x114130826f13e6 0xde01b839709c6 0x10cc0f180eb0351 0xdc4de88fd13ce))) (q (q (w 0x39c115820b0f06 0x4d44cc814f030a 0x98412f826b09c6 0x54c0f9801704da) (w 0x98412f82b8806f 0x138c504839502ce 0xde01b801704be 0x1bb205cc19d0171)) (q (w 0xb2428e40e7806e 0x1e043b780d1067a 0x1e1c0a2878d0f16 0x14e401b80130ada) (w 0x4e0c180e7002e 0x5a40e381170365 0x8041088139049a 0x5f426684dd0ab6)))) (q (q (q (w 0x8dc4be853c806f 0x19ac068864a81cf 0x63c15f839081d7 0x68c0cc8390826b) (w 0x5f419e84de829f 0x8d42ca85af01a2 0x81a0a9c211044e 0x13642e64167844e)) (q (w 0x3ce05680f282d3 0x1af400e88610de1 0x17b402286410d5a 0xc941f9897a8307) (w 0xb1c23386ef0832 0xcec17782350a8a 0xf4416d833706ae 0x1e6c29682ff06c6))) (q (q (w 0x1d0424f87010e2a 0xd3c2e581830cb6 0x1904356809b0dae 0x67635e85ed008a) (w 0xc1418681cf0ddd 0x6763568379033a 0x12743d983e306e9 0x141c20c85cb123a)) (q (w 0xc3437781f1089e 0x1bc41ab8305060e 0x1ab436b801d0306 0x1af42f680450c82) (w 0x1720c1c19d0dc2 0x60c59086e3076a 0x141c2e54183833a 0xcc418680c50dde)))))) (q (q (q (q (q (w 0x26c00e83570a26 0xb242f680450c82 0x67635686bd0306 0xcfc0e388c70b95) (w 0x344411874506ae 0xb240ce865b02fa 0x1ab404d86bd0306 0x60e2f680450c82)) (q (w 0x134c10c83cf04d1 0x4c418381dd021a 0x2c5c0dc880906c6 0x1c043d9847b0a5a) (w 0x4360be849d093e 0xe42098c3051195 0x14dc20c84cf118a 0x17b20cec3630436))) (q (q (w 0x14dc32d84a50c3a 0xfbc06083d1057a 0x19040c185a70d7a 0x47a060c733008a) (w 0x6c09b82f906fa 0x15bc0278809088a 0x145c3d084cf0a5a 0xb4a027c1d30162)) (q (w 0x16c2668b1701a2 0x74c2f6889105b2 0x1af436b86090182 0x60c2d386ad011e) (w 0x60c14880450c82 0x306108875c8163 0x1ada08fc17d0371 0x170c33586c511ae)))) (q (q (q (w 0x2240308132826f 0x78c5a7844e8307 0x7c0fd867f0353 0x16343fd85968367) (w 0x7b409981c7061e 0x1520dccaad03c6 0xfac03e40559202 0x68c18281b900aa)) (q (w 0x2ab40d9805d155a 0x10545564055860a 0x1ac5398223060a 0x120c25e406b8b42) (w 0x22439841a3904a 0x205410b88230a42 0x6a415841b981a2 0xc1402285970372))) (q (q (w 0x168419e859b155a 0x167c2ce82c900d6 0x209422741a98b1a 0x2fc4c48aad060a) (w 0x3142c588230562 0xcf42ce82c90662 0x6a4099806b0b42 0x4b20d4c58d0b3e)) (q (w 0xc14212412d904a 0xd7a0eecaad0352 0xc9c0ab83ab07e2 0x127414f84d70f66) (w 0x4cc0688741114e 0x167418385a30b1a 0x102c0ee8593067a 0x6a4035859f0b42))))) (q (q (q (q (w 0x113c50c833082af 0x77625e82bf0582 0xcf4182858d0266 0x55c1588271155a) (w 0x1684035859f0352 0x55e0d184d480d7 0xc145568425003d 0x173a0d1c06b061e)) (q (w 0x72c087415782ae 0xb340c6866d0bce 0x6a631d86a7060a 0x2ab4182830f0365) (w 0x277c4c041b380d6 0x154c1b683e30446 0x24a4154812500fa 0x2ab418281e313da))) (q (q (w 0x1f6353868700d6 0x7543ab87b906a5 0xbdc17684790a4a 0x208c38082a109ca) (w 0x756046868b0e16 0x75438082131069 0x1b1c302866d0e16 0x111a0eac5e7011a)) (q (w 0x1d1c24e81c70abe 0x179c06886a70e16 0x754022863b02fa 0xb241858aad060a) (w 0x1ac2f3808d0d6e 0x1f2105c1b30d4e 0x514530407d8366 0x10542198a7506aa)))) (q (q (q (w 0x8661168a930c42 0x88c10383f51059 0xf8c2a9836d00ba 0x21cc13e837907d6) (w 0x641a182f109ee 0x2fc0488331077a 0xc242e2812d0456 0x2ab418282190da6)) (q (w 0x1adc164830b0d8e 0x1a9c03585e7011a 0x1f431d820b0caa 0x6644d2407d8366) (w 0xb3415f81d5089e 0x1a9c18586550d4e 0xc1403581a30d6e 0x9f2096c07d155a))) (q (q (w 0x13dc3b8801907ce 0x209417881450122 0xd0c181805514c2 0xb0422785171026) (w 0x109415f81a903ba 0xc2c35b86c7097a 0x1a9c03585e7011a 0x2ab409681570da6)) (q (w 0x15603e81a3060a 0x1ae4128927089d 0x1f61de837f0079 0x2460a28ac51369) (w 0xb72096c0bf00d5 0x10ac3614157854a 0x7ec02c89f08333 0x170419f8a0080b3)))))))) (q (q (q (q (q (q (w 0x7ec35280ad00b2 0x1a9c022866903b2 0x106449740598d66 0x17443b6894902f2) (w 0x1c3405f83370d82 0x22542af85130e96 0x145c288808d094a 0x1b4436181050be6)) (q (w 0x144a0d1c05500b2 0xba20d4c2c90d62 0xc041b786bd04f2 0x258c49b87a107a6) (w 0x76438b81a90d7e 0x1c32541b38066 0x15020eac5dd000f 0x1c5c0d486bf138a))) (q (q (w 0x1140d981d503b2 0x264c3d0843c8367 0x7760ec80550856 0x1b14103c2170b21) (w 0x1540ec81dd0ca6 0x177401980068417 0x11402a81b30416 0xdbc25c8394800f)) (q (w 0x256417e82791056 0x17541bc8377066e 0x179416480450bba 0x6cc4e287bc8367) (w 0x17d20d9c0450bba 0x7642f781b3040e 0x11459d85dd01d2 0x1640d18007011a)))) (q (q (q (w 0x145c0f3400780aa 0x2bc44cc870f04f2 0x1544e2836f0d7a 0x1aec51385188367) (w 0x1afc0d9836d0a82 0x1540ec87170352 0xdb4513872a8367 0x1f6c019878f00ba)) (q (w 0x15402c80450366 0x15e20d9c0070346 0x774362887702ba 0x3bc33d415d83b2) (w 0x1140d9815d0cd6 0x6ce0d1805500b2 0x12e457889e90961 0x77605681f30bda))) (q (q (w 0x271441887dd0ae5 0x3a42f781d903ba 0x6cc044808d0bba 0x68c02a8059008a) (w 0x184c2f34007800e 0x15402c80070d6e 0x5e40ac88a8800f 0x2fc330876d003a)) (q (w 0x174436088ed0e16 0x145c4488513094a 0x191c08285f3011e 0x1c00f80550d86) (w 0x9e4131832c80b3 0x27141b78541124a 0x7c0d486390d7e 0x154481815d0e2e))))) (q (q (q (q (w 0x18ba074c133003e 0x144c068833d0c4a 0x5642ec86390c36 0x416099801f03a6) (w 0xdcc01585fb00b5 0x186c0df832b01a2 0xae16485130e96 0xac31c89e10ca5)) (q (w 0x176c2b0842a8057 0xae01585d90bca 0x18c4337874b00b5 0x5762ee866b0bfa) (w 0x68e30786df00b5 0x6ce3a589930c92 0x18e4362820310ed 0x20c41eb41b38366))) (q (q (w 0x740d985d90bca 0x41401581f302ba 0x7c02a813301d2 0x7e2015c059000e) (w 0x179c31d81330e46 0x1e00380550056 0xf42015c22f0a1d 0x246c05740598b0a)) (q (w 0x122c0fe807b0426 0x130413482f70302 0xbe416182cb054a 0x1e6c29682ff06c6) (w 0x127c38084d7091e 0x198438680d1093a 0x19e430686dd0356 0x1b0c046834f008a)))) (q (q (q (w 0x9d44ce407b8be6 0x1bf441085b30422 0x2b401588ab0a1e 0xd3c2e8807b0222) (w 0x1a7c35985f3011a 0x2340ea407b8d86 0x7ec02280330bba 0x3a63d280da815f)) (q (w 0xd1c030800b029d 0x196c04680e8820b 0x7ec0828af101b6 0x17bc046804281d3) (w 0x3a626d80e88087 0x136c35e810515e1 0x7644e240e981d2 0x14cc04687a482bb))) (q (q (w 0x7ec021815d0f7a 0x1502021c1d90e2e 0x3a402186bf02ba 0x10e0ec80550e2e) (w 0x1212074c54907a1 0x7ec02a80e912ca 0x1c03d80af0086 0x2594042404380aa)) (q (w 0x15403d80af0086 0xb042564043800e 0x3142b988b30832 0xcf44bc4085867e) (w 0xac28786b50422 0x178c0ec80850b82 0x99402286690d4a 0x76412840858222)))))) (q (q (q (q (q (w 0x25e4108813a8303 0x16c40ae833f03ba 0x60427980ad0056 0x84428785b08277) (w 0x1f742fa89791086 0x7640c085e50276 0x2b4042811104ca 0x5340a2878e810b)) (q (w 0x1f6c0a4803300ba 0x1ec0228043010a 0x103a021c055000e 0x127c13c871510ca) (w 0x234068870b09a2 0x1a9c042c5e700f7 0x11433686d103b2 0x1bac268413b8d6e))) (q (q (w 0x179c04680d10e16 0x20420a6c6a70d92 0x19540a6813b020a 0x1b440ec800700aa) (w 0x10c35b80450cda 0x4ec0c085e68277 0x19b436886a7000e 0x2492021c0450086)) (q (w 0x13ac429413b86d2 0x60632385f305b2 0x37402d41ab8086 0x195c25185db0367) (w 0xb5a0dfc62f0bf6 0x17d20ecc5ef092a 0x1640ec815d0f4a 0x79e11c801f037e)))) (q (q (q (w 0x2cc24780230005 0x13a44bc80cd036e 0x85c47684bb0f42 0x1b144b289630eae) (w 0x18e432986bf02ba 0x79c30186b90bca 0x6ac38b80070266 0x10c4818055003e)) (q (w 0x66e0cd80e683cf 0x16c419f821512f1 0x1643d285f50336 0x12a419181bf03b2) (w 0x7c0d587170472 0x1c0f3890300aa 0x25e20cdc0430266 0x8c0fb848f0006))) (q (q (w 0x6dc0da80b309d2 0x12ec3d080cd03be 0x194c4b2896311da 0x180c35c85e50c72) (w 0x7c02a81330336 0x66e0d580431206 0x67429682c10f25 0x2d5423441ab86c6)) (q (w 0xd8c19b86c1046a 0xd3c38085d10a5a 0x17cc36183a90e16 0x191c33c8661011e) (w 0xdec0a041d9803e 0xbbc192854507e6 0xd8c1e882c30676 0x1c543cd852d05fe))))) (q (w 0x34424f87010f3e 0x18e431785d90e16 0x5060e981db0c7a 0x127c3cf861f0c7d) (w 0x176438580d100f6 0x1ee0a086390c5e 0x127c15787150f9d 0xedc70b01a2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711606407),(1,3122269041077113403329975746874620415483920390),(2,1425561),(3,136349643333657),(4,14564114486),(5,1728663),(6,623992810980960092087229841523),(8,1058446529491198067),(9,94018043199622),(14,16980123835),(15,1491030),(16,9335174031757284933784),(18,7084369463005573013526),(19,13557358727),(20,571996911774500810861650526272),(21,76471716269599640775606386),(22,14161649810),(23,704571),(24,1040422783455182983),(25,15503646784),(26,136904970133618),(27,1059735010793124028277760385050),(30,2332739577330310856679650824142879),(31,66498447215181171191382164),(32,1121531011953918104),(33,136351724011545),(34,1581239),(35,1058470169058599051),(36,102814874550419),(37,914334090999971996),(38,623992508380264022045553786967),(39,20106601917395091675491291283084132377),(42,1245273),(43,846779546229506194),(44,37782510941183410327478328),(45,164713282907300581937537245383196120678425),(46,1425454),(47,139104932790455),(48,127005875363990),(49,247616118444883903609112182790),(50,1121523313090437255),(53,136903694704794),(55,98416492470406),(56,9187564022332237602950),(57,1116995523670524024),(59,16711606386),(60,121510330515570),(61,319896333148282318761693147416769679532054),(62,1282437145754741668977888429077720855931510810),(63,138555109113945),(64,1135033554297118767),(66,319903808818514286489788790952137375285273),(69,292764764185247766),(72,1121525514328563887),(75,102814874550386),(80,128655813894240),(82,12215058583),(83,1098981675721973874),(84,115460667252850),(86,12550856839),(87,837770142514937881),(88,1053948427421696097),(89,12618009843414642122777),(90,9187564044875917172910),(91,143611321533501596293037899782),(92,7969822200590991827094),(94,7627057596929726796195045648850969),(96,1441255792728088631),(97,463036122801291300778677821471),(99,26296534919090934823247901),(101,117270416639050752291512379),(105,309519770017737215012013072406),(107,8855279414832968810608),(109,11677876254),(111,9335151508811345649778),(112,100615582826610),(113,299616249518986732075724759071),(114,1121530462466408600),(115,1139543210299244701),(116,37783396411922196961173529),(117,864793387331739675),(118,9335174029561348718706),(119,37783175050993312446734358),(120,1135012671697158205),(121,128655142805639),(122,128656485195914),(123,14564303000),(124,2213875024314985824278),(126,338961116605600279790607406148592083353625),(127,1135039057962598465),(129,477898052143236709364611104790),(130,127005875363954),(133,71032915162908861670039582),(134,26217079572744485360425486128742550890240347930646),(135,1072112597870639041122626953241),(136,124257364795506),(137,194620672491619),(138,1544764912113598486),(140,15237573608169932406810),(141,1544784703926820886),(142,72846525437937515333279914),(143,11437499272096353927190),(144,34759975017706603835285526),(150,136903694704667),(151,71032878246906568029356166),(152,977328953398386710),(153,12215058455),(154,136903291723890),(155,1135012669683351640),(157,4766938245002585091763329097457686),(158,11806781000567619272760),(159,1139542662825082994),(160,30908242600163106121016430907762090006),(163,1121528813870047407),(164,105563586183232),(165,1135009369000501275),(166,569488991619503007086928134169),(167,14094377074),(168,76473192157747074961719434),(169,262729393459079590550726792921093025030168),(170,14094409842),(171,4575242941376037027868),(172,1116998272919207993),(174,76473450479681262095704089),(175,15533243974338782887992),(178,4243016880121228550166),(179,8670839012187721556125),(180,16107405340),(181,1121531011081502914),(182,75264118642576069369487391),(185,7708093146764150929878369727389722),(186,136355549569126),(189,157788039290935),(191,1139542662825123954),(192,9150404799263056338969),(193,127005338304535),(196,12282388594),(198,12550824050),(199,12013690994),(200,128653061922840),(201,102816619585650),(202,100617327632498),(203,100617059246215),(204,103372307702606537484328982),(205,9150422813660022317081),(206,34894689343195732318635864546532057110),(207,581890458303198084178522620038),(209,343025231344652387281787569148786353864729),(211,15237960912789815353375),(212,42039289823015535177171099898522042390),(213,20106885871129845030332122505314246678),(214,1121502421831860254),(215,126455515381784),(216,12282175635),(217,213717433028266750145567800494174752727065),(220,453123836704922919987776544799),(221,37782289463144991978414102),(222,136901747777566),(223,460568705203502892923161608217),(225,101166211072023),(226,65588468875105984730882070),(231,136903694426226),(232,1032479775902164654429017956383),(234,69520319015288343313457174),(236,5030619469745844161276495312453657),(237,2454453841690618017425673590923286),(238,1053945129424044062),(242,5131994359914411246737367526473750),(250,9298194897145512566875),(253,1523798),(255,134155586969714),(258,567633027192194490825643574447325862641686),(260,86745039725303814443991066),(263,34760011924706101771714630),(276,8458391237142673787398800298926106),(285,2398346976348290105366),(286,8892389110398929829942),(287,1072180602568011019820156330043),(291,1058452027854946479),(292,5755654399413434179606),(293,36573585126071831024336951),(295,7785444843393597464690),(297,74960485185537028854874142),(298,9187564028380759695474),(299,106394770104808981591162934),(300,4612208489316584267835),(301,37481017459632092062916699),(302,76171514199737919440044079),(307,579425760603833660335813566555),(308,220458792943692),(313,1292599620019126359),(315,1400686012351053880),(320,16443170982),(322,8486412110995305644166),(323,8855473088860211503274),(324,139102986444914),(326,9298240003519188263087),(329,127248039242166956353658935),(330,16108011550),(333,128656552321162),(337,1053944579198673031),(339,12685074598),(342,12953297049),(343,20106885878558996534003890481451450390),(345,9150404801458388541468),(349,129758144094347),(350,72846414577305448010981467),(351,16712114290),(358,136903694753906),(359,76471716269595242729095282),(360,1950106471098474522),(361,164715609117155299606560010449384571658266),(362,8855495628299160641650),(363,2765619107595204950145381918234197714673066010),(367,16443416690),(368,75264524660127114718625945),(369,102814874525843),(370,1058448728514551943),(371,1860096053417271318),(376,213311967363148),(378,1116998272918429726),(380,1747451637511463003),(381,102815746982023),(392,16980549746),(393,9187528014428691398808),(394,1751918947952836614),(396,405370151052345384),(402,930968390707639553604299948108),(406,12618392664777339625542),(407,1035930730847658123),(408,3394610782210705539094),(410,284757040223120367769810034722),(416,873798944769122442),(418,9150449853955188408377),(420,36573585103544484756668438),(422,102816619372694),(423,3579078226246335963158),(427,1135035756072149085),(428,8892389116998617604290),(429,15089702383366206349318),(430,136904768413846),(432,100061598179351),(435,1837537374155579485),(436,129208120270962),(437,15705358563),(438,15436898419),(439,15705333875),(440,24831221861),(448,139104328573042),(450,55617339620467223978008607),(452,106115422830706),(453,134155586912370),(455,8892366596249084100783),(456,134154512908402),(463,1121523314500059289),(466,9298276038364058402992),(470,15168151666),(471,1032479775976032704315389599826),(473,562999985562935327),(475,71032915207958055708082318),(479,1080992565643894807),(480,128653330358300),(482,9298280538661727887484),(485,136345482371159),(486,16108011610),(488,1585335794821455960),(492,7626953570371634206016490975977494),(493,102816753614962),(494,1117024664487215270),(495,1098984424501117042),(500,1121523864255873177),(502,1751961834812653614),(507,1098999817731268722),(511,139104060145778),(515,16108044378),(518,136904768495730),(522,139104932995288),(523,15168135282),(526,33798608172834084806772845579824877183512967708706),(527,3579078226249758760989),(529,139102986150002),(533,12618090910408166268950),(534,136904365793394),(536,139104932790425),(548,139103388975218),(554,1121528813870317752),(556,873794546387173522),(559,8892371099848241635471),(560,1121528813870121134),(565,574474000631317234551666983027),(567,824242854582894678),(568,1042415336882693115867868577814),(569,1747451633954258978),(570,16376160370),(571,16980476089),(573,3449143),(574,1058470169058599082),(576,3547451),(584,3547417),(585,136354877866097),(586,1080966172666748955),(588,581901641088376937585229111430),(589,9150666051479267631279),(592,16108011616),(593,837755300718526519),(594,3547423),(596,1597554),(597,136355147202680),(599,1035927976699158551),(600,6457108103609828458526),(601,842273747042017419),(602,138554170458236),(603,8892389096106017382575),(604,128655142739998),(605,3383607),(606,136903292051570),(607,15705358422),(609,8892375600152152965314),(611,12618090910408166268998),(615,3547447),(616,3247018808625449877526),(619,3416379),(624,9150404784419448447030),(625,124804368777350),(630,3547457),(631,3187043),(633,16107061278),(640,58639839069350577887559794),(642,3911160149773751246858),(644,132504104591520),(646,846779546229506199),(649,34760196396652087829258262),(650,129662902481831927279706167),(653,3383643),(660,138546787590233),(661,10552240219536180346906),(665,128658297012282),(666,128658296766492),(668,80273610948638),(669,846779545692635279),(671,238052656554043),(672,15705358426),(673,131956831895610),(675,103670001262959567227592760),(677,129207784300683),(679,4612122917624927969311),(680,103366643630194),(681,15705358432),(682,12765561280205473407007),(684,1116972981198831736),(686,136904701657289),(687,3416435),(692,175926223003677),(694,1053968766440915078),(696,8486524694388450672815),(698,102265050619931),(702,37782326473739374294351901),(703,4464621025927757307959),(704,4612208489316584456252),(705,1950108670390165526),(707,136355548889177),(708,136351924822074),(725,134155587002482),(729,842273745968218226),(730,37783138157505163483897887),(733,124257096056946),(739,136349911810141),(740,10469466139),(760,129208120131698),(763,4243161012903637934102),(768,9335174030111171772610),(773,36574249231378683204780061),(776,9298239979876734877750),(777,4243161012903637934105),(778,131957100298294),(785,139104932823228),(786,869297544634531894),(787,1099007517198622834),(788,131953609990198),(789,131956831862838),(790,9335174030110165246157),(815,614076294787898632880335282234),(827,139104932823197),(843,1139547607875911832),(845,8892371094353166794928),(864,138555109081181),(881,16108044518),(882,13087473815),(895,16108011694),(896,3383583),(899,3247018815224801591318),(900,16712007869),(901,1288079525166702614),(903,29058670648),(906,3449209),(907,544997683224911928),(909,35737819144217),(910,837722313356206107),(915,23689682966),(918,16106922014),(919,15839617219),(924,828762948495417479),(925,16106922074),(927,1080949679992873053),(928,10551947485560669921311),(929,1139531664621789354),(932,1035927981665894553),(933,34760196392146838866862102),(938,1117025212095135911),(941,562985691508981786),(943,28185976854),(944,139104396075240),(945,1044962122311065775),(947,1139543212648317130),(948,581900129672843494267743715462),(950,1139513522008596634),(951,80273610948694),(953,3514721),(955,12618437700773613142038),(956,1085473625619161241),(957,190771777732696),(960,80273610948698),(963,1134987379708313724),(967,128658297061440),(970,851233662061707329),(973,3449175),(976,3383639),(978,36573363643530361125937174),(980,819735405792378934),(982,1040432131183337622),(983,136351656386614),(985,3416445),(986,1116998272918749241),(989,1085497264313819279),(990,15705358366),(993,103366643826827),(995,136355146301553),(997,1085473625686343855),(998,235851083079711),(999,206716307021912),(1000,3416411),(1002,34760011924706101771681818),(1004,9298280537558256320614),(1006,16912195614),(1008,100615112966208),(1010,16108011715),(1011,16108044318),(1013,1040432130981970062),(1014,1035891143059628115),(1017,9298240006267967332527),(1019,842269348726947979),(1020,15503745190),(1025,16108044391),(1028,1585333595798208599),(1029,16108044462),(1030,16107618358),(1031,95667646251142),(1032,15704899680),(1033,16912711773),(1034,12765561280206010277919),(1038,3383667),(1040,1135043453593067613),(1042,12550873242),(1046,1062978719843836079),(1047,13872496542762679066649),(1049,11806479223652350386231),(1050,27649384508),(1051,132506721984687),(1052,4464580488031405129753),(1053,175930249584699),(1057,4612122915974116999197),(1060,175929981149239),(1065,1441288232415461441),(1067,14832705692),(1072,37782510941183411803840543),(1073,57128644878783260614418486),(1076,131953609941046),(1078,132506655146185),(1080,1117025214578606280),(1081,16712007896),(1082,13872496542762007986201),(1086,684627416971264024),(1089,1966110),(1090,8892393559566422908983),(1091,131957100331066),(1095,4612122917624928018491),(1096,29319808829440772280672285),(1097,16106864687),(1098,1288077324264357913),(1107,3394610777814538117142),(1109,1022419930287661190),(1110,16443203754),(1111,873801142584434822),(1113,3579082731499056414746),(1114,35063091961364546388115530),(1121,3579078226248617910301),(1125,396364601467592726),(1126,3247018808627060531226),(1127,4612208495364301086808),(1128,7158178969948368552070),(1131,563003285641371677),(1132,1121530462130856089),(1134,1085473625686270105),(1142,1288077325875011610),(1148,3579082731499056414794),(1153,1116992773347090489),(1159,1058448728716075162),(1166,10551947485560401289245),(1169,391843957598208031),(1170,571996609764109550677930729494),(1172,136903694672038),(1177,101709187899418),(1179,8892393559566422908984),(1181,11437274089915626496022),(1183,391848905467682847),(1189,12618009843415447429145),(1192,10201784459),(1198,13651113095330674655303),(1199,132506923581645),(1202,157788039290905),(1204,9335151511563212128460),(1205,138544975421470),(1207,12765709898993713274909),(1208,139104396075228),(1214,1139532215182966941),(1215,35738154688538),(1217,14564352155),(1228,1040455772025577647),(1235,157236001693727),(1236,846779546028187787),(1239,12550750362),(1240,100067437764751),(1245,102816082509963),(1247,1135039612953878729),(1248,139104395132958),(1250,76473450479681262095704120),(1254,1139544862318362829),(1256,86749614864629408065093692),(1260,14564352146),(1261,1121515617918664857),(1262,136905372786904),(1265,139104932921527),(1266,139104597278907),(1273,136905372786883),(1274,76169411005133513872982042),(1276,75264524642054433703206971),(1277,1121528813870129327),(1278,23689961528),(1280,436899747295928376),(1283,1040432681274695830),(1286,61816607172050968150277726847409750098),(1289,127008157278374),(1290,34760011924705551143452694),(1291,69521204522110359302250644),(1298,1139544860371943580),(1299,9335137998015013806255),(1302,127005405601927),(1304,9335137998014409965762),(1306,13557153863),(1311,1121528813870399654),(1312,136905372827849),(1314,1085494519024451751),(1317,12617969311018801094687),(1318,1135039063265132714),(1323,34760196396652087829258266),(1328,12550873258),(1332,138548934877277),(1333,837755298839748666),(1334,6715317457704702402614),(1335,1966170),(1336,9297978721614351261750),(1342,1058470170803527855),(1350,16443203723),(1351,1053944579198673062),(1354,139104932995102),(1360,139104126099486),(1361,1139544862318485692),(1373,129208119345182),(1378,134705946517679),(1379,1040455770549117094),(1385,1540294300922478614),(1393,139104396075184),(1396,7121289990348647784615),(1400,1425515),(1403,102816686727318),(1411,842274297670353043),(1413,102816686727334),(1415,1040432681274720431),(1419,11437499272096421175318),(1420,139100771729562),(1421,9187564043226314096814),(1423,101167352037523),(1424,15705358383),(1433,100065758928919),(1441,100617260572822),(1447,134703195054263),(1456,127008761045127),(1468,1121530463808970936),(1477,132506923409578),(1478,16980345011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076577 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77e1bd83831071 0x36c2f5815b009e 0x6fc0ed85e91576 0x13e00f807b0282) (w 0x6dc1b1801b0005 0x33424884cf0a5a 0x2cc46685170f42 0x4ec0ef86ba8007)) (q (w 0x1794329800304f2 0x1ec02786030d72 0x7c02a81330282 0x1f3c12d88748037) (w 0x14b42b7836307a2 0x762027c0b30f42 0x10c00380550036 0x108c360401b8336))) (q (q (w 0x17442968363066e 0x17cc385834f0e02 0x57a03dc6c30cc2 0x1c2c578849f02e2) (w 0x18c42ec86410c2a 0x1f72059c6390c5e 0x6fc0ed85dd0512 0x57e19b801f0282)) (q (w 0x249441b8387151d 0xc578827902e2 0x194c20386bd0a82 0x180c35c85e50cd6) (w 0x50405981ab02be 0x1c02a813300f6 0x6c0cd8043003e 0x57407486488007)))) (q (q (q (w 0x6e38b86390c86 0x1c543b983d10179 0x16a03dc4e909d6 0xfac1a786d50c0e) (w 0x13ca02dc05d01b6 0x1ec380815d134e 0x2ce00f824309ca 0x252c41782c10151)) (q (w 0x5e408785170af2 0x6c05985e51246 0x7c00380550302 0x6e02189030006) (w 0xc2054c369082d 0xc61678053024e 0x18fc018807b10a5 0xd3c1f38af10b6e))) (q (q (w 0x18d431c85d90c82 0x294099800700aa 0x10c001801b0302 0x2594018852a80f7) (w 0x2f616b84f28167 0x2cc4768aa100b9 0xca405e8965126e 0xcdc38b823903ca)) (q (w 0x9e44928265067e 0x17d2059c01f009e 0x259447640bd8346 0x2cc19487bd01b7) (w 0xcf419f80bd03ca 0x7c0d5833703e6 0x30c05f80da8167 0x1ec05985e50187))))) (q (q (q (q (w 0x15409980a50302 0x240c001801f000e 0x18c200dc01b0086 0x21842f9407b8c4a) (w 0x191c33c801d0dfa 0x1c9c2ec40b3803e 0x15403d83d10266 0x36e00d80030086)) (q (w 0x19bc0a481b30bb9 0xe24074c1d30bfa 0x7cc02a805b028a 0x4ec0e9801f011e) (w 0x23c0e9804f04f2 0x1c02a80b301b6 0x6c0018043003e 0x1ec15e8af0809f))) (q (q (w 0x16e31886410c2a 0x2bc437e82bd0de9 0x19e4377801d07c2 0x3a400e80bc80f7) (w 0x74c0d5833d067e 0x13c02d808f00f6 0x10c00f800700aa 0x13e00d800303e6)) (q (w 0x16e0b88167020d 0xf8c02e84b70d7d 0x1c05486bb07d6 0x28b4457407b8d06) (w 0x204c0b882250aa2 0x1af42a081ab15e2 0x23c00e807b080e 0x1b0c31c866b03a6)))) (q (q (q (w 0xc00d804f0d06 0x10c00f800700aa 0x1954042814c8007 0x18ec0e9801f0d6e) (w 0x19b43d285e68037 0x195400d88110142 0x7c31d808f0d6e 0x7c49f85e68037)) (q (w 0x16c284404f8c76 0xfac1f1805d0d9a 0x13c33680a90d92 0x19b406185e6809f) (w 0x6c02788110142 0xc368863b03a6 0x10c00f800700aa 0x8bc056819e8007))) (q (q (w 0x3ec38580bf0b2a 0x10ac4818517094a 0x16742d6859b0352 0xc02a834f0b16) (w 0xfcc3b085a8800f 0xb0c19d8325072e 0x1e6c29682ff06c6 0x1c2c24f87010e2a)) (q (w 0x2b4015401b88a6 0x6d420c82768057 0x1db4106817901be 0x164c0ac82af017e) (w 0x6c2ca822f0056 0x16b42cd85a3000e 0xd3c2c585970b3a 0x1e00180550b3e)))))) (q (q (q (q (q (w 0x16bc015c72707a1 0xc2cf8055000e 0x22cc19b8b8c800f 0xb2402a859501a2) (w 0x70457b80030b3a 0xc2c68089038e 0x27142d440438266 0x154021804f8e2e)) (q (w 0x10e00185970b5a 0x168c23982130709 0x16e0c985950b1e 0x21f40948123035d) (w 0x65402d83150072 0x71c0eb81c30382 0x4cc04485ad0b1e 0x16742c680990126))) (q (q (w 0x10c02780398006 0xc2cb85ad00aa 0xcd44ae84c68087 0x1e8419e82c90836) (w 0x13e1e8852d103a 0x16cc08880ad1155 0x16442185950b16 0x10c2d7804f0072)) (q (w 0x168400380890266 0x16b42ce858f00aa 0xc2cf858d0b2e 0x1e6c1ec82fe800f) (w 0x127c01cc71508f6 0x8a424e4043934e 0x1d04068801b01c6 0x1542cf858d0266)))) (q (q (q (w 0x1142c985ad0b3a 0x1c00e85950b42 0x4cc015401b8006 0x16bc2d0859f0b1a) (w 0x15400380450036 0x2e3458740078006 0xcdc1f38af10b4a 0x6a428981c71206)) (q (w 0x169c2ce85ad00aa 0xc2cf85a1000e 0x2bc40c185a48037 0x165c2d3801b07ce) (w 0x14ba00dc003000e 0x16e19e83d1075e 0x167402a859f0592 0x16b420d80070b4e))) (q (q (w 0x6c2d785a10006 0xc42ca401b8006 0x4140ac80a503b6 0x166c02a834f0b16) (w 0x167c2d0801b0b5a 0xf9c2d28af10b1a 0xc600180070b4e 0x22409981890f59)) (q (w 0xf9c57885a50062 0x6c00180070b4e 0x169413388528063 0xf4429b83e709da) (w 0x1c2d380550b3e 0xc42d7801b0b2e 0x6e00185a10006 0x162c0e381530f95))))) (q (q (q (q (w 0x16843aa8891124a 0x16940b88ac70b3e 0xf841f38af10b52 0x169c2d6859d00aa) (w 0x1634003836f0b26 0x6c02280030266 0x9340e381da8063 0x16b400e82350b2a)) (q (w 0x16a457881710062 0x22442c5813307c2 0x16742c680550b42 0x164c00385a70b3e) (w 0xc6001801b008a 0xaf429b85830b29 0x4cc01885af07a2 0x16a42cf85a10b1a))) (q (q (w 0x169c02a83e115e2 0x6c0228003000e 0x25fa003c0770007 0x8410882370aea) (w 0x198a00dc0030866 0x2c3a018c65301de 0xa037c06100de 0xecc449407b88c2)) (q (w 0x1741f2807b0dee 0xc0f1800100de 0xfd40b083c280f7 0xd9c13d835a810b) (w 0x127c4e8879b0602 0x3e4080800300aa 0x234042847d0272 0xf1410b81e303f6)))) (q (q (q (w 0x21635c86030006 0x1c241ac803f026d 0x704042806710e6 0x1aec3c08b1f030e) (w 0xf144af80d30d06 0xc0f180af0002 0x1540fd808d0062 0xf3201fc01106da)) (q (w 0x1f9400b800d01a6 0xc403d8011007e 0x40f1801b00aa 0x7ec04680af0006) (w 0x34040805c801b 0x15400d803100f6 0x78c05781fb011a 0x1d2c2a0400d8006))) (q (q (w 0x25a411b839b0a6a 0x278c072802101ee 0x78c02a843300be 0x1bc026401b8006) (w 0x34c25a402186f2 0x6c01880210a82 0x23402a81e3001a 0x36001800103f6)) (q (w 0x2b4c35b811b0ca9 0x7ec0468055001a 0x72c0b2400d800e 0x184c33586390ca6) (w 0x1c6c325401b811a 0x4e422c40218c5e 0x11340bc83870402 0x53c09a838b0722))))))) (q (q (q (q (q (q (w 0x135c3cd82ff0582 0x344385849d093e 0x7ec04680550042 0x8600182bf0952) (w 0x2de40a782c10e0d 0x19ac31c84070396 0xd415f808d0042 0x1540fd800d0036)) (q (w 0xb0446540218006 0x1365bc814f007f 0x23401a80211016 0x7ec006801b057e) (w 0x19b2010c00300aa 0x24ec004406783aa 0x53c1c8844f02f2 0x11ec3cd82ff0582))) (q (q (w 0x1ee00182bf00aa 0x23401080670ebe 0x1540fd800d0036 0x2c645bc80fe801b) (w 0x1b41f282e3169e 0x2bdc02e880f0dca 0x40f1818500de 0x1dba00dc0330006)) (q (w 0x1740a2854b160e 0x12fc0f186ab07d6 0x1d2c2a940218002 0xb8c3b485350a82) (w 0x7044a880a300da 0x402a81e3030a 0xdb4010836d0006 0x7d428940678006)))) (q (q (q (w 0x1b2435d860100db 0x2c841f5895f0d1e 0x234033805d0dfe 0xdb400180550042) (w 0x115200dc00d0036 0x92010cb790082 0x2ccc00f80550c26 0xc4c226401b8036)) (q (w 0x2fc035882505d6 0xbfc28b84a5112a 0x15415f84bd0582 0x96599801f0006) (w 0x10600d800d000e 0xdac48789830121 0x340c684bd085a 0x19e02080030036))) (q (q (w 0xc02a803f0979 0x1741f586ab011a 0x6c006804100ce 0x17bc54a87dc801b) (w 0x175402e83e5066a 0x78c037401b8bce 0x2c5c2ed40018002 0x144c28b84cf037a)) (q (w 0x176409981cb1296 0x179c1bc801b0002 0x17742f285e30592 0x6006800300aa) (w 0x13b453e883b0bb5 0xf4447c8537051e 0x17bc54a85f50fba 0x1ef41f583e300ba))))) (q (q (q (q (w 0x178c2ee85eb0592 0x41b685e50bce 0x6006800300aa 0xafc23a89cd04a9) (w 0x684072401b8c46 0xc15f801b1546 0xf4403d85308037 0x2a5400385f50266)) (q (w 0x178c00185e700aa 0x177400085e509e6 0x7b434b4001801a 0xc432a400d8006) (w 0x179c4b585128063 0x7c02a8613007f 0x400680450266 0xee4013812a8083))) (q (q (w 0x2c6c05a8a411426 0x1144fd802108aa 0x104537800303da 0x125407e40218002) (w 0x284058802507c2 0x241cd880b09e6 0x154166840d006a 0x8400080450006)) (q (w 0xd41cd8406804b 0x840128027881a 0x1aea010c0010006 0xda012c6c900da) (w 0x113c2e480090a2a 0x8940d288130062 0x1543e581710462 0x3400181ed003e)))) (q (q (q (w 0x197201bc0450266 0x17bc37b86bf01a6 0xf8c40187f30d9a 0x941f5805d006e) (w 0x11400f80550266 0x84000800d06da 0x1aec2a78658804b 0xfac12e85eb0d92)) (q (w 0xbac3e584bd00ba 0xa2c1d1832104aa 0x7b400680f708ea 0x15416682bf081a) (w 0x840008003008a 0x19dc2c54001804a 0xcdc19e833f0b5e 0xde42c78003066a))) (q (q (w 0x154000859f0b3a 0x4ca006c0010b42 0x86001808906ba 0xa3c0688a7d0b29) (w 0x16ba012c8f91166 0xcdc19e85a912e2 0x1742d3802507c6 0x168402a83eb07ce)) (q (w 0x16742cf82c90b1a 0x342d2836d0002 0x84026400d8002 0x167402a858d057e) (w 0xc1cd800d0002 0xc01a81908043 0x401085a9001a 0xf8c00d85a88007)))))) (q (q (q (q (q (w 0xf9c2d3802b0b5e 0x168402a80070266 0xc2d2859f001a 0x2122000c0010b1a) (w 0x1c7435b400389d2 0x3617089dc800f 0x40fd846f0699 0x4600883408037)) (q (w 0x400281250ff2 0x7ec2c480308043 0xa9c04487f708ca 0xfd403083410502) (w 0x266456382b707ba 0x1fe4010836f0ec6 0x860008005024a 0x13c04d81a90cc5))) (q (q (w 0x192c2fd83450c5e 0x7c32985890cc2 0x13c19b823c804b 0xc3431c85f9066a) (w 0xc604d80428057 0xc424f879b0eed 0x1922018c09b134e 0x13c19b88630e86)) (q (w 0xc431c85f9066a 0x940a28073061a 0x7c1bc8001000a 0x171c19840378042) (w 0xcc2020c0bf01aa 0x2c642e88821018a 0x23440c580410092 0x26c164869f00e6)))) (q (q (q (w 0x143d783cb061a 0x7a020c01f0002 0x29b445940438bee 0x62c58c80bf01aa) (w 0x298408480b8809b 0x1ea446887c31352 0x8b40218089009a 0xdbc5b080250082)) (q (w 0x240008005006e 0x7c31c82c90c6a 0x138402d40438042 0x1340218648809b) (w 0x7c31c86410592 0xdbc5b080250082 0x840008005006e 0x1e6c01c81988087))) (q (q (w 0x26ec0a889ae8073 0x3ec1b180bf066e 0x156116849f0a62 0xe63cd80390eed) (w 0x204c4d780490025 0x26ec298836300aa 0x1424f80fb017e 0x127c4d340558002)) (q (w 0x104021809b0072 0xdc1b78b61003e 0x840128001000a 0x161c18687c68043) (w 0x1fe40088000806f 0x1d6c03f4043824a 0xa04153813908ca 0x2b1c1fa82b70fd6))))) (q (q (q (q (w 0x10c1b787631332 0x400281250066 0x16e01783cb01a2 0x16c01b89330931) (w 0xcc01783cb01a2 0x1409287f9032e 0x14fc28b405b8002 0x48402ec3010d8a)) (q (w 0xa04153808908ca 0x2b1c1fa827900c2 0x10c1b787631332 0x126a030c125005e) (w 0x16c030804306de 0xce00080050066 0x34436e82f90661 0xf2c186809b0592))) (q (q (w 0x191a021c02f0f5e 0xc335402b8056 0x26c09080390d86 0x10c0158003805e) (w 0x140ad83a907da 0xcc01783790002 0x127a015c3ef0042 0x5f4164874108e2)) (q (w 0x1ebc1e5809b0087 0x39c324405b805e 0xb2420f804d0b6e 0x13631c86350c82) (w 0x20cc09e80e70d89 0x19ac34184e9039a 0x26c09080390d86 0x21b401781f3009a)))) (q (q (q (w 0xcc015836f00b6 0xd9401e402b8042 0xf2c02d817d0592 0x4002815b0f5e) (w 0x15fc35f4039805e 0x26c09086c30cd6 0xbc1d4803910d2 0xe601580210066)) (q (w 0xdc1df8121080d 0xbc019802b0072 0x1a1c00840218042 0x1b4a008c001000a) (w 0x119432a80070eb6 0xd0414082a70286 0x1b343f583f50272 0x266456383e1056e))) (q (q (w 0x441b786cb0ec6 0x1a1c0008005024a 0x1a9c49f863a8023 0x8433680110f6a) (w 0x101c0e288868023 0x2240fd81471252 0x281c58587f90932 0x40f4812500ca)) (q (w 0x44f9800c8043 0x141408988b4801b 0xcc417880cf09de 0xe7c20c833d053a) (w 0x7bc218844f0cc6 0x195c32783790002 0x194c31782c90136 0xc1400f83070752)))))))) (q (q (q (q (q (q (q (w 0x2832015c3050122 0xbe413484ef0ace 0xce419e85110abe 0xb2419a8a4b0676) (w 0x194c32b85fb0c5e 0xce0048090805f 0x149c10e821f06a1 0xa9413483190482)) (q (w 0x90c1b182c50392 0xdc4525842b0eee 0x157c3cd84e50a5a 0x269c24e849f0e02) (w 0xac01780330136 0x8400f843b06f2 0xc14048402b8752 0x269c24f879b1496))) (q (q (w 0x1adc32a863b0592 0x44010801f0056 0x962015c001000a 0x10c422786490832) (w 0x18e4318800103de 0xd94238402f8042 0xb243a0803d093e 0xba019c17d0136)) (q (w 0x19da017c0210012 0x1074120403992fa 0x158c58b81c91076 0x1ae43e684eb099a) (w 0x5f4019866b0c06 0xde40ad802f0136 0xea4010801f0876 0x1adc019863a805f)))) (q (q (q (w 0x56c1d4802b005e 0x140088021003e 0x277430a402b8002 0xd5c198402f8012) (w 0x40358431017e 0xcc201ec01f0592 0x1ac05f80d70e7e 0x2774443803d07c2)) (q (w 0xbc04d836f16c2 0x8400f82c90056 0x4c400080050022 0xac017809b0592) (w 0x140088021003e 0x1e6c196403d8002 0xe34182805504f2 0x194c203839b13ba))) (q (q (w 0x26c1b78b61007a 0x8400f802b005e 0xf600080050022 0x1c2446680bf08d5) (w 0xc1418d82790d36 0x1b341cd89dd071a 0xf432a86cb07c2 0x1574010801f005e)) (q (w 0x4002802b06de 0x10c203402f8022 0xdbc00f8615077e 0x5f408a832c807b) (w 0xc1400482790136 0x28fc4ee838d022e 0xdbc017803d0736 0x44010801f0056))))) (q (q (q (q (w 0x17ba008c001000a 0x1f74085871712e2 0x40028335066e 0x17942ee85d506f2) (w 0x442f385e3061a 0x77404f84b08043 0xae2ed8001024a 0x20241c682930a61)) (q (w 0xbe305833f04f2 0x5c021c0d50091 0xbc2d8822b1352 0x17842ed802b0bb2) (w 0xdbc5b085e50bc6 0x223c07385f48057 0xac20f85b10bc2 0x841b787e710da))) (q (q (w 0x400285f3061a 0x179416485e70bba 0x220a010c0110bc6 0x360088021001a) (w 0x25404e803b016d 0x1f5410788d713f2 0x9e43ee85f5007e 0x276c261838d0c5a)) (q (w 0xe6c25c83050012 0x1f9c2ae8a3f13ba 0x1794010800d06de 0x17542ee85e70bc6) (w 0x3600080110bc2 0x2008c01b003d 0x4c1e3401b8682 0x47a00ac01504c2)))) (q (q (q (w 0xe840b540218136 0x276c0f783e9089e 0xbe000864f0057 0x5201dc02b0001) (w 0x1cbc00d400f801e 0xd0200ac54b07a6 0x1e1a01fc0010c9e 0x17f2024c0010362)) (q (w 0x106c0278581042e 0x65c024404d861a 0x1a0c1a040498002 0x6e43f040558002) (w 0x65c19e81b10a72 0x154164803f0002 0x1a1c1a0403f8022 0x152c00a8049007e))) (q (q (w 0x4002800d06da 0x229c1bf85ea802b 0xfe16488b5142a 0xf2c36188850c71) (w 0x22432f803f0cd6 0x20c55180bb0832 0xcdc42b8477046e 0x28c4300887112e2)) (q (w 0xf4c3b3872f051e 0xdb42a5801112be 0x540008005001a 0x9601285da807f) (w 0x1fc2f9809b01a5 0x22ca024c7af061a 0x156068800314e2 0x17542f9804f0be9)))))) (q (q (q (q (q (w 0x156164804900aa 0x17941e580030c71 0x152c008802500aa 0x4002800d06da) (w 0x1f2001c03f002a 0x1ba4324801582fa 0x18c201fc0d10592 0x26c291851b047e)) (q (w 0xfc19e80d3102a 0x34000800502b6 0xd0201fc2c90752 0x341b6854b001e) (w 0xa02ac001000a 0x257c2a5800f0056 0x4002800d06da 0x18ec16480148007))) (q (q (w 0x179c00386c90caa 0xea40ad80030d6e 0x341b6854b0022 0xe02a8001000a) (w 0x17942f387dd14ad 0x2ec18280090062 0xbec17280730106 0x26bc09783e9017e)) (q (w 0x289c53082b5023a 0xc0a28a7d105a 0x3c4af801100aa 0xdb400080050a96) (w 0x3c00d4003801a 0x124c2c340158a96 0x1c5c2f7401b861a 0xae2ee85f305ea)))) (q (q (q (w 0x484257809b0c51 0x1c5a015c01b0056 0x1b0c35f8639039a 0x94015866b0796) (w 0xc00a854b0022 0x4002800d06da 0x26c102849c804b 0x34401f862b0e82)) (q (w 0xc00882c9002a 0x14006836d0a96 0x3400182950002 0xa5404d81208057) (w 0x150c01583050012 0xc00a854b0022 0x4002800d06da 0x3400183cd004a))) (q (q (w 0x4600680030942 0x440a2817708f9 0xdb400080050006 0x2e345a14003801a) (w 0x2d0c5c686e88023 0x22cc0448337067a 0x5606880010242 0x17c3ec833d0371)) (q (w 0xc1418686e708a2 0x1fb432c81e1002a 0x42f586710d76 0x224008401583f6) (w 0x22cc09084b5066e 0xb24000830d009a 0xd5c0dc401181a2 0x172a012c541096a))))) (q (q (q (q (w 0xe8418280e7083e 0x1bbc01289e3082a 0x150434982c90022 0xf9c3c787bd0a66) (w 0xfbc001800d002a 0xc006855303f6 0x15640a180728023 0x2a3400988ac802b)) (q (w 0xc14186801511b2 0x4e000834d013e 0x1d2c0a184b30a69 0x27c00985410ada) (w 0x12fc079834d0112 0x442a98001000a 0x1902008c003001a 0x1ef4257809b07ce))) (q (q (w 0x12d420a84aa8027 0x4840698305061a 0x14cc2a087bd0026 0x44001800d003e) (w 0x56001800d0aa6 0x12d419e812d0661 0xc1418684ab082a 0x4c3de8553002a)) (q (w 0x3400185410592 0xb244658011003e 0x7c2a087bd0026 0x1b8c001800d0022) (w 0x198a001c00d0006 0x3636286490e82 0x1ebc5718a691165 0x11400f82c90c76)))) (q (q (q (w 0x29ac19840118006 0x4404d81030027 0xc022801f0592 0x40c32940118aea) (w 0x15d4008863906c2 0xab44fd8171048e 0x5600180450002 0x9600180451019)) (q (w 0xcc15685750025 0x56c00080250136 0xc022801f0592 0x12c1db82b88027) (w 0x51415682250a76 0x29ba012c0030002 0x541d480250026 0x22cc02485888027))) (q (q (w 0x23b200ac01f0592 0xd8432986c5021a 0x5430186b90c72 0x23744fd82331026) (w 0x11400f82390156 0xab42ba80130142 0x43bc80030002 0xf444340158006)) (q (w 0x540098003008a 0x1044488614804b 0xc022801f02d2 0xc602288688057) (w 0x144c05f830500d5 0xac018809b0662 0xc022801f0592 0xc00e88130e76))))))) (q (q (q (q (q (q (w 0x940018001055a 0x2841b78b61002a 0x400280030026 0xd8412486528027) (w 0xab446e80110422 0x11c007895f0076 0x5c423e8139008a 0x14009836d0006)) (q (w 0x1c41d2400f8002 0x237411982a3151e 0x46000800502e2 0x3e0018013001e) (w 0x5bc15a83c70dc5 0x8040108139022e 0x127424f84d708f6 0x150c31588ed02fa))) (q (q (w 0xc022801f0aea 0x4002801306da 0x400182ad001e 0x143bc8002801f) (w 0x7414640158002 0x54000800506da 0x3e0018013001e 0xc1418684310be5)) (q (w 0xcfc2be841f0bea 0x176c2d882c902fa 0x7c2f385e50bb2 0xc156800f008a) (w 0xc3402740138002 0x17940d685f50be6 0x11400f85e70baa 0x7cc0008005001e)))) (q (q (q (w 0xe0018013003a 0xc140e7400f820a 0x128c2dc86611122 0x432a86530c5e) (w 0x230a009c1fb0006 0x76a00ac5b70f5e 0x26c15985d1061a 0x23b438084e50ad2)) (q (w 0x15d40fd8003002a 0x7bc15f8b78802b 0x31a00ec0030002 0x18e42e186c3039a) (w 0x1ed406385c48043 0x7ec01080150c76 0x84407680f0802b 0x23b438084e50482))) (q (q (w 0x73c01a801d0012 0x140078013002a 0x15d40a481fb0002 0xf042e640218006) (w 0x1c040788834804b 0x2c1c880fb0622 0x407081890112 0xae2015c5750006)) (q (w 0x2e2c1ea82970f76 0x23341d1836b04f2 0xc744ed844d03fe 0x73c15f83050012) (w 0x14009801503de 0x12a42ba81fb0002 0xc0a480210056 0x40078004802b))))) (q (q (q (q (w 0x162446786628043 0x1fa015c6550ca6 0x3441c284d1042e 0xc41e5805c8063) (w 0x3ac1a486788063 0x28d40fd80310cda 0xf2420c83110056 0xaec02882990722)) (q (w 0x138c044800b06d6 0x3840c485bb0e72 0x1400181e10362 0xc03b80210002) (w 0x21b412780168043 0x17c42a5895f16c2 0x2022015c00306d2 0xc211833713fa))) (q (q (w 0x6740d3852c8063 0xc4331833d07a2 0x7ec04d86610006 0x18bc32583450b12) (w 0xce00a80210caa 0xe4c147845f0571 0x16ac13f839d0aaa 0x108c18880e7066e)) (q (w 0x85c0e8403b8006 0x1f4401d807f007b 0xc3d78741093a 0x1dea01fc001000a) (w 0xc211803b066e 0xc2da86fc8083 0x129401e800c808f 0x7ec00185370a5e)))) (q (q (q (w 0x26c0e682ae801b 0xf61e886490dbe 0xfc0208047001a 0xc2548001000a) (w 0x19ea01fc0d103f6 0x1c04020852d07a2 0x18c433c8741061a 0x7ec0008005007e)) (q (w 0x208201fc0030952 0x1f4440a818f0892 0x12745b082c1002e 0x1d041b485f10a96) (w 0xc3d78037061a 0x4fa00bc001000a 0x108c11b83110c4e 0x15fc12b40418006))) (q (q (w 0x5c16b8047001a 0x34400184a903f6 0xcf41398740802f 0x12633d86310cf2) (w 0x7ec01f8041002e 0x1f4401d8040802f 0x1d040dd849d0da6 0x19b431d87b50136)) (q (w 0x7ec0008005002e 0x127200bc0030952 0x1fc3a0821703a2 0x11a01dc0030f5e) (w 0xc006803b007a 0x7ec02480d103f6 0x8400b8032801b 0x8c0314017802a)))))) (q (q (q (q (q (w 0x12ec1808a4b036e 0x13942a3834b019a 0x85c419824b0476 0xc43624023839a) (w 0x1b0c1e581cd0046 0x1adc31c83610ca6 0x5c33586030d72 0x5e01081fb002a)) (q (w 0xc44551836b0b55 0xc600182370846 0x14dc52583291011 0x1624169870f0a2e) (w 0x192c32b8661068a 0x7ec00186550c5e 0xeec1e982868067 0xc442d583ff06d6))) (q (q (w 0x140018423046e 0x5c00a800d0002 0x1d02006c0210066 0x19b431d86d102f6) (w 0x840fd8033001a 0x202416d8156801b 0x1c3c28b85371496 0x1b0c1e581cd0046)) (q (w 0x1adc31c83610ca6 0x3433586030d72 0x8400a80dd03f6 0xc01a8886801b) (w 0xb9c15c4017803a 0x2e2c14b852d02c6 0x198c1b583d1071e 0xc4017830503fe)))) (q (q (q (w 0xc00081cf057e 0x18bc04d81fb0ca6 0x195400b854303f6 0x2a3a00bc001000a) (w 0x7fc226838702ee 0x73c15f81ef006a 0x40028003003a 0x27d2017c00d0047)) (q (w 0xc540654031919a 0x3240a586030d72 0x1c07580d1019a 0xa1413c80190062) (w 0x4e41fd81630572 0xe8c5c5829707aa 0x7fc226803906d6 0x7bc182831d13b6))) (q (q (w 0x400281cf057e 0x5c00184a903f6 0x54010800d005e 0x85419f8252800f) (w 0x2802006c5e70bba 0x342d88423066e 0x3c17a80590bea 0x177400080050006)) (q (w 0x17942f385f3061a 0x5600381fb0bb6 0x106418888cf0be9 0xdac15d83910792) (w 0x6242dd83410016 0xc00081b101c2 0x7ec18685e50bc2 0x2a8c3de40178be6))))) (q (q (q (q (w 0x16c42fa8311046e 0x5c17a800d00b2 0x4002801509e6 0x176c2f285dd0006) (w 0x179c0fd85f3061a 0x56011800d800e 0xe8c4e0888f0be9 0x7bc182831d089a)) (q (w 0x179400081cf057e 0x177400a80030876 0x3400385db0bce 0x2a3c52283ac800f) (w 0x40b888dd0056 0x189a006c0030952 0xc0bf82890622 0x293457483dc802b))) (q (q (w 0x7ac0018369075a 0x224200ac0150002 0x185420380a1006e 0xab40068015004a) (w 0x1140fd8001000a 0x14a44484015800e 0x5e32485d30dfa 0x9401b8891080d)) (q (w 0xfec1dd83ac8033 0x5c446e80110e92 0x11400080050006 0x11644d882b88023) (w 0x1e4179818f142e 0x28941dc83bb010e 0x215c2d5824d07fe 0x5fc14482330622)))) (q (q (q (w 0xab402280050006 0xd8a010c00103d6 0x1c0429684a10036 0x84409862b11da) (w 0x415685750022 0x1140fd80030952 0x17d2008c007002a 0x343de8ae302e6)) (q (w 0x1ecc0b88333051e 0x14bc27984810a36 0xcfc1b185370a5a 0x17cc2d885c9061a) (w 0x179c2f285db055a 0x7ec00080050022 0x92006c0070006 0xc1400480a11122))) (q (q (w 0xc0e78035004e 0x7ec0228001000a 0x26003800d003a 0x4a008c2ad0001) (w 0x114004817102da 0x1c00080050022 0xc741d14013801a 0x2400981cf081a)) (q (w 0x1c001800d0022 0xe3c1d640098002 0x1cb40b889fb0f96 0x340f880090bce) (w 0x140018007008a 0xfdc4f240078002 0x26001822d0622 0x88406282091239))))))))) (q (q (q (q (q (w 0x1fc2f985d10dde 0x7c1e587af061a 0x25bc159400d9026 0x94c12282c1002e) (w 0x52400f821102aa 0xc7c05d40138006 0x1a405382df137e 0x6342a880570a1a)) (q (w 0x24254802b07b6 0x40028003000e 0xb045258638802b 0x8440aa801304a6) (w 0x13b43d0851b002a 0x341b185370a5a 0x524007801f0056 0xc00488130952))) (q (q (w 0x360008005000e 0x2427980190c21 0x1c00782d5003e 0x4e00080050006) (w 0xb44291400d801a 0x1ebc18683330be6 0x1b0a00bc01f0796 0x146c38a8333087e)) (q (w 0x5c1b1852d0a62 0x18e408c8648802f 0x24dc21f81cd0ade 0x106400b86c1061a) (w 0xa3c14d802d0722 0xe4c1fa83970572 0xa0c0298a2d024e 0x25c4d48501017e)))) (q (q (q (w 0x8ac132802906d2 0x105c0c680430012 0x34003800f003e 0x2600080050006) (w 0xe4c1d380f50571 0x14041418053024e 0xde411581751352 0x34004800305aa)) (q (w 0x260038001000a 0x29a006c003012d 0xc144ec88130f2a 0x12f40e782bf0702) (w 0xc00e8149000e 0x73a00bc0010012 0x425e804313b2 0x1c00b80198006))) (q (q (w 0xd3419740098012 0xe4403a800b01b2 0x6341b58ac5121e 0x140018001082e) (w 0x24005c0070002 0x6341158570802f 0x5c00dc003082e 0x400280070012)) (q (w 0x5406086d08013 0x1b2c1f086cd003a 0x1394336841706d2 0x18ec2e2891d0e02) (w 0x179c35b8007001e 0x1a9c00080050006 0x1ed404540158012 0x19b40068019017e))))) (q (q (w 0x1c007863b0136 0x179c3538001000a 0x2c004c0150012 0x1400d8006801b) (w 0x26004800d0002 0xf7c46e82bf0025 0x40028003044a 0x2a2006c009000e)) (q (w 0x3405040038006 0x1c00480110006 0x440058001000a 0x12) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h90 h95 h103 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u39 := (R u103 Z1958 103)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076577 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1473 u31 31) u61 61),Z2922,(R Z3995 u107 107)⟩,⟨(R u90 Z491 90),(R u103 Z1779 103),Z3339,(R Z4083 u109 109)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R (R Z2195 u47 47) u59 59),Z3649,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R Z1259 u26 26),(R u55 Z2607 55),Z3874,(R Z1259 u26 26)⟩⟩,⟨⟨(R u1 Z103 1),Z1516,(R Z2990 u26 26),Z4026⟩,⟨Z546,(R u34 Z1910 34),Z3464,Z4101⟩,⟨Z941,(R (R Z2271 u107 107) u112 112),Z3739,Z941⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2690,(R Z3931 u112 112),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4045⟩,⟨Z620,Z2064,Z3553,(R Z4130 u109 109)⟩,⟨Z1046,Z2335,Z3793,Z1046⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R Z3950 u107 107),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1692 65) 98),Z3223,Z4063⟩,⟨(R Z694 u16 16),(R u34 Z2128 34),Z3602,Z4153⟩,⟨Z1156,(R u40 Z2446 40),Z3837,Z1156⟩,⟨(R u90 Z1423 90),(R u63 (R u55 Z2808 55) 63),(R Z3968 u79 79),(R u90 Z1423 90)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1495 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z512,(R u98 Z1828 98),Z3412,Z4087⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z2226,Z3697,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R u90 Z1265 90),Z2630,Z3881,(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z127 65),Z1530,(R u90 Z2995 90),Z4031⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1936 98),Z3489,(R Z4116 u107 107)⟩,⟨Z963,Z2283,Z3749,Z963⟩,⟨(R u90 Z1337 90),Z2700,Z3936,(R u90 Z1337 90)⟩⟩,⟨⟨(R u65 Z237 65),Z1644,Z3117,Z4049⟩,⟨Z630,Z2076,Z3574,(R Z4135 u112 112)⟩,⟨Z1069,Z2342,Z3806,Z1069⟩,⟨Z1399,Z2753,Z3955,Z1399⟩⟩,⟨⟨(R u65 Z437 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z3227 u125 125) u128 128),(R Z4068 u107 107)⟩,⟨Z701,(R u34 Z2137 34),Z3616,Z4157⟩,⟨(R (R Z1177 u95 95) u119 119),Z2525,Z3848,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1430,(R u63 (R u55 Z2821 55) 63),(R Z3973 u79 79),Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1500,(R (R Z2960 u123 123) u125 125),Z4017⟩,⟨Z524,Z1861,Z3439,Z4093⟩,⟨(R u18 (R u1 Z838 1) 18),Z2233,Z3718,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1273,(R Z2643 u119 119),Z3922,Z1273⟩⟩,⟨⟨(R Z139 u68 68),(R u90 Z1538 90),Z3003,Z4035⟩,⟨Z592,(R u98 Z1950 98),Z3496,(R Z4121 u107 107)⟩,⟨(R u18 Z972 18),(R (R Z2299 u47 47) u61 61),Z3760,(R u18 Z972 18)⟩,⟨Z1349,(R u55 Z2712 55),(R Z3940 u79 79),Z1349⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1656 u95 95) u128 128),(R (R Z3122 u123 123) u128 128),(R Z4054 u107 107)⟩,⟨Z634,Z2089,Z3582,(R Z4139 u112 112)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2354,Z3818,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1403,Z2776,Z3959,Z1403⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1735 98),Z3321,Z4073⟩,⟨Z719,(R u98 Z2152 98),Z3632,Z4161⟩,⟨Z1217,(R u34 (R u18 Z2551 18) 34),Z3859,Z1217⟩,⟨Z1439,(R u55 (R u40 Z2862 40) 55),(R Z3978 u79 79),Z1439⟩⟩⟩,⟨⟨⟨Z88,Z1509,Z2965,Z4021⟩,⟨Z530,(R u103 Z1894 103),Z3458,Z4097⟩,⟨Z922,(R Z2247 u36 36),Z3730,Z922⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2670 u36 36),Z3926,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z194,Z1606,(R Z3012 u114 114),(R Z4040 u109 109)⟩,⟨Z614,(R (R (R u103 Z2007 103) u104 104) u119 119),Z3539,(R Z4125 u109 109)⟩,⟨Z1023,Z2330,Z3765,Z1023⟩,⟨(R (R Z1367 u31 31) u59 59),Z2732,Z3945,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R u34 (R u1 Z1666 1) 34),(R (R Z3199 u61 61) u64 64),Z4059⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z2119 34),Z3593,Z4145⟩,⟨(R u18 Z1094 18),(R (R Z2376 u109 109) u112 112),Z3824,(R u18 Z1094 18)⟩,⟨Z1413,Z2793,(R Z3964 u79 79),Z1413⟩⟩,⟨⟨Z459,Z1746,Z3328,Z4077⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z2160 98),Z3639,Z4165⟩,⟨Z1235,Z2594,Z3864,Z1235⟩,⟨Z1455,(R (R Z2907 u119 119) u128 128),Z3983,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1478,(R (R Z2933 u59 59) u61 61),(R Z3997 u109 109)⟩,⟨(R u90 Z497 90),(R u103 Z1791 103),Z3341,(R Z4084 u109 109)⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R (R Z2196 u47 47) u59 59),Z3651,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨(R Z1260 u26 26),(R u55 Z2613 55),Z3875,(R Z1260 u26 26)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1525 u26 26),(R Z2991 u26 26),Z4028⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1911 34),Z3465,Z4102⟩,⟨Z960,(R (R Z2272 u107 107) u112 112),Z3741,Z960⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2696 u84 84) u114 114),Z3932,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4046⟩,⟨Z621,Z2065,Z3559,(R Z4131 u109 109)⟩,⟨Z1063,Z2337,Z3794,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2748 u119 119) u125 125),(R Z3951 u109 109),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 (R u65 Z1694 65) 98),(R (R Z3224 u125 125) u128 128),Z4064⟩,⟨(R (R Z695 u6 6) u16 16),(R u34 Z2131 34),Z3613,Z4154⟩,⟨Z1158,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3840,Z1158⟩,⟨(R u90 Z1424 90),(R u63 (R u55 Z2811 55) 63),(R (R Z3970 u79 79) u107 107),(R u90 Z1424 90)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1496 u95 95) u125 125),Z2946,Z4009⟩,⟨Z518,(R u98 Z1839 98),Z3417,Z4089⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),Z2227,Z3703,(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨(R u90 Z1267 90),Z2636,Z3918,(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1532 90),Z2997,Z4032⟩,⟨Z565,(R u98 Z1937 98),Z3491,(R Z4118 u107 107)⟩,⟨(R (R Z964 u81 81) u84 84),Z2285,Z3756,(R (R Z964 u81 81) u84 84)⟩,⟨Z1341,(R u55 Z2703 55),Z3937,Z1341⟩⟩,⟨⟨(R u65 Z238 65),Z1646,(R (R Z3118 u123 123) u128 128),Z4050⟩,⟨Z631,Z2077,Z3575,(R Z4136 u112 112)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2343,Z3813,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1400,Z2767,Z3956,Z1400⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1730 98),(R Z3229 u128 128),(R Z4069 u109 109)⟩,⟨Z704,(R u98 Z2145 98),Z3618,Z4158⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2537 u81 81) u114 114),Z3849,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u90 Z1432 90),(R u63 (R u55 Z2824 55) 63),(R Z3975 u79 79),(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1502,(R (R Z2961 u123 123) u125 125),Z4018⟩,⟨Z525,Z1872,Z3445,Z4094⟩,⟨(R u18 (R u1 Z840 1) 18),Z2235,Z3719,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1274,(R (R Z2645 u119 119) u123 123),Z3923,Z1274⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),(R u90 Z1539 90),(R u90 Z3004 90),Z4036⟩,⟨Z598,(R u111 (R u103 Z1995 103) 111),Z3498,(R Z4122 u107 107)⟩,⟨(R u18 Z974 18),(R (R Z2300 u47 47) u61 61),Z3762,(R u18 Z974 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u55 Z2713 55),Z3941,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z1657 u95 95) u128 128),Z3177,(R Z4055 u109 109)⟩,⟨Z639,Z2100,Z3585,(R Z4140 u112 112)⟩,⟨(R Z1075 u81 81),Z2355,Z3820,(R Z1075 u81 81)⟩,⟨Z1404,Z2781,Z3960,Z1404⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1736 98),Z3323,Z4074⟩,⟨Z720,(R u98 Z2154 98),Z3633,Z4162⟩,⟨(R (R (R Z1229 u72 72) u84 84) u86 86),(R u34 (R u18 Z2557 18) 34),Z3860,(R (R (R Z1229 u72 72) u84 84) u86 86)⟩,⟨Z1447,(R u55 (R u40 Z2865 40) 55),(R Z3979 u79 79),Z1447⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1510,Z2966,(R Z4023 u107 107)⟩,⟨Z531,(R Z1903 u109 109),Z3460,Z4098⟩,⟨Z934,Z2265,Z3733,Z934⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2678,Z3927,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3071,(R Z4041 u112 112)⟩,⟨(R Z615 u68 68),(R u40 Z2025 40),Z3540,(R Z4127 u109 109)⟩,⟨Z1025,Z2331,Z3767,Z1025⟩,⟨Z1370,Z2733,Z3946,Z1370⟩⟩,⟨⟨(R u1 Z414 1),(R u34 (R u1 Z1668 1) 34),(R (R Z3200 u61 61) u64 64),Z4060⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z2122 34),Z3594,Z4147⟩,⟨Z1129,(R (R Z2377 u109 109) u112 112),Z3830,Z1129⟩,⟨Z1414,(R (R Z2802 u86 86) u114 114),(R Z3965 u79 79),Z1414⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),Z1766,Z3333,Z4078⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2174,Z3641,Z4166⟩,⟨Z1247,(R u55 Z2600 55),Z3866,Z1247⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3985,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1479,(R (R Z2934 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨Z498,(R Z1796 u107 107),Z3351,(R Z4085 u112 112)⟩,⟨Z815,Z2223,Z3661,Z815⟩,⟨(R u90 Z1262 90),Z2623,Z3878,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z125 65),(R u90 Z1527 90),Z2992,Z4029⟩,⟨(R (R Z561 u79 79) u107 107),(R u40 (R u34 Z1916 34) 40),Z3467,(R (R Z4114 u107 107) u109 109)⟩,⟨Z961,(R (R Z2274 u107 107) u112 112),Z3745,Z961⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2697 u84 84) u114 114),Z3934,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z3096 u59 59) u64 64),Z4047⟩,⟨Z622,Z2067,Z3561,(R Z4132 u109 109)⟩,⟨Z1064,Z2339,Z3799,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),(R Z3952 u112 112),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1695 65) 98),(R (R Z3225 u125 125) u128 128),Z4065⟩,⟨Z698,(R u34 Z2134 34),Z3614,Z4155⟩,⟨Z1161,Z2488,Z3841,Z1161⟩,⟨Z1426,(R u63 (R u55 Z2815 55) 63),(R (R Z3971 u79 79) u109 109),Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1497 u95 95) u125 125),Z2947,Z4013⟩,⟨Z519,(R (R Z1850 u68 68) u104 104),Z3432,Z4091⟩,⟨(R u18 (R u1 Z833 1) 18),Z2229,Z3706,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 Z1268 90),(R (R Z2641 u119 119) u123 123),(R Z3919 u79 79),(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z129 65),(R u90 Z1533 90),(R u90 Z2998 90),Z4033⟩,⟨Z569,(R u98 Z1938 98),Z3493,(R Z4119 u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2297 u47 47) u61 61),Z3758,(R (R Z966 u81 81) u84 84)⟩,⟨Z1343,(R u55 Z2704 55),Z3938,Z1343⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1654 u95 95) u128 128),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨Z632,Z2086,Z3578,(R Z4137 u112 112)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2344,Z3816,(R (R Z1071 u81 81) u86 86)⟩,⟨Z1401,Z2768,Z3957,Z1401⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1731 98),Z3317,(R Z4070 u112 112)⟩,⟨Z710,(R u98 Z2148 98),Z3619,Z4159⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2538 u81 81) u114 114),Z3854,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u90 Z1433 90),(R u55 (R Z2829 u39 39) 55),(R Z3976 u79 79),(R u90 Z1433 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1503,(R Z2962 u123 123),Z4019⟩,⟨Z528,(R Z1875 u39 39),Z3452,Z4095⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2236,Z3722,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1277,(R (R Z2646 u119 119) u123 123),Z3924,Z1277⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1542,(R u90 Z3007 90),Z4037⟩,⟨Z610,(R u111 (R u103 Z1999 103) 111),Z3505,(R Z4123 u107 107)⟩,⟨(R u18 Z985 18),(R (R Z2302 u47 47) u61 61),Z3763,(R u18 Z985 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u55 Z2716 55),Z3943,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1659,Z3196,(R Z4056 u112 112)⟩,⟨Z650,(R (R Z2112 u107 107) u109 109),Z3589,Z4141⟩,⟨(R u18 Z1081 18),Z2374,Z3821,(R u18 Z1081 18)⟩,⟨Z1411,Z2782,(R Z3961 u79 79),Z1411⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1739 98),Z3325,Z4075⟩,⟨Z722,(R u98 Z2157 98),Z3635,Z4163⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R u34 (R u18 Z2560 18) 34),Z3861,(R (R (R Z1231 u72 72) u84 84) u86 86)⟩,⟨Z1452,Z2898,(R Z3980 u79 79),Z1452⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1514,Z2971,(R Z4024 u109 109)⟩,⟨Z532,Z1905,Z3462,Z4099⟩,⟨Z935,Z2269,Z3735,Z935⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2679,(R Z3929 u107 107),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3087,Z4042⟩,⟨(R Z617 u68 68),(R u40 (R u8 Z2026 8) 40),Z3542,(R Z4128 u109 109)⟩,⟨Z1037,Z2332,Z3773,Z1037⟩,⟨Z1381,Z2736,Z3947,Z1381⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),(R (R Z3201 u61 61) u64 64),Z4061⟩,⟨Z671,(R u34 Z2125 34),Z3595,Z4149⟩,⟨(R u55 Z1142 55),(R (R Z2378 u109 109) u112 112),Z3833,(R u55 Z1142 55)⟩,⟨(R Z1420 u26 26),(R (R Z2804 u86 86) u114 114),(R Z3966 u79 79),(R Z1420 u26 26)⟩⟩,⟨⟨Z486,(R (R Z1769 u36 36) u39 39),Z3335,(R Z4081 u107 107)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2191 u47 47) u59 59),Z3642,Z4167⟩,⟨Z1248,(R u55 Z2601 55),Z3868,Z1248⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3987,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1490,(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R u90 Z501 90),(R u98 Z1827 98),Z3357,(R Z4086 u112 112)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2224,Z3670,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R u90 Z1264 90),Z2624,Z3879,(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z126 65),Z1529,Z2994,Z4030⟩,⟨(R (R Z563 u79 79) u107 107),(R u40 (R u34 Z1917 34) 40),Z3488,(R (R Z4115 u107 107) u112 112)⟩,⟨Z962,Z2281,Z3746,Z962⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z2699 u84 84) u114 114),Z3935,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨(R u65 Z233 65),Z1643,Z3111,Z4048⟩,⟨Z628,Z2070,Z3572,(R Z4133 u112 112)⟩,⟨Z1065,Z2341,Z3800,Z1065⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z3953,Z1394⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1715 34),(R (R Z3226 u125 125) u128 128),Z4066⟩,⟨Z700,(R u34 Z2135 34),Z3615,Z4156⟩,⟨Z1167,Z2511,Z3847,Z1167⟩,⟨Z1427,(R u63 (R u55 Z2817 55) 63),(R (R Z3972 u79 79) u112 112),Z1427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1499 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4015⟩,⟨Z522,Z1852,Z3434,Z4092⟩,⟨(R u18 (R u1 Z836 1) 18),Z2230,Z3716,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u90 Z1271 90),(R (R Z2642 u119 119) u123 123),Z3920,(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z130 65),Z1536,(R u90 Z3001 90),Z4034⟩,⟨(R Z588 u16 16),(R u98 Z1948 98),Z3495,(R Z4120 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2298 u47 47),Z3759,(R (R Z967 u81 81) u84 84)⟩,⟨Z1344,Z2706,Z3939,Z1344⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),(R (R Z1655 u95 95) u128 128),(R (R Z3120 u123 123) u128 128),Z4052⟩,⟨Z633,Z2088,Z3579,(R Z4138 u112 112)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2345,Z3817,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1402,Z2773,Z3958,Z1402⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1732 98),Z3318,Z4071⟩,⟨Z713,(R u98 Z2151 98),Z3620,Z4160⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2539 u81 81) u114 114),Z3858,(R (R Z1181 u95 95) u119 119)⟩,⟨(R u90 Z1436 90),Z2859,(R Z3977 u79 79),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1504,(R (R Z2964 u123 123) u125 125),Z4020⟩,⟨Z529,(R u103 Z1881 103),Z3456,Z4096⟩,⟨Z917,Z2242,Z3724,Z917⟩,⟨Z1280,Z2647,Z3925,Z1280⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),(R u90 Z1545 90),(R u90 Z3010 90),(R Z4039 u107 107)⟩,⟨(R Z612 u68 68),(R u111 (R u103 Z2002 103) 111),Z3525,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u18 (R u4 Z986 4) 18),Z2329,Z3764,(R u18 (R u4 Z986 4) 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2725 u61 61),Z3944,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1663 1) 34),(R (R Z3198 u61 61) u64 64),Z4057⟩,⟨Z652,(R (R Z2116 u107 107) u109 109),Z3591,Z4143⟩,⟨(R u18 Z1083 18),Z2375,Z3823,(R u18 Z1083 18)⟩,⟨Z1412,Z2787,(R Z3963 u79 79),Z1412⟩⟩,⟨⟨(R u65 Z452 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3327,Z4076⟩,⟨Z723,(R u98 Z2158 98),Z3637,Z4164⟩,⟨(R (R (R Z1234 u72 72) u84 84) u86 86),(R u34 (R u18 Z2561 18) 34),Z3863,(R (R (R Z1234 u72 72) u84 84) u86 86)⟩,⟨Z1453,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3981,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1515,(R Z2989 u26 26),(R Z4025 u112 112)⟩,⟨Z541,(R u40 (R u34 Z1906 34) 40),Z3463,Z4100⟩,⟨Z940,(R (R Z2270 u107 107) u112 112),Z3737,Z940⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2681,(R Z3930 u109 109),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4044⟩,⟨Z618,(R u40 (R u8 Z2031 8) 40),Z3543,(R Z4129 u109 109)⟩,⟨Z1038,Z2333,Z3774,Z1038⟩,⟨(R (R Z1389 u95 95) u123 123),Z2745,Z3948,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u65 Z1689 65) 98),Z3220,Z4062⟩,⟨Z681,(R u34 Z2126 34),Z3596,Z4151⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R (R Z2379 u109 109) u112 112),Z3835,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩,⟨(R u90 Z1421 90),(R (R Z2805 u86 86) u114 114),(R Z3967 u79 79),(R u90 Z1421 90)⟩⟩,⟨⟨(R u90 Z488 90),(R u103 Z1778 103),Z3337,(R Z4082 u107 107)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R Z2193 u47 47) u59 59),Z3644,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R Z1256 u26 26),(R u55 Z2606 55),Z3873,(R Z1256 u26 26)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2912,Z3989,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
