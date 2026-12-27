import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2569583 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816619585683) (lf 133605831098546) (lf 141838208024582)) (node (lf 1543675923) (lf 33539064438813) (lf 3359055) (lf 1543675923)) (node (lf 12550627467) (lf 13758980237) (lf 126456320278586) (lf 12550627467)) (node (lf 15637881001) (lf 729161) (lf 15637881001) (lf 15637881001))) (node (node (lf 13355901063) (lf 12685090997) (lf 3195139) (lf 13355901063)) (node (lf 1237015) (lf 1548465) (lf 3424615) (lf 1237015)) (node (lf 1288063580436119566) (lf 663569) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 129204361715851) (lf 121510263619740) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 11476787339) (lf 100617327796375) (lf 3490079) (lf 11476787339)) (node (lf 118209782145171) (lf 12027736550504451858438) (lf 3219847) (lf 118209782145171)) (node (lf 1482925) (lf 1089988771796639890) (lf 1482925) (lf 1482925)) (node (lf 1433647) (lf 127008828350631) (lf 1433647) (lf 1433647))) (node (node (lf 122891) (lf 12416622745) (lf 3424567) (lf 122891)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 85772107743256) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 1540279456911474758) (lf 127005338427527) (lf 127005338427527)) (node (lf 97318524493969) (lf 129758144512170) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 9799024774) (lf 837769598330101906) (lf 16443654356) (lf 9799024774)) (node (lf 10403111059) (lf 12685107373) (lf 3277139) (lf 10403111059)) (node (lf 103914386186389) (lf 15906611405) (lf 128658296356966) (lf 103914386186389)) (node (lf 32438747504683) (lf 119311374647496) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 92919001391241) (lf 16443220149) (lf 3326211) (lf 92919001391241)) (node (lf 5838675991) (lf 1450145) (lf 3457387) (lf 5838675991)) (node (lf 2214830105) (lf 1728595) (lf 2214830105) (lf 2214830105)) (node (lf 1053937981860438154) (lf 193519952724000) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 13624500363) (lf 100617260679318) (lf 3260709) (lf 13624500363)) (node (lf 963870385950048390) (lf 117661167575174) (lf 3359103) (lf 963870385950048390)) (node (lf 56628540153895) (lf 7852433429) (lf 56628540153895) (lf 56628540153895)) (node (lf 11142112670088899641358) (lf 127008761233574) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 96216999387275) (lf 11584834534455804051482) (lf 3309881) (lf 96216999387275)) (node (lf 1269787) (lf 1486246156249423882) (lf 102265050841116) (lf 1269787)) (node (lf 1035927981531652230) (lf 119311441748119) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 797232803100295312) (lf 7315742765) (lf 797232803100295312) (lf 797232803100295312)))) (node (node (node (lf 2617434119) (lf 1089973376620322962) (lf 206715971371064) (lf 2617434119)) (node (lf 14161240211) (lf 12684992669) (lf 3318163) (lf 14161240211)) (node (lf 6936696433977169445004) (lf 5436399631) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 10994736874783114616842) (lf 14765605018) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 1138699) (lf 31339772698647) (lf 3514795) (lf 1138699)) (node (lf 3691175943) (lf 1745097) (lf 3391859) (lf 3691175943)) (node (lf 88521223381137) (lf 1522279351851835410) (lf 88521223381137) (lf 88521223381137)) (node (lf 11879686315) (lf 194621209362531) (lf 11879686315) (lf 11879686315))) (node (node (lf 112710479093899) (lf 3825655833) (lf 3211559) (lf 112710479093899)) (node (lf 119307280507029) (lf 14027399367) (lf 3473791) (lf 119307280507029)) (node (lf 10847144912192706764806) (lf 14295916693) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 96768768688270) (lf 1621353597059530792) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 95667109314694) (lf 102816351084699) (lf 3522875) (lf 95667109314694)) (node (lf 3959644179) (lf 128656552321162) (lf 133051376877596) (lf 3959644179)) (node (lf 3825606697) (lf 118761685827734) (lf 3825606697) (lf 3825606697)) (node (lf 63225878454323) (lf 1666395641519816786) (lf 63225878454323) (lf 63225878454323)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 208914994659388) (lf 10134610055)) (node (lf 99516339658901) (lf 4228309039) (lf 3490145) (lf 99516339658901)) (node (lf 8117414157133615890572) (lf 183623408467982) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 102815948431499) (lf 761933) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 10403029131) (lf 11437260579666835849238) (lf 3359007) (lf 10403029131)) (node (lf 118207768879251) (lf 5839069255) (lf 3424633) (lf 118207768879251)) (node (lf 88521156264080) (lf 16309215443) (lf 88521156264080) (lf 88521156264080)) (node (lf 15906250925) (lf 16242262243) (lf 15906250925) (lf 15906250925))) (node (node (lf 1171471) (lf 101717107974297) (lf 3309867) (lf 1171471)) (node (lf 119307280490633) (lf 14564335817) (lf 85771570872336) (lf 119307280490633)) (node (lf 100616656707719) (lf 16443482325) (lf 100616656707719) (lf 100616656707719)) (node (lf 1369121227708629008) (lf 1925227) (lf 1369121227708629008) (lf 1369121227708629008))) (node (node (lf 7674638256168252850316) (lf 102816283967642) (lf 3293509) (lf 7674638256168252850316)) (node (lf 102814874558603) (lf 5436448781) (lf 126456051843126) (lf 102814874558603)) (node (lf 11342766217) (lf 5973401673) (lf 11342766217) (lf 11342766217)) (node (lf 100617462112403) (lf 133605898215603) (lf 100617462112403) (lf 100617462112403))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 2007157) (lf 1138823)) (node (lf 10134659219) (lf 4094124077) (lf 3457359) (lf 10134659219)) (node (lf 837755303000948874) (lf 14832771277) (lf 1523770) (lf 837755303000948874)) (node (lf 15637749897) (lf 729113) (lf 15637749897) (lf 15637749897))) (node (node (lf 13356032135) (lf 12416622741) (lf 3227907) (lf 13356032135)) (node (lf 1677910035) (lf 1548449) (lf 3457383) (lf 1677910035)) (node (lf 1288063580436086798) (lf 14027423944) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 129205167022219) (lf 193520221225040) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 13624270987) (lf 101167352135846) (lf 3522847) (lf 13624270987)) (node (lf 118209782145159) (lf 127008023060679) (lf 3375485) (lf 118209782145159)) (node (lf 12081004712) (lf 5973385299) (lf 12081004712) (lf 12081004712)) (node (lf 26941189349415) (lf 127558852821190) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 3154239495) (lf 12416524441) (lf 3522871) (lf 3154239495)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 100065759117336) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 1540279456911474710) (lf 127005875298439) (lf 127005875298439)) (node (lf 11879702673) (lf 129758144315562) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 1105927) (lf 1089973376620331187) (lf 16443408564) (lf 1105927)) (node (lf 12013723795) (lf 12685107357) (lf 3342675) (lf 12013723795)) (node (lf 103914386137229) (lf 14832738445) (lf 1884262) (lf 103914386137229)) (node (lf 32438747488267) (lf 119311240331416) (lf 32438747488267) (lf 32438747488267))) (node (node (lf 110511187435657) (lf 16443154581) (lf 3350935) (lf 110511187435657)) (node (lf 47832447000599) (lf 103366442483872) (lf 3244397) (lf 47832447000599)) (node (lf 270365) (lf 63227757764691) (lf 270365) (lf 270365)) (node (lf 1417261) (lf 1859683) (lf 1417261) (lf 1417261))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 3309861) (lf 7453250302387237781643)) (node (lf 1253401) (lf 126457260597382) (lf 3383707) (lf 1253401)) (node (lf 30239724199943) (lf 14564368595) (lf 30239724199943) (lf 30239724199943)) (node (lf 11142112669538808283150) (lf 1908841) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 96216999387271) (lf 11584834534455803985946) (lf 3359035) (lf 96216999387271)) (node (lf 1946378259) (lf 15772262603) (lf 117658213859356) (lf 1946378259)) (node (lf 1384489) (lf 118211661586583) (lf 1384489) (lf 1384489)) (node (lf 1466419) (lf 1639370194860736556) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 1482805) (lf 206715166064696) (lf 9597689991)) (node (lf 14161436819) (lf 851282596235411612) (lf 3375457) (lf 14161436819)) (node (lf 8117288054694580748428) (lf 183623811153990) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 14094516378) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 1006739467) (lf 30239992635415) (lf 3547567) (lf 1006739467)) (node (lf 5838659591) (lf 1745101) (lf 3424627) (lf 5838659591)) (node (lf 10805813401) (lf 14430150867) (lf 10805813401) (lf 10805813401)) (node (lf 12684992683) (lf 133606435250403) (lf 12684992683) (lf 12684992683))) (node (node (lf 95118293082253) (lf 3825639449) (lf 3309863) (lf 95118293082253)) (node (lf 101715094462601) (lf 14564270279) (lf 3506559) (lf 101715094462601)) (node (lf 100617059377319) (lf 14832836821) (lf 100617059377319) (lf 100617059377319)) (node (lf 96768768655502) (lf 128108608430249) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 97316510998665) (lf 103366643826858) (lf 3350935) (lf 97316510998665)) (node (lf 3959644171) (lf 6241755211) (lf 1425454) (lf 3959644171)) (node (lf 7046897705) (lf 118211594469526) (lf 7046897705) (lf 7046897705)) (node (lf 63225878470707) (lf 1666395641519816754) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 3129406) (lf 11208351879)) (node (lf 117108525703317) (lf 516151) (lf 3514795) (lf 117108525703317)) (node (lf 2214813711) (lf 1712209) (lf 2214813711) (lf 2214813711)) (node (lf 129205167038635) (lf 761885) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 11476770955) (lf 11437260579116744491030) (lf 3408159) (lf 11476770955)) (node (lf 100615582834823) (lf 56630687899719) (lf 3449251) (lf 100615582834823)) (node (lf 160532187676712) (lf 14430134419) (lf 160532187676712) (lf 160532187676712)) (node (lf 12684992653) (lf 1892455) (lf 12684992653) (lf 12684992653))) (node (node (lf 3154255887) (lf 12416639145) (lf 3457327) (lf 3154255887)) (node (lf 119309428007061) (lf 15638077641) (lf 102264245534736) (lf 119309428007061)) (node (lf 127005875314855) (lf 14832803989) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702701) (lf 1630361895557480490) (lf 11879702701) (lf 11879702701))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 3342661) (lf 7674638256168252850312)) (node (lf 10537361547) (lf 14027432139) (lf 128655075131446) (lf 10537361547)) (node (lf 15637749927) (lf 729175) (lf 15637749927) (lf 15637749927)) (node (lf 133602945179827) (lf 134156727894226) (lf 133602945179827) (lf 133602945179827))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 958579) (lf 1204359)) (node (lf 12013707411) (lf 4094124061) (lf 3490127) (lf 12013707411)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 133053390143546) (lf 85837127663781805736280084)) (node (lf 8560118009301034123400) (lf 119311441764505) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 3260675) (lf 7305658333200028598407)) (node (lf 1677910023) (lf 1515697) (lf 3178857) (lf 1677910023)) (node (lf 1288063580033433614) (lf 14027423888) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 837765199746654346) (lf 193520221224992) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 11476885643) (lf 101167352135830) (lf 3178789) (lf 11476885643)) (node (lf 819738705199775878) (lf 118210990497927) (lf 3391869) (lf 819738705199775878)) (node (lf 1368103) (lf 6241820755) (lf 1368103) (lf 1368103)) (node (lf 11142112670088899674150) (lf 127558852821158) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 122887) (lf 32439015923739) (lf 3178809) (lf 122887)) (node (lf 7969822190145161576584) (lf 1663051) (lf 117657945423896) (lf 7969822190145161576584)) (node (lf 819750800968704134) (lf 1540279456911376406) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11879686289) (lf 129207784521898) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 1543626759) (lf 1089971177462849682) (lf 206715971502168) (lf 1543626759)) (node (lf 14161207443) (lf 103916399599773) (lf 3424599) (lf 14161207443)) (node (lf 121506572181645) (lf 15906480269) (lf 1917034) (lf 121506572181645)) (node (lf 58827831894059) (lf 14765670602) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 110512261243017) (lf 9002857885867424759956) (lf 3449251) (lf 110512261243017)) (node (lf 3691175955) (lf 178126521466952) (lf 3285391) (lf 3691175955)) (node (lf 270361) (lf 63227757748243) (lf 270361) (lf 270361)) (node (lf 4094009387) (lf 63229100089443) (lf 4094009387) (lf 4094009387))) (node (node (lf 86321394720907) (lf 3825655861) (lf 3326245) (lf 86321394720907)) (node (lf 84122774184073) (lf 5973352521) (lf 3408255) (lf 84122774184073)) (node (lf 56628540203047) (lf 14832804051) (lf 56628540203047) (lf 56628540203047)) (node (lf 97318524510375) (lf 7047274569) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 95667176464522) (lf 11584834533905444192282) (lf 3391803) (lf 95667176464522)) (node (lf 1946378251) (lf 13758980235) (lf 128653330300956) (lf 1946378251)) (node (lf 3825541159) (lf 118761685926086) (lf 3825541159) (lf 3825541159)) (node (lf 32439284441139) (lf 15906472108) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 11208302727) (lf 3825639475) (lf 208914994790492) (lf 11208302727)) (node (lf 7748434236364146507923) (lf 4228341815) (lf 3408225) (lf 7748434236364146507923)) (node (lf 8117414157133615939732) (lf 183623811153934) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 1810525) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 2885804043) (lf 11437260579666835947558) (lf 3383707) (lf 2885804043)) (node (lf 5838921751) (lf 14228750536) (lf 3252619) (lf 5838921751)) (node (lf 10805813393) (lf 133605092925651) (lf 10805813393) (lf 10805813393)) (node (lf 11611234445) (lf 15705358563) (lf 11611234445) (lf 11611234445))) (node (node (lf 918828891648401546) (lf 11511025036863824265240) (lf 3326247) (lf 918828891648401546)) (node (lf 119309428007063) (lf 15638012103) (lf 3539327) (lf 119309428007063)) (node (lf 96218610196615) (lf 16443449557) (lf 96218610196615) (lf 96218610196615)) (node (lf 96218677297294) (lf 15638249672) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 6493974569610265067656) (lf 103366643826842) (lf 3547567) (lf 6493974569610265067656)) (node (lf 102814874558611) (lf 6241787981) (lf 102266795671606) (lf 102814874558611)) (node (lf 11879653543) (lf 1777753) (lf 11879653543) (lf 11879653543)) (node (lf 63225610002451) (lf 1666395641519685682) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 13355835527) (lf 12148170901) (lf 3162371) (lf 13355835527)) (node (lf 954862087250813074) (lf 516143) (lf 3539297) (lf 954862087250813074)) (node (lf 1812127759) (lf 663629) (lf 1812127759) (lf 1812127759)) (node (lf 102816082649227) (lf 14832803997) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 13624254603) (lf 101717107957927) (lf 3440927) (lf 13624254603)) (node (lf 118207768879239) (lf 6912925767) (lf 3539321) (lf 118207768879239)) (node (lf 1417385) (lf 133605092909203) (lf 1417385) (lf 1417385)) (node (lf 15906349229) (lf 1612345848116297766) (lf 15906349229) (lf 15906349229))) (node (node (lf 139279) (lf 12416639129) (lf 3522863) (lf 139279)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 117657408552976) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 16443416725) (lf 100617059360903) (lf 100617059360903)) (node (lf 97318524526737) (lf 129207851638955) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 7674638256168252833928) (lf 33539064504349) (lf 3211591) (lf 7674638256168252833928)) (node (lf 12550643867) (lf 14832738507) (lf 1490998) (lf 12550643867)) (node (lf 12416589993) (lf 5973401625) (lf 12416589993) (lf 12416589993)) (node (lf 102816485367955) (lf 134156727894194) (lf 102816485367955) (lf 102816485367955))))) (node (node (node (node (lf 1204363) (lf 133603213598867) (lf 7852679253) (lf 1204363)) (node (lf 14161191059) (lf 12685107381) (lf 3162451) (lf 14161191059)) (node (lf 85837127663781805736280076) (lf 14027432077) (lf 1753174) (lf 85837127663781805736280076)) (node (lf 1400875) (lf 119311441666201) (lf 1400875) (lf 1400875))) (node (node (lf 84122371432583) (lf 12685058197) (lf 3293443) (lf 84122371432583)) (node (lf 3691192343) (lf 1515681) (lf 3391851) (lf 3691192343)) (node (lf 1318945) (lf 14027391120) (lf 1318945) (lf 1318945)) (node (lf 1053944579064430763) (lf 193520221159456) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 13624369291) (lf 101167352037526) (lf 3227941) (lf 13624369291)) (node (lf 963853893275631750) (lf 127008023044231) (lf 3416479) (lf 963853893275631750)) (node (lf 30239724216359) (lf 7852433491) (lf 30239724216359) (lf 30239724216359)) (node (lf 11142112670088899674126) (lf 127558852591782) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 385039) (lf 11584834534455804051498) (lf 3277113) (lf 385039)) (node (lf 7969822190145161560200) (lf 7181279307) (lf 1245208) (lf 7969822190145161560200)) (node (lf 1035923583082487942) (lf 1540278906820018198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11879653521) (lf 7315742797) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 2617368583) (lf 1089973376486105234) (lf 206715971502136) (lf 2617368583)) (node (lf 12013756563) (lf 12685058205) (lf 3490135) (lf 12013756563)) (node (lf 121508719730837) (lf 5436432399) (lf 1982578) (lf 121508719730837)) (node (lf 58827831861259) (lf 14765670554) (lf 58827831861259) (lf 58827831861259))) (node (node (lf 900812294115631238) (lf 1499191) (lf 3482023) (lf 900812294115631238)) (node (lf 5838659603) (lf 1679561) (lf 3482023) (lf 5838659603)) (node (lf 270353) (lf 1522263958689046546) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 194620672491619) (lf 4094042157) (lf 4094042157))) (node (node (lf 95118293049483) (lf 3825655849) (lf 3162407) (lf 95118293049483)) (node (lf 101715094462613) (lf 7047159881) (lf 3441023) (lf 101715094462613)) (node (lf 10847144907794660253702) (lf 16443416787) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 96768768688294) (lf 7047274537) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 95667176464518) (lf 103916399648939) (lf 3506491) (lf 95667176464518)) (node (lf 3959660571) (lf 15772246155) (lf 1277980) (lf 3959660571)) (node (lf 7046766631) (lf 118761685926038) (lf 7046766631) (lf 7046766631)) (node (lf 63225610018867) (lf 1990771) (lf 63225610018867) (lf 63225610018867)))) (node (node (node (lf 13355786375) (lf 7852204085) (lf 208914994790460) (lf 13355786375)) (node (lf 86321931657363) (lf 516155) (lf 3440993) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 183623811121166) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 761941) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 2885902347) (lf 11437260579666835947542) (lf 3490077) (lf 2885902347)) (node (lf 100615582834835) (lf 1630279) (lf 3375481) (lf 100615582834835)) (node (lf 10805780625) (lf 16309199059) (lf 10805780625) (lf 10805780625)) (node (lf 15906218155) (lf 16242229475) (lf 15906218155) (lf 15906218155))) (node (node (lf 918828892453707914) (lf 12416639157) (lf 3244331) (lf 918828892453707914)) (node (lf 101715094446217) (lf 13490512009) (lf 83572547584016) (lf 101715094446217)) (node (lf 127005338443943) (lf 14564368533) (lf 127005338443943) (lf 127005338443943)) (node (lf 1450033) (lf 15638003880) (lf 1450033) (lf 1450033))) (node (node (lf 7674566190327676371080) (lf 103366643761306) (lf 3178821) (lf 7674566190327676371080)) (node (lf 10537361555) (lf 7315529805) (lf 117659958689846) (lf 10537361555)) (node (lf 12416524455) (lf 5973401685) (lf 12416524455) (lf 12416524455)) (node (lf 102816619602099) (lf 1666395090623021106) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 11208417415) (lf 16443154611) (lf 3187075) (lf 11208417415)) (node (lf 954862087519248530) (lf 1548473) (lf 3342691) (lf 954862087519248530)) (node (lf 1288063580436119574) (lf 663625) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 129205167055019) (lf 14832738461) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 10403045515) (lf 101717107957911) (lf 3473695) (lf 10403045515)) (node (lf 118209782161559) (lf 5839052807) (lf 3187075) (lf 118209782161559)) (node (lf 1482921) (lf 16309182611) (lf 1482921) (lf 1482921)) (node (lf 15906218125) (lf 1612345848116068390) (lf 15906218125) (lf 15906218125))) (node (node (lf 3154239499) (lf 101717107875993) (lf 3178801) (lf 3154239499)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 1179664) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 1761367) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879702697) (lf 129758144512202) (lf 11879702697) (lf 11879702697))) (node (node (lf 1204243) (lf 4094124085) (lf 3342667) (lf 1204243)) (node (lf 12550627475) (lf 15906480331) (lf 117660227125306) (lf 12550627475)) (node (lf 15637815465) (lf 729173) (lf 15637815465) (lf 15637815465)) (node (lf 133603213615283) (lf 134156727763122) (lf 133603213615283) (lf 133603213615283))))))
set_option maxRecDepth 65536 in
private def p2569583 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e2288c2d90569 0xe0c27344398996 0x145616c838a8a27 0xad228bc3b30785) (w 0x12ec24b4519870e 0x12e61d484978972 0x48c28dc4390925 0x10d4264841a8a3b)) (q (w 0x132626584c8886b 0xea428fc41b0926 0x11ae265846a8a43 0x12da251c42f0945) (w 0x81412244c98992 0x10cc2214523816e 0x149e0cf81d48a4b 0x9ca294c2030489))) (q (q (w 0x134c20d452b8406 0x106c21984d489a7 0x12bc21f44438886 0x2f41b8452d88b6) (w 0x14c60c681c68a5f 0x22299c161078d 0xd541fd4535840e 0x102a29bc33506de)) (q (w 0xb641b84225844a 0x10c1f142d185a2 0x48229cc1d105b3 0x864104452d8a5a) (w 0x14f60af83c48a77 0x125626284c70929 0x120a29fc49b0931 0x126c2424483895e)))) (q (q (q (w 0x10b62168460890b 0x11b2230c51b074d 0x10ee21d846d898e 0x1134156842b08f5) (w 0x133e267841a8a83 0xdb21c2c3850a31 0x10bc22d45198672 0x123625d848c885f)) (q (w 0x13422a1c42d0879 0x116e20d845b095e 0x10cc22e45458392 0x151e0ca81d088bb) (w 0x13122a4c15f0491 0x10c4220454b898e 0x10c424c83a68883 0x126623b82ac8863))) (q (q (w 0x10ae09d842b0899 0xc5c24984cb0901 0x10fe241843e889b 0x89c1ad810f013d) (w 0xf1e0af83c6844f 0x44a240c21d013d 0x110c0914483873e 0xa1c0fb82728997)) (q (w 0x2dc10082448a9b 0x6cc0de83e28a9f 0xc1618283ec8aa3 0x1d2259c4bb0965) (w 0x10722a9c03b0082 0x42228555897e 0x131c25845578276 0x15660c681ca8963))))) (q (q (q (q (w 0xba2adc357013d 0x1074000455d85be 0x10cc238441d883e 0x10ce1cd8414883f) (w 0x11c6020804307c9 0x12a22afc0ff071d 0x131c25344a9895e 0x7860f081d2894f)) (q (w 0x121a257c41f04cd 0xce41c94487897e 0x128625d84a08ac3 0x12ee00f802306e5) (w 0xad22b1c3530569 0xbc22b2c35505be 0x5dc0b34567808e 0x11da2b4c249048a))) (q (q (w 0x11de15680010aaa 0x4422aac2290815 0x9222b5c04f0522 0x80c13c456d8406) (w 0x15c614482768adf 0xdba2a0c5410275 0xe1429745738672 0x15d61ac83fa8a5f)) (q (w 0xe3a2bbc337071e 0x47a2bcc39305fa 0x80c200457b8152 0x15fe0fc82448afb) (w 0x132620d84c90821 0x147c1d24581880a 0xe3c2b3838c8b07 0x87c11482728acf)))) (q (q (q (w 0x48428d83a88b0b 0x47a2c3c05d0642 0x104a2c4c29701de 0x80c1fe44138972) (w 0x162e17783e48973 0x15ba2a1c543046d 0xc7c1d4456f8346 0x163e266841a8b1b)) (q (w 0x97e0ac825f048d 0x106c26284c70999 0xab220ac415098b 0x9c06e447b88f6) (w 0x123e24d848e898f 0x9b4266c41f09a9 0xb2c1b6426d8836 0x118e23a84628b23))) (q (q (w 0x11d620d823709aa 0x2ae055859384a2 0x16561b6802106dd 0x7c0b345918b22) (w 0x47a2cbc243048a 0x96c1214599816a 0xf1401182c88b37 0x11e4156459d8786)) (q (w 0x100410f840a855b 0x125c206447987f6 0x113622683a88b3f 0xe4a2d0c3530719) (w 0x133420d45a38202 0x169605a8236899b 0x1642266c4cd04d1 0xa2c13a45a786aa)))))) (q (q (q (q (q (w 0x16ae02e81208b53 0x1552240c0850901 0x2ec12f455586b2 0x166614d859884bf) (w 0x2213c4270001 0x108400044298852 0x108e21180008843 0x4ea000c4250001)) (q (w 0x111c09d4425888a 0x111e224813a888b 0x106a09dc44b0275 0x134420d444989aa) (w 0x10de24d84368837 0x1082225c4bf089d 0x12d421144218982 0x111625a84448847))) (q (q (w 0x111a000c4ad0001 0x12442134447895a 0xab624882ac884f 0x10a2227c47308a9) (w 0x4bc2c3442988e6 0xf341e7854088ab 0x124602281a888e7 0x126e002808d0ad1)) (q (w 0x9e413a81b30351 0x12b600380910367 0x100225ac34d0ae9 0x4821a7c3fd069e) (w 0xae423b443f887e 0xca41c742bf857e 0xdca25fc36301d2 0x110408f44c1858e)))) (q (q (q (w 0x6dc1f644d189a6 0x15a6050837089ab 0x126a2bac01b0011 0x741b9449b8126) (w 0xb0623e82c08b0f 0x11e21f5c4ab07d5 0xecc1ef447d8766 0xbd417983128957)) (q (w 0x16b614781428627 0x16be16380bd06e5 0x13022d8c30100ed 0x12541d244c18186) (w 0x2fc2b944958832 0x16d624080e28b67 0xb561e482d50789 0x9e413b821b0419))) (q (q (w 0x68c07c82768b6f 0x12b604984ac8b73 0x16ee144819b04ed 0x90a2dec2f10721) (w 0xe7415a45bf8406 0xc2426a439f873e 0x134a26ac3df07ca 0x8c0b244318862)) (q (w 0x83a2e0c3c50786 0x170e12482470432 0x14461a983030a21 0xfc22e2c0f7071d) (w 0x9ca1f8c4cf0966 0x47a2e3c2030336 0x58c12345c9814e 0xc0c15a45cb8176))))) (q (q (q (q (w 0x173e02980748b9b 0x10622e8c2030b2d 0x125c1d245d3880a 0xf3c0a483bc892f) (w 0x175e05a81228bab 0xdba2ecc1010add 0xe222edc33d0182 0xea21c4c2af0566)) (q (w 0xcfc2e245dd86f6 0x167e2cf83a88b8b 0x15224ac39b0929 0x23400440558602) (w 0xe541c84301803e 0xdd415b844c8bbf 0x9e2226c36f06e6 0xecc1f245e1833e))) (q (q (w 0x17960f181d28bc7 0x179e07880f30851 0x17a613b821b04f1 0xfea2f5c0fd04ed) (w 0xecc1a5c3550696 0x17be0ff82728bdb 0x16b22f8c20704e9 0x55c0e745ad8522)) (q (w 0x9dc04782728be7 0x98413181428beb 0xad41a9838e8bef 0x17ee12082788bf3) (w 0x17322fec08b0011 0x17361c98391069a 0x10041fd821f0411 0x18061f484168bff)))) (q (q (q (w 0xdbc165c2d30595 0xce4200460386e6 0xfec10f84008c0b 0x824200421f8672) (w 0x17e2303c339043e 0x57c12345f98af2 0xf240bd81648c13 0xb0c15a41658786)) (q (w 0x5dc10782448787 0x182e2e18167027e 0x712306c4b107e9 0x7cc11a460f88ba) (w 0xdbc00e82ca8c23 0x6f41f642cb86e6 0x6c00e83c88c27 0xdbc16185f88c2b))) (q (q (w 0xb0c1b845f986e6 0x186601083c88c2f 0x168c1a0834d0721 0x18761a683408c37) (w 0x99a30fc08d07fd 0x7b614a81ed04fe 0xf9213fc3ad07e5 0x132a14ac3e105fe)) (q (w 0x2d41b142ff80ce 0x140c07784ee8c43 0x18961cd83a48c47 0x9da313c33907f5) (w 0x184e14a83e10c26 0x752257c4af0891 0x76c0a146298342 0x15d2316c1df0c57))))))) (q (q (q (q (q (q (w 0x15d60e881cf007e 0x15d22fac2770bea 0xd3c112462f81fe 0x125c208463187fa) (w 0xb2616a82c8892f 0xf12319c3b30791 0x88413946358766 0x5f40bb81ce8443)) (q (w 0x5f610c822082ef 0xec2110c4c10595 0xcf430142cb893e 0xe4c2bc82f08763) (w 0x1ec183805685e3 0x10c2b0405780ea 0x18de14d84fc860f 0x3fc1c9809304e9))) (q (q (w 0x6400f81d28c73 0xbbc07d83908c77 0xf8402483de8c7b 0xc9415783268c7f) (w 0xc9e0228274864b 0x4dc320c02b01bd 0x191616e83d68c87 0x145e16e82d30a2d)) (q (w 0x91c121806b0bf9 0xb6c1eb464783a6 0x19261c184e485b7 0x1922325c093041d) (w 0x1040e7464986f6 0x90c045820e8083 0x68429c464d848e 0x10602081d28a73)))) (q (q (q (w 0x5ee0bf817b03a5 0x17f2094c1290b91 0x172613a8277033a 0x50a327c395071d) (w 0x39a328c1e503ce 0xf402a46538132 0x88600c822080ab 0x1b6036800300dd)) (q (w 0xff2037c29b0bad 0x161a1a7c34f0816 0x1408145878032 0xc8426c41038006) (w 0x96c12b81428baf 0x83c00281668cab 0x196610d82448caf 0x196e1e282d507ad))) (q (q (w 0x19761f0829507d9 0xe4a164c2c90791 0x50a32fc3b907f2 0x9d2330c289050e) (w 0xa1c0a0854d0922 0x198e05f82448923 0xed2332c2030c61 0x16fc333c34f02b6)) (q (w 0x5d42df46698406 0x7dc0a1466b8ba2 0x19be202850e8cdb 0x17aa338c2a90be9) (w 0xce42ca45eb8516 0x3b407584288ce7 0x3b617785a281d7 0x9e4336828d04ed))))) (q (q (q (q (w 0x16fc00f8244851b 0x19b412246758406 0x158a0acc01f02b2 0x19de1b7837305a6) (w 0x91a169c2d30715 0xe4233cc01b0032 0x6e41f0467b8086 0x304122467d8cba)) (q (w 0x1a06194864e8cff 0x914123815b0cd9 0xb260ad82c88d07 0x17ca262c4c50ba5) (w 0x1a160cf85f383be 0x50a343c1f3046d 0x15820bbc17d02ee 0x1392344c0450092))) (q (q (w 0x1842272c0b5014e 0x2a427b4611852e 0x1122271c4e509c6 0x19dc1c744e58c1e) (w 0x106a27bc3390af2 0xa5c266460f852e 0x5660ac8246899b 0x1a2e102861f0489)) (q (w 0xfb230fc5fd0c3d 0x534284430d861a 0x13ee0e4853109f6 0x1426139823d039d) (w 0x14ae14481990a55 0x1a36049808b06dd 0xab2347c05b0241 0x6f42fa42ad872e)))) (q (q (q (w 0x67c1f0865d0cfa 0xe641cb847a8d23 0xc040d185848d27 0x15f429485bf069e) (w 0xc0633284b90406 0xab21c0c3810b19 0x3c0a842ad8732 0x53a007c1c5038e)) (q (w 0x5ec32d40118022 0x9342154151878a 0x742fe41c5849e 0x5ec02086090486) (w 0xf2432d817f0302 0x220c0c53d02be 0xcfc2af442b8bb2 0x14a60d081d08973))) (q (q (w 0x104323447188e2 0x151e03485468a7b 0x16722bec27b0555 0x5740e9458587ae) (w 0xa8c338458d8cf2 0x1766079841c8b3b 0x132a1f5c44507d5 0x3bc27544458142)) (q (w 0xef623983bc8c8f 0x13ac1cd83210861 0x34166847688e7 0xbe401983490102) (w 0x47c1d283a70832 0x130c08381050242 0x11ac21b84410a7e 0x3bc1cd826908de)))))) (q (q (q (q (q (w 0x8ea019c297050a 0x1762040c1cb023a 0x51c212810581e2 0x7b404082830296) (w 0x118c22e826d04ce 0x20614b8449083e 0x41e14b818d095d 0x18e031805f084d)) (q (w 0x90c020863b0bf9 0x10d20f6c15f0c12 0x54c32642cd852e 0x514050824685f3) (w 0x13c21a4c1cb0246 0x14741d44437880a 0x11be1bd83a488d7 0x12be05a85430b31))) (q (q (w 0x1772275c05d0995 0x13c6237839b0bae 0x48a28ec32109bd 0x5342a2454380ce) (w 0x175e1ae84808a8b 0x1d22ecc15b0c99 0xc6c03e45dd8052 0x19e400446658a42)) (q (w 0x19e60bc82468ce3 0x96612c81fb0cc5 0x133234ac3b30591 0xa406e469783e6) (w 0xc2e18580768d33 0x9d234dc14509c9 0x154c0d2469d83fe 0x1a8618d80788d3f)))) (q (q (q (w 0x11da33cc67901c9 0x11cc26e432b8656 0x4ac09784d888e7 0x140c0c6850c88ef) (w 0x2fc2da86628d47 0x4fc0a081e88b6b 0xbec01583228d4b 0x13fa191c07900ea)) (q (w 0xbbc00446478c8e 0x4b409584e08d4f 0x1aa615e850a89c3 0x12ae2f181b70955) (w 0x1372355c39b09dd 0x144c1d244dd8d1e 0x4bc09684d68d1f 0x45c1ad809c89af))) (q (q (w 0x794155409d8222 0x12fa357c1350d5b 0x2a426784d1091a 0x3e0c4800e897f) (w 0xa74033851d08d5 0x1ac614e82fe88d7 0x4b42c18395097d 0xecc180437d86fa)) (q (w 0x12fe14485c68603 0x13521bec29d06f9 0x171e1c8839307f2 0x11f429b82410c09) (w 0x11f619c83b30cb6 0x91c1b980230c05 0x47c28d868e8a6f 0x1ace1c680e9072a))))) (q (q (q (q (w 0xbbc2fe46b58b8e 0x14dc05080c30d6a 0xe4a35ac47d0b2e 0xd4c1d046b38d66) (w 0x1dc1ba846b026a 0x159c2b2846b0a2a 0x10c01e837506aa 0x24359851905da)) (q (w 0x10041ff80a10782 0xa74122867f0486 0x150a03bc3390982 0xe54347849d0a4a) (w 0xa7435982ed0ace 0x81419c84c10012 0xd2e1a584788a2b 0x91c2b983730782))) (q (q (w 0xce403b85150142 0x89415885a680ef 0x19c28e844c8a2b 0xe7c1ab811900a6) (w 0x180c08182c50716 0x8fc2b984f706e6 0xce428a83ff0286 0xacc1ac85668207)) (q (w 0xce435a4357844a 0x15dc02386b2889b 0x11e405080c30bfa 0xed42cb85370a2b) (w 0x141c19c844d00ee 0x4b4065829d0382 0x11f4081444d86fa 0x40e12b82a7053e)))) (q (q (q (w 0xb0c02385a10715 0x13dc1b9836f0012 0xed4102823f0982 0x40c1ab83fb07fe) (w 0x32c22685070672 0x141a081c37d025a 0x1a2432e423f86fa 0xecc2cd82470bfa)) (q (w 0x96c09e815b0982 0x1a9c35943578672 0x14dc05080c30182 0xd5e19c825b06ae) (w 0xed429b85150801 0x8fc19c835700ee 0x32c14e810304b6 0xa443574077825a))) (q (q (w 0x40e1e083728197 0x166a11fc30505b1 0x10aa16cc13f0cce 0x195433a85070cfe) (w 0x22182c203097e 0x221abc0c10186 0xf040b18373067a 0x50c29583570ada)) (q (w 0x1244283834f076a 0x19a21abc203060a 0xc14248835704b6 0xdf40e080770406) (w 0xc162c0850e80ef 0x1ac21abc51d0a41 0x12621bec0a1025a 0xbd41cb841d063e)))))))) (q (q (q (q (q (q (q (w 0xf061d283a90717 0x11740e580370241 0x17c26984490882 0x14141258580806f) (w 0x4840a280f3048e 0x11041c5805f006e 0x14842c180a3014a 0x4b414e86b109a6)) (q (w 0x176202fc37d00ee 0xe0c02f442b827e 0x11360fb849080bf 0x153414383270011) (w 0x4042dd432783ee 0x284358447d8286 0x6640808570897f 0x58c28ac0090286))) (q (q (w 0x91412381f70402 0x150e125830482c7 0x17c14e84bf02c6 0xbfa0b1c12d00ee) (w 0x160c01b838b0146 0x5140b3800b0a42 0x150c0e0812d048e 0x58c03b829d06fa)) (q (w 0xa2c09a82aa8017 0x4f425f8682806f 0xc428f83c080ef 0x9140ac82010012) (w 0x1ac405080a3014a 0x2c14e825b027a 0x2e1c1812d00be 0x17e1b782d306e5)))) (q (q (q (w 0x28e0a1828f09c1 0xaaa052c00b09cd 0x16120acc1330b5a 0xfb40a182af04b2) (w 0xbbc25541638766 0xecc004863f02c6 0x139212cc5cb0a46 0x91c0a282d38d46)) (q (w 0x75c26f805b088a 0xcc27742ff82b2 0x7ac1c1c50306fb 0x16c22282450717) (w 0xbfc272c4df0957 0x9660528259053a 0xbfe02680fb0221 0x50c0fd84bf0489))) (q (q (w 0x2bc05983c08a3f 0xa7426986b10a7e 0x7ac1be40318062 0x32c01885070cc6) (w 0x147c2e585230012 0xc628180a504b2 0x58c0de81b90555 0x148c1d980090c7e)) (q (w 0x4bc26f40af8b96 0x75c34d824282c7 0x1a8c0a1815903f6 0x58c27780cb015e) (w 0xa7401881270256 0x1343324031814a 0xa4c15540af8266 0x79c057813702b3))))) (q (q (q (q (w 0x4fc14e846b0052 0xb22057c0a1027a 0x1d4021803f0cbe 0x6e402682928373) (w 0x137c01481e70556 0x1a540578127025e 0x56c1238243017e 0x24018813f027a)) (q (w 0xc605285230b96 0x2be14e864709b9 0x3a406e80a109a1 0x1ce08c811500e6) (w 0xe5403980990285 0xaac1ab80cb0b06 0x50a039c1330856 0x16b403941b98522))) (q (q (w 0x2c01884e70856 0x19c0e44073853a 0x19343078145085e 0xa740e086a509b6) (w 0x3c22341bd83ae 0x95423284670896 0xc14337840d02e6 0x12dc224845d0a06)) (q (w 0x2dc2bf400f886a 0x3e109800e816f 0x4cc2d682ab03ae 0xa7400583bb09ce) (w 0x50c018842b045e 0x16b415581bd0196 0xc427381330856 0x1ce039812f0016)))) (q (q (q (w 0x5ce14e847709c9 0xeec005822f001d 0x75c2158143053a 0x5cc09b82ab03ca) (w 0xc400584e700e6 0x6f609584ee801f 0x1e20e4c4bf0cb1 0x148418d82ef00e2)) (q (w 0x72414985510376 0x5cc09b829d0382 0x172c00781bd0542 0x3e039800b09ce) (w 0x3a410780930c9d 0x1642228121048a 0x72414981bb00f2 0xc6c16981d70556))) (q (q (w 0x134c2c185210882 0x10ac1dc865b028a 0x3c0398173026e 0xa74005803109ce) (w 0xd22007c073037a 0x83a018c12f00b6 0x198c070868d0132 0xdec2834071817e)) (q (w 0x38a038c07100e7 0xb0c107802f043a 0x2fc33183710d1a 0x7262e5837b0a0e) (w 0xdbc07083510901 0x96603980bf0cc6 0xdd41bd85b30a0d 0xb2605f80728527)))))) (q (q (q (q (q (w 0xa4e00782930149 0x10ac1ba81c909cd 0xb4e0eb82aa8393 0x96409b837500e1) (w 0xa4c0e484e7026e 0x3e005800f06ea 0x127429286230241 0x24c30540718752)) (q (w 0xdc41b782470046 0x14da0e4c0bf0cc6 0x58c1ab4293817e 0x1ca1a4c29d0637) (w 0x6c433e83f90526 0x165c2d682ab03d2 0x19e2149c1330382 0xd241ba82930592))) (q (q (w 0xa4e00780a50266 0xa74033851d00e1 0xe6c26c407188ee 0x1c2164c4ab0b06) (w 0x8c0b340718526 0x2fc011c371048e 0x59e1ba837b0a0e 0x91c19a81790b69)) (q (w 0x1cc1a4c0bf06de 0xa4c038837502ce 0x1c600780a50382 0xaac0f481b10cf9) (w 0x19c0e542938b5a 0x193432e8145030e 0x4cc149813f027a 0x11741db80a502e6)))) (q (q (q (w 0x3c038829d0892 0xdec05740718382 0x7ec0a140af88ee 0x1d2149c59702e7) (w 0x154c026807d047e 0x97c01481e70012 0x32c09b85230526 0x79c0ac423f8382)) (q (w 0xc8a09ec13f027a 0x6ec2a882ef0ce2 0x4f414981e50556 0x3c0e0823f0a46) (w 0x56603880a5026e 0x6ee2cb86570c99 0x69401d80450221 0x69614780990cba))) (q (q (w 0xa40f3869f0cb9 0x4dc06581a50376 0x19c0e341a5876e 0x19f4224818708ba) (w 0x6ec10d82ab03ae 0xedc0d2813d0b2e 0x704052813702b2 0x1c6038800f053a)) (q (w 0x117426f86a30061 0xc626984490882 0x91c097805b0889 0xa4a0acc17509be) (w 0x41c28641a58382 0xaac0f5827b0a06 0x32c0d281e705b2 0x3c14e81330062))))) (q (q (q (q (w 0xb220ddc0a500e2 0x3c14e81c102ce 0x59e0dd8477014a 0x11041ba8349015d) (w 0x11dc0b384d30592 0x2be0dd80a5053a 0x4f40e0838b0b2d 0x6ec05280af026e)) (q (w 0x41c2744167801e 0x9ec0b3812b09da 0x7ac0d281e50556 0x2bc09b813d0b2e) (w 0x1c400781c10376 0x72428340af814a 0x9fa0b3c37506f6 0x696287850d0cde))) (q (q (w 0x165c0f581bb8a16 0x7262c784b10382 0xab410a846904a9 0x143c18281a50ba6) (w 0x28428383650576 0x130c11782450cc6 0x163c25884d3091e 0x25c06e4215886a)) (q (w 0x142c10a820f0482 0x5d4155827b02ce 0x4fc0b5864d02f2 0xa740e081330392) (w 0x29400780710016 0xa740184167815e 0x12c40d2403180e2 0x7ac0b5c50b0b1e)))) (q (q (q (w 0xc409b813d0b2e 0x70405280af02ce 0x3e0078071053a 0x2c007825d09cd) (w 0x3e35585828017 0x1244004852b0285 0xc6101830105b2 0xf12038c5b90011)) (q (w 0x22057c15b02fe 0x50c0d8857101f2 0x704226828b0556 0xaac03883b9015e) (w 0x9742a7828b0266 0xc9c23e800880e3 0x29412e85cb0a9e 0x113428a40af8016))) (q (q (w 0x172c0e0854f015e 0x1dc00580a504ba 0x1de052825d0016 0x3a4090805b09bd) (w 0x124c278847280b7 0x14b40e340af886a 0x59e039800e827b 0x5d614581330555)) (q (w 0x3c05f83750045 0x16c146402382ce 0x9740ba81e90362 0x110412e80230382) (w 0x2c052807709a6 0x5d2011c1c1053a 0xa74005825d02b2 0x38a02dc0a50046))))))) (q (q (q (q (q (q (w 0xdbc0bc85b506a2 0x3c05f8375048e 0x974011805b02ce 0x19b2011c29d014a) (w 0xa24155405b83ca 0x165c0fb814300b6 0x56609b825d00b7 0x5d4007837504b1)) (q (w 0x8c09b815903ce 0xa7400580a504ba 0x1ab2011c0770382 0xfc03a40778512) (w 0x5d42b784770072 0x174433583b502f2 0x241938031069e 0x80c2df86750a9e))) (q (q (w 0x1c2018c12704ba 0x8a038c25d0b96 0xdec206415982c6 0x2fc0c285070796) (w 0x1a0c0ad81e70052 0x10d419384b70286 0x1c42a784370b96 0x704018812b053a)) (q (w 0x8c093815900ee 0xc600580a504ba 0x704005812700b5 0x79c0ba84ee80b7) (w 0x4ac0ac803100b6 0x2c052825d0046 0x8e0df830c8017 0x9a2018c1dd0a8d)))) (q (q (q (w 0xa5c135405b852e 0x29614b826680e3 0x4a20acc2970a61 0x1430f41298536) (w 0x5d614d84ae82b7 0x9b20d2c2990a89 0xa5c27d41bf852e 0xce09580328393)) (q (w 0x16920eec2970d0d 0xacc2de41e98536 0x80e1788341069a 0x14da0dbc1b70285) (w 0x16a2107c2450c96 0x2a42c4421581fa 0x8be0af865a8153 0x192211fc2970a05))) (q (q (w 0x147405785210266 0x188c2bd40af824e 0x134c220850709ce 0x50a12ac503052e) (w 0x101424a42598512 0x13fc28284e906f6 0x97e13d82970cc2 0x2a627380a909dd)) (q (w 0x140a12ac66104a9 0x15a2054c5070152 0x13ac26f4267856e 0xd140a283bc84d3) (w 0x7ac0f883f10486 0x105c1f383e9075a 0x14340dd8503098a 0x1284285850f0cde))))) (q (q (q (q (w 0x163c26784c30962 0x7c613d823f086a 0xe32135c13f05f1 0x3bc02d426d8672) (w 0x54c121405b850a 0x9ae12d826a84ff 0xa1613d81870149 0x19fa005c00b09e5)) (q (w 0x674004428d8402 0xa9c2c6859d0527 0x2242e442ad8552 0x153c12282b3818e) (w 0xaa42c682ad0402 0x90a15dc2a3054e 0x5740ed81df0cda 0x80413f42c98c76))) (q (q (w 0xb2415980c704aa 0x4042e4425588ee 0x9fe05d854f0012 0x67402085750bf5) (w 0x2ec13f82a10012 0x2ee00582550a9e 0x78c29e81530cc1 0xaec05d81e30556)) (q (w 0x7dc31540bb8016 0x95412c82aa84ab 0x91c122815303ee 0x2ee00582bb0176) (w 0x19b412181cd04e5 0x7de15581db03be 0x2c15d80bb0516 0x14240c981428177)))) (q (q (q (w 0x95c152825b053e 0x2ee00580bb04ab 0x10412cc1530285 0xa242c6827f8012) (w 0xab40fb82a1050e 0x95400580bb051a 0x8fc0b540bb8016 0x8fc1bd831a83ef)) (q (w 0x2ec00581e30a0e 0x91c06185fc84ab 0x7dc33e81a1039a 0x9a20e6c3b703d6) (w 0x198c05084d7047e 0x9540e681f7848a 0x73600581e30176 0x5ce0ef81db02e5))) (q (q (w 0x46404480390011 0xe8c1ca8477022a 0xffc28e822b0a42 0x123c29f83630652) (w 0xaa411f80a109a6 0x50c0ae824503c6 0x2ec0e681730486 0xdec00581df03b6)) (q (w 0x5cc0fb40398a0e 0x2c0f181cd0072 0x8fc05740398176 0x5ae14b816a815f) (w 0xe5c12981ab0a81 0x139c0a183cf079a 0x142c1df82f50266 0xc142908583001e)))))) (q (q (q (q (q (w 0xdcc1ba8145056e 0x24c0fc868d048e 0x5ac23880090bfa 0x12841db826b0b1a) (w 0x2bc2818297099e 0xe4155812703d6 0xe0a0b5c0bb0016 0x49c0f5816b026a)) (q (w 0x5ae05d80390556 0x140c14b812704d1 0x28405d80390556 0x13420b9c16b048a) (w 0x5cc09a823f0c46 0x2ec0b582450142 0x5ae01c82ab024e 0x5ce281829706ad))) (q (q (w 0x7420d5c0bb0a05 0xdd42b941cd8092 0x6ac14b81270a42 0xaac02080af0482) (w 0x814004851d0176 0x2c01c816b0b1a 0xaac05d80ae8357 0xbbc2b040af8072)) (q (w 0x2430280fb076a 0x2bc331867f0272 0xaac005858d0356 0x50a057c16b0072) (w 0x8140fd80090062 0x127429280a88273 0x234044864f074a 0x91409b8649018e)))) (q (q (q (w 0x4d429e81530272 0xaac093816b015e 0x2c05d80390b1a 0x1a434481d0818f) (w 0x4e4063867f0012 0x5ac057853d02a6 0xe600580390b1a 0x59a057c5ad04bd)) (q (w 0x31e13580af0b5a 0x9ac06385ad08ed 0x31e00580390176 0x141c1bd80bb02e5) (w 0xa3c291827e8273 0x4e423b84d70522 0xe4150858d018e 0x6e41c140c78016))) (q (q (w 0x2433f81eb0436 0xa842c681f108e2 0x2ec1358039018e 0x19fa09cc3b70016) (w 0x15d41834167840a 0x5ae004868903a2 0x163409c816782ce 0xe4063800b0542)) (q (w 0x2fc12c82468273 0x11dc26b8291051e 0xe400580c70272 0x148401d86a0817f) (w 0x3a063c06903a2 0x9ac1bd80af0b5a 0x141c00580390176 0x8a40dc800e815f))))) (q (q (q (q (w 0xa8c06380090d16 0xa8429e81530b1a 0x14a2063c50706f6 0x8fc063413980d2) (w 0x2ec01c80bf015e 0x86c10740af8016 0x4e400480c10cfe 0x31c05d81f0818f)) (q (w 0xa8405f80af0b1a 0x59c05d800b0072 0xe4150858d015e 0x173403c40af8016) (w 0x114024803b0056 0x1a405181d10aa6 0x11615182a10062 0x1a605180b70285))) (q (q (w 0x24034829109dd 0xa842c6812b008a 0x9ac05780bf0072 0x1382034c00b0176) (w 0x1a2c29182290372 0x1e4022800880f3 0x1634034853d02a6 0x2fc00580390542)) (q (w 0xc241c84039815e 0xfc02183e307da 0x76c00486290342 0x22c31681fb0772) (w 0x60412181ed0c12 0xfe01c800b02be 0x14741e5866f0b3d 0x8426b8649078e)))) (q (q (q (w 0x78c01f85cb0186 0x7b4304862d03f6 0xe4005815f0486 0xc1405d823e8043) (w 0x8412e86490496 0xa5c04e800e8073 0x140c26b85750046 0xed401881950a72)) (q (w 0x10411e86310caa 0xa9c15282570012 0x3e12e8649053e 0x171429284e10151) (w 0x8942088359097a 0x81419f83ff0806 0x2c3248039001e 0x8412e824b0176))) (q (q (w 0x8fc2898304801f 0x8412e824b0176 0xa940b5800a8047 0xc6011800f0042) (w 0x3041ff835500bd 0xe619e85db040a 0x97400780230062 0x1924290400f8042)) (q (w 0x882011c29709ae 0x18ec2e180230672 0x1ac281851d000a 0x2c152815d03a6) (w 0x8412e80bb001e 0x13843278496801f 0x20c0ad81110806 0x924324808d0112))))))))) (q (q (q (q (q (q (q (q (w 0xa9c12582050072 0x6d4020829f04ba 0x73c32a81970772 0x3c11782a502be) (w 0x8e010825b0016 0xf2c26086490825 0x135c28e83c707f2 0x18ec035801d0492)) (q (w 0x97412580230012 0x65c1dc81d30082 0xa940af81cf0caa 0x96c005800f045e) (w 0x3fc004400b8042 0x4c406e400f8202 0x6842c54021812e 0x3842ae80dc8047))) (q (q (w 0x23c04884008063 0xfe1a985908073 0x186a020c32d0655 0xe4a022c0070202) (w 0xbb41c6405f86d6 0xbbc1c640698ace 0xf0c28c406b8ace 0x7400c837080f3)) (q (w 0x53422d81ca8107 0xc8423085aa811b 0x276162852e8123 0x28e104853b0ca5) (w 0x22054c0670119 0xb1c29940af81ea 0xb1c0b083c8816f 0x2be07c80ae8177)))) (q (q (q (w 0x13f201fc34d007d 0x13f205fc50b029a 0xd92054c50b0152 0x17409140c3891e) (w 0x3d61338316818f 0x180a07cc0ef0241 0xe8a09cc0050936 0x54e1bd84d30a7e)) (q (w 0x56e06f851100f9 0x1f20aec4430249 0x11206cc11301b2 0xc52022c1a90092) (w 0x1140d34049887e 0x14040d284f4808b 0x123c1b341138392 0x59e306858e82bf))) (q (q (w 0x9da092c0670249 0x76c2fa416b8516 0x106a0b9c1930512 0x6c0b441818952) (w 0x48c05880ea8037 0x110c09040eb8242 0x5a635181ca8247 0x6561bb837908f5)) (q (w 0x134a0cbc39b0861 0x68615e80c38186 0xf6a0d5c62d039d 0x10141f941818302) (w 0x6fe0f981be8373 0xcc20e4c43b00b5 0x7b61b283670686 0xbc20f8c2fb0b61))))) (q (q (q (q (w 0x7de00380ff095a 0xb8a0fcc1310c81 0xb7c2b141fb87a6 0x47a070c0dd01c2) (w 0x1a041b1411f8a36 0x816267848d0b06 0x220aec29b02b9 0x7242c44209811e)) (q (w 0x7de0e081f68393 0x392107c33b05e1 0x40c1da42218ab6 0xaaa081c6050672) (w 0x8a609b81e704c6 0x27207cc29701f1 0xa7409e409d855e 0x2460978090827b))) (q (q (w 0x3aa01fc2b1007d 0xa6404640eb8536 0x4e60608138811b 0x1802054c29d0151) (w 0x2c31b422f8506 0xcf41038400847b 0x90e1aa840a8483 0x252010c0b90041)) (q (w 0x18741c940958172 0x6dc1f242458722 0x2d427c41b787be 0xd8c1b082bd048f) (w 0xea418f86928493 0x88c06f4253874a 0x141d840df81ca 0x9561d980388447)))) (q (q (q (w 0x161a12bc37b0a41 0x14d42f042598672 0x976143869c84b7 0xad212fc2870bdd) (w 0x11e2133c5ed0a2e 0x9a601c833f0aee 0x1862135c34b0b29 0x5840a8427f803e)) (q (w 0x60c1eb41518c2a 0x4c406c418385c2 0xaf41bd836481b3 0x7c00c8526851b) (w 0xa6624581ec852f 0x3d602e80f5018d 0x20214dc6330a1d 0x18142874081831a))) (q (q (w 0xa7e200850e853b 0xbc2151c4bb03a9 0x88c28742a98126 0xab603381228447) (w 0xabe1908461018d 0x143a159c3390a1d 0xff428741ff83fe 0xb161fd850e8577)) (q (w 0x143a164c3ff0a1d 0xfbc20442d98766 0xb8629a850e85bf 0x143a17ac3ef0771) (w 0xfbc10642f987f2 0xc0619a850e841b 0x143a182c3370a1d 0xfbc1084307867e)))))) (q (q (q (q (q (w 0x82e1f7820a8423 0x143a103c2070a1d 0xfbc1db43098ac2 0xc6e2bb850e861b) (w 0x143a191c4b50a1d 0x171428743278a32 0xcb6303850e8657 0x16da10fc21f0a1d)) (q (w 0x17c4287433187de 0xcde1a7850e866b 0x143a19cc6730a1d 0xfbc337433d8c4e) (w 0xd062ff850e867f 0x143a1a2c6890a1d 0x13dc28743498ae6 0xd362f1850e8697))) (q (q (w 0x143a1a7c4b90a1d 0xfbc0dd43518b8e 0xe601c850e8377 0x143a136c26d0a1d) (w 0xfbc022407980f2 0x80e1f78202808b 0x143a1a9c6350a1d 0xfbc12241038206)) (q (w 0x906120850e848b 0x143a12ec25d0a1d 0x954287425f84be 0x99e133850e84ab) (w 0x143a12dc25b0a1d 0x9a4287426b84d6 0x96612c850e84d3 0x19420b4c06702d1)))) (q (q (q (w 0xb643484355851e 0x8dc008823486af 0xc1e181648023 0x27c043829e82cb) (w 0x21e1ae822b0bae 0xa7401c808b0695 0x47c3124039865a 0x214106409f847a)) (q (w 0x47e13a8115043a 0x134a10dc21b0415 0x28c164415f82be 0xd6c06680990816) (w 0x120a051c1170222 0xe14028c0510266 0x31406480d101f6 0x1aa068c00b0006))) (q (q (w 0xb415a8333073e 0xc06280c900a2 0xb7c116402d8016 0x2c19883270422) (w 0xac416b80550612 0x1340998111005e 0x444027803b0286 0x324069802d0b5a)) (q (w 0x2c00180c50266 0x15ac2fb402d81a2 0x314099802d01ce 0xb6068800b0006) (w 0xbd40b2845b0225 0x1e41da402f89e6 0xbbc0b5802f065a 0x45c033804b05fa))))) (q (q (q (q (w 0x32c31b84f300da 0x2c0ed804f0362 0xee09982ab03ae 0xd140b5803d0145) (w 0x4cc00582b30612 0xbb4353802e809b 0xbe00586370006 0xb8a027c10d0721)) (q (w 0x45c1cf832500be 0x83410a802f009e 0x75c04d80cd009a 0x50c0ef817f0452) (w 0x4cc06782ab0132 0x77c27980670016 0x324155803b0286 0x26406780d10266))) (q (q (w 0xc062802d0136 0x2fc0b4402f8016 0x8fc224845d0c7a 0xee14584f30016) (w 0x16b401d82c303f5 0x69c025403b864a 0xec15a863d05da 0xee145829100da)) (q (w 0x77c1c880430399 0x33406880c90076 0x2c00180c50136 0xbc085810f0b5a) (w 0x19ec03a403b805a 0x43c085803b03ce 0xb4066802f0b5a 0x2c00180c50266)))) (q (q (q (w 0xb22017c0fb005b 0x3dc08a403b8aaa 0xd5c01c404b873e 0x10a414c404d85b2) (w 0xcec06085f8809f 0x99c30b40518272 0xacc1b94055856a 0xc041b7405f858e)) (q (w 0xa7202ac26700aa 0xa541a2834b0412 0x15616c805f00aa 0x134a035c23d099d) (w 0x8f4224406d847a 0x26e11e843480f3 0xb02051c23d0a41 0xc5418c8421063e))) (q (q (w 0x134c26584850162 0xe5423740bf847a 0x7c163829a8183 0x11c309401f80be) (w 0x11e0d1834d05b2 0x140c0f9803309dd 0xce27e80ff01ee 0x10940a4824f0c21)) (q (w 0x3e40588035083a 0xa0413e81bd09a2 0x13340df8441085a 0x1fc0f984d3099e) (w 0x13bc07f850301d2 0x2c27e850b01ee 0x224111405f847a 0x184032804e8197))))))) (q (q (q (q (q (q (w 0x166421e848d0d52 0x1fc0658507016a 0x17c00584fd01d2 0x6f411e80e90246) (w 0x1524019404f81ee 0xce027808f0112 0x3a426984410b55 0x17e11e80f7037a)) (q (w 0x32e03385e509e5 0x3e428380590206 0x134c2688441016a 0x3fc281808901d2) (w 0x13f407b81bd09de 0x95402f84df0016 0x13e11e808f009e 0x13c01982ad09e5))) (q (q (w 0x8f407b81bd01d2 0x94409684968067 0x125a027c39506ea 0x139c12883950a26) (w 0x139c1648403025a 0xe3c1a580b90116 0xb2202fc3070066 0x7e4073808b044a)) (q (w 0x2260158097026a 0x19440a1805302b5 0x4d4130826301aa 0x33612182c8811f) (w 0x4ec1f5806302b1 0xbdc12784190506 0x132420a842f0a96 0x13cc20d858f02a6)))) (q (q (q (w 0xaac20181d703c6 0x334109828f045a 0x22404780e10116 0xe5403f80970056) (w 0x812031c23d026a 0x22611e80b5025a 0x18c26f812f055d 0xe741cf808909ce)) (q (w 0xcc1c783950af2 0x141c05a8503060e 0x18e11e805f00e6 0x6f42c4851b08dd) (w 0xe3c1ca806309de 0x2d428183070066 0x2c27e805f0a0e 0xa7c1ee827880bf))) (q (q (w 0xe4c02f800505c2 0xbc40038033060e 0x17e1838033000e 0x1482031c23d08e9) (w 0x22611e80c30622 0x188c1c783950121 0xc4099823d09be 0x13ba018c033000a)) (q (w 0x22e09381310392 0x12c27781bd0391 0x7ac04580dd0056 0x1400385fd010a) (w 0x17f40428031016a 0x140c0498005000e 0x86409f821b09fa 0x141c005805f0416))))) (q (q (q (q (w 0x139c0f580aa8063 0x8f4283803109fa 0x17e430140318016 0x1c2fe80330062) (w 0x19da018c093000a 0x15e42af80050bfa 0xc40198093000e 0x92c09382d2810b)) (q (w 0x19c0f4806f038e 0x133c220842f085a 0x67c27984d30836 0x13f40f5818704de) (w 0x24c00382f10402 0x132a045c23d0066 0x19c0de808f816a 0xc32048c23d09e6))) (q (q (w 0x5ac04883e10d0a 0x16ec0a183ed0116 0x13f42bc81fd00be 0x24c00382f10402) (w 0x19c047408b8066 0x22c018408f847a 0x6f2018c0850a0e 0xc413a4085842a)) (q (w 0x61c054408b8066 0xcc2fc805104f2 0x3042af40518382 0x1ac405080510a0e) (w 0x21411e84350926 0x13cc2f082f080a3 0x146019800700a2 0x782045c6610115)))) (q (q (q (w 0x13cc02c84df02ae 0x110404784cb018e 0x21411e80b509a6 0x2d41b386a90116) (w 0x141c194800b09fa 0x134c24780510676 0x1432028c031047a 0xc4c2184085875a)) (q (w 0x6540a7831d057a 0x224213842908a6 0x134426580f300ca 0x8f426984850d62) (w 0x23e02c80ca8117 0xaaa048c27b0149 0x78c049c1cf050a 0xc7434983a2814b))) (q (q (w 0x30c1b182b90082 0x1cc11e84d3091e 0x294279814b0bce 0x137c047815d01e6) (w 0x5b40458127025e 0x10b4125823b028a 0x133c23a849308da 0x7cc03f82cd0b1e)) (q (w 0x2d402f80510a06 0x13f2020c23d0a0e 0x106020807f8016 0x7cc27380a70b25) (w 0x13ba045c23d09fa 0x22c04a809700b6 0x11b400584fd03e6 0x14428180330b1e)))))) (q (q (q (q (q (w 0x10419d803100be 0x19c0ae4031847a 0x14611e81c68083 0x48202dc23d0395) (w 0x8f411b405f847a 0x23e11e82388117 0x8ea04ac23d0469 0x8f426540a5847a)) (q (w 0x2ae11e8582814f 0x1152060c23d0b01 0x8f42c740c3847a 0x32e11e841a818f) (w 0x10c2066c23d09a1 0x8f40d040cf847a 0x34e11e818081a3 0x12206ac23d032d))) (q (q (w 0x8f40b34049847a 0x39e11e82ac81c3 0x3d207bc23d04ad 0x8f40af40f5847a) (w 0x3fe11e812481f3 0x42081c23d0ab1 0xa4c0d54011847a 0x13cc0de86b0821b)) (q (w 0x118c0528145021a 0x7ac00584fd00f2 0x3c1a5802d0142 0x81c163800903fe) (w 0xda417685a2805b 0xb413c410d870a 0xacc1b6800f068a 0x2c00380c5021a)))) (q (q (q (w 0x3160188008805b 0xd1413c402d805a 0xe82086c0c5001e 0x3c1c78579007e) (w 0x314103802f0566 0xd2a016c02d021a 0xc2a007c02d001e 0x4dc0f8826d0606)) (q (w 0x9641c280c309be 0xdcc00b833906ea 0xdd431240178566 0x10e4249800f0672) (w 0x13f400b84e70252 0x27a00bc00f0016 0x6f41ba80170142 0x3a400784ef0672))) (q (q (w 0x7ac045401781fa 0x100c24e82c908c6 0x4b4128804f074a 0x28405e839509ce) (w 0xce41a5838f06ea 0x13f400780170566 0x1c017400f8016 0x5e0058330800f)) (q (w 0xe2016c6b109e5 0xb641a0402f8482 0xc5417980ce807f 0x13e0368485063a) (w 0x139a04ac14d0129 0x62c2ab409f825a 0xb642e040c38312 0x2f40038008818b))))) (q (q (q (q (w 0xe1417d85cc821b 0x89c08580d9070e 0x43406e810901ca 0x8a401482630042) (w 0x366093809f03ce 0x2408c80db0105 0x3642d6408380a6 0x98406c814281b7)) (q (w 0x27c09380db0556 0x173c1cf808281b3 0x20e0048027013a 0xe7c06b82d100f9) (w 0x1c07d81170222 0x27c06c80530106 0x14e09380db0556 0x25c02583870c85))) (q (q (w 0x27c06d80530172 0x2f42634053824e 0x84015804a80fb 0xbfc00440218132) (w 0x98404c807d0042 0x14c093809f0ca2 0x4ac277805306aa 0x1942f3402182c6)) (q (w 0x12e0f980a48057 0x13ca029c17309e5 0x224053407d8326 0x2260a884f28107) (w 0x57204bc48d00d5 0x1144210806101e6 0x774052824f029e 0x26603c846303e6)))) (q (q (q (w 0x13f2025c0b50095 0x154283409d816a 0xe9a02ac0a1016a 0x116205cc31d0732) (w 0x3d205ec191084e 0x28c292848506ea 0x65206bc07900da 0x19424985e70172)) (q (w 0x29c041809b019a 0xc1412a803e81b3 0x94a01fc2d90636 0xc8406b40db832a) (w 0x11ec1bf825281af 0x4207ac0b90702 0x714207861102de 0x8bc04080f5089e))) (q (q (w 0x22008c1f3080a 0x141a040c32b00d2 0xac06640fb8696 0x2b4214402b814e) (w 0x3ea015c02b0162 0x13f207dc0a1016a 0x27428341098b32 0x42e26a8390813b)) (q (w 0x2e405985e701b5 0x440c840b381b2 0x6b401a842308ae 0x2b40df869700be) (w 0x130c25b84930162 0x10b40368441059a 0x101c24c401180d6 0xfd418b8105063e)))))))) (q (q (q (q (q (q (q (w 0xdbc1b88329056e 0x1ac259806d090a 0xc7c2f3869281b3 0x3641ba80a30156) (w 0xeec008811d009e 0x460f980b10142 0x5640a381af03b1 0x2fc17481070206)) (q (w 0x414079847f08be 0x19c073804f0bce 0x1e406b845d0022 0x2b405a83bb03e6) (w 0x2d428385030162 0x19407880988023 0xeec05380cd0d62 0x7d421480f4809f))) (q (q (w 0x78c0e98145014a 0x17403284f309b6 0x124c216805900c2 0x26c03580a70d62) (w 0x1aaa008c011009e 0xdd405583950102 0xacc1b982c70692 0x141c00880550142)) (q (w 0x1c178404f816a 0x2c159834b009a 0x1361bd8082800f 0x3bc27780070a0e) (w 0xb428180cd01d2 0x22003c04f0022 0x46011815104d2 0x1e005800709f9)))) (q (q (q (w 0x63406984290595 0xb61c482668047 0x1e422e80c300a1 0x70c04882aa809f) (w 0x85c1f9405183ae 0x1440ac804f075e 0x52c0a385e7093e 0x117420f824b0096)) (q (w 0x46c078842d0966 0x104035807900c6 0x2d409383bb03e6 0x84283800b09fa) (w 0x6e2027c503000e 0x24c0ef865b0756 0x107c125804b028a 0x1e4031842d0966))) (q (q (w 0x2d409381f300d6 0x84283800b09fa 0x13c27980070a06 0xb9c1bb84988097) (w 0x7b419482b90c42 0x179c172848b0726 0x40c0a58023020a 0x3a408d80f301e2)) (q (w 0x1b4247850d016a 0x84283807908ba 0x8428380b50082 0x13f4279804b0776) (w 0x16a011c00b000e 0xb540a280a504ca 0x46c08582eb056a 0x1ac21680b501d2))))) (q (q (q (q (w 0x84283807908ba 0xb6427980b501fe 0x84283806d0882 0x8c003803f09fa) (w 0x1882011c00b0096 0x9a41a0832900e6 0xfe010850709fa 0x29412581450125)) (q (w 0x107c035842d00c6 0xddc15f404180f2 0xe4c19480f90c42 0x9941ed82e505ce) (w 0x129c036848f016a 0x3c407980e9018e 0x1460f18162809f 0x143401f83ab009d))) (q (q (w 0x84283806d091e 0x92c2be403f89fa 0x5140c3808f00e2 0x57402c81d303a2) (w 0x1ac21680b5024e 0x842838079083e 0x102027c00b09fa 0x13c09380b5007e)) (q (w 0x13f4010850700a2 0x1c011804b0016 0x1c16c8010800f 0x1e281804b0046) (w 0xfdc1f98347065d 0x12cc0f981ba8023 0x141a011c00700d6 0x2c01180390166)))) (q (q (q (w 0x1fc04d8493076a 0xeb42854023800e 0x63c00084890022 0x2c01c81f3037e) (w 0x2c4283806b0966 0x8c2cc80cd015a 0x1b4220850d076a 0x142a000c00700fe)) (q (w 0x2d41464023800e 0x1b424784fd0a0e 0x8c00580010042 0x3cc01580f48003) (w 0x2c27e82cd0926 0xd40d680bc8047 0x3434b81bf015a 0x1b4220805f09fa))) (q (q (w 0xf640e08023019a 0x180a006c00b0002 0xe5413683dd0546 0xacc1a483750156) (w 0x17c02c809d0072 0x1b406684410142 0x8c003800b001a 0x9342ab400d8002)) (q (w 0x694308818902e2 0x441d7814d011a 0x4742f3849f0916 0x12cc1ec80f301e2) (w 0x435880b50162 0x13cc035842d03e6 0x3427980e7001a 0x3a407d86b08003)))))) (q (q (q (q (q (w 0x34279800101ce 0x1cc068400180fe 0x13f428380b50a16 0x1c000800b0042) (w 0x78c27940018a06 0x360cf84f2800f 0x13ca008c16109e5 0x73c279402382aa)) (q (w 0xd60e984f28057 0x13ca01cc1c10351 0x674279403f83aa 0x12e0ef84f28083) (w 0x1702027c15709e5 0x149c27940518382 0x1760bd84f280ab 0x13ca030c17709e5))) (q (q (w 0x7040d940638c5e 0x1c605d84f280cb 0x112039c0b709e5 0x178427940458382) (w 0x6e0e0801a80ff 0x13ca040c25b09e5 0xa5c27940838d22 0x23e14984f2811b)) (q (w 0x312048c5f309e5 0x8428340938382 0x16e0c3805a8133 0x60c1a9817900a1) (w 0x214285405185b2 0x2761f48540810b 0x20e000830d0105 0x20403f82ef06a1)))) (q (q (q (w 0x12c01580630046 0x34029825f0286 0x6ea011c0830002 0x1ac259821503d6) (w 0xc3c075402b8002 0x21407a80d501a6 0x149404d849309fa 0xac277812b00f2)) (q (w 0x2015c1870a1a 0xdfc04e40638bd6 0x18942ea81ef0866 0x6ec19f80b90702) (w 0x124c27e850b010a 0x32c251809b0986 0x13bc095806b0966 0x8c015850d00c6))) (q (q (w 0x1ae14380008057 0x2040c19b0001 0xb84000400d801a 0x21608080008107) (w 0x204ec0fd0001 0xa2c00040a384e2 0x2c613980008157 0x2059c2770001)) (q (w 0x9e400040b784ea 0x1f603e80008173 0x2020c0410001 0x81c00040bb8512) (w 0x2fe0cc8000817b 0x2061c5bb0001 0x5c00040c58b46 0x31e19a8000802f))))) (q (q (q (q (w 0x2065c5710001 0x5f4000405580aa 0x356076800081a3 0x206bc6390001) (w 0xd3c000406180c2 0xde01b800081b3 0x203bc0770001 0x19400040af815e)) (q (w 0x1fe03f800080cb 0x206dc5a90001 0x14c00040eb83ee 0x3b6198800080a7) (w 0x2077c25d0001 0x85400040f184be 0x236046800081e7 0x207ac5e90001))) (q (q (w 0x47c000408f811e 0x11e023800081f3 0x132000c00f0001 0x9ac004400f816a) (w 0x1a2017c2b3005e 0xacc017840b0646 0x2017c21f067a 0x3c27e402b8056)) (q (w 0xae015800f8a0e 0xbc4194837b0491 0x274277404d8082 0x4ac04b8099009a) (w 0x6f2011c02b0046 0x2c015802300c6 0x23406880dc8047 0x83c047402b801a)))) (q (q (q (w 0x5402a404d801a 0x16401a40138026 0xcc0428008802b 0x13c0258014806b) (w 0x1ac27e814300de 0x3cc0de401580fa 0x4ac06d84ee8097 0x23c0388202809f)) (q (w 0x15617a80410046 0x134283406f80fe 0x2dc0118041002a 0x1bc002806d0882) (w 0x42834005809e 0x14fc17285df08de 0xeac095806d01a6 0x36c19b84ef0a1a))) (q (q (w 0x61c002807f01de 0x3402a40058172 0x14020800d0552 0x22417c82f0802b) (w 0x3401180150106 0x50a002c0050082 0x24407a801580a6 0x362002c0050046)) (q (w 0x42201dc3070076 0x141c020c06d0882 0x8c019808f00e2 0x3400282f501d2) (w 0x12e051804a801b 0x1912006c005001a 0xce412c807300ba 0x17c02c8024809b))))))) (q (q (q (q (q (q (w 0x1b406684410142 0xcc026808e804b 0x3600680050046 0x141c04e86ab08dd) (w 0x14006806d0a7e 0x340258004801b 0x12e01a8004801b 0x4c01f801d0049)) (q (w 0x3a4011804b0022 0x50a008c00d000a 0x2200ec05300d6 0x8c01980850112) (w 0x4600882f5000a 0x11dc05780130055 0x2c4003821d09ae 0x50c030801d0556))) (q (q (w 0x49c011809100a6 0x1e008800d000a 0x6f40118089015d 0x14003801105ea) (w 0x2440788014800b 0x2c00680050046 0x1e0c380a9000b 0x3613181370d31)) (q (w 0x1e003803101d9 0xf442528487065d 0x103c0708343059e 0x51c11882330182) (w 0x46202809b096e 0x1400380e901cd 0x5605a80a68027 0xc4008805b002d)))) (q (q (q (w 0x1494056805f01d2 0xd7c03c80a708ba 0x141a008c0050776 0x460098011002a) (w 0x13f400880670009 0x35c12240118016 0xe7c0a282d507ba 0x2ac0f580f9014a)) (q (w 0x49c04e80f300c6 0x2d40de84fd0042 0x26403c846309fa 0x2fc02240138022) (w 0x3ac04e80630406 0x440098021037a 0x2740de4013800a 0x440098007002b))) (q (q (w 0x600080078016 0x1400084e30d61 0x2fc06540118016 0x4604f80108027) (w 0xa7400f80d50105 0x5e00382d90566 0xa9404982db00f5 0x4409b80e504c6)) (q (w 0x2c002800700a2 0xb940748048803b 0x98c2fb81b70186 0x14400880e501be) (w 0xb6413f80670016 0x120200fc005000e 0x21c15d82c5060a 0x1c09982a701c6))))) (q (q (q (q (w 0x20403140238022 0x39400f85f708ee 0x185400e851d0046 0x24016805104fe) (w 0xb64023801704d2 0x1c0058011000a 0x50c15085dc802f 0x2cc0658043007a)) (q (w 0x2141a280c501de 0x1c15985af0012 0x4409b800501d6 0x2140778142803b) (w 0x2ac110401f800e 0x17dc1148029001a 0x2140778013003e 0x2c00380c90012))) (q (q (w 0x1d2006c011026e 0x32c17c81b50c2a 0x14003806505e2 0x440138003026e) (w 0x18c02b401383ca 0x50c01c861503ce 0x194178801305f2 0x4dc003800501de)) (q (w 0x4e00880270006 0x3400980e90081 0x3ac005801d0a0e 0x2740de8017000a) (w 0x14075800d0026 0x33a009c017003a 0x16bc0048069072a 0x3ac00880210566)))) (q (q (q (w 0x4c28e8005002e 0x147407b4009800e 0x4c00481630a0e 0x2f401d80c68013) (w 0xb741ea4013800e 0x6c00c818501ca 0x5e0058011000a 0x79c00b803700ad)) (q (w 0xc01385f70286 0x32001c011026e 0x3bc009c0030026 0x13f200bc0070186) (w 0x2c412581eb02ea 0x4dc05d80770102 0x6600585070022 0x61c0eb80670279))) (q (q (w 0xc03580f10556 0x4dc00280070bee 0x3a400c80350022 0x660048001002e) (w 0x5a00dc095048d 0x640008009002a 0x92c0f581e8802b 0x118c05d8077016e)) (q (w 0xbc28384fd00f2 0x4dc00a8007076a 0x4c00580090022 0x241da802f01de) (w 0x4e0058015000e 0x92c0f5801b0115 0x140a08077066e 0x2c0088137000e)))))) (q (w 0xc01c80f08023 0x4c042800d0022 0x3ac27e807908c6 0xed40178507000a) (w 0x2c00a80070012 0x2c000800e8007 0x302c6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569583 : (runProg 5 (evenMask 217) (s2569583,get4 s2569583 0) p2569583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u39 := (R (R (R Z4110 u56 56) u103 103) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u62 := (R (R (R Z4164 u56 56) u120 120) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569583 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1273,(R (R Z2964 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z408 1),Z1508,Z3680,(R u1 Z408 1)⟩,⟨(R u109 Z664 109),(R u98 Z1938 98),Z4059,(R u109 Z664 109)⟩,⟨(R u82 Z1011 82),(R u60 (R u48 Z2240 48) 60),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1325 82),Z3319,(R u65 Z129 65)⟩,⟨Z512,(R u128 (R u96 Z1647 96) 128),Z3787,Z512⟩,⟨(R (R u15 Z748 15) u47 47),(R u48 (R u39 Z2020 39) 48),(R (R u15 Z748 15) u47 47),(R (R u15 Z748 15) u47 47)⟩,⟨Z1065,(R (R Z2381 u112 112) u126 126),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z3465,(R u65 Z232 65)⟩,⟨Z554,(R Z1770 u33 33),Z3868,Z554⟩,⟨(R u82 Z910 82),(R Z2114 u97 97),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1129,Z2636,Z1129,Z1129⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u96 Z1432 96),Z3575,(R u39 (R u15 Z315 15) 39)⟩,⟨Z614,(R u98 Z1841 98),Z3918,Z614⟩,⟨Z962,(R (R Z2191 u47 47) u59 59),Z962,Z962⟩,⟨Z1214,(R (R Z2748 u119 119) u125 125),Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1282 u81 81),(R (R (R Z3012 u114 114) u124 124) u126 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z443 65),(R u96 Z1528 96),Z3703,(R u65 Z443 65)⟩,⟨Z703,(R u98 Z1948 98),Z4153,Z703⟩,⟨Z1025,(R (R Z2270 u112 112) u124 124),Z1025,Z1025⟩⟩,⟨⟨Z184,(R u82 Z1332 82),Z3327,Z184⟩,⟨(R u15 Z519 15),(R u128 (R u96 Z1652 96) 128),Z3806,(R u15 Z519 15)⟩,⟨(R u15 Z778 15),Z2064,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R Z1072 u81 81),(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),Z3493,(R u65 Z239 65)⟩,⟨(R Z564 u79 79),(R (R Z1794 u97 97) u103 103),Z3880,(R Z564 u79 79)⟩,⟨Z926,(R u34 Z2137 34),Z926,Z926⟩,⟨(R Z1154 u55 55),(R (R Z2646 u119 119) u123 123),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z329,(R Z1470 u61 61),Z3586,Z329⟩,⟨Z618,(R (R Z1877 u33 33) u45 45),Z3945,Z618⟩,⟨(R Z969 u81 81),Z2200,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1231 u120 120),(R u62 Z2762 62),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1287 u81 81),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u1 Z102 1)⟩,⟨(R u65 Z450 65),(R u96 Z1540 96),Z3756,(R u65 Z450 65)⟩,⟨Z718,(R u39 Z1965 39),Z718,Z718⟩,⟨(R Z1046 u17 17),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨Z194,Z1349,Z3337,Z194⟩,⟨(R u15 Z529 15),(R u98 Z1736 98),Z3835,(R u15 Z529 15)⟩,⟨Z814,(R (R Z2089 u33 33) u45 45),Z814,Z814⟩,⟨(R u82 Z1103 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z282,(R u60 Z1404 60),Z3500,Z282⟩,⟨Z595,(R u98 Z1826 98),Z3884,Z595⟩,⟨(R Z941 u17 17),(R u98 Z2152 98),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2670 u50 50) u56 56),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1490,Z3596,(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z630 15),(R (R Z1901 u97 97) u103 103),Z3958,(R u15 Z630 15)⟩,⟨(R u18 Z981 18),(R (R Z2221 u111 111) u123 123),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1242,(R (R Z2933 u59 59) u61 61),Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u65 Z125 65)⟩,⟨Z497,(R u63 Z1571 63),Z3762,Z497⟩,⟨Z723,(R (R (R u39 Z1984 39) u47 47) u55 55),Z723,Z723⟩,⟨Z1057,(R u62 (R u48 Z2343 48) 62),Z1057,Z1057⟩⟩,⟨⟨(R u65 Z225 65),(R Z1366 u59 59),Z3460,(R u65 Z225 65)⟩,⟨Z542,(R u39 Z1751 39),Z3860,Z542⟩,⟨(R (R Z825 u79 79) u112 112),(R u109 Z2102 109),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1115 82),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z300,Z1423,Z3524,Z300⟩,⟨Z606,(R u98 Z1836 98),Z3896,Z606⟩,⟨Z951,(R u98 Z2160 98),Z951,Z951⟩,⟨(R (R Z1208 u32 32) u56 56),Z2700,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩⟩,⟨⟨Z403,(R (R Z1499 u95 95) u125 125),Z3639,Z403⟩,⟨Z652,(R u34 Z1918 34),Z4044,Z652⟩,⟨(R u82 Z999 82),(R u48 Z2228 48),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1264,Z2958,Z1264,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,Z2965,(R u65 Z24 65)⟩,⟨(R u65 Z434 65),(R u62 Z1509 62),Z3684,(R u65 Z434 65)⟩,⟨(R Z665 u79 79),(R u98 Z1942 98),(R (R Z4061 u56 56) u120 120),(R Z665 u79 79)⟩,⟨(R u82 Z1012 82),(R u60 (R u48 Z2242 48) 60),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1328 82),Z3321,(R u65 Z130 65)⟩,⟨(R u15 Z513 15),(R u128 (R u96 Z1648 96) 128),Z3789,(R u15 Z513 15)⟩,⟨(R (R u15 Z749 15) u47 47),(R (R (R Z2058 u103 103) u112 112) u120 120),(R (R u15 Z749 15) u47 47),(R (R u15 Z749 15) u47 47)⟩,⟨Z1069,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z1069,Z1069⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),Z3467,(R u65 Z233 65)⟩,⟨Z558,Z1780,Z3873,Z558⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2119 34),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1130,(R (R Z2641 u119 119) u123 123),Z1130,Z1130⟩⟩,⟨⟨(R u15 Z317 15),(R u96 Z1437 96),Z3579,(R u15 Z317 15)⟩,⟨Z615,Z1850,Z3923,Z615⟩,⟨Z963,(R (R Z2193 u47 47) u59 59),Z963,Z963⟩,⟨(R u96 Z1216 96),(R (R Z2750 u119 119) u125 125),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨Z88,(R Z1283 u81 81),(R (R (R Z3017 u114 114) u124 124) u126 126),Z88⟩,⟨(R u65 Z446 65),(R u96 Z1529 96),Z3706,(R u65 Z446 65)⟩,⟨Z714,(R u98 Z1949 98),(R (R Z4154 u56 56) u120 120),Z714⟩,⟨Z1037,(R (R Z2275 u112 112) u124 124),Z1037,Z1037⟩⟩,⟨⟨Z185,(R u82 Z1334 82),Z3328,Z185⟩,⟨Z522,(R u96 (R Z1653 u95 95) 96),Z3813,Z522⟩,⟨(R u48 (R u15 Z781 15) 48),Z2067,(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1076,Z2488,Z1076,Z1076⟩⟩,⟨⟨Z244,Z1394,Z3495,Z244⟩,⟨Z565,(R (R Z1795 u97 97) u103 103),Z3881,Z565⟩,⟨Z934,(R u98 Z2145 98),Z934,Z934⟩,⟨(R Z1155 u55 55),Z2647,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z332,(R Z1471 u61 61),Z3589,Z332⟩,⟨(R u15 Z619 15),(R u109 Z1886 109),Z3950,(R u15 Z619 15)⟩,⟨Z970,Z2211,Z970,Z970⟩,⟨Z1235,(R (R Z2776 u50 50) u56 56),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1288,(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u65 Z115 65)⟩,⟨(R u65 Z452 65),(R Z1551 u126 126),Z3758,(R u65 Z452 65)⟩,⟨Z719,(R (R (R u39 Z1979 39) u47 47) u55 55),Z719,Z719⟩,⟨Z1051,(R (R (R u109 Z2328 109) u111 111) u125 125),Z1051,Z1051⟩⟩,⟨⟨(R u1 Z195 1),Z1355,Z3339,(R u1 Z195 1)⟩,⟨(R u15 Z530 15),(R u98 Z1739 98),Z3837,(R u15 Z530 15)⟩,⟨(R u96 Z815 96),(R u109 Z2091 109),(R u96 Z815 96),(R u96 Z815 96)⟩,⟨(R u82 Z1107 82),Z2525,(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R u60 Z1410 60),Z3505,Z287⟩,⟨Z599,(R u98 Z1827 98),Z3885,Z599⟩,⟨Z948,(R u98 Z2154 98),Z948,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2683,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z391,(R (R Z1495 u95 95) u125 125),Z3613,Z391⟩,⟨(R u15 Z632 15),(R u34 Z1910 34),(R (R Z4030 u56 56) u120 120),(R u15 Z632 15)⟩,⟨(R u18 Z985 18),(R (R Z2222 u111 111) u123 123),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1248,(R (R Z2934 u59 59) u61 61),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),(R u65 Z126 65)⟩,⟨Z498,(R u63 (R u15 Z1572 15) 63),Z3763,Z498⟩,⟨(R u15 Z726 15),Z2011,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1058,(R u62 (R u48 Z2345 48) 62),Z1058,Z1058⟩⟩,⟨⟨(R u65 Z226 65),(R Z1367 u59 59),Z3462,(R u65 Z226 65)⟩,⟨Z546,Z1754,Z3861,Z546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u109 Z2103 109),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1119 82),Z2594,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u96 Z1425 96),Z3540,(R u15 Z308 15)⟩,⟨Z607,(R u98 Z1837 98),Z3902,Z607⟩,⟨Z952,(R u98 Z2161 98),Z952,Z952⟩,⟨(R u96 Z1210 96),(R (R Z2726 u55 55) u61 61),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z404,Z1500,Z3641,Z404⟩,⟨(R u109 Z653 109),(R u98 Z1932 98),Z4045,(R u109 Z653 109)⟩,⟨(R u82 Z1000 82),(R u60 (R u48 Z2229 48) 60),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1265,(R (R Z2959 u123 123) u125 125),Z1265,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R u62 (R u60 Z2966 60) 62),(R u65 Z25 65)⟩,⟨(R u65 Z440 65),(R u62 Z1510 62),Z3686,(R u65 Z440 65)⟩,⟨Z694,(R u98 Z1943 98),Z4062,Z694⟩,⟨Z1021,Z2253,Z1021,Z1021⟩⟩,⟨⟨Z139,(R u82 Z1329 82),Z3323,Z139⟩,⟨(R u15 Z517 15),(R u128 (R u96 Z1650 96) 128),Z3793,(R u15 Z517 15)⟩,⟨(R (R u15 Z750 15) u47 47),(R (R (R Z2061 u103 103) u112 112) u120 120),(R (R u15 Z750 15) u47 47),(R (R u15 Z750 15) u47 47)⟩,⟨(R Z1070 u81 81),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),Z3488,(R u65 Z237 65)⟩,⟨(R Z559 u79 79),Z1781,Z3874,(R Z559 u79 79)⟩,⟨Z917,(R u34 Z2122 34),Z917,Z917⟩,⟨(R Z1151 u55 55),(R (R Z2642 u119 119) u123 123),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1464,Z3581,(R u39 (R u15 Z318 15) 39)⟩,⟨Z616,Z1852,Z3929,Z616⟩,⟨(R Z964 u81 81),(R (R Z2195 u47 47) u59 59),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u96 Z1222 96),(R (R Z2752 u119 119) u125 125),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1285 u81 81),(R (R u60 (R Z3092 u59 59) 60) u64 64),(R u1 Z99 1)⟩,⟨(R u65 Z447 65),Z1534,Z3719,(R u65 Z447 65)⟩,⟨Z715,(R u98 Z1950 98),(R (R Z4158 u56 56) u120 120),Z715⟩,⟨Z1038,(R (R (R u109 Z2323 109) u111 111) u125 125),Z1038,Z1038⟩⟩,⟨⟨Z187,Z1337,Z3333,Z187⟩,⟨(R u15 Z524 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3823,(R u15 Z524 15)⟩,⟨(R u48 (R u15 Z784 15) 48),Z2080,(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u18 Z1081 18),Z2499,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨Z275,(R u60 Z1398 60),Z3496,Z275⟩,⟨Z593,(R u34 Z1810 34),Z3882,Z593⟩,⟨Z935,(R u98 Z2148 98),Z935,Z935⟩,⟨Z1156,(R u60 Z2655 60),Z1156,Z1156⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z1473 u61 61),Z3591,(R (R Z350 u79 79) u103 103)⟩,⟨(R u15 Z620 15),(R u109 Z1887 109),Z3956,(R u15 Z620 15)⟩,⟨(R u18 Z972 18),(R (R Z2217 u111 111) u123 123),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1236,(R (R (R Z2805 u114 114) u120 120) u126 126),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1290 18),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u65 Z117 65)⟩,⟨Z455,(R u63 Z1566 63),Z3759,Z455⟩,⟨Z720,(R (R (R u39 Z1982 39) u47 47) u55 55),Z720,Z720⟩,⟨Z1052,Z2329,Z1052,Z1052⟩⟩,⟨⟨(R u1 Z206 1),(R Z1363 u59 59),Z3341,(R u1 Z206 1)⟩,⟨(R u15 Z531 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3854,(R u15 Z531 15)⟩,⟨(R u96 Z817 96),Z2093,(R u96 Z817 96),(R u96 Z817 96)⟩,⟨(R u82 Z1108 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1415 u32 32),Z3506,(R Z296 u66 66)⟩,⟨Z601,(R u98 Z1828 98),Z3886,Z601⟩,⟨Z949,(R u98 Z2157 98),Z949,Z949⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2694 u114 114) u120 120) u124 124),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z400,(R (R Z1496 u95 95) u125 125),Z3620,Z400⟩,⟨Z650,(R u34 Z1916 34),Z4034,Z650⟩,⟨(R u82 Z997 82),Z2223,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1251,(R (R Z2935 u59 59) u61 61),Z1251,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1322 82),Z3317,(R u65 Z127 65)⟩,⟨(R Z509 u66 66),(R u63 (R u15 Z1573 15) 63),Z3764,(R Z509 u66 66)⟩,⟨(R u15 Z735 15),(R u48 (R u39 Z2013 39) 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1063,(R u109 Z2362 109),Z1063,Z1063⟩⟩,⟨⟨(R u65 Z227 65),Z1369,Z3463,(R u65 Z227 65)⟩,⟨Z547,(R u39 Z1763 39),Z3864,Z547⟩,⟨(R u82 Z906 82),Z2106,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u96 Z1426 96),Z3543,(R u39 (R u15 Z309 15) 39)⟩,⟨Z612,(R u98 Z1839 98),Z3907,Z612⟩,⟨Z960,(R u98 Z2163 98),Z960,Z960⟩,⟨Z1211,Z2745,Z1211,Z1211⟩⟩,⟨⟨Z405,Z1506,Z3644,Z405⟩,⟨(R u109 Z654 109),(R u98 Z1936 98),(R (R Z4046 u56 56) u120 120),(R u109 Z654 109)⟩,⟨(R u82 Z1007 82),(R u48 Z2230 48),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1267,(R (R Z2960 u123 123) u125 125),Z1267,Z1267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1280,(R u60 Z2968 60),(R u65 Z28 65)⟩,⟨(R u65 Z441 65),(R u96 Z1527 96),Z3697,(R u65 Z441 65)⟩,⟨Z695,(R u98 Z1944 98),(R (R Z4120 u56 56) u120 120),Z695⟩,⟨Z1023,Z2258,Z1023,Z1023⟩⟩,⟨⟨Z172,(R u82 Z1331 82),Z3325,Z172⟩,⟨(R u15 Z518 15),(R u128 (R u96 Z1651 96) 128),Z3803,(R u15 Z518 15)⟩,⟨Z777,(R (R (R Z2062 u103 103) u112 112) u120 120),Z777,Z777⟩,⟨(R Z1071 u81 81),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),Z3491,(R u65 Z238 65)⟩,⟨(R Z560 u79 79),Z1792,Z3875,(R Z560 u79 79)⟩,⟨Z922,(R u34 Z2125 34),Z922,Z922⟩,⟨(R Z1153 u55 55),(R (R Z2645 u119 119) u123 123),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z1469 u61 61),Z3585,(R u39 (R u15 Z320 15) 39)⟩,⟨Z617,(R u39 Z1855 39),(R (R Z3936 u56 56) u120 120),Z617⟩,⟨(R Z966 u81 81),(R (R Z2196 u47 47) u59 59),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u96 Z1225 96),(R u62 Z2761 62),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1286 u81 81),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u1 Z100 1)⟩,⟨(R u65 Z449 65),(R u96 Z1538 96),Z3722,(R u65 Z449 65)⟩,⟨Z716,(R u39 Z1962 39),(R (R Z4162 u56 56) u120 120),Z716⟩,⟨Z1043,(R (R (R u109 Z2325 109) u111 111) u125 125),Z1043,Z1043⟩⟩,⟨⟨(R Z190 u66 66),Z1341,Z3335,(R Z190 u66 66)⟩,⟨(R u15 Z525 15),(R u98 Z1735 98),Z3830,(R u15 Z525 15)⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R Z2086 u33 33) u45 45),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u18 Z1087 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z281,(R u60 Z1403 60),Z3498,Z281⟩,⟨Z594,(R u34 Z1813 34),Z3883,Z594⟩,⟨(R Z940 u17 17),(R u98 Z2151 98),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2656 60),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1478,Z3595,(R (R Z351 u79 79) u103 103)⟩,⟨(R u15 Z621 15),(R u109 Z1898 109),(R (R Z3957 u56 56) u120 120),(R u15 Z621 15)⟩,⟨(R u18 Z974 18),(R (R Z2219 u111 111) u123 123),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1239,Z2912,Z1239,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1303 18),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u65 Z118 65)⟩,⟨Z486,(R u63 (R u15 Z1569 15) 63),Z3760,Z486⟩,⟨Z721,(R (R (R u39 Z1983 39) u47 47) u55 55),Z721,Z721⟩,⟨Z1053,(R u62 (R u48 Z2341 48) 62),Z1053,Z1053⟩⟩,⟨⟨(R u1 Z211 1),(R Z1364 u59 59),Z3456,(R u1 Z211 1)⟩,⟨Z541,Z1746,Z3858,Z541⟩,⟨(R u96 Z820 96),(R u109 Z2096 109),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R u82 Z1109 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1421 96),Z3521,(R Z298 u66 66)⟩,⟨Z605,(R u98 Z1829 98),Z3895,Z605⟩,⟨Z950,(R u98 Z2158 98),Z950,Z950⟩,⟨Z1182,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1182,Z1182⟩⟩,⟨⟨Z401,(R (R Z1497 u95 95) u125 125),Z3632,Z401⟩,⟨(R u109 Z651 109),(R u34 Z1917 34),Z4039,(R u109 Z651 109)⟩,⟨(R u82 Z998 82),(R u48 Z2224 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2938 u59 59) u61 61),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1323 82),Z3318,(R u65 Z128 65)⟩,⟨(R Z510 u66 66),(R u128 (R u96 Z1645 96) 128),Z3774,(R Z510 u66 66)⟩,⟨(R (R u15 Z747 15) u47 47),(R u48 (R u39 Z2016 39) 48),(R (R u15 Z747 15) u47 47),(R (R u15 Z747 15) u47 47)⟩,⟨Z1064,(R u109 Z2364 109),Z1064,Z1064⟩⟩,⟨⟨(R u65 Z231 65),Z1370,Z3464,(R u65 Z231 65)⟩,⟨Z548,(R u39 Z1764 39),Z3866,Z548⟩,⟨(R u82 Z907 82),(R u109 Z2109 109),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1121 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z314 15),Z1428,Z3545,(R u15 Z314 15)⟩,⟨Z613,(R u98 Z1840 98),(R (R Z3914 u56 56) u120 120),Z613⟩,⟨Z961,Z2170,Z961,Z961⟩,⟨(R u96 Z1213 96),(R (R Z2747 u119 119) u125 125),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z406,(R u62 Z1507 62),Z3670,Z406⟩,⟨(R u109 Z663 109),(R u98 Z1937 98),Z4054,(R u109 Z663 109)⟩,⟨(R u82 Z1009 82),(R u60 (R u48 Z2235 48) 60),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1268,(R (R Z2961 u123 123) u125 125),Z1268,Z1268⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569583 ok2569583)
