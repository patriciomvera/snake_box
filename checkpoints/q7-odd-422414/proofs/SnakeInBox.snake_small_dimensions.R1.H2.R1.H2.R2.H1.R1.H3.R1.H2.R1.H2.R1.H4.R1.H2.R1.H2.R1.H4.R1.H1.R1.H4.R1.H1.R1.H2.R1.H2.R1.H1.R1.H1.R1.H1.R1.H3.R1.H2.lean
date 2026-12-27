import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 53328528744465) (lf 98530627489893313900199942) (lf 2007157)) (node (node (lf 43433863553039) (lf 13825065027) (lf 43433863553039) (lf 43433863553039)) (lf 11879653513) (lf 53331750412365) (lf 3490073)) (node (lf 12013723795) (lf 106114751766673) (lf 66526963769417) (lf 3539291)) (node (lf 50031738724379) (lf 66524816023577) (lf 1908841) (lf 100065759117336))) (node (node (node (lf 2617368583) (lf 11677679662) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 5973286921) (lf 1892567)) (node (node (lf 96217938911371) (lf 131955220676686) (lf 96217938911371) (lf 96217938911371)) (lf 129205167022219) (lf 114912858284177) (lf 3211559)) (node (lf 30238650343447) (lf 63225610002451) (lf 6241869851) (lf 3211625)) (node (lf 837756402512576650) (lf 9150449853405433594024) (lf 9150666052578913616040) (lf 95667980976156))) (node (node (node (lf 9740205152083120300038) (lf 12214640694) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1876141) (lf 99740291233316286277107722) (lf 942187)) (node (node (lf 79724190736521) (lf 15704342618) (lf 79724190736521) (lf 79724190736521)) (lf 1062946280693907596) (lf 6241853525) (lf 3277117)) (node (lf 118208171548823) (lf 4094074901) (lf 53332555800609) (lf 3449251)) (node (lf 17044242358287) (lf 35738222026781) (lf 16175177963) (lf 10940039198))) (node (node (node (lf 10403045515) (lf 128655343566906) (lf 10403045515) (lf 10403045515)) (lf 8486322021408760414342) (lf 14027432077) (lf 3227907)) (node (node (lf 7674638256168252850312) (lf 16643981413) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622097) (lf 1540279456911474710) (lf 3342667)) (node (lf 101715094462613) (lf 1396146124410372118) (lf 1876195) (lf 105562780467216)) (node (lf 18144022470681) (lf 106115221553312) (lf 132506789224625) (lf 11677319203)))) (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 88521357631633) (lf 113812943986823) (lf 16443662517)) (node (node (lf 43433863536647) (lf 15435874371) (lf 43433863536647) (lf 43433863536647)) (lf 1400875) (lf 53331750412305) (lf 3408159)) (node (lf 29139004497941) (lf 132504104607913) (lf 136903762043093) (lf 3473761)) (node (lf 50029859659787) (lf 136901614297269) (lf 66528037642313) (lf 113259898847256))) (node (node (node (lf 9597689991) (lf 126455514972206) (lf 9597689991) (lf 9597689991)) (lf 1400995) (lf 15638012103) (lf 2039929)) (node (node (lf 113810124955783) (lf 14362083414) (lf 113810124955783) (lf 113810124955783)) (lf 3288703019) (lf 1080978823360118984) (lf 3457327)) (node (lf 30238650327059) (lf 133603213615283) (lf 12765561280206010400794) (lf 3375473)) (node (lf 121506840682651) (lf 1531963) (lf 7181262891) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 131953610063926) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 128656552321162) (lf 876603)) (node (node (lf 97316511015049) (lf 827488) (lf 97316511015049) (lf 97316511015049)) (lf 1360113478899384334) (lf 7852433429) (lf 3473729)) (node (lf 100615985488019) (lf 12148170901) (lf 1585320401323032608) (lf 3187075)) (node (lf 1288046537603203086) (lf 1581121) (lf 16175177933) (lf 105563719991326))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 3825541159) (lf 1695823) (lf 3350935)) (node (node (lf 3422724115) (lf 133056342933606) (lf 3422724115) (lf 3422724115)) (lf 35737416572945) (lf 14430036119) (lf 3490127)) (node (lf 119307280490633) (lf 12282388631) (lf 1892455) (lf 9664413712)) (node (lf 18144022437905) (lf 811075) (lf 132506722107568) (lf 12483584058)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 106113677910161) (lf 963883583378350214) (lf 9150688575524852891828)) (node (node (lf 96216999387275) (lf 16643981379) (lf 96216999387275) (lf 96216999387275)) (lf 90068884532266470469812234) (lf 62128917192777) (lf 3522847)) (node (lf 117108525703317) (lf 8855301943827497320616) (lf 136903762043033) (lf 3162467)) (node (lf 87421711769739) (lf 101717107875993) (lf 132506789404841) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 136351119769646) (lf 10134610055) (lf 10134610055)) (lf 10773348927599370633250) (lf 14027399305) (lf 1693419988130267192)) (node (node (lf 7600842263877932630150) (lf 128657222615126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315267629) (lf 47834460741651) (lf 3277107)) (node (lf 47830836371463) (lf 6863008549520194945170) (lf 53332555816989) (lf 3506545)) (node (lf 121506840682637) (lf 3959840795) (lf 129207851638955) (lf 10469769244))) (node (node (node (lf 1812062219) (lf 12482797626) (lf 1812062219) (lf 1812062219)) (lf 96218610196615) (lf 7315628109) (lf 16376496348)) (node (node (lf 97316510998665) (lf 16107044960) (lf 97316510998665) (lf 97316510998665)) (lf 96218744414351) (lf 16443449557) (lf 3178821)) (node (lf 7896026202252887867526) (lf 16443154581) (lf 133606435250403) (lf 3383707)) (node (lf 87421577519247) (lf 1441187618913452064) (lf 1974385) (lf 10603937822))) (node (node (node (lf 112710479126669) (lf 12885688384) (lf 112710479126669) (lf 112710479126669)) (lf 7046832169) (lf 1504245711217672206) (lf 3547567)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 97318524526737) (lf 66526426882133) (lf 3359063)) (node (lf 7969822190145161576596) (lf 66524279136309) (lf 1612345848116068390) (lf 128652524994576)) (node (lf 53328528793617) (lf 1745097) (lf 7718330419) (lf 13825064995)))) (node (node (node (node (lf 1543577607) (lf 105564793733166) (lf 1543577607) (lf 1543577607)) (lf 106113677861009) (lf 5436416071) (lf 2039991)) (node (node (lf 113809185431687) (lf 13825253454) (lf 113809185431687) (lf 113809185431687)) (lf 129205167038635) (lf 101553310987325458780586000) (lf 3260709)) (node (lf 1237015) (lf 8855301943827363070096) (lf 977398781112287384) (lf 3424615)) (node (lf 102815008776339) (lf 106115288604825) (lf 132506789159081) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 1663051) (lf 16712114393)) (node (node (lf 1187857) (lf 786522) (lf 1187857) (lf 1187857)) (lf 11611234445) (lf 117661972979858) (lf 3424567)) (node (lf 100615582834835) (lf 4094074931) (lf 14832803997) (lf 3342709)) (node (lf 990879889489084564) (lf 12550815898) (lf 1062978719843958954) (lf 131951865233436))) (node (node (node (lf 5033517067) (lf 12483035194) (lf 5033517067) (lf 5033517067)) (lf 127005875364007) (lf 15906480331) (lf 16376496348)) (node (node (lf 6493974569610265067656) (lf 15705350250) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96218677297294) (lf 1761367) (lf 3342661)) (node (lf 48932092846103) (lf 30239992635415) (lf 827491) (lf 10939924496)) (node (lf 87971601793166) (lf 106115221553312) (lf 1657386792259289136) (lf 128653464518686))) (node (node (node (lf 17043571204107) (lf 128655746220096) (lf 17043571204107) (lf 17043571204107)) (lf 12416524455) (lf 114363102478478) (lf 3244303)) (node (lf 10134659219) (lf 132503030849705) (lf 66526426882121) (lf 3539287)) (node (lf 1269787) (lf 66524279136297) (lf 15504007367) (lf 85772107743256)) (node (lf 35736342732817) (lf 125358554317000) (lf 134706483716275) (lf 737315))))) (node (node (node (node (node (lf 155659) (lf 15436374118) (lf 155659) (lf 155659)) (lf 53330676293657) (lf 98531217785703672605851654) (lf 13724904574675183108148)) (node (node (lf 25840603750411) (lf 14362001475) (lf 25840603750411) (lf 25840603750411)) (lf 15637815465) (lf 62127843434573) (lf 3522841)) (node (lf 14161207443) (lf 132504104607917) (lf 53332287234073) (lf 3318163)) (node (lf 32437673615379) (lf 66524279021593) (lf 66528037642343) (lf 102264782405656))) (node (node (node (lf 4764852231) (lf 11677728814) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 7047028745) (lf 1892535)) (node (node (lf 113810124955787) (lf 133054732320846) (lf 113810124955787) (lf 113810124955787)) (lf 6862972516324592599178) (lf 132505178595473) (lf 3162411)) (node (lf 47830836387863) (lf 92487031319405306755432466) (lf 6107586635) (lf 3244397)) (node (lf 1286173) (lf 9150449853405433594008) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 9740205152083657170950) (lf 15369420854) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1876149) (lf 129206509478091) (lf 942171)) (node (node (lf 97316511015053) (lf 16107044954) (lf 97316511015053) (lf 97316511015053)) (lf 1433647) (lf 7852466261) (lf 3350935)) (node (lf 100615582834823) (lf 7852236853) (lf 1585320401323098192) (lf 3473785)) (node (lf 1288047087694594070) (lf 35738221977629) (lf 132507057873101) (lf 95668115193886))) (node (node (node (lf 11476787339) (lf 131953878499386) (lf 11476787339) (lf 11476787339)) (lf 8486322024707295297670) (lf 15906611405) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 16644874360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 1540279456911376406) (lf 3359055)) (node (lf 119307280507029) (lf 101717107957927) (lf 1908965) (lf 9664225296)) (node (lf 18144022470673) (lf 581699) (lf 132506990739664) (lf 11678277678)))) (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 106113677910173) (lf 127008023109831) (lf 16712114389)) (node (node (lf 43433863667727) (lf 15704342595) (lf 43433863667727) (lf 43433863667727)) (lf 58827026571307) (lf 62127843434513) (lf 3440927)) (node (lf 86321931657363) (lf 132503030800529) (lf 119311441764505) (lf 3490145)) (node (lf 50031738740763) (lf 106115288719529) (lf 108807456308923179341512744) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 128654538260526) (lf 10134560903) (lf 10134560903)) (lf 1466531) (lf 13490512009) (lf 66528306077753)) (node (node (lf 113811198697607) (lf 14362124374) (lf 113811198697607) (lf 113811198697607)) (lf 4094009387) (lf 1080978823225868432) (lf 3506479)) (node (lf 47830836371475) (lf 102816619585683) (lf 1810525) (lf 3441009)) (node (lf 86322065875085) (lf 4094124083) (lf 130307900334283) (lf 113260167282716))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 88859811084653856798556166) (lf 7315497035) (lf 745531)) (node (node (lf 97317584773263) (lf 1876064) (lf 97317584773263) (lf 97317584773263)) (lf 1360112928808026126) (lf 14832804051) (lf 3506497)) (node (lf 118208171532435) (lf 16443154611) (lf 1585320401054597152) (lf 3219847)) (node (lf 88521357615255) (lf 35738222010417) (lf 16175177901) (lf 10603749406))) (node (node (node (lf 13624500363) (lf 113262583201856) (lf 13624500363) (lf 13624500363)) (lf 2751782921) (lf 1504246261309063238) (lf 3449251)) (node (node (lf 5570207763) (lf 136354877866086) (lf 5570207763) (lf 5570207763)) (lf 62126769446953) (lf 972895731106496662) (lf 3539279)) (node (lf 119309428007061) (lf 828762948696850582) (lf 57731273252903) (lf 9664462864)) (node (lf 35736342749209) (lf 696397) (lf 1990771) (lf 12885426211)))) (node (node (node (node (lf 89070240874630) (lf 16644333688) (lf 89070240874630) (lf 89070240874630)) (lf 88521223381137) (lf 1035941177416278150) (lf 2040051)) (node (node (lf 113809185431691) (lf 117661569302606) (lf 113809185431691) (lf 113809185431691)) (lf 102816082665643) (lf 53331750363153) (lf 3178789)) (node (lf 117110136316053) (lf 8855234388183685070992) (lf 136903762026649) (lf 3309923)) (node (lf 102815008792731) (lf 106115288703129) (lf 128108608430249) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 1384611) (lf 15638143177) (lf 1693419988130136120)) (node (node (lf 7600842271574581174410) (lf 131955757547606) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7315365933) (lf 63228026216531) (lf 3309875)) (node (lf 47832447049751) (lf 8929043885775664726162) (lf 51133398229021) (lf 3539313)) (node (lf 121506572181645) (lf 3959775259) (lf 129758144512202) (lf 15369207836))) (node (node (node (lf 2885804043) (lf 113262180548666) (lf 2885804043) (lf 2885804043)) (lf 127005338443943) (lf 7315496973) (lf 1999084)) (node (node (lf 114910844559501) (lf 16241279072) (lf 114910844559501) (lf 114910844559501)) (lf 96768768688294) (lf 16443482325) (lf 3195205)) (node (lf 7896026205551422750854) (lf 1098979476296319124) (lf 1053968771944571042) (lf 83572547584016)) (node (lf 720663361889681550) (lf 1441187618913386528) (lf 1657386792527921232) (lf 10603986974))) (node (node (node (lf 918828891648401546) (lf 12885729344) (lf 918828891648401546) (lf 918828891648401546)) (lf 7046897705) (lf 114912858300559) (lf 3211529)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 132503030849709) (lf 53332287348809) (lf 3424599)) (node (lf 7969822186296669536392) (lf 35737953558569) (lf 1612345298024710182) (lf 131951059927056)) (node (lf 53330676293663) (lf 1745101) (lf 7718199347) (lf 13825761358)))) (node (node (node (node (lf 2617319431) (lf 11677491246) (lf 2617319431) (lf 2617319431)) (lf 725166411895472272) (lf 4899528713) (lf 1990887)) (node (node (lf 96217938927759) (lf 15369617486) (lf 96217938927759) (lf 96217938927759)) (lf 102816082649227) (lf 132505178595533) (lf 3309861)) (node (lf 17044108140563) (lf 1466419) (lf 6241869907) (lf 3457383)) (node (lf 102815008776331) (lf 136902151184553) (lf 136904835670185) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 50033081294923) (lf 16712114361)) (node (node (lf 26939175854089) (lf 827482) (lf 26939175854089) (lf 26939175854089)) (lf 15906218155) (lf 133055135768722) (lf 3473719)) (node (lf 118207768879251) (lf 7852171315) (lf 14832738461) (lf 3252619)) (node (lf 990879889489084556) (lf 12550750362) (lf 129207784521898) (lf 133051376877596))) (node (node (node (lf 9597722763) (lf 12483076154) (lf 9597722763) (lf 9597722763)) (lf 127005338427527) (lf 13758980237) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 16107044965) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1450033) (lf 48934106587159) (lf 3162439)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 860261) (lf 95667175669776)) (node (lf 87971601760398) (lf 12953518256) (lf 132507057856721) (lf 131951999451166))) (node (node (node (lf 25839664226315) (lf 131954281152576) (lf 25839664226315) (lf 25839664226315)) (lf 11342766217) (lf 114363102445710) (lf 3457297)) (node (lf 10403094675) (lf 106114751783057) (lf 66526426882073) (lf 3211609)) (node (lf 17044376608779) (lf 66524279136281) (lf 15504007335) (lf 86871619387416)) (node (lf 53328528777233) (lf 1630279) (lf 16309313715) (lf 1335386))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342563) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293649) (lf 118211393167559) (lf 16712114419)) (node (node (lf 43433863536651) (lf 737347) (lf 43433863536651) (lf 43433863536651)) (lf 15637881001) (lf 53331750412361) (lf 3244315)) (node (lf 12013756563) (lf 132503030833297) (lf 66526963769369) (lf 3375457)) (node (lf 50029859659795) (lf 106115288719541) (lf 62129454243913) (lf 105563317338136))) (node (node (node (lf 2617434119) (lf 11677769774) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 14027399367) (lf 1761463)) (node (node (lf 113811198697611) (lf 136353267253326) (lf 113811198697611) (lf 113811198697611)) (lf 8633859947400709554314) (lf 132505178579089) (lf 3359023)) (node (lf 30238247673863) (lf 102816619602099) (lf 6107586587) (lf 3342701)) (node (lf 51131384569883) (lf 9150418326558640242840) (lf 7315742819) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 126456051843126) (lf 84122371432583) (lf 84122371432583)) (lf 1026919682631073954) (lf 129206509461643) (lf 942139)) (node (node (lf 114908697059469) (lf 16241279066) (lf 114908697059469) (lf 114908697059469)) (lf 1360113478899417126) (lf 7852499029) (lf 3375425)) (node (lf 118207768879239) (lf 7852171285) (lf 12986944727638820388896) (lf 3506553)) (node (lf 1288047087694594062) (lf 35738221912093) (lf 15906726093) (lf 100066161770526))) (node (node (node (lf 13624270987) (lf 133053390143546) (lf 13624270987) (lf 13624270987)) (lf 1384489) (lf 14832738445) (lf 3293443)) (node (node (lf 1204243) (lf 128658296356966) (lf 1204243) (lf 1204243)) (lf 62125695688721) (lf 1540278906820018198) (lf 3440975)) (node (lf 101715631349911) (lf 12416639155) (lf 1941733) (lf 113259361976336)) (node (lf 35736342749213) (lf 614467) (lf 132506990739632) (lf 12214255651)))) (node (node (node (node (lf 1204363) (lf 16241279011) (lf 1204363) (lf 1204363)) (lf 88521357598865) (lf 118211393151111) (lf 16712114357)) (node (node (lf 81605370651179753903570950) (lf 16107044931) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 58827831894059) (lf 62128917192781) (lf 3473695)) (node (lf 117108257235091) (lf 132504104607889) (lf 136903762043081) (lf 3514795)) (node (lf 85232590957988797898440714) (lf 106115288719513) (lf 136905372803303) (lf 10201284632))) (node (node (node (lf 11208302727) (lf 131953073193006) (lf 11208302727) (lf 11208302727)) (lf 1859747) (lf 14564335817) (lf 66527500640313)) (node (node (lf 113811198828687) (lf 15369683030) (lf 113811198828687) (lf 113811198828687)) (lf 7315234859) (lf 1728595) (lf 3522863)) (node (lf 47832446984211) (lf 133603213631667) (lf 53332555817045) (lf 3457393)) (node (lf 121506572230805) (lf 4094124059) (lf 130307900334251) (lf 117658213859356))) (node (node (node (lf 110512261177481) (lf 136351656640566) (lf 110512261177481) (lf 110512261177481)) (lf 88859811120682653817520134) (lf 6241787981) (lf 1702423338423107642)) (node (node (lf 114909770817679) (lf 15435874400) (lf 114909770817679) (lf 114909770817679)) (lf 97318524510351) (lf 16443416787) (lf 3522881)) (node (lf 100615985488007) (lf 12416622741) (lf 1859683) (lf 3342715)) (node (lf 88521357615247) (lf 35737953509409) (lf 15906480301) (lf 113260301500446))) (node (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (lf 3825606697) (lf 1504246261309063182) (lf 3482023)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 1777753) (lf 3244369)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1612345848116297798) (lf 15369109520)) (node (lf 53328528793625) (lf 11953940565911115726914) (lf 7852679251) (lf 12886237248)))) (node (node (node (node (lf 1105927) (lf 100067235512366) (lf 1105927) (lf 1105927)) (lf 106113677893785) (lf 1035945575462789254) (lf 2040039)) (node (node (lf 87420906365063) (lf 13825163342) (lf 87420906365063) (lf 87420906365063)) (lf 129204361732267) (lf 62127843385361) (lf 3195173)) (node (lf 954862087250813074) (lf 8855301943827497320592) (lf 136903761928345) (lf 3342691)) (node (lf 102814874558611) (lf 136902151184565) (lf 136905372803273) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 14564270217) (lf 1693419987324829752)) (node (node (lf 7600842271574581174406) (lf 133055269191766) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 7315234829) (lf 50033618214931) (lf 3326259)) (node (lf 47832446984199) (lf 1482805) (lf 53332555767837) (lf 3178869)) (node (lf 720662262378037388) (lf 102816351084699) (lf 129758144512170) (lf 126454307012636))) (node (node (node (lf 5033287691) (lf 117660227125306) (lf 5033287691) (lf 5033287691)) (lf 100616656707719) (lf 14027432139) (lf 1999068)) (node (node (lf 97317584773257) (lf 16643981408) (lf 97317584773257) (lf 97317584773257)) (lf 96768768688270) (lf 14832803989) (lf 3227973)) (node (lf 1253401) (lf 1499191) (lf 1089997568963535010) (lf 85771570872336)) (node (lf 720663361889681550) (lf 1441187618644951072) (lf 1657386792527921200) (lf 15369224222))) (node (node (node (lf 918828892453707914) (lf 15369502784) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046766601) (lf 114363102478534) (lf 3326217)) (node (node (lf 5570256915) (lf 136355548954736) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 66526963769431) (lf 3473751)) (node (lf 7969822190145161576584) (lf 35737953558553) (lf 15638257891) (lf 133050571571216)) (node (lf 35736342732825) (lf 1876173) (lf 16443662563) (lf 14362001443)))) (node (node (node (node (lf 4764803079) (lf 113261375242286) (lf 4764803079) (lf 4764803079)) (lf 864779649611399312) (lf 5973352521) (lf 1990871)) (node (node (lf 113810124972175) (lf 126457662455886) (lf 113810124972175) (lf 113810124972175)) (lf 129205167055019) (lf 114912858316945) (lf 3326245)) (node (lf 30238247673875) (lf 63225610018867) (lf 51133398278171) (lf 3506535)) (node (lf 711654513434574986) (lf 136902151184537) (lf 8855486620552901755048) (lf 86871887822876))) (node (node (node (lf 7305658333200028598407) (lf 12214550582) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1876137) (lf 58829979639883) (lf 136905641107641)) (node (node (lf 82209907429036952849072140) (lf 1876058) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906250925) (lf 1744981) (lf 3506487)) (node (lf 87421443301511) (lf 4094107701) (lf 121510263619740) (lf 3375481)) (node (lf 990879889489035404) (lf 102816283967642) (lf 1941613) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 15369453626) (lf 10403029131) (lf 10403029131)) (lf 8486322024707362447522) (lf 14832771277) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 16241279077) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622125) (lf 47834326425623) (lf 3293511)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 893029) (lf 100065222246416)) (node (lf 87421510402190) (lf 12953518240) (lf 132507057856689) (lf 133051511095326))) (node (node (node (lf 25840603766799) (lf 133053792796736) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 113813011087502) (lf 3490065)) (node (lf 12013707411) (lf 132504104607919) (lf 66526963769429) (lf 3359067)) (node (lf 32437673631771) (lf 66524816023605) (lf 15503777959) (lf 10939990040)) (node (lf 53330676293661) (lf 56630687899719) (lf 16309182643) (lf 786467))))) (node (node (node (node (node (lf 1138823) (lf 15704809578) (lf 1138823) (lf 1138823)) (lf 88521357631641) (lf 127007486189767) (lf 16443662549)) (node (node (lf 25840603750407) (lf 786499) (lf 25840603750407) (lf 25840603750407)) (lf 8560118009301034123400) (lf 62128917192783) (lf 3359007)) (node (lf 14161240211) (lf 106114751733905) (lf 103972048106303450790821912) (lf 3440993)) (node (lf 32437673615371) (lf 101717107974297) (lf 66527500755017) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 15369355310) (lf 4765048839) (lf 4765048839)) (lf 1368227) (lf 14564270279) (lf 1117025763931635894)) (node (node (lf 96217938911367) (lf 14362034262) (lf 96217938911367) (lf 96217938911367)) (lf 1417261) (lf 132505178546321) (lf 3440943)) (node (lf 47832447000599) (lf 102816485367955) (lf 6107521051) (lf 3285391)) (node (lf 51131384569877) (lf 9150449853405433495704) (lf 7315742795) (lf 105563585773596))) (node (node (node (lf 92919001325703) (lf 128655075131446) (lf 92919001325703) (lf 92919001325703)) (lf 1368103) (lf 113263389532298) (lf 876635)) (node (node (lf 88520417992841) (lf 16643981402) (lf 88520417992841) (lf 88520417992841)) (lf 1360113478899417102) (lf 6241820693) (lf 3440961)) (node (lf 118209782161559) (lf 12416622771) (lf 1585320401323098144) (lf 3539321)) (node (lf 1288047087694561294) (lf 11658617006051033448476) (lf 15906726061) (lf 102265185058846))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (lf 3288670247) (lf 15906480269) (lf 3326211)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 14430134423) (lf 3457359)) (node (lf 119307817394327) (lf 12282388647) (lf 2007269) (lf 117657408552976)) (node (lf 53328528793629) (lf 680003) (lf 132506990543024) (lf 12215148598)))) (node (node (node (node (lf 1335435) (lf 16241680498) (lf 1335435) (lf 1335435)) (lf 106113677910169) (lf 127007486173319) (lf 16443416757)) (node (node (lf 87420906365067) (lf 16241279043) (lf 87420906365067) (lf 87420906365067)) (lf 58827026554891) (lf 62127843418129) (lf 3490079)) (node (lf 99516339658901) (lf 7084346957107568115856) (lf 119311441666201) (lf 3539297)) (node (lf 87421711769747) (lf 136902151184567) (lf 132506789404873) (lf 10201333784))) (node (node (node (lf 13355786375) (lf 133052584837166) (lf 13355786375) (lf 13355786375)) (lf 434221) (lf 15638077641) (lf 1693419988130267224)) (node (node (lf 6420178585566483398790) (lf 126458199326806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094042157) (lf 50033618231379) (lf 3162419)) (node (lf 30238650327047) (lf 133603213598867) (lf 53332555817037) (lf 3482023)) (node (lf 121506572230797) (lf 3959840811) (lf 130307900137643) (lf 10469720092))) (node (node (node (lf 900812294115631238) (lf 105565599039546) (lf 900812294115631238) (lf 900812294115631238)) (lf 100617059377319) (lf 7315529805) (lf 16443613405)) (node (node (lf 114910844559503) (lf 15704342624) (lf 114910844559503) (lf 114910844559503)) (lf 97318524477583) (lf 14832836821) (lf 3547567)) (node (lf 118208171532423) (lf 16443187381) (lf 106994141370980030466244642) (lf 3416479)) (node (lf 88521357582479) (lf 1441187618913452080) (lf 8855504637150434525356) (lf 117658348077086))) (node (node (node (lf 95118293082253) (lf 12885639232) (lf 95118293082253) (lf 95118293082253)) (lf 3288670217) (lf 1504246261309030414) (lf 3514795)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 106114751783085) (lf 53332287348821) (lf 3342675)) (node (lf 7969714099905612644488) (lf 35737953558581) (lf 1612345848116297766) (lf 126453501706256)) (node (lf 35736342749201) (lf 1679561) (lf 7852679219) (lf 1335363)))) (node (node (node (node (lf 1006706695) (lf 102266258800686) (lf 1006706695) (lf 1006706695)) (lf 106113677893777) (lf 1646665) (lf 2040023)) (node (node (lf 96216999387271) (lf 13825212494) (lf 96216999387271) (lf 96216999387271)) (lf 102815948431499) (lf 62128917192721) (lf 3227941)) (node (lf 954862087519248530) (lf 8855301943827497287824) (lf 1117012018962530504) (lf 3359079)) (node (lf 102814874558603) (lf 136901614280857) (lf 136905372803241) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 8560262142083443769480) (lf 16712114409)) (node (node (lf 7600842271574514024582) (lf 136353804124246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879686315) (lf 102158438020455122562727954) (lf 3359031)) (node (lf 87421443301523) (lf 3825639475) (lf 53332555702301) (lf 3309941)) (node (lf 8117288054694580748428) (lf 12550815914) (lf 129758144315562) (lf 128653330300956))) (node (node (node (lf 2885902347) (lf 12482986042) (lf 2885902347) (lf 2885902347)) (lf 100617059360903) (lf 14832738507) (lf 1933532)) (node (node (lf 114910844690577) (lf 15704342629) (lf 114910844690577) (lf 114910844690577)) (lf 96768768655502) (lf 16443416725) (lf 3293509)) (node (lf 48929945346057) (lf 31339772698647) (lf 1089999767986790562) (lf 86871082516496)) (node (lf 87971601793174) (lf 106115288670369) (lf 1657386792527724592) (lf 126454441230366))) (node (node (node (lf 1171471) (lf 126456722931776) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 936862535504150670) (lf 3211535)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 97318524493969) (lf 53332287348761) (lf 3490135)) (node (lf 7969822190145161560200) (lf 66524816023607) (lf 15638257863) (lf 136349106503696)) (node (lf 53328528777241) (lf 1876181) (lf 16443662515) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 117659421818926) (lf 1543626759) (lf 1543626759)) (lf 319523) (lf 7047159881) (lf 1990839)) (node (node (lf 113811198713999) (lf 128656685744206) (lf 113811198713999) (lf 113811198713999)) (lf 129204361715851) (lf 132505178595529) (lf 3162407)) (node (lf 17044108140551) (lf 32439284424723) (lf 6241869899) (lf 3539303)) (node (lf 837755303000948874) (lf 136901614182553) (lf 9150634525732254580904) (lf 10940022812))) (node (node (node (lf 22541666230281) (lf 12214599734) (lf 22541666230281) (lf 22541666230281)) (lf 1482925) (lf 50033081278475) (lf 1121530463204868280)) (node (node (lf 82209907429036952849072136) (lf 15435874394) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906218125) (lf 7852433491) (lf 3522871)) (node (lf 100615985504407) (lf 7852204085) (lf 53332555800657) (lf 3424633)) (node (lf 1302559) (lf 102816283967642) (lf 13429720636300764741676) (lf 10603487262))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 8486285992611741450374) (lf 15906513101) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 16242221170) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688749) (lf 1540279456911474758) (lf 3244363)) (node (lf 84122774184073) (lf 1396146674501730326) (lf 958565) (lf 102264245534736)) (node (lf 1318945) (lf 12953452704) (lf 132507057660081) (lf 136350046027806))) (node (node (node (lf 43432789811215) (lf 136352327729216) (lf 43432789811215) (lf 43432789811215)) (lf 12416589993) (lf 1712209) (lf 3424537)) (node (lf 10403111059) (lf 132503030849681) (lf 53332287332377) (lf 3391835)) (node (lf 50029859676187) (lf 66524816023593) (lf 1044962122311188646) (lf 95667712540696)) (node (lf 35736342700049) (lf 56630687948871) (lf 1099011914909499570) (lf 1335392))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x206247cc55d0b7d 0x1d8247dc2e505da 0x23ee47d875b05c6 0xfe247ec48708d5) (w 0x109423c48ff885a 0x1f4163490188fa 0x24163a887169207 0x1b14343c7510d0d)) (q (w 0x1a9a484c1c3120f 0x243638c890b8e82 0x243e466858311a9 0x160c488c5050f25) (w 0x24563a886c49227 0x23d446885050f2d 0x246603180ae922f 0x11e248dc0ff0771))) (q (q (w 0x19c4366491d893a 0x233248fc3d50d9b 0x1b2a488c8eb1222 0x248634783d50cde) (w 0x1cfa491c1790771 0x249e36389258e82 0x24ae1ea89298c62 0x24b639f87410e55)) (q (w 0xfe2497c18b10b1 0x1d44352450f8a1e 0x1cfc3a087069263 0x18cc49ac54b1267) (w 0x24e60f9854a926f 0x1c1249dc5830c5d 0x24fe0e3893d8d0e 0x18ca4a0c7510e79)))) (q (q (q (w 0x1c124a1c66b0e7e 0x241439e49458ea2 0x239c24b876e928f 0x1f6c24b87569293) (w 0x1b5c381869a9297 0x1c6a4a6c3ed0462 0x2454352494f8cda 0x24564a086b68d4b)) (q (w 0x11ec4a0c45511fd 0x254e3a8872892a3 0x255624e84a107f1 0x1a424abc9330c65) (w 0x1cec39149598ce2 0x8c42df86970e47 0x16fc39186d48d2f 0x1c3433e45bf87da))) (q (q (w 0x1c8e14e82d88cfb 0xeea4adc2490589 0x257616381790512 0xeda4afc9310e51) (w 0xb8c1ea4961865a 0x230c29887b892c7 0x1aa4397868c92cb 0x25a60cc83b892cf)) (q (w 0xa743e3496b865e 0x4f40ed496d8f86 0x191c324885692df 0x25ce0c581c492e3) (w 0x1daa4a8c95108f9 0x1eb24bac1f303de 0x229c3c58531040e 0x152c2a484f50a0a))))) (q (q (q (q (w 0x18b42ec497783be 0x1c1439483d50a96 0xcbc009462d8d8a 0x102c45f49798456) (w 0x1d24357497b914e 0x25f61bb835a8d5f 0x174c4a9c9530e2d 0xb5403285b692ff)) (q (w 0x260e4b381c49303 0x26160f68121038d 0x194a198c3470661 0x17042f149878576) (w 0x1b5639d86d49313 0x262e1e98907038d 0x7624c6c3930489 0x1fdc009498f815a))) (q (q (w 0x205405688389323 0x26561c8816c9327 0x1b2c4cbc70d0e15 0x1b9a4cdc5491333) (w 0xc241f046e78e5e 0x1ba638686e8933b 0x19ac35c499f8d56 0x268e49e85489343)) (q (w 0x1c1437ec7510df9 0x1fee3fd8012934b 0x269e42b8195032e 0x4a3f6c7ed0025) (w 0x1fa400947ff8ffe 0x195c15e83de8fd3 0x26361cc898c9353 0xf4a285c50b0a1d)))) (q (q (q (w 0x2b444a450f9332 0x19b435449ab9042 0x26b636482c90d53 0x26be2b285670ca5) (w 0x18ca4d8c7510d6d 0x26c436249b3924e 0x1af24dbc35f136b 0x1a3c1af89b98cde)) (q (w 0x1bce3a086f29377 0x26fe27189bd8d16 0x1cf44e0c7510de1 0x27164d0868a9387) (w 0x271e2ec86710e65 0x272634789b906c1 0x4a4e5c0ff02a5 0x19c435649cd8fce))) (q (q (w 0xf7a4e7c2c90ce3 0xddc45b49d185de 0x21324e9c86d1076 0x275641f883b09ea) (w 0x1a3a4ebc9c10e09 0xddc46a468f8cde 0x15224ecc83f10e2 0x762337c66f0e16)) (q (w 0x27760cd89db8146 0x4a4efc0ad05a9 0x198c35849e18336 0x912331c6990646) (w 0xfb24f1c8ad0fee 0x8ac1db49e58da2 0x26bc4c649e78452 0x19a434e49e793ce)))))) (q (q (q (q (q (w 0x4dc0eb46698462 0x27824f4c1990d3b 0xadc1db47f78fee 0x24c438249e187b6) (w 0x4a4f6c2c913d7 0x1f9e41987e713d2 0x1fea4f7c0a30fd9 0xb4a4f8c19b0332)) (q (w 0x2840ee49f3853a 0x27bc43549f58336 0x27de14e85b693df 0xf6a4fcc0ad03b9) (w 0x15442da49fb85fa 0x27fe4d683d293fb 0x1c14500c7510dc5 0x1bfe3a786fe9407))) (q (q (w 0x1a323a7c7190ae1 0x19ac3a74a058dce 0x1d3e4a786f48cd7 0xf7a35cc90b0d71) (w 0x26fc0e3490b8606 0x218432588c0940f 0x96416c486192e2 0x28262c1857092e3)) (q (w 0x4a505c921038d 0x6b408b4a0d8fc6 0x4a507c0fb09aa 0x259c0e347f38fe6) (w 0x89c12f4a118592 0x1794217859e84bf 0xc941db4a138bce 0x10b422a84aa942b)))) (q (q (q (w 0x1cb250bc47b08fa 0x16dc2ab4a198cda 0x13d44184a1b80d2 0xfcc2554a1d903e) (w 0x9fc1ef4a1f87e2 0x18ec1d183a51443 0x24b431a4a23869e 0x103c23d492d8ba6)) (q (w 0xe9c11d83a2944b 0x8e411f83a48747 0x289e17083d4874f 0xc3a514c95f0ba9) (w 0x92445f4a2b84fe 0xeda517c83d145b 0x11ea518c2890636 0x18744744a3388fe))) (q (q (w 0x186c45a4a358c42 0xee251aca35115e 0x1ae41654a37868e 0x28ee3a4865a9473) (w 0x28f611880050d26 0x1d7a145c28b051e 0xa3e42987c7013a 0x28fe4f880950ed1)) (q (w 0x22da520c5050c65 0x22ba521c8eb0c42 0x290e52186150c2e 0x184c522c6171169) (w 0x23dc30e88b6948f 0x187c45a4a49948e 0x18744254a4b9076 0xf4a525ca4b0c4a))))) (q (q (q (q (w 0x12526c2c70d4a 0x105232dc65d0cb6 0xe423d465d884a 0xd7c48a8634949f) (w 0x11f432e847894a3 0xdd41bb879a8cbb 0x976113825c94a7 0x295640a83771031)) (q (w 0x18ca52bc49f07f1 0xdec5204a5986f6 0x296e12485729483 0x297611685610aa9) (w 0x1aea52fc0a903b5 0x1a42dd4a618cda 0x16f42da4a6380ce 0x18c03285ba94cb))) (q (q (w 0xf544da897c94cf 0x29ae1bb83d494d3 0x29b624b82e50bb1 0x16d2537c5830c69) (w 0x19b43644a718b82 0x195c269853c8cdb 0x29d614e82d494e7 0xf54336c66d0e59)) (q (w 0x29ce539865294ef 0x195a53cc6010ca9 0x17043284a7b8b5e 0x29fe2e084aa94fb) (w 0x762540c3770f91 0x1552541c06700c6 0x1552542c6150c26 0xb1a543c61f0c46)))) (q (q (q (w 0x13443084a299452 0x2a2e4da835c9513 0xd2c32a4a8d87a2 0x2a4613b82d4951f) (w 0x194a38dca610e35 0x11ea530c5bd0c02 0x177c2e74a93893e 0x2a5e2de8656952b)) (q (w 0x195a4afc95f058d 0x18043194a9989a6 0x2a40568a0c9537 0x25be054896e953b) (w 0xa1a54fc60b0ca9 0x1dca550c42b0852 0xb8c551c82d05c2 0x23ec5514aa58586))) (q (q (w 0x2a9e4e087289547 0x1c62554c37b10fd 0x133c1fc4aab8e82 0x2abe0568478955b) (w 0x27be43580a913dd 0x167a558c23f0631 0x2ace2f185e70506 0xfe235cc6b90589)) (q (w 0x1cf454d4ab5884e 0x2ade27d86329537 0xc5618b82390629 0xd7a18bc31b077d) (w 0x18c238dc5710e36 0x257c2eb4ab98c02 0x2aee056847c92bf 0x4a356c9c70d59))))))) (q (q (q (q (q (q (w 0x26841ae477d8efa 0x1451d86d0938f 0xcc41ee46d187da 0x8ce11980128663) (w 0xf7c1ee827f0749 0x2af621783f89477 0xefa55fc08f03b1 0x13443284ac1865a)) (q (w 0x1ae635c83609587 0xfe22a9c5610aa5 0x151a026c23d009a 0x125c2a5450f8a1e) (w 0x2b1e3868730958b 0x1d72564c4f70a8d 0x8c2565c81500fa 0xcec2f786638cc6))) (q (q (w 0x2b3e32588c2959b 0x2b460e189bd09c1 0x151a569c2b51299 0x2b5e0e18ad5927a) (w 0x57256cc1230385 0x155201fc03f0706 0x1b421c1c61d0c42 0x71a2aac43b087e)) (q (w 0xf4256dc35d138a 0xc242f249b39366 0x2b7e2c685e895bb 0x2b8627189d70a95) (w 0xf72571c18b0385 0x1b543764ae5842a 0x1b4224cc49907da 0x17a236ac4b5095e)))) (q (q (q (w 0xf5431a82db0b02 0xd2c1db46ed8702 0x24f649e854a95cf 0x18d2574c17d0385) (w 0x24d62c18505126a 0x11e2548ca9105b1 0x76a575c06900c2 0x2b1c3854aed841a)) (q (w 0x2bbe3258816958f 0x74a578c60707f1 0x11aa579c08f041a 0x1bda501c54b1406) (w 0x205a4dcc35d1372 0x17044164af58772 0x27141ae4af78b06 0x2bee29284e095f3))) (q (q (w 0x1d4434886f10386 0x1a4638787050d9e 0x2bf627089bd038d 0x70a49ec93d0385) (w 0x15b24dfc133137e 0xf8257bc71d15ee 0x153c2b64aff860e 0xe341ee4b018e26)) (q (w 0x2c0e0f9877f1032 0x2c164bc82bb0545 0xeda583c4cf0ca9 0x14ac32a4b098b5a) (w 0x77c0f68b029617 0x1b6636c83ec9607 0x160c2b689470c69 0x1ada586c829105a))))) (q (q (q (q (w 0x25fc2b646b7928a 0x25fe04e8a7e928b 0x17ec2dd80631609 0x1841df8aee94ff) (w 0x14742a14aef815e 0x1bd438481c909c2 0x174c396872f0d1a 0x2bbc251882d0b06)) (q (w 0x20a42de87c30266 0x16b44bf847f00ee 0x187c40a8a7f0bfe 0xfcc3f18a1d0c0e) (w 0x105423a847d103e 0x187441186131062 0x121c496451d9042 0x121c4a2492d8b06))) (q (q (w 0x1c3437b49458b06 0x4cc2718af70def 0x1cd4301893a92ff 0x1c4439787490e86) (w 0x174c1b8854f0e5a 0x160c243892d128a 0x20943f0881b105a 0x170425e85bd0b46)) (q (w 0x17ac50e861f102a 0x1cb6418881f07fe 0x208a496c98d07c1 0x207430e86130e5a) (w 0xeea28ec8290a3a 0x192c40b897914c6 0x181c2ff88210b5e 0x1afa28ec51d0b56)))) (q (q (q (w 0xd423a46bf8d9e 0x251640e872d88f2 0x26362e98ac70a85 0x263423f84871289) (w 0x16f441685831616 0x20c42e088231052 0x208c50e851d0c0e 0x76a4a2c61d0c26)) (q (w 0x25fc52a87c30422 0xe4389854f161a 0x1b5c23d870307f6 0x12343ad83ed0132) (w 0x206c23f8491092e 0x20a42d188250fc2 0x2632389c82d102a 0x16f441687130b06))) (q (q (w 0x111c58585c11052 0x17ac4118a1d128a 0x187c00384bd07e6 0x181c3098831103e) (w 0x72228ec61d0a3a 0xa40b7471395f6 0xf6a4a2c13d03b6 0x1afc1b0497f8612)) (q (w 0x147630d851c94ff 0x2bbe3ad809d0f85 0x2bde23a872d0829 0x151a57dc4870bad) (w 0x17141fc4b0589da 0x1476413851d1617 0xffc2e98aa709bd 0x4cc0e14aa7890e)))))) (q (q (q (q (q (w 0x1b5c3818736961f 0x1952588c3ed0c06 0x17141fc84cd0996 0x15b228ec51d104e) (w 0xc344964b138b06 0x7b440c875b0efe 0x1f8c0ef81f303e2 0x181432947e3904e)) (q (w 0x16143818b00925b 0x7c00286d50cca 0x137c271843f096a 0x1b8c37888fd08de) (w 0x1c1438687510e3a 0x121c1ff85430e16 0x138c4eb85428b0b 0x1b5e36b83ec9603))) (q (q (w 0x1b942a1851f11f9 0x1c643a887410e0a 0x16fa38bc4870e2e 0x24cc31747198562) (w 0x14ac3008543162b 0x2bba58bc6570ca6 0x11b2577c1f3040a 0x155258cc5490a3e)) (q (w 0x161c01284b5095e 0x15b42b9846b09be 0x1d4438e86e30de2 0x2c0438587050e1a) (w 0x1d6a2aac3ff0a86 0x7cc0f88819061a 0x1b8e28e86528b0f 0x111a378c13306b9)))) (q (q (q (w 0x1c2e2da85b300d6 0x1d4631a892707a1 0x284a58dc1331029 0x209c3f185870472) (w 0x1f8e0c983b88b0f 0x2bc258ec3ff11f9 0x1b9458e881d0886 0x209c49d873f0e82)) (q (w 0x2bc239fc4390c02 0x1cfc4168ab308aa 0x17d42d98823143a 0x20a428e88270dc6) (w 0x18743098831103e 0x16342f1451d8c36 0x1cfe4e184de8dc7 0x11ba578c07f0389))) (q (q (w 0xdd41ea4b1f87f6 0x154e11685529643 0x1842131c22704c5 0x8b42ab46118ace) (w 0xcce11583328aaf 0xa92151c2290545 0x89c13042a58452 0x173e2b285ce84c3)) (q (w 0x16822cec5630b39 0x158c2cf45a18ac6 0x2a8e1e48aa28b3f 0x2a2254ec0a31539) (w 0x8b45424a898ace 0x2a1e1168a86950b 0x162a1c1c22d0705 0x157c301458b8ab6))))) (q (q (q (q (w 0x11061f284408c07 0xc8a148c2210521 0xf9c25b43238446 0x93610f824c896f) (w 0x100a125c21f0495 0xf8c200440387c6 0x153e112854e8803 0xcc254ac5651529)) (q (w 0x157c56643318456 0x286e1168a1a959b 0x1b52145c2210515 0x13d42aa46d587ce) (w 0x199633280048aab 0x12333c6670009 0x1984002465f8cbe 0x19863498230800b))) (q (q (w 0x8c2349c6950461 0x1a6c11846958d32 0xfb636983ec8463 0x19fa326c74d0c99) (w 0x1cbc33d467f8e82 0x1a0638686808cf7 0x1c42341c6cf0d05 0x1d2436d46998e92)) (q (w 0x1a7e3a4869e8d37 0x197a351c7490d45 0x1d2c349465f8e96 0xfb63a583ec8d27) (w 0x1a52002c73b0009 0x1c0c36e46958e4e 0x199638186648d9f 0x19d2369c7030dad)))) (q (q (q (w 0x1b0c35a46758d86 0x199e36186668d6b 0x4a113c2270025 0x8b40094237846e) (w 0x8a61148012845b 0x4a115c22b0025 0x1fbc0094235846a 0x1b5e3e080128d87)) (q (w 0x4a36dc8030025 0x202c00946dd901e 0x1c363cf80128e07 0x4a388c8130025) (w 0x1d640094727900e 0x2e00582448027 0x912007c00f0489 0xfa42a740118022))) (q (q (w 0x15842ab42458ab2 0x155e22f8a948a9f 0x286a2acc2231599 0x13c4369472f80ce) (w 0x1cfc49d473b89f2 0x1d0601d82268e7f 0x1d26007800b0455 0x5423a5c4630bcd)) (q (w 0x19c152474d8062 0x1e7e033819c8eb3 0x175a3e0c19d0771 0x199435947ef8cda) (w 0x18cc4e184e08d67 0x201e35f835c9007 0x1f0c405c17f161d 0x28140e2480f8f42)))))))) (q (q (q (q (q (q (q (w 0x11d403284489027 0x28642eb4a1b88f6 0x2b3603182a4952b 0x249e1ea89270c69) (w 0x179c2f182db0b02 0x440058a0c9647 0xe641c98303001e 0x209e41383dd07be)) (q (w 0x67a409c81308d9 0x122c4094b258012 0x49c4014b2780fe 0x1c20a847a9007) (w 0x2bdc594c44900ca 0xb6c1b683da9657 0x2cbe09384e0965b 0x200a598c033044d))) (q (q (w 0x1704385480386f6 0x29e653c86329667 0x2cde4e08b358e7a 0x162e34987210b15) (w 0x76a390c09503b5 0xb6c2ec4b398232 0x18d41b6862b07c2 0x1cf431787290e7a)) (q (w 0x2cee0bc8b0e8c57 0x19b61ea866d0bb1 0x195a59ec4570b65 0x14ec1fc4b3f8a56) (w 0x190c4104b418a72 0x2d16323882a9687 0x2832561c4cf1585 0xd2c1dc4b47831e)))) (q (q (q (w 0x2d2e18683de9693 0x80c10088190eb6 0x10942f14b4d83be 0x10bc2f24b4f8852) (w 0xcfc3014b518bce 0x199a5a9c62f0c6a 0x11bc2358055003e 0x3c425b86ef003f)) (q (w 0x1102078c4df09c6 0x12de237846b00aa 0x174c2ec84510e31 0x26642a346ef8b06) (w 0x6ea5aac3d10e33 0x17b449d4b5780da 0x279c5724b5989be 0x12dc00f86e096b7))) (q (q (w 0x2d761a58610803f 0x19424abc9570a85 0x170432b4b5f8b7a 0x2d8e243882d16c3) (w 0x186c2a685551051 0x170459f8b630e16 0x11a43f0881b104a 0x2d4a5b1c3ef1042)) (q (w 0x146c25785431266 0x18045af4b658c86 0x1cd45b2873f154e 0x1c5c2b682450d32) (w 0x186c41483ff0b06 0x14745b1882d090e 0x191c4158643105e 0x287440f88311042))))) (q (q (q (q (w 0x1c2c2fa86528e2f 0x2c7239ac4690b82 0x186c41485850876 0x121c2a187051402) (w 0x14741f78735105a 0x207c3f0881b104a 0x20ac321882f143a 0x1c5c29588210c8e)) (q (w 0x23e41f58b528b0b 0xcfc33487250e72 0x24ec31a82b104da 0x1c1c50c89250bb2) (w 0x160c2a1898d0e12 0xcfe4d181c28563 0x1c5e21684331311 0x2d4a392c31b06b9))) (q (q (w 0x1b4c3958737124a 0xac4297852d0dde 0x187441742b18b06 0x161641086430b0a) (w 0xa84377c1970775 0x1cd613386688e57 0x1d6239fc3ff09bd 0xeea47cc3b9056e)) (q (w 0x163c52e4aa78532 0x163e2e089890e16 0x5d40bb80f9022d 0x16162c2882281f3) (w 0xfe25b1c30d07c1 0xfe2284c50d0a12 0x23fa286c5150a26 0x195a5b2c4cf08ba)))) (q (q (q (w 0x183432a4b678b8e 0xeec082833296d3 0x16042b84b6b876e 0x2dbe2c0898896db) (w 0x152a5a1cb43105d 0x16f43294b719332 0x2dd609081c296e7 0x16125bbc45d07f1)) (q (w 0x3622c2cb430c26 0x172c3294b7980de 0x2df62e0865296f7 0x20ae41586471041) (w 0x2dfe04e820903b1 0xfe25c0c09d03b1 0x24c5064b838886 0x171c3294a0d8132))) (q (q (w 0x2cbe27b8b2e970b 0x203a5c3c1010771 0x203e4138ae5041e 0x105401c802f02e5) (w 0x2e2e56385d69713 0x18c23c4b8d8a92 0x1c5c5618516971f 0x24cc2a34b918b82)) (q (w 0x2e4e1f8853c9267 0x7125cac21907b9 0x71a5cbc7c302f2 0x11fc5b74b998266) (w 0xdb45ca8a5496df 0x2e7610b83dc9737 0x2c6a5cfc38f07b9 0x4640ed87c31606)))))) (q (q (q (q (q (w 0x1dc23c4b0383be 0x2e8622284789637 0x100248ec4431239 0x1dfa013c56f004e) (w 0x10061008a9d026e 0x2bda24dc49b14ad 0x196a52bc3ef0886 0xfe25d1c66101e6)) (q (w 0x2b0e2e087171586 0x2b8a5d2c91f0e1d 0x63c3d04ba78266 0x2b762c88adc9753) (w 0xdb41bd880f0efd 0x203e2f185810c6a 0x1f0c3ad840103ad 0x77c5a88587061a))) (q (q (w 0x2ea2200caef1032 0x1f0c3ad8a9d03f6 0x2d442c38401061a 0x1dfa200caef1032) (w 0x161e40a837b1736 0x20843e181330e25 0x138a389c077013a 0x1c4c23d8b0307f6)) (q (w 0x25644e089970a8e 0x18d43a3873d0e8a 0x11fc24b875b0b0e 0x187c40a8585103a) (w 0x160c30e8a1d103e 0x20c430d8829105a 0x16f458b4a9d8c26 0x20b42c18a9d131a)))) (q (q (q (w 0x187450e861b1052 0x29524c6c6131062 0x25644928635101e 0x151c410870f0e0e) (w 0x11ec2f184010b02 0x170428e8b4f093e 0x207c30f88150c36 0x184c418861d143a)) (q (w 0x17dc4c382a48803 0x20aa407c3b90776 0x161440e898d0802 0x81441388188803) (w 0x20ae5a6877f03be 0x100641184011685 0x2bd24c6c6d30e6d 0x152a52ac1790316))) (q (q (w 0x13d42a54a9d958e 0x2bd61fd8a3295df 0x205c40a832b14a9 0x205e0e28973130a) (w 0x6e24b9c4590cad 0x205c3bf810b0426 0x205e03b809d0f86 0x152a52ac5c1167d)) (q (w 0x2e5c40b4b15962a 0x205e03b8a0d013a 0xfe258bc5c90cad 0x9c2b64b4f88be) (w 0xfec40b847a804f 0x161c3a38b0d12b2 0x1cdc3ad824516a6 0x1b4c23f84970d32))))) (q (q (q (q (w 0x105c2c182b113ca 0x184c28e88291062 0x2954416861f0c36 0x1f8440d88250b46) (w 0x17ac2958585103a 0x1e84296852f1686 0x208c20088210a62 0x2872158c821168a)) (q (w 0x208c158861d0c26 0xfcc2e742b19686 0x1f8656385d88a3b 0x11ea40bc497158a) (w 0x12cc27048258812 0xf7c1cc8312943b 0x1dfc40c89a915ca 0x2c363ad8201040a))) (q (q (w 0x2d5a581cb0309c1 0x12cc26f4b4595d6 0x2e5e2c185d896af 0x270428d87131605) (w 0x18d43a3873d12b2 0x207c41885830b0e 0x187c30e8613102a 0x208c20082b10a82)) (q (w 0x186c4148585103a 0x14ac5a18b0d105a 0x14c43d082b103be 0x150641184011042) (w 0x1f0c5bf896f168d 0x209c40c81f3168a 0x128c5a6877f03be 0x208429887a10a82)))) (q (q (q (w 0x161440e84010a56 0x20ac3ad88230562 0xac641182b10a82 0x2bf2200c9790771) (w 0x75a2a0c1230966 0x48456d45858292 0x1c4e30486528b0f 0x1d6e1fc84630bc5)) (q (w 0x2b123bfc2bd0ca5 0x76a3d0c4971716 0x191c423481d813a 0x209e14d83ba9043) (w 0x20fa414c18f1399 0xe04426482b83fa 0x20c614e83be905b 0x16ea57ec0670451))) (q (q (w 0x6444144b038aa2 0x2c360fd883e9053 0xb1a5a1c2a1077d 0x27c53a4b458d4a) (w 0x6140c48664968f 0x15244d28528969b 0x4400789cc934b 0x12243ae4b9b9086)) (q (w 0x2e6e0058b9a9753 0xeea5d5c09705ad 0xbcc16a4bad853a 0x2a4413082d8975f) (w 0x2ece4bb883e9763 0x11ea503c123140d 0x17fc3134bb5815a 0x11542244bb78aa6))))))) (q (q (q (q (q (q (w 0x2eee19483b69773 0x2ef60cd81991399 0x16ec2da8459088d 0x26364c68b52977f) (w 0x20fa5a9c8431735 0xf825cdc7c503da 0xf725e0c3070732 0xc041ef4bc38726)) (q (w 0x20f43258832978b 0x2f2619783b8978f 0x11e423d84571569 0x2f2e0ca81b8956b) (w 0x167a5e6c09f05ad 0x15dc2148af70c2e 0xb8c2c189268aef 0x15f62be8260924f))) (q (q (w 0x251e31a89470ae1 0x5425e7c2bd0cad 0x982274c03909d2 0x8441f0427d84fa) (w 0x2f4e12982d297a3 0x2f561dd8105076d 0x20544c9809b1751 0xe4c1cc8b52902b)) (q (w 0x2ea60bf81c49327 0x174a39bc7370c05 0x1ba4241846b0896 0x112e48287290e3a) (w 0x11e25ebc1fb0f39 0x26423d4bd9815e 0x127c23a4bdb881a 0x2f7e1a5833297bb)))) (q (q (q (w 0x2f8608080310455 0xb225f1c671058d 0x26dc1ea46ad8d5a 0x2f96080822a936f) (w 0x2aec5dccbb908f5 0x2f9e1558a3c9577 0x2fa6114822705b1 0x1fea4dbc375136d)) (q (w 0x1e325f5c14f0296 0x128c3b54bed8406 0x2fbe17182e111a2 0x14f25f8c14b03ad) (w 0x2fce32a865308c6 0xb141b08289062d 0x2fd63518660862f 0x2c825fbc45d0955))) (q (q (w 0x1a941624b2185c6 0x2fee18183da97f3 0x2ff636289b106b5 0x546003800d02a1) (w 0x2a4a5ffc2491199 0x10a423d4a938812 0x4dc09e87fa9803 0x30160548a249807)) (q (w 0x16ea603c5950bc5 0x28a2604c5b508b2 0x22c3ab4a2985c6 0x1f43b24c0b8102) (w 0x11ba605cc0b0f9a 0x122c2ec4c0d87fe 0x2ffe5ff883e981f 0x1d82608c13309c1))))) (q (q (q (q (w 0x304e43887c903e2 0x304a60ac1211415 0x305e0ef80e312ea 0x11b260cc13315b5) (w 0x19ac3724c1b890e 0x30761ff8b1d0cd7 0x237c007800b0db9 0x2cfe2de8b3e983f)) (q (w 0x308617a82ef0015 0x308e17a82ef183d 0x309617a82ef0e91 0x2174007800b0fd1) (w 0x4f405381da984f 0x8a411382d29853 0x2cc2113c00f0016 0x2cc616a82d300c2))) (q (q (w 0xeea613c011184d 0x2f545984c2b8336 0x89e0088226985b 0xa4c616cc2d0775) (w 0x2c00786d6985f 0x30c63ea80110faa 0x30ce32984d30c21 0x443f64c358cae)) (q (w 0x30de43a800b001e 0x77261cc0a70fd9 0x8da61dc1370332 0x30e211bc0a1014e) (w 0x24cc3194c398142 0x297c056825e987b 0x66c3f64c3f83b6 0xd8c1d04c418332)))) (q (q (q (w 0x21b21b1c279068e 0x2efa621c87707fe 0x30cc5b34c45950e 0x8343904c338b8e) (w 0x312626584b8988f 0xaec54cca990c21 0x14f43284c4b930e 0x159c1fa83f70aca)) (q (w 0xfde2e385b487eb 0xd1c1db4651852a 0x122424b88a0989b 0x66c0cc87fe989f) (w 0x14143c64c5190b2 0x125c49a4c53918e 0x1e9262bc20118ab 0x11b262cc8590a62))) (q (q (w 0x17042f24c5b9402 0x317e0c78bf098bb 0x4a5f8c19917e1 0x3186053809b0142) (w 0xe8a631c0a703b9 0xee2632c6250c2e 0x2c40ee4c678666 0xa5c1dd40b197ca)) (q (w 0x31ae51b8c6698d3 0x764636c0630775 0x2f841dc4c6f8336 0xffc41c4be183b2) (w 0x384230807498e3 0x31bc5f0446181b2 0x31ce23185ce97c3 0x31d632a8653053a)))))) (q (q (q (q (q (w 0x2efa63bc34f189a 0x186c5db4c79853a 0xa7430d8552976f 0x2f240838bd50bfe) (w 0x194c639865498f7 0x31de63b83dc98e7 0x31f62ff861d1891 0x31fe28282010f41)) (q (w 0x1b5a5d5c2511755 0xb5a640c0970122 0x30c2641c031006e 0x2dda642c2f905e6) (w 0x6c0214b7789a6 0x26436b401b8842 0x121c2a444218126 0x32262c185d4990f))) (q (q (w 0xc2c6184c8b85c6 0x17e452e4c8d860a 0x3246025816e991f 0x286454bca970bad) (w 0x1f42649c54b0e12 0x195a64ac7dd0c86 0x17925bbc65316ee 0x191c3ec458d8b1a)) (q (w 0x1f1c32587d0992f 0x326e30686529933 0x170464bcc970fa1 0x9fc31f4c9d9936) (w 0x165c2f185e90c9e 0x328632087d8993f 0x165c3ea8b651312 0x1c3c60589ce9947)))) (q (q (q (w 0x92430585490936 0x1f0c3e4863f040a 0x3214184827f0eae 0x165c3ea82db191a) (w 0x32823e1c47f0f8a 0x328c64f87c318ba 0x184c30a87dd0fae 0x165c29587d30c32)) (q (w 0x273e1cd83da8f87 0x195c3ee85c11941 0x30c43e186550c0a 0x19143ee47c3993a) (w 0x327625383f8990b 0x168264fc2db123d 0x267c16445a18866 0x200e27d8802933f))) (q (q (w 0x328642684fb0f01 0x328e27a84fb0f1d 0x328c3cd84f711a9 0x22a4282878a9947) (w 0x224a652cca3116e 0x15ba653c78909ee 0x13dc4694ca9929e 0xa7c4c04cab8f32)) (q (w 0x17423380729303 0x1760dc81bd0cae 0x32b618483031861 0x2402657c61b0fb9) (w 0x2dd2658c3ef0892 0xfbc50d4b7583c2 0x184c32188ee9437 0x32d619383b89967))))) (q (q (q (q (w 0x25d43ab82050fa5 0x32de2958a9692eb 0x32e6184830316a5 0x20e265dc5c50cad) (w 0x1d265ec849090e 0x134432a4cbf80be 0xc041838b529983 0x331608781769987)) (q (w 0x2f62663c08b1071 0xe5c6624bd98e5a 0x4f44e64cc98a1a 0x15845424ccb826e) (w 0x2a1e2b08a86950b 0x155a1c1c5610705 0x27c5064557857a 0x264e1c68992941b))) (q (q (w 0x2f0a4bac9751825 0x8645e04c13842a 0x15f601d857c9783 0x108200dc26b0035) (w 0x4fc665426b813a 0x1d2600887488843 0x311a603c49f180d 0xa545d74c47827a)) (q (w 0x1cbe2b0872e975f 0x305a619c23f1865 0x133c55a4c17837e 0x31de11f8c76956b) (w 0x2d2664c2431991 0x31ea059c0b3000e 0x2d9455a40b5865e 0x163e1f7858e956b)))) (q (q (q (w 0x11ba55dc0ad1575 0x31ee1ff84890102 0x332e2bd85fb14b9 0x2d72666c3a707b5) (w 0x21746134b5d8bee 0x2c960038b2490bb 0x8443ae8497107d 0x333e1c283da984f)) (q (w 0x3172668c3ff0ae1 0x11542234cd3850a 0x158c2b285e499ab 0x335e65884148bcb) (w 0x1ac32e4cd99576 0x33760fb87a699b7 0xa8a66fc19103b1 0x33862da85b300d6))) (q (q (w 0x2a4a671c20b07b9 0xff436a4ce58152 0x1dac24588968dab 0x2ac05286d699cf) (w 0x33ae0558a4e99d3 0x33b6474858311ed 0x1c42677c01117d1 0x238c005800f0022)) (q (w 0x1c222865c99e3 0x33ce14e8c2c888b 0x1d267ac0ff0339 0x1d641dc4cf788ce) (w 0x33ee11f8a1519f3 0x2407f825f06d5 0x33fe2e5865699fb 0x34062e58a9916f5))))))))) (q (q (q (q (q (q (q (q (w 0x2c00780110459 0xc943a445618ac2 0x1b0634a86c09a07 0x672682c5810c7d) (w 0x341e5ea83bb00d2 0x2e2a684cca11075 0x1bdc2724b8b892e 0x343617f82d49a17)) (q (w 0xb62687c97114b9 0xc1c6814d11812e 0x85c1ef4d138602 0xa644b08c329a2b) (w 0x30d428e86109a2f 0xcac1db451d98e6 0x346e53387229a33 0x347628e82bd1869))) (q (q (w 0x147268fc2e50ead 0xffc3e64d21864a 0x3c61ff80f09a47 0xdec27d812714a1) (w 0x3c008877c9a4b 0x1e463c8800b0f22 0x44007800b0e4d 0xa4c5ea48d991b2)) (q (w 0x4400582289a4f 0x3c00587f29a53 0x20e244dc89b0022 0xb22695c89d0492) (w 0x24342b74d2d921a 0x5f60be87ae921b 0x234a697c4cf0a79 0x1aac4cb86410a8e)))) (q (q (q (w 0x32cc4604d31858e 0x21542a087829967 0xa341dd886510ae 0x302c6598d310512) (w 0x6a450d87c30562 0xfe42138d2f19c6 0x143432a852b099e 0x18fc309861709da)) (q (w 0x17042e485570bba 0xf740ef86530aca 0xc0c18682db13f6 0x190446c428d87b6) (w 0x2c60f822914e2 0x18342b08011001e 0x25fc14685670c0a 0x2172146c3db0606))) (q (q (w 0x143431f45418c8a 0x5f60c5817c9437 0x8a41db864910b9 0x1d24008800b11b2) (w 0x15942e085cb001e 0x194c146839b072a 0x1e2a146c28d0c76 0x1c6a46cc1330242)) (q (w 0x2c3ff471b8492 0x1e72659c00f0022 0x1e920c0c1810316 0x48c41d4d2f82fe) (w 0x1daa46cc8d90f02 0x4a698c1e903da 0x232c6594d33801e 0x34d64f582c69967))))) (q (q (q (q (w 0x284260fc011183d 0x9244754d378492 0x4cc4194d39909a 0x34ee30e861f10aa) (w 0x34f6643808b127d 0xffc69fc08b08e1 0x350e099835e9a83 0x322a6a2c21107bd)) (q (w 0xfda53bc2e314ee 0xb8c1e943f78532 0x352618f83609a8f 0x22e26a5c08b1421) (w 0x1f45054d4d8c96 0x1ad439c4d4f85c2 0xffc21e88e48d6b 0x21ea6a8c46f08da))) (q (q (w 0xc42552caa511f6 0xa041884d5384fe 0xf7a06fc0df01b6 0x2a2c5904d5585f6) (w 0x26c6864a8b86ea 0x355e32588a69a1b 0x70a4a6c2651299 0x94416b4d598d0e)) (q (w 0x357603e81c49ab7 0x26426afc07d0f9d 0x75a6b0c1d90322 0x358e0c98be197c2) (w 0xa426b2c643114d 0x359e16282c900a6 0x9326b4c2e3103d 0x93616282c70042)))) (q (q (q (w 0x35ae1bc83710cd1 0x26426b6c19316fd 0x6541dc4d6f832a 0x1a760c7869c9ae3) (w 0x936330869f0499 0xf5234fc0991449 0x26c0ec4d7393a6 0x16fe22885be9aeb)) (q (w 0x2afa6bbc25b1321 0x16bc23c4abf8322 0xbe417989e29af3 0x35f622185b69af7) (w 0x1bc4f14d7f8b86 0x29962a68a649b03 0x360e09b818f03a5 0x321a6c2c07705ad))) (q (q (w 0x274a6c3c6870e0a 0x91c4be4d898c26 0x3636097865a9b17 0xbd4177834713c5) (w 0x27ea6c7c3df07ba 0x2cfc2a44d91868e 0x1b2c50c89970bae 0x355c42a4b3f8d92)) (q (w 0x364e2be847a9aaf 0x70a13ec03304f9 0x271a6cac6870762 0x271e0e1868b0756) (w 0x22a26cbc4970bad 0x181432a4d9983fa 0x24045fb84789b37 0x36761a7865497ef)))))) (q (q (q (q (q (w 0x36326cfc4871269 0x9142b94d8d8252 0x368e305849a9b43 0x199604380830cc9) (w 0x1eb26d2c6070ca9 0x17042f34da799c6 0x24c43948c8a9b53 0x36b646c87ce9b57)) (q (w 0x36be2ff810718f9 0x141a6d8c967058d 0x16da1f6c3ed0df6 0x3272283c2b7057a) (w 0xc144f146fb894a 0xd3c3294c9d8616 0x36d624b8b3e9b67 0x29f26dbc1391321))) (q (q (w 0x130c3014db98a56 0x2a7a6ddc6310c6a 0x30045594a9f9682 0x36f61c38cc49803) (w 0x29aa359c6b30645 0x24fc2a54a6b85c2 0x1bbe14d86ee927f 0x63600286850319)) (q (w 0x71c342c9670595 0x36fe05582d692cf 0x13926e0c07d1421 0xac26e1c3e307ce) (w 0x3cc3594dc585ae 0x36c45cc42238446 0xba617483d48d67 0x2be45874dc786e6)))) (q (q (q (w 0x1b041e34af98266 0x1b0628d8ad0878f 0x1aca6e4c339078d 0x2945484dcb80fa) (w 0x296e1ff8a5a9b9b 0x34426e7c04902e5 0x2ac16c4d11853a 0x368634c8da09ba3)) (q (w 0x313c3b284870ee5 0x374e0bf8ad6989f 0x231a5a6c0871699 0xbc416a4dd589ea) (w 0x1c41fc4dd78526 0x331e66387c49bb3 0x20b6529882d0f01 0x294e5298aa90f09))) (q (q (w 0x136446c81270ef5 0x144011818c9553 0x71c27084e301ea 0x1c144ac89c115b2) (w 0x71a011c1230e1e 0x3c69440f58116 0x230432088c495b3 0x34a6321887c9183)) (q (w 0x2b526bec5c51af9 0x234a56ac80b0a62 0x3c0ce4ddb8c86 0x191c4774ddd8022) (w 0x2e0c2d94ddf8c86 0x376e6ed88b89707 0x190c6ef872b0db9 0x2c2e5858b829bc3))))) (q (q (q (q (w 0xfe2460cddf1181 0x22d258bcb41162e 0x36344f24ddf8c86 0x22c26f2c0831bc7) (w 0xf141184de78c8e 0x258c1e9837f06fa 0x34a44374de985c6 0x1dd43d088f29a53)) (q (w 0x37b62518b229bd7 0x1eda6e9c5311ba5 0x14ac61e4def8c8e 0x191c4674df18c02) (w 0x33e667c83b69be7 0x324a60fc8df183d 0x230a649c2e3090e 0x228a6fac8f30c86))) (q (q (w 0x227a6fbc8950c86 0x21e244fc8950c8e 0x36a26fcc86f0c8e 0x190c3ba4dfb88fe) (w 0x1ddc1bb875c9bfb 0xf4c1e882e11bff 0x2a5654a868c9c03 0xb8c2438b3f12c5)) (q (w 0x3816320884a9c07 0x23b257dc2e315f5 0x2b1c6434e078c82 0x45a704cafb158f) (w 0x672705c0fb09ae 0x26644b14e0d80c2 0x9a41e34e0f990e 0x11b2708c33d0556)))) (q (q (q (w 0x256450081c50a4e 0x230c32388ec9c27 0x2b646ee83be91db 0x14dc29a86d89bbb) (w 0x37be6f787ae9c2b 0x385e44286471115 0x1da270cc6411161 0x37f43b44e1b8c8e)) (q (w 0x22e432588589bfb 0x387e32587689c3b 0x30322b8cd2d0ae1 0x2d524cfc249133e) (w 0x15625aac4f506ee 0x192c4374e2181ee 0x17044794e23909e 0x157c2ad862e9c4b))) (q (q (w 0x229c099883c8c5f 0x26d64da8d429c4f 0x2daa3f0c7e10a91 0x14843604e298532) (w 0x127403880da8d83 0x26d41ea449d8a1a 0x1b042a349b583e6 0x128c6d446918d22)) (q (w 0x38ae29887ba8d83 0x35ba716cd651169 0x11fc06d4d6f832e 0x340c61988c09c5f) (w 0x38ce03781ba9c63 0x38d600380090339 0x1fec71bc6430db9 0x38ee68183b89c73))))))) (q (q (q (q (q (q (w 0x6d26eec7491bb9 0x63215cc3bb0572 0x42c5e54e3d80ae 0x2c0088d329c7f) (w 0x39061a587489a67 0x6e20c5c18b1065 0x390432a4e43821e 0x391632588c69c83)) (q (w 0x35c2723c5c116ed 0x6543ff4d718656 0x16f461a4e49832e 0x28e651c83609c97) (w 0x194a726c06d01b5 0x8143aa4b099612 0x4e436b4e4f83fa 0x394e518897c9ca3))) (q (q (w 0x3c650089c101e1 0x3342253c4a716ed 0x13d431a4cd18492 0x13540b74e5586ee) (w 0x208441e4e57899e 0x379e6f388a69043 0x2dda72cc3ff0ae5 0x31746d485c1085e)) (q (w 0x39765b281b69cb7 0x229272fc377118d 0x33c2730c83906ee 0x324a731cb5306ee) (w 0x383a649ce0f0a56 0x6445794e6586da 0x399e15e80d895e7 0x1af26f9cdf31171)))) (q (q (q (w 0xc6c1b04d0b9a16 0x1b542714e69876e 0x79c3d346d589c2 0x39b629887a69cd7) (w 0x1fb26e9c1e71ba5 0xadc56c4e6f832e 0x39ce0f387a49ce3 0x26bc28e83090e91)) (q (w 0x386670c88b49ceb 0x268e29889a31751 0x39de0f381f10ea9 0x231a73cc23f18e5) (w 0x22fa73dc8f10c8e 0x1dc273ec8e50c8e 0x347c3ed47719c36 0x20cc32488469a3f))) (q (q (w 0x8ec11f83129c37 0x2d8e10c8b629cff 0x2f5e73b8bd70ead 0xf7a70fce1f0ebd) (w 0x16f44af4e77841e 0x34d42a5495f8512 0x3a060f187b09a6b 0x1f3c3ef84f5102d)) (q (w 0x3a0e68f87db0eae 0x219256ac1e715a9 0x1e12432c6430c96 0x1e0a742c1f303da) (w 0x2312743c78d0c96 0x3a2643288570c8a 0x3a2e0f982030ef5 0x1e62746c193146d))))) (q (q (q (q (w 0x1a42747c78d0c86 0x1fea348c12309ee 0x3a46008800f0016 0x3a4e42f864b117d) (w 0x3a563c686470f29 0x3a5e0f681e70ef1 0x3a5c3bd81f70f39 0xf6c186821a9d2f)) (q (w 0xffc4734e9987ba 0x1e2428288a49d37 0x3a7e4b285469d3b 0xeda642cc850f8d) (w 0x2f12750c74915b2 0x22f47484ea3842e 0x3a9642e864b1d23 0x3512753c50510cd))) (q (q (w 0x8043b34ea98602 0x1db46994eab8f16 0x34ce75387828edb 0x152474e8487122d) (w 0x8043bd49178a8e 0x7b43a94ea783e2 0x1da2753cea70eae 0xb22756c8950102)) (q (w 0x230c3b48ead05ca 0x1e5c0fb87b89d5f 0x6ec26a81149d63 0xc041ec4115836a) (w 0x8fc6804eb3842e 0x33862e08ce09a03 0x3a6275ac61f1d11 0x33ec5b083dd0352)))) (q (q (q (w 0xedc1dc8ad9070a 0x26bc1468d011a06 0xc4c10b819c9d33 0x333c15083dd19fa) (w 0x3a441db83b9070a 0x26bc30c8c331a06 0x3a6434888c10c46 0x5541618eb50c3e)) (q (w 0x8c5624e9983da 0x1da43fc88851186 0xc2410d81a30d22 0xea41ed83dd060e) (w 0x13dc74c838b1d6a 0xa1a011c1ed02aa 0x12243ba4e998b2e 0x121c49f4eb79146))) (q (q (w 0xc9467d493f8116 0x1c142448c5a99f7 0x1dfe3bf8c7298b7 0x3ae6429864b1129) (w 0x2152567cacf10c5 0x150460f4ebb8c8a 0x316662c88568a83 0xd543128ebb1495)) (q (w 0x187c3128e2c9d77 0x3252011c0231d7b 0x33f40ce4ebf8c3e 0x8e0118ebe9d83) (w 0x29b275fc2bd0625 0xec12f4a6d8b06 0x3b0e172881684bf 0x2ba65748ae30f5d)))))) (q (q (q (q (q (w 0xb1a642c61f1909 0x8c74749839306 0x33f43cf4ec58c3e 0x2fec68183b70772) (w 0x16dc460479f935e 0xc4c75f82b71a0e 0xb0c30f86230f3e 0x3ad47628ae507b6)) (q (w 0x1ddc6cb88f49d8f 0x3b2e68385ba9d93 0x1ccc33882c70512 0xb6c3bb8ec900fa) (w 0x13d44594ec987b6 0x265c394854b0bae 0x302c16386ab1262 0x13d43b34ecd989e))) (q (q (w 0x265c163854b00fa 0x175c39987310ce2 0x3b3c23f8bd89d9f 0x16bc1508ecd1bea) (w 0x16f47648ecb0512 0x189430c8c351a3a 0xc2430f862314ba 0x3b145728ec70476)) (q (w 0x77c1ed82db0586 0x3b025ecceb507ba 0xee467d82a10c46 0xc1c6898791076e) (w 0x2f645ce82190602 0x8c16183db07ba 0x1e625ecceb5135e 0x345c3ca861f0c82)))) (q (q (q (w 0xe2c1c28791071e 0x8c5ec838d1d6a 0x1e461c68b948c83 0xf6c31183090f3d) (w 0x160c3128e828f3f 0x188c3eb86190fbe 0x2b945eb879f0fb6 0x19043bd838d0f22)) (q (w 0x8e16180231d6a 0xa8a320c19113b5 0x28c0ee42a39506 0xafe15f8cf68f23) (w 0x33a23cfc3511c15 0xb0c55249db815a 0x2a961aa8aa89507 0x2afa554c2071b05))) (q (q (w 0x40448d4abf8412 0x17962f28a129237 0x16fa509c10519f9 0x3784432455d8aba) (w 0x2e560f78d4e8b7f 0x268a317c62f1319 0x1224236498d83ce 0xedc2b287489347)) (q (w 0x8a25ecca150b6a 0x1c0a0a4c14d0292 0x1df4009871118fe 0x2a46278d3499d3) (w 0xda40ee807719d2 0x30d415083090b7a 0xc941958e751a06 0xeec1dc8289056e))))) (q (q (q (q (w 0xb6c10881df135e 0xda6011820f194a 0xaf41528e75076d 0x231a674ccfb186a) (w 0x286445f88c31912 0x33de2a387090c86 0x33ee3b485310ea9 0x37ac67b89650f42)) (q (w 0xb6c73f8c350b7a 0x183c29e4cf7994a 0x16cc67ec65308ae 0xc242e08b6115b2) (w 0x188c52e8cf714e2 0xda40cd8ce91a2e 0x82c0ef89af0586 0xf6c011820f0422))) (q (q (w 0xaec56c43698c32 0x33dc71883b699ef 0xe2c1c2838f186a 0x3a821b4c9af06d2) (w 0x33a41c583851a2e 0x31bc1ee83df173e 0x8c16189af06d2 0xfbc22e8ab28047)) (q (w 0x195c32984d30a7a 0x8c74443698486 0xe3e24b87688047 0x8a5cfc2b70549) (w 0x376c011c6250c3e 0x345e69187d699d3 0x3032674c61f19d1 0xd941db4d1d8dce)))) (q (q (q (w 0x1da40f4878c9a47 0x78c5d4478d8fa2 0x2ea668183b683c7 0x1e5269acdc31105) (w 0x27ca6a7c8b109f6 0x4e43e049f3849e 0xa745ec413986d6 0x215427a88588f83)) (q (w 0x1dac74087d290ab 0x12543694bd797ae 0x2f660f087b0892b 0x360e47382e50edd) (w 0x11e2247c48f0929 0x33a415842cd859a 0x1f0417a89f2892b 0x125452e88c11866))) (q (q (w 0x125630f8e890c3e 0x234203cc0790ccd 0x1f0647a88b309ea 0xf82674c85510cd) (w 0x14c446343e185ea 0x47c08d80789b87 0x47e311849480f3 0x2b6224ac1f11589)) (q (w 0x16f44c04de18526 0x37ae1c089269303 0x382e7428e8b0f91 0x1612718c2010ec1) (w 0x8146304e758332 0x80c3be4c619872 0x31840ec819b1882 0x382c73a8e0b03be)))))))) (q (q (q (q (q (q (q (w 0x80c3c14e7583be 0x31840ed4e81909e 0x27a2741c1df027e 0x27a47414ec1841a) (w 0x26c5764e8383be 0x111604984449d8b 0x35c63778d710fd9 0x2582763ce831ce9)) (q (w 0x187c69449618536 0x373e1c88dce9d93 0x38ee1dd82971c75 0x79c3d381951cdd) (w 0x3b22737cc410f92 0x190c4744ec9823e 0xe044938ecd917e 0x3b24158861f1d1e))) (q (q (w 0x3b3c3128ca49d9f 0x382c6b187789d9f 0x3b3c0ef81fd0406 0x3482767cec9023e) (w 0xeec1dc82a1052e 0xcac71c42978c3e 0xa5c690c61f0772 0x1a42dd88c0852f)) (q (w 0xa5c30f806714ba 0x66471b89f09c73 0xb142de8daa9c6f 0xa2411d8247186a) (w 0xcac68c8a130272 0x269a09cc2e3033a 0xdb409c81950b7e 0x187c1d482b1124e)))) (q (q (q (w 0x38e430f8e371d9a 0x4e67678ec9052e 0x3af20a3c1471b6d 0x1e7209cc13909ea) (w 0x39422dfc19b032e 0x64c3864a13827e 0x65436b4d198332 0xa5c2df8d190f3a)) (q (w 0x3b2409c81fd03e6 0x4e430f8df48273 0xa5e5fc83d28273 0x2e822dfca9d0bb1) (w 0x125c70f8a9d8126 0x3aea5fcc86108fe 0x38c43c24dab89ea 0x1fa432587fa9b6f))) (q (q (w 0x42c109816c9c63 0x4e609c8eb49c6f 0x161664c85851c61 0x1df436b8a1303ad) (w 0x284e73587c88efb 0x76c0c8813f0ef1 0x38ea09fcc9900c2 0x346c2da824f0aca)) (q (w 0x2974460824f8536 0x38e614d83bf065a 0x213c322861f10f9 0x121c5fc8eb89c77) (w 0x174c16d898097f3 0x152c3848a190bb2 0x2184749858317f2 0x4e471c89819b56))))) (q (q (q (q (w 0x230452e85ba97f3 0x2586033806912c2 0x260609c8bf91302 0x2fe614e832b077d) (w 0x1fec321861f0db9 0x8ac11483be9b57 0x3946736886e9c73 0x187c460829d17a9)) (q (w 0x26046d58eb51cd7 0x7cc3ce49818272 0x1df23ceca1303fa 0x1e746b886ef03e6) (w 0x77c73a8e8302aa 0x21ac0f987cc8efb 0x21dc0f987d69427 0x3a0c0cb879c9ae3))) (q (q (w 0x7cc36b4dab9cea 0x39b63ce8e6f032a 0x321273acec71d69 0x343be8e3b03e6) (w 0x16140f98e3a8efb 0x16160ef877d1a42 0x4fc3bec1f31c45 0x4fe0d181df1b56)) (q (w 0x161409f8e6d1d69 0x39d4705879d02aa 0x4fe09c811f1302 0x381a2c2c04b01b5) (w 0xcb452e88f3049e 0x23ca127c29b077e 0xefe43186450c3e 0x34841df424f849e)))) (q (q (q (w 0x93e09f8139049e 0xefc4b08e6b0e05 0x4e609f8139049e 0x1c4209fce4510cd) (w 0x23da127c1990336 0x4e446386430c3e 0xefe29786d88273 0xba2035c06b171d)) (q (w 0x8a453842e986fe 0xa846904961845a 0x297474488c114e2 0x5ca5c7c1390c3e) (w 0x21aa642c4270856 0x126c23a4c439886 0x29c453182289b57 0x17041b48c349c0f))) (q (q (w 0x230452e8e07032a 0x1c3a1b4cb8f0272 0xda47444b8f993e 0x1a4030865c86d3) (w 0xda630f8368993f 0x1d4a703c473088d 0x346271dc2050406 0x3466737819b03fa)) (q (w 0x39163ce81971cd9 0x2a723bec77d1931 0x7ec3b04e6b8946 0x21d23d3ce4f0f4e) (w 0x378243ac7d503e6 0x378616b82d904fe 0x29da736c0ad17d1 0xa741874e6f8702)))))) (q (q (q (q (q (w 0x158c2b285e29ceb 0x258c17189ac8ac7 0x2e860518ba09d07 0x36b2682c36d1a09) (w 0x16f453b4aa5954a 0x3ad61818ad89b5b 0x3b12390c14f0e41 0x5440ee4ebb8282)) (q (w 0xa0c15b8e749d7b 0x39d62f385b50bc6 0x3b1e0cc819b0e05 0x2daa764c29b1761) (w 0x2a40ee4ecd8c26 0x294c41a4ecf829e 0x1e3c69887d29da3 0x284c44b4d319d4e))) (q (q (w 0x233c0f988789427 0x3b4e0f9886e9d4f 0x225c43582050ec9 0x1da4102886e8ecb) (w 0x3b4e76987d09dab 0x1d823eccea70fb1 0x7943d74ea785fe 0x2fb44374ed78fa2)) (q (w 0x3b660a78be497db 0x12240408c5b0a91 0x1e3c0ff876a98b7 0x3b4c45c4e3b9c76) (w 0xc2c1828e909db7 0x1d2e22e874a9dbb 0x34f276fc4570a0e 0x230a770c1ed0242)))) (q (q (q (w 0xf82771c895090e 0x7943e943e18732 0x7963ce88710f62 0x2d423cec9bb0385) (w 0xfbc5c94ee58b82 0x1f3424387da9727 0x17045bb8ab29dcf 0x21bc0fe87ae9dd3)) (q (w 0xf3e17183ce9dd7 0x36de71d8db710e1 0x1c3c3828d95100d 0x365601188b8900f) (w 0xf5271dc2171aa9 0x2d2c6984eed905a 0x3bc62678bf29ddf 0x1d72779c17f16e9))) (q (q (w 0x1d2277ac76f0492 0x100277bc3290526 0x3bdc1dc4ef98dde 0x1bc1524ef78776) (w 0x82c6b14efb80da 0x65411483b69dfb 0x3be63778ef912f2 0x8a277fc2150749)) (q (w 0xb6c6164f018536 0x118c22b89f69e07 0x239c12488489e0b 0x3c260b081b49e0f) (w 0x3d2785c64711c9 0x169464449bb9376 0x3c3633f86c68b4b 0x191c3db81fd10f1))))) (q (q (q (q (w 0x122c04086ac90f3 0x3c3e43d87611506 0x2bb2788c1211375 0x2e4c7744aed8282) (w 0x3c0c1ea43f587ea 0x23540f987de9e07 0x20fc0f987c49e27 0x3c461248f109e2b)) (q (w 0x279a78bcc53126d 0x27ee4fd82fd185e 0x3ba2617c3091d69 0xbd43a44eb5935e) (w 0xa741db8c2d0652 0x29fc38f4ee9935e 0x236455287c494ff 0x28e61248a3891b3))) (q (q (w 0x1392552c08b140d 0xffc27249bd937a 0x20e460c87cc9e33 0x306442247cd9126) (w 0x1e0278dc8af0fae 0x98278ec77b1832 0xe541134f1f8066 0x9f416a4f218736)) (q (w 0x3544458427d85a6 0x161c41e4d51887a 0x70c5718d2e9e47 0x20ec69b88ae95c7) (w 0x357c3b34d2f8f9e 0x357e03f81c69a6f 0x71a792c29d1d95 0xa4c1604f2780fa)))) (q (q (q (w 0x41c03086dc9e53 0x1b62795c1db03ae 0x157227fc4ff0a06 0x11442eb45038a5a) (w 0x123438287290a92 0x3cb6045846e88a3 0x6f2797c497017d 0x2cfc1ea4f319682)) (q (w 0x36c66d881c69e67 0xf141264f3580fa 0x119c23181bc849b 0x59e28c83f902ce) (w 0x118e26380e70da1 0x119e4b18f0d02b5 0x15c012826917cd 0x71416482c701da))) (q (q (w 0xcf44ac8671038e 0x9402b8666898f 0x71416482c701da 0x22c343893101ea) (w 0x15e5b88a26804b 0x3b60c9820903ad 0x1b341ea84c707a5 0x56c07381c2898f)) (q (w 0x63c36e40e78236 0x46e5798c4703ae 0x146604a808f0db9 0x6ac368c6fb01b5) (w 0x46c3ba4af38222 0x1e640fe87bb040a 0x77c0f987dd0406 0x57c08886d08237))))))) (q (q (q (q (q (q (w 0x2d0437d85848da3 0x2afc36e4b718a72 0x1dd408d8137027a 0x8143ee87990f76) (w 0x46e0f9820303fa 0x46c43e8efd1d11 0x4f409b86dc97cf 0x3cde0c98e889e1b)) (q (w 0x764462819b10c9 0x1e643ba8f0d011e 0x2f9c3dd81f703f6 0xc1c60f486583be) (w 0x58408780d91d66 0x65c744415f82be 0x3ce61c98c1e97cf 0x2d94180830702ee))) (q (q (w 0x57c06d80d9037a 0xe4c5ce4f3b91be 0x1eec0378307183e 0x3ce61cc8f389e7b) (w 0x1bc79e8f3f87b2 0x1b74018802b1e76 0x1e6443e80ff17ce 0x1eea5f3c7bb0eea)) (q (w 0x1eec0378f39173a 0x3cec0af81b49e77 0x43c0da415f8f76 0x3cfc0618307183e) (w 0x1bc7848eb29e77 0x1eec5f3815f1e76 0x7c40f387990eea 0x77c43287dd03da)))) (q (q (q (w 0x307a0afc11b10fa 0x219679c810f15fe 0xf6257fc1b51d46 0x2bfc432816d01a2) (w 0x1dd43dd8ea31e72 0x75c3ee81f103ce 0x57c08d887d03be 0x3a8c79c8b9c90cb)) (q (w 0x7c40f387750f76 0x3a2208dc11b10fa 0x7ec3ba85190332 0x1f740ed8f370f76) (w 0x57c0ef88650236 0x63c28c81da8237 0x1f743ba87bb03ae 0x1e640f6820103ee))) (q (q (w 0x46e0ef815f0236 0x6f20afc1af01b5 0x62411140d381a6 0x14660cd8b428313) (w 0x393208dc11b11a5 0xddc42548658126 0x6dc0b480e295ff 0x1a7c676416980e2)) (q (w 0x124424688a30c5e 0x152c3ba847f090e 0x1a1c4928705158a 0x23dc08d888f0d16) (w 0x16f43d08e249687 0x20bc17086570236 0x234c104829d0eea 0x21f40c98d630776))))) (q (q (q (q (w 0x3a2446084ed1dfa 0x29ee53d83ba97cf 0x1bfc257852d0a51 0x71436e86891686) (w 0x143453d8179032a 0x11ec3cc88f300ee 0x230422386911586 0x10e4276811b118a)) (q (w 0x2f9c3ee8e891282 0x237c66083f9084e 0x234c45a88c11976 0x1a264ac81c6895f) (w 0x71c03b847b088d 0xfe421389410236 0x29e237fc8df08b2 0x292a4a0c68b124a))) (q (q (w 0x250437f8a798242 0x2f9c3ee84ed0702 0x1e6466088f709b2 0x237c32b84590a16) (w 0x14423146ff895e 0x70c0ad815d002e 0x11344ac8683130a 0x18cc49b8c3d0e8e)) (q (w 0x212c300837b0242 0x1bfc43e811f0caa 0xfe428584170f32 0x237c47b865708b2) (w 0x46c406888f11ba 0x2f9c3ee8cc109da 0x1422226c4af11a6 0x12bc46f844d12e6)))) (q (q (q (w 0xd2c31c8a88889b 0xf4a231c6550772 0x1b1416483d51c22 0x260c34686870d52) (w 0x12be171808b038a 0xedc30a8b5d0ca9 0xac463c829d14ba 0x23cc39688a3095e)) (q (w 0x237c1fc8ac3085a 0xea408d880d11ba 0x32ec460846302f2 0x230423181950dba) (w 0x11340d18be70fba 0xa7473f444d9982 0xd3c57383db173a 0x2d8432a86390c22))) (q (q (w 0x3304460844d10fa 0x1cac744444d9d12 0x113622684639182 0x265c2a385311189) (w 0x1e641c089630d96 0x76c104820d0f76 0x2c42284c09d0236 0x16242628345091a)) (q (w 0x18d4319854b0a8e 0x1b1c3658925132e 0xd161c0896308ce 0x3c340ec819b1d11) (w 0x4641a28799041a 0x46c44788dd0a12 0x212a1a2c82f013a 0x1b344b183770c46)))))) (q (q (q (q (q (w 0x16fc2a58ced0e1e 0x46c1a288a3090e 0xd1641782e311ee 0x3cac03b8b1f09d5) (w 0x5041068c4703b6 0x46c243862d1402 0x2074451446785c6 0x1e640a0820d08ce)) (q (w 0x13b427a8505116a 0x50641788f7068a 0xa244c185271189 0x46c2d388ef0b6e) (w 0x19321a2c5bd0872 0x7142d485270766 0x19c44ac8025058e 0xd142eb87330e52))) (q (q (w 0x11b408d880d111e 0x180c35a8322868b 0x143c2268e2a88cf 0x1344583450989da) (w 0x169e27788b48a17 0x381a2d4c20f03ad 0x16cc591864d88aa 0x292452988c10b82)) (q (w 0x55430b8a4b0706 0x1ad608d88b510fa 0x14c43ba82090f75 0x1b2c4cb8547158a) (w 0xee4195884b1642 0x46c35a88f31d12 0x75c43e800d118a 0x1ad645a814b03ba)))) (q (q (q (w 0x1ad635a85051491 0x1bfe6d48ee516ed 0xb8c395ce5b11e5 0x228e46088df05b6) (w 0x23da253c8df094d 0x188445a84f50c2a 0x6bc0d982b891df 0x2d9c305853d0362)) (q (w 0x22d20d8c5c70ca6 0x30ca15cc4f50c42 0xa642db845b0362 0xb0446085c71d12) (w 0x230474482990b8e 0x142e28583f88363 0x250634589a11a85 0x142e46f842d0a15))) (q (q (w 0x138a481c2e51205 0x22d471b88d91956 0x10ac1148d2117ca 0x26161fd8409080a) (w 0x22d41b686f11095 0x102420289851a42 0x21f24c2c31b037e 0xb1c16d82e31a2a)) (q (w 0xee44c2847b00ee 0x128438289c10d7e 0x1c3c33889030eea 0x2616144829d105e) (w 0x71436e80771049 0x12844c28179032a 0x19c44ac89030eea 0xa7441782890e1e))))) (q (q (q (q (w 0x11ec04c8774904b 0x20942a4847f092e 0x102408d82a111a6 0x36cc1ee8e74930b) (w 0x126c5498c350132 0x261447985c1180e 0x14ac0ca81a90dba 0xa8429c88df1682)) (q (w 0x194c5a48c34832b 0x5ba529c5c1180e 0x259c09087990426 0x13447788e90492) (w 0x246c19380fd183e 0x136417811b0772 0x196c20285a713c9 0x1dc041808708f6))) (q (q (w 0x3944258775009a 0x348423f8497091a 0x2c142a385490452 0x294c4798825130a) (w 0x203444788dd032a 0x14e429d82890a56 0x237c5a0841711a6 0xa7441782a10532)) (q (w 0x19c4481404d8236 0x12842a487750e1e 0x2f7423a88f308fe 0x13452e85b1080e) (w 0x2d04144852b0236 0xa7441788d311be 0x65646f8ba8809b 0x10166e880a50455)))) (q (q (q (w 0x3742203cbb908f9 0x8ae195822b06ce 0x7221b3cc7b10e1 0x3a9c40c4417937a) (w 0x169e3e187de8943 0x33ba412c457088d 0x2ebc4c2c00f0016 0x2f54575819c94a7)) (q (w 0x112416682a494f7 0x2b62035c2b700d6 0x182c31f827f1b66 0xadc2f085df0936) (w 0x2b340038cda859b 0xe5c56c45e1854a 0x1b8c52b4b07873e 0x295e603849b07f2))) (q (q (w 0x2dda58fcc4d16d5 0x2caa2edc63f0bb6 0x2b7c2f485c90b2a 0xac22cacda90bce) (w 0x2a1c5db4adf85b2 0x20b47684b2b8bfe 0x2d2639182b09687 0x194a5aec60b0c7d)) (q (w 0x185c2ca86370bba 0x16544c488c08b2b 0x172c5bb45958c26 0x3a8231bc49f0482) (w 0x184c2a04ba9935e 0x126a2a0c6371752 0x165231bc49f153e 0x184c46045418a82)))))))))) (q (q (q (q (q (q (w 0x165c31f827f18ba 0x150411e849b0c16 0x2b8c42b423d8b2a 0xcfc0bc8a3715d2) (w 0x11fc2a4870f12b2 0x165e30b88d88a83 0xe242cb85411bb5 0x184c31b85db072e)) (q (w 0x8fc121860d0f86 0x128c4ba849f047a 0x159c6d1423d8b2a 0x8f429586550487) (w 0x5940a8423d8b2a 0x1c64f879103b2 0x297453888c082cb 0x177c5bb43898c26))) (q (q (w 0x101a2a0c49f13be 0xb5c0b282790afa 0x185c12182cd0bb6 0x127c7238619015a) (w 0x2dec30b85e082cb 0xe2472381650486 0x165411e89af093e 0x115438541658c2a)) (q (w 0x184c6fb423d8b66 0x7ac4db416582ca 0x34142ea43898242 0x15f6362872907aa) (w 0x21aa2cac5f309c9 0x16f44fb45979cc2 0x178641286568bb7 0xad41ea833d0d2d)))) (q (q (q (w 0x18de25185e6856b 0x7123c8c61f1b11 0x32d254fc7cf1a6e 0x2642571c9911ade) (w 0x2ba66238abf1d82 0x1f3a5d7cd9910d9 0x7dc0f687ad1d1a 0xf741c9878b1152)) (q (w 0xf7a5dbcd5703be 0x2f145db89e3060e 0x2ebe5d78bb783be 0x1f3a5dccd5302ed) (w 0x80c0f9878b15d2 0x21b45d787ad1152 0x35825d7cbb71aae 0x7c43e781df1552))) (q (q (w 0x3aac3b381fb0f5a 0x355a554cbaf1152 0x264403080630776 0x7c43e7869d1552) (w 0x3aac3b381fb0f5a 0x2aa60ef8baf1152 0x16a45dbc1931aad 0x1eb43e78aa9027a)) (q (w 0x7ec75581f110da 0x2ebc3b388a9040a 0x2aa663689908b53 0x27a40eb81d9027a) (w 0x2ebe5db82071aae 0x265602381431329 0x1c416d850d1ae5 0x14ac0de805d01c2))))) (q (q (q (q (w 0x22a449e854708fe 0x8e4456817709da 0x1b146b78031008e 0x4640e186870e0a) (w 0x16a40bc8baf0f9e 0x1766ab8ae510da 0x22dc45782ed1911 0x16642cd85931166)) (q (w 0x177c39183148b27 0x164c14384370aae 0x164e2de886d0ece 0xb6c23f85d71165) (w 0x164c06c80db15e6 0x35bc02388ad0b7a 0xdc32b81ab15ca 0x28646b780390062))) (q (q (w 0x1f3c08c81c30d1a 0x58c0d685a902f2 0x22c421e89a282c7 0x1d9c449807f0b8a) (w 0x117c22c80db08ee 0x22a40b183f90cae 0x17408881ab035a 0xc402388a7115a)) (q (w 0x1a343738d6f0072 0x1f3c6ab81190386 0x1762d48179175e 0xd740b1c2af1b91) (w 0xe6443683d107aa 0x2684362805d06da 0x4640e1868b0d0e 0x68c2d487f51156)))) (q (q (q (w 0x5e41d48baf0f9e 0x1761328d571076 0x145a22fc39915c9 0x109e2138b411982) (w 0x1dc54f8d5b0561 0x164e2d487cf038a 0x36421381ab02dd 0x71403b803d0b26)) (q (w 0x5e43e785a9115a 0x355c6b78047175e 0x177e1cf827904fe 0x1d9c4588a271691) (w 0x11c2d480d90c8e 0x9e413f836d10da 0x268a54fc6870d8a 0x1704449847f1aa2))) (q (q (w 0x22cc055861b0bd2 0xf5451382ed0562 0x268e03b886d0b52 0x1bec40f89631165) (w 0x268c3b380e3012e 0x195432b8611153e 0x4440d581ad1152 0xd0c31984ed02de)) (q (w 0xf441ea82af078e 0x1a1c49286e70d8a 0x22dc2ef868b0d1a 0xdb413f8285073e) (w 0x16a445687f51156 0x8ec45383a90346 0x1746b7804704ca 0x177e6ab845f10da)))))) (q (q (q (q (w 0x268e4598c9d01c5 0x224c49c8afb08fe 0x25c04c88a9103e 0x22ca54fcbaf0f9e) (w 0x143445485c9158a 0x2bce27685a9115a 0x2bcc45b89d30c65 0x1c1454f876715e7)) (q (w 0x1a3434389251432 0x16a403b81c50d16 0x21b411d81790f9e 0x18040ba84ed0356) (w 0x6b432b85bd0caa 0x11c02e85df02da 0x355c5d7845f1ade 0x1c1439e8af2953f))) (q (q (w 0x18e42134af389da 0x1a1c2c98277007a 0x5e4456876715e6 0x1954300865702ea) (w 0x1742ef816d035a 0x117c5d78d6f008e 0x2d3a2c9ca9f1aae 0x2a7c2c980db085a)) (q (w 0x4440d581ad0cae 0x1742ef816d02ea 0x355c6b788ad008e 0x6ac73389e280bb) (w 0xd3c1d04593821e 0x23fc07143a18c7a 0x6ac4f182bd0b9a 0x250a2e6c8ad021e)))) (q (q (w 0x145434588b713a6 0x5b408c81670386 0x180426883a10b9a 0x13b40bc85a9115a) (w 0xb6c4e9891e82cf 0x151c071850d0e1e 0x14ac5b281af0a76 0x16a445681670caa)) (q (w 0x21b44548d6f008a 0x1745d787cf09da 0x164c0b741679aae 0x7140e180770232) (w 0x268c1790b52 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,1188999232510689289),(15,454634856302932895936409607748017654521874),(17,106115153797167),(18,8377647825138995449960361045000223),(19,886463599420017561080559157320),(31,693282995252667918627511648273),(38,4908925022702957699346364155969567),(43,240186966941167111731060932625),(46,529893349174655382460547932246),(53,8634013089031708352683),(60,1012654900665982928595003252751),(88,510085402036187522577743298694),(89,927837191354318991),(90,1099011912291967123),(105,66498631615052520713519249),(111,4868293345967603203088656224075916),(115,708186330525489717430808944659),(118,842260552030011537),(120,562165413741641321675455296180960576946210),(122,10551893420373096783894),(124,534854176828936409132123234440),(138,54407565547911714012545164),(141,16241279009),(143,16644579511),(156,9150666050926625734753),(159,16644522104),(160,5030636797278768260128403947790401),(163,6752197464743073595478),(164,824252750724522122),(168,963870386017198219),(175,547232367410423296172934414472),(177,247606446115877201146762510364),(178,1121528812863488078),(179,322623743491346408374903158081677830529110),(180,36558171682014199202284711022618157201),(190,85765866643483),(192,711654509138894875),(196,2312420019852856447709170228224006),(197,6863008500583537827867),(198,1825580289944514897476308764278790),(202,73146911993221933660700786),(216,16241787053),(241,10551947454772330766350),(242,105563720744993),(273,282270278373146871828672757766),(275,8412526042313250930856),(276,94018043199622),(277,62568811071597777008279690),(278,124804368777350),(280,14905419600110310195234),(281,92918531571846),(282,95117554827398),(283,815247750492995727),(286,1062978719844016334),(289,1121531013564604623),(290,194621209395299),(293,10847144907794660253702),(294,27586980878749665626076606430770404511516331360285),(295,9150427321111833264248),(302,1035927981531660455),(303,1035937327380496551),(304,1035927981128999046),(305,1035927981531652230),(309,932325396946477086),(318,8597218666330316988586),(325,2170465435547780508135207559380998),(326,16712081601),(327,6862832853051513225232),(328,10994736881380184383498),(331,19647258394225192691089440),(337,6862972516324592582815),(338,1053937981860438154),(344,1425454),(346,3568267612491176605112818704635927641689686029),(348,8929264529717450252377),(351,130302598029450),(358,616566985757439348351465562283),(372,11806461178465904492561),(394,1080969475564880016),(395,6288294749438710112992674367979542),(401,11289920815357093109778),(408,7121280982050149761170),(409,1089971177462849682),(415,29319845686869884500394006),(418,55500177449428805461282218508225339406),(433,1116998273120755879),(435,827001978482396661619754393617),(436,1117019163707097185),(449,1859799),(452,2398324453952576544793),(455,648580475258617937),(464,9039881982802352586920),(465,1116998273120780440),(467,1116994424628682904),(479,1010189298781447905145468289090),(483,247606446115881701997610811420),(487,11806425149670160793647),(496,869290946692645017),(502,2434136767347830231678982132613144),(506,9150670557278187004060),(507,129207784399021),(512,1094477524124123270),(513,12027736546106405347334),(514,62568515887658852229988495),(515,1053956125546889354),(523,26297162157915291007500302),(528,716156463526002742),(531,9150612000586352615581),(544,12175328519691929477130),(546,8671005660219421368459),(549,13245271208861257801798),(550,1089992070666625138),(552,15200626076826045120544),(559,106114214764697),(560,435806883542358030672054009992),(561,16241631371),(563,35365286459710967164330002),(583,122407908650548009959440401),(586,12987016787981636984849),(588,2028478670243140771177216585777168),(589,1085492868750647503),(590,41376846295523683989673003941455052936),(592,8892195431967533416464),(595,8929309628942018289778),(599,153824246800682805358604214570015801966618),(603,827043686533867342118183862342),(611,71946493676246668789299004826024402958),(616,26126984699635440818152218981484258045716199030815),(628,896316391606640786),(639,123314123386405014953541657),(641,269902968677519922698748706860),(643,129206173704365),(644,40213609539906943537625701810360942624),(645,1089990420862697586),(646,1121521666105114777),(647,29319845722916825407553568),(652,1058448728715944075),(654,9150675063626861543596),(672,72846193288445152650936479),(679,16242262243),(681,15705358563),(682,1349335297463611990350640413746811213680492578),(683,130307833077937),(684,4316799350066922192914),(686,32947139713123221101887532),(688,124806650757288),(689,16175112400),(696,31435871654537908059422734),(699,8597119600884155211944),(702,8356969324596496832941525360312352),(706,62871558931738411075223692),(707,16926990841650492131713038),(709,2271889873848535090615370251567138),(710,1121528814205984944),(711,8929309628392195866825),(713,2642929615648996651376548718714848080710139990),(714,12618090908207934758934),(715,9150512907648506642489),(718,1080992019110232232),(719,1117020816129196200),(720,1117024664621359272),(722,111225640025577310462435376),(723,1085462078800461854),(724,14362001441),(735,34155991763778153507848224),(743,1080994218401956012),(749,1058456975657263213),(752,129756198166666),(754,9150670557827942449320),(769,1675403390463148084),(776,1117027414004367540),(789,1020120928945452853645913292880),(790,1020099166546597742856454406176),(791,7626485626920758319577906935300162),(795,1085497266461343889),(800,932333094467510411),(806,114912589373578),(808,129207784300717),(813,14351864145614343323654),(814,8486466158039661658246),(815,14499438098204019736582),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,122406174417886809864421391),(819,15089733908562725388294),(820,15089887040847405711394),(821,1508763056686546982),(822,34155991687204313848217632),(823,1932097572630560800),(824,3547439),(826,3350793),(829,3481873),(830,3514641),(831,3449113),(832,3514649),(833,3547417),(834,1292558934397468686),(835,3383583),(836,1950076232918024206),(839,3514655),(840,3579078225696647274521),(841,14499591230488700059682),(842,14794739135668052885538),(843,269902968788123804504984715298),(844,3187043),(845,3187015),(846,720663362091032723),(847,1040445877024596103),(849,3186987),(850,2629935),(852,3481903),(854,34155991687194967395319822),(855,3186995),(857,215418191336774992334095114254),(858,40213041488849087836723873447089135641),(859,2892087),(860,16624574910307145563291670),(863,3547447),(864,1085496716705530001),(865,80273610948675),(870,3547457),(871,3318087),(872,40047618158598491807209221849269518476),(873,14942313105852063088706),(874,465523393786755840861655188370248951742470),(875,711649014735487006),(876,15052993570294320398402),(877,1035908187906162790),(878,1089951383434608754),(881,1121528814205984976),(883,3481935),(884,3514703),(886,7626978365443625745080110658355225),(887,102816082534539),(888,11437373169657520209951),(889,3449175),(891,3514711),(893,1085492868750647441),(894,3383643),(895,1085497268340818096),(897,1080944184179867760),(901,1062978719843991756),(902,702641815480746012),(904,1116972981198831736),(905,16309387445),(907,132506923507913),(908,1445708812874612768),(909,31435871654542306642878486),(912,968361891486376071),(913,1058448728514674830),(914,1396214294534086678),(915,1053922586415644778),(917,8929282602943992709232),(918,114363102478471),(919,1090000867430719627),(922,123616354638624696635285538),(923,1819518578539003956),(925,122408203798455938494070850),(927,12618036865563303231567),(928,109412615340170),(932,1026919683100868776),(933,132505983885488),(934,7896026202252887867535),(935,2941271),(936,36573843362462369485094944),(940,1053937981860438171),(941,72846340947973834312122568),(946,927847086018904097),(950,810742502202146832),(952,15704653840),(958,864793393640513569),(959,134156526633137),(966,711652313672663073),(968,1094492370080809017),(974,16926990787607296603275286),(975,134700644655253),(976,34156139337730741036646417),(979,864776900026572833),(992,1117024663345430617),(993,1121528809910419486),(998,4340945741489597362302450498011150),(1004,1053947876525031457),(1008,34155991763780352531103776),(1009,102816283877533),(1011,450658537199416747288189943862),(1012,837749804301860922),(1014,864771402066083904),(1015,1445717610041311280),(1017,927821796849270862),(1019,64684431147823790921138262),(1021,80273610948698),(1023,80273610948704),(1025,4464634531228745654297),(1027,106689880549023540245159958),(1029,86441553801710807428620317),(1031,8966171564951662182538),(1033,24181431311140196295327758),(1034,55011991501149145550733358),(1035,34155991763778151360233489),(1038,932333094467453073),(1040,15704965174),(1042,121509860958346),(1043,102816082509963),(1044,6715331001493094449206),(1045,819690869933482013),(1046,1116992773347090489),(1048,1058448728716075162),(1066,963872582959571002),(1070,837768498281513018),(1072,1917114),(1074,62871780292669494613074056),(1082,1031429878388105249),(1084,8633941003392942563361),(1101,927840490828922958),(1103,15705161806),(1105,1089933786348920879),(1120,1982698),(1132,963870386419859479),(1142,16108044400),(1143,1089998111067873369),(1148,8633918497494803005611),(1149,864786795631353905),(1150,12322934001327489499206),(1152,113813011112078),(1153,11142342353119804121105),(1154,3383655),(1155,2629919),(1156,1445673074652561430),(1157,132504104575136),(1158,1364647868610920486),(1159,1117019159009239136),(1160,1117019161626460249),(1161,69518842983037269615321177),(1162,3088695),(1163,871584749913088801011032358944),(1164,6420237140058287759494),(1165,12550594707),(1166,1058459725644046478),(1167,1950094376537817120),(1168,1292568830941724704),(1169,12550815771),(1170,3449209),(1171,299615645461891771489036132384),(1172,1445722008624889912),(1173,36574286156377732283760672),(1174,16712098028),(1175,837722313356206107),(1176,3383599),(1177,1697910392007360544),(1178,299615645461932312132019552281),(1179,36574286124865180886564896),(1180,12986944725439260139551),(1181,13872496542763753201752),(1182,29319698112917294823981078),(1183,279803768576604364068803043350),(1184,10588822942266880737311),(1186,7969714103204348854407),(1187,36573843430029008950460454),(1188,8855473062466563088465),(1189,8855148803293056737310),(1190,3427974836415235819003942357270562),(1191,3481959),(1192,8412692695292820635790),(1193,3023207),(1194,1026937277300465809),(1195,36574286124867380446887992),(1196,3547423),(1197,11142297321521979711530),(1198,11142675620042320863246),(1199,71635164107590728847581198),(1200,1085496712611577990),(1201,11806425149669892284448),(1202,1080949679992873053),(1203,14206428078128464511811598),(1204,102816283877523),(1205,133603213435027),(1206,8670739917045080899614),(1207,932333094467477639),(1208,1040432130981970062),(1209,14765629643),(1210,105563720646689),(1211,106393368057717874364260432),(1212,1094477525801844870),(1213,932354531118497878),(1214,11437526296992653131814),(1215,132504104665257),(1216,5030631862444457987391903245279264),(1217,14508844018487257410519054),(1218,8412526041763293757582),(1219,16375980203),(1220,132506923630800),(1221,19647258394216945615552526),(1222,3579078221848289452046),(1223,932341340871843994),(1224,963850593868234838),(1225,869296444452053046),(1226,6752269527285920596103),(1227,3514721),(1228,2892097),(1229,1445708812874547232),(1230,1085473625417785504),(1231,255041945181199821217651351566),(1232,3449143),(1233,4340950692645365682779890639568982),(1234,240188176272891670371462545434),(1235,707150362641645626),(1236,120959232483488),(1237,716150961873731630),(1238,1445681871819423758),(1239,229),(1240,3383607),(1241,36574286084320138514333728),(1242,240186664156269352916145717279),(1243,19647073926779507122053142),(1244,1544765462205054998),(1245,195611453197918226425913270294),(1246,1292580927314640918),(1247,26599578080272879938953242),(1248,3383639),(1249,3088727),(1250,2547999),(1251,151046518514938761147261861910),(1252,1292563332980850710),(1253,7896026205551691227270),(1254,819735405792378934),(1255,136902151110825),(1256,106114617548960),(1257,9150548936445525671993),(1258,1117010367546597430),(1259,2892119),(1260,1116998272918749241),(1261,932341339932188702),(1262,932347937941610635),(1263,932341891634380959),(1264,869297544769192109),(1265,963869287847886934),(1266,14315123807345938333762),(1267,869297544836251801),(1268,842261101920067731),(1269,2892079),(1270,1589797059895279630),(1271,7084265876919165763648),(1272,842260551895662682),(1273,8670811988390934077609),(1274,842269348257251467),(1275,1062978718233223343),(1276,932341340804694166),(1277,1085473625619161241),(1278,1094504467595583658),(1279,19647258394225192422604814),(1280,3383631),(1281,29319698112943136233275424),(1282,2744607),(1283,26599578080260235488075790),(1284,13208413754460270542886),(1285,19647110820264355939139598),(1286,932325396946477102),(1287,121508115734677),(1288,14508844000472858901004302),(1289,927847086958428193),(1290,102816619602090),(1291,8855414550312466382990),(1292,3481969),(1293,75264635327079107953885337),(1294,12618090910408166268950),(1295,131955691233424),(1296,106115288604832),(1297,1103483625746464920),(1298,1040445877024571527),(1299,11806208971939372072977),(1300,34156139369243293977493518),(1301,7084382987553988771984),(1302,1035877396009836583),(1303,1035927975893524519),(1304,12549775403),(1305,113812742193233),(1306,7651246166),(1307,102816753819802),(1308,31131869222130632009891854),(1309,9150454355355659141272),(1310,2028404384168011861222355525255174),(1311,6899798441129872670736),(1312,13872496542762679066649),(1313,8053899350),(1314,136905438937174),(1315,16711041110),(1316,8053997654),(1317,7651115062),(1318,19647258394225192691040270),(1319,936862532081139847),(1320,36573843362457421347078166),(1321,72846451628415734097707150),(1322,16175161437),(1323,616566986052672832369568940239),(1324,13872496542762075086873),(1325,108202661326189092844003375),(1326,16242229475),(1327,932333094467453063),(1328,958573),(1329,129207784136843),(1330,129204025663587),(1331,129207784038539),(1332,299601136617913825975664427040),(1333,96718529974000387191210001),(1334,111225640025575111036100625),(1335,13872496541113814548536),(1336,132506923581610),(1337,15839363228),(1338,1058448728581857422),(1339,299615645646426766220542205984),(1340,513457638600810519),(1341,62871780414273832250212507),(1342,134156593750236),(1343,1616822506151526422),(1344,7084261359569871495198),(1345,1080969473349263407),(1346,2040035),(1347,1859767),(1348,1117027414004408500),(1349,279794095952431733781381193750),(1350,19647258430258388293386262),(1351,14765433011),(1352,96218677321870),(1353,1085481323139809415),(1354,1292595222710714416),(1355,1657445616735354928),(1356,1117027414004564148),(1357,1855617744771940408),(1358,1058460275534078091),(1360,7416487435123968778406),(1361,1080959577744744497),(1362,217903743965704388027491803161),(1363,129205167038618),(1364,64684431125300844780634198),(1365,3449191),(1366,1026942225639637192),(1367,936862535503962271),(1368,8855301946026721869968),(1369,74962293209726508034818248),(1370,1026942225639661710),(1371,13872496542762007986201),(1372,1693488158186733624),(1373,8634008580482332352650),(1374,1049464071731683532),(1375,87421711687819),(1376,1094477526070542490),(1377,1085496718115152076),(1378,12987016787981636993041),(1379,13614206086488030568480),(1380,12986944727638752886809),(1381,6715398548333900587023),(1382,1053937981860438159),(1383,16107651184),(1384,26599578134303431016529942),(1385,18112759891526742782501742838389424141),(1386,29319808829440772280672285),(1387,29319845722898681519357974),(1388,1026919682631098536),(1389,16926990841650492131688462),(1390,1085497268072095913),(1391,93469629595694),(1392,29319698144468883111936022),(1393,64684431246904081698046038),(1394,106115221397657),(1395,134702725243050),(1396,64684431147824890902618198),(1397,114363102093451),(1398,968361341327909006),(1399,12987052816778589241376),(1400,10551893412126692425745),(1402,113808983597127),(1403,8486466158589753508040),(1404,26296202859679909463449626),(1405,111225344855148633803726895),(1406,94018647244934),(1407,8929043853335708835897),(1408,29319845722928921377816598),(1409,1094503917571096746),(1410,1585386372356341792),(1411,9187505471138766872729),(1412,1099007516929908914),(1413,8670996659617572446408),(1414,819684821210210321),(1415,10551929453568162258970),(1416,289712427268365160154757873716),(1417,13208413754460270772294),(1418,36574286156395326617550880),(1419,1085492868750573725),(1420,871610736541923756916582121486),(1421,114363102478351),(1422,100949475365906288218857546),(1423,1089973926577488042),(1424,96718234826095207838384153),(1425,596758433233301074223644999712),(1426,102265051635847),(1427,34155069322960886986653713),(1428,579425459516329135913662243016),(1429,74962403921718345767469234),(1430,12952477745),(1431,12618009843415447429145),(1432,792729753094414482),(1433,1085496717980844236),(1434,1855604000876593208),(1435,1544855626588028984),(1436,87971601694743),(1437,10552235715936553009183),(1438,1062978719844114637),(1439,11843318655411108053024),(1440,125359158263965),(1441,1116998272919207993),(1442,1445681871819456526),(1443,8670902062582504743057),(1444,1058448727910498350),(1445,132504104468625),(1446,1002758937318736161087940681743),(1448,132506990485680),(1449,819754099772031030),(1450,299610809352780439751368302624),(1451,12618090910408166268998),(1452,7627032798534148582955071864234054),(1453,869297543963713689),(1454,1121523865061335224),(1455,16376365165),(1456,16175161564),(1457,1085473625417654417),(1458,125359158403281),(1459,15772385453),(1460,16711909557),(1461,1089973926376145066),(1462,1612416766616059942),(1463,132506922590289),(1464,4888625281937021904537754388250764),(1465,1998957),(1466,10551785325185745502233),(1467,129757674610888),(1468,53199119357155448965939336),(1469,16376537261),(1470,16376537323),(1471,932332544577454225),(1472,932333094467485841),(1473,71335294353922738880110792),(1474,16376488109),(1475,102814673199251),(1476,569517707961641409315949715604),(1477,13023910282176974159889),(1478,34156139337732942207516704),(1479,1589867979603378208),(1480,1117025214511390934),(1481,14832705692),(1482,2398328957001978265617),(1483,13577348635934461657136),(1484,10551929453568162258958),(1485,819741997224173593),(1486,106115221397649),(1487,1053939631262097546),(1488,1058460275534192779),(1489,16616688715106468934918845048620662790),(1490,1589806406348177440),(1491,86441553801713007995387935),(1492,102816418201768),(1493,792729753027223687),(1494,129205167055002),(1495,963857741969039446),(1496,8486322025257252274310),(1497,871574471903597105979408908342),(1498,936862535235526815),(1500,39881221349444341421271402074963345544),(1501,133603213615274),(1502,6899902026121131114550),(1503,1058470171071824010),(1504,106114214731921),(1505,106115020095641),(1506,106114483224721),(1507,12483739702),(1508,133603213394067),(1509,8117409653533988520083),(1510,932341891634348177),(1511,14765400237),(1512,869295894964723857),(1513,1040428282691272873),(1514,12550750355),(1515,86871888756769),(1516,702614320642777113),(1517,968388282986668167),(1519,1103514961828012178),(1520,102815075917978),(1521,1950085030084952078),(1522,98416425255046),(1524,788210208669253766),(1525,968361341193633882),(1526,864774697849143329),(1527,7711671320714378879023),(1528,968376734960574611),(1529,16376299676),(1530,11031603344631304355874),(1531,8855432564711244300430),(1532,8670811988390866796691),(1533,132504104665261),(1534,1445686270402904102),(1535,1035927976296177703),(1536,5030634340139770394386162236645518),(1537,716156463526002778),(1538,1040445877024710791),(1539,1121528814205788361),(1540,129207784546474),(1541,927828394320977935),(1542,12322888959833724805134),(1543,13577312602188029493265),(1544,12617969311018801094687),(1545,106115020071065),(1546,160949132097932079029763121166),(1547,62871226962395530910769183),(1548,26296202859679909463449614),(1549,12322934001327489499150),(1550,279805884750272098667825020966),(1551,1089970077414260850),(1552,8412584591307564245127),(1553,73147133340642768407642226),(1554,68915892971992665942253714),(1555,58337386136415646721384502),(1556,788217906391621767),(1557,102815747006603),(1558,102816149790890),(1559,8892357570357997478059),(1560,810742502202261534),(1561,136355684114605),(1562,136355684122804),(1563,864790096045736000),(1564,7084337941660231131200),(1565,842260551761551502),(1566,36574286124867380446691360),(1567,69520872336584250657857686),(1568,7084391984856363483200),(1569,8486466157489234174016),(1570,8670996648620509708426),(1571,87421443252359),(1572,121510397894802),(1573,1117025760575856811),(1574,102816753819818),(1575,1080977169931051089),(1576,716157561896435770),(1577,1116976276981891161),(1578,299615645461932298936269348881),(1579,36574175471427282584936465),(1580,102265051127866),(1581,29319845682389375690997777),(1582,132506923630768),(1583,968361891486474387),(1584,58034896418080613427060769),(1585,788217356300238983),(1586,118210386403480),(1587,8929066404873380249746),(1588,102815948292235),(1589,8929066406522781909138),(1591,102815075917963),(1592,7600878270131204579382),(1593,134156526633132),(1594,9003092074696912765099),(1595,8855306452925152616608),(1596,8670987641421523443850),(1597,100949106403997718168330257),(1598,9003105606939358675090),(1599,36574175493945280184918033),(1600,6457072074813548388382),(1601,96768768532615),(1602,7416487435122425118868),(1603,12987016787981905813536),(1604,13577348635934797389872),(1605,111225640025577860217970735),(1606,8892141388778314014750),(1607,134705611301043),(1608,65289410570967669760229521),(1609,279803768576604373966018437152),(1610,16241639454),(1611,15704768542),(1612,12483543070),(1613,16712040629),(1614,8892294512816187121750),(1615,8486466158036507517062),(1616,9150404799260976144438),(1617,136349643120727),(1618,136353804386393),(1619,7896134288640320413774),(1620,1914087023150120998),(1621,1089954680358510679),(1622,8892199937224012447774),(1623,127004197142558),(1624,1053956125748215946),(1625,98967590600800),(1627,1657386791521091632),(1628,8892199938323725557814),(1630,8855364996965891448886),(1631,918845935957803149),(1633,7121262966551994310710),(1634,65288783476248604570755208),(1635,7600878300365559554063),(1636,75263159357832243644145800),(1637,15235178663),(1638,9150454355355390812312),(1639,106115154485424),(1640,108202698242195238399959087),(1641,1085496715229135017),(1642,114912791191690),(1643,579425459516324627911827079302),(1644,4746653364357731243776642494054534),(1646,7084252339176946802713),(1647,720663362090942603),(1648,8892389113697733558444),(1649,106115221414045),(1650,1085481323139948679),(1651,927820695659610193),(1652,1117010367815032890),(1653,936862533691826311),(1654,9150675058121249792105),(1656,1116991675178483832),(1657,129205167063215),(1658,711654513434615946),(1659,1067478468093370536),(1660,1053945129088696492),(1661,702640713217318928),(1662,1062971021718888604),(1663,16175038637),(1664,136355684163757),(1665,8412557571359201657000),(1667,914333540103209116),(1668,9150548930945954291766),(1669,1400667318371532822),(1670,1085463728873529489),(1671,8929246549407895470222),(1672,8670811983992216232071),(1673,68915893003520062491336849),(1675,8486430102296889712670),(1676,58035339139943329654644769),(1677,8670987630975357599883),(1678,15680196381248863199246),(1679,8855148803289835233310),(1681,102816753836202),(1682,4464580488031405129753),(1683,102816082665619),(1684,16241918016),(1685,8486430115490425069607),(1686,1616818657659502606),(1687,38219645765129442846264554911344803854),(1688,86871620321313),(1689,9150422813660022513722),(1690,188030850195478),(1691,7895918111459421577231),(1692,9150620988537844391975),(1693,1094476967924981783),(1694,279803768724178316658479456278),(1695,12322780866295170981919),(1696,100949106358957323512569887),(1697,11437373169657520111647),(1698,106114684543121),(1699,11806425149670160719904),(1700,11437247068317056942099),(1701,23878056036510077672480790),(1702,786491),(1703,8634040080387332194393),(1705,8855301948225745174700),(1706,106114617442449),(1707,14362820694),(1708,1860004240370647062),(1709,792729753027199111),(1710,10551749296938616569873),(1711,10551893412126692392977),(1713,102815075917981),(1714,14362239062),(1715,747805852612901954708832616486),(1716,7895990152011029422129),(1717,123617129618052973334986786),(1718,932347937874485393),(1719,7896048723000072126550),(1720,8486367051903113371681),(1722,788217906391629969),(1723,69823362077430136337154134),(1724,8744815151213861757070),(1725,8892294512816187367510),(1726,129206509478058),(1727,1085496716705767594),(1728,64684172933940255078326358),(1729,8855473062466562695215),(1730,96768768655375),(1731,10588940058399664103456),(1733,11437733493362508881970),(1734,117570471175457090184601610),(1735,7896075756693806645334),(1736,1085473625216540847),(1737,7674777879852872949902),(1738,106115153739823),(1739,13577312604388260708369),(1741,16712098012),(1742,14765465781),(1743,299615645461932311582263738393),(1744,117581244339748101828427814),(1746,16309256405),(1747,7896075759441511366684),(1748,132506923434160),(1749,8892357580805170086086),(1750,586820152796741659992583954464),(1751,9003105606939358675099),(1752,14508844018487257410486286),(1753,15839207605),(1754,11843318655408960438289),(1755,105563317993505),(1756,134156593750109),(1757,113652751966364216383176756),(1758,65288746582760457151651976),(1759,932341891634348167),(1760,14508844000472858901004305),(1761,1116958684795871261),(1762,96768164479022),(1763,11806208971389213605905),(1765,215418191336774992334095114257),(1766,932341341543014539),(1767,65288746528713412862705809),(1768,932341341542989959),(1769,3579078226246335963158),(1770,1116946039942357079),(1771,842269349196734606),(1772,8412670170694258139277),(1774,68915671611059932532818076),(1775,133055269003350),(1776,68915671633582329186009230),(1777,16617053857906804222961999335368351754),(1778,136126905203972540194504757103782497804303),(1779,15705227350),(1780,67132504457827065467285634022837059613),(1781,299615645461891771488432029721),(1782,4888645084745856537483413293563936),(1783,15704752156),(1784,74054860457265503704383520),(1785,1917024),(1786,16242311280),(1787,16242032718),(1788,15705047104),(1789,132506923171921),(1790,16241524752),(1791,9150404794861318774800),(1792,792356585258722879859044245536),(1793,34155733428283682287116320),(1794,133053121650742),(1796,279807093454708262015361998880),(1797,864778000075071521),(1798,711654513434574991),(1799,279803768724178326555694850080),(1801,1072180898969682281343115059214),(1802,123314123386407213708361757),(1803,1916995),(1804,133056612188246),(1805,128655344189494),(1806,1523808),(1807,12483428368),(1808,4316911943906366947368),(1809,12886425664),(1811,963870381855465495),(1812,8929282580404407533741),(1814,16242098262),(1815,5903611203607747166289),(1816,102264380407942),(1817,8117346603139205382289),(1818,86871888846983),(1819,55616380669045303061651592),(1820,842257802512646278),(1821,106114617417873),(1822,1825580289944846965891783660290054),(1823,8117409653533988561043),(1824,1026941673333424296),(1825,8117382631936224346265),(1826,58035339135439730027274273),(1827,1085496718115086536),(1828,842259452384034912),(1829,136355683663981),(1831,702640713217089569),(1832,864776896872423488),(1833,93698650647388621143105574),(1834,113643491624268673533354039),(1835,8154420235271450837128),(1836,13208332681419566997542),(1837,132506923598000),(1838,564566249851307184059699069068),(1839,1116942189973676087),(1841,74960116241692341310070841),(1842,458071970269077539887304269856),(1844,11437823592292419944470),(1845,1085496716705276043),(1846,7637740263871517638790),(1847,299615645646426766219938103321),(1848,1026919682966642856),(1849,6862891410292029530143),(1851,106114684543129),(1852,134156526633141),(1853,16644915320),(1854,15705358438),(1855,1080963428250927248),(1856,7084387477404552478753),(1857,34154552733070276633559054),(1858,864774697848676383),(1859,12483493912),(1860,1982650),(1861,711652310518341665),(1863,16241590296),(1864,98967590600794),(1865,15436562534),(1866,15704719384),(1867,711654513232846881),(1868,75264524430413293931511944),(1869,8855473044873370263623),(1870,9150512885652569923662),(1871,106394327265865868990152736),(1873,106114483200145),(1874,102266662387880),(1876,106114483216529),(1878,927820694115704847),(1879,91282754745880577390796838),(1880,8855139800492855271457),(1882,1117025214511497416),(1883,8929151952371149709393),(1884,13825949774),(1885,968370137823649937),(1886,64684246680382504472526987),(1887,8855504605810728960144),(1888,842260551761551505),(1889,34155991763778151293124625),(1890,788217356233130129),(1891,8855279415932480438384),(1892,69520134529876093897367686),(1893,8670987630975021990044),(1894,1121499123767738538),(1895,968387730009702535),(1897,864777996384026657),(1898,864770299802632225),(1899,711654509071835169),(1900,968372336846889098),(1901,105563720204321),(1902,1085466478122246234),(1903,1085496717645291693),(1904,279803768724178321057532600345),(1905,1080977166776877137),(1906,132506923376816),(1907,8855364983771751915550),(1908,8966176071850697023660),(1909,864776896872398881),(1910,96723215973969593341706272),(1911,8892199926227621052449),(1912,134155251425436),(1913,10551947467966604615705),(1914,8486322008206566809616),(1915,8966144543353965183130),(1916,1094477525533565062),(1917,8633859946850014077069),(1919,614076596982460083579682824349),(1920,842269349062525062),(1921,96720965439677298989531168),(1922,1058467422225785007),(1923,8855473083357954695207),(1925,128658296324187),(1927,594269252609454745176567570470),(1928,255039526444008785631066185753),(1929,1116979577060073505),(1930,819741997962543137),(1931,5030413952051843145608768050888736),(1932,12618036865013211848726),(1933,4665484102188652763256395961466894),(1934,3691789782859409328379071029248014),(1935,1035927981128999055),(1936,75264044855604722401665196),(1937,450637377197080283050817036302),(1938,8670987630975357534364),(1939,10551749296938616537105),(1940,8707705472689995358348),(1942,12322785372643577421855),(1943,673473537104535523494402834440),(1944,8412616105508497162380),(1945,34155733432787281914495008),(1946,14508844018487257410486289),(1948,8929093428119875035250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ac28ac03102dd 0x173602280e301c2 0x25c2efcd691165 0x22b408885930df6) (w 0xd3c6c04639808a 0x195431c8177037a 0x173423f85490a56 0x21b402285a905b6)) (q (w 0x5dc01885928c73 0x18e41ea836d02ea 0x134434386c50e0a 0x2ebc3e785a902ce) (w 0x355c6b7804500ba 0xcfa0b3c86d1152 0x134608c80311c5e 0xf522c9c1ad0cad))) (q (q (w 0x5bc1b681191212 0x5e42d4859302ee 0x194a31ccd6f008a 0x6bc32b48ff8742) (w 0x24f423f80db1287 0x1f3c2d481190062 0x35bc0228baf02f2 0x13b40b388a91aae)) (q (w 0x2a7c2c9816c953f 0x2ebc3e7863911fe 0x355c6b7804500ba 0x177a2c9c16710da) (w 0x278c0718f290df6 0x22b4088810f0356 0x177e16d8d6f008a 0x11454f88ff02d9)))) (q (q (q (w 0x59c2c985df1ade 0x18e66ab805d10da 0x5bc018894301b1 0x164c16d85df0c72) (w 0x11402e886d02ce 0x278a0b3cd571ade 0x1740b38ea31826 0x59e49081c480bb)) (q (w 0x39722c9c21300b9 0x58c1e845df818a 0x2b6c50586870d8a 0x5bc1b68119038e) (w 0x16a43fa88ab02ee 0x9940d183a91076 0x1f3c6ab845f10da 0x1484453416380ee))) (q (q (w 0x383c3168687038a 0x11fc37d88b305c6 0x38c449881f116e 0x2441b6839f04fe) (w 0x8cc0ba806d0126 0x21b42d488ad02a6 0x44403b87cf08be 0x22a402481630216)) (q (w 0x10dc6ec40938426 0x38f247fc0e30c73 0x3d40e281290a42 0x24c470782c70d0e) (w 0x1bec45982e30c5a 0xa1445b88ff08fe 0x5d41b6839f04fe 0xc401a881f1126))))) (q (q (q (q (w 0x24c00a80970132 0x220c3fa81630222 0xea441d85a9115a 0x12445482130346) (w 0x1f3c6ab845f10da 0x9436c409380ee 0xf5431986c5098a 0x5a428688b713a6)) (q (w 0x120429588b3193a 0x151c23f8485090e 0x131c38787470a96 0x22b444187f51156) (w 0x8ec45482130b52 0x13b42c9845f10da 0x5b408885168253 0x17a20b1c2850866))) (q (q (w 0x58c143816b0bbe 0x3a620b4c0490426 0xb8c4598169073e 0x207c449812905b6) (w 0x25c04c80310066 0x117c4368049115a 0x38a0b4c0770b26 0x1bea0b5c071094a)) (q (w 0x10ce10985df0222 0x18d408c86890e8d 0x10cc2f4858102c6 0x5ac28688b713a6) (w 0x12410985a9115a 0x13b403b859308be 0x38620b1c7cf0126 0x5ae30d8bd3053a)))) (q (q (q (w 0x1c3c2a3852b1795 0x5ac40f82e3098e 0x22ac31a8583115e 0x5ae2d488830fea) (w 0x265c2a3852b0371 0x22dc4e9816b0e8a 0x1c4119850d0216 0x84c2d488ad00b6)) (q (w 0x355c22f886d1152 0x5a427680770b26 0x58c45987cf0126 0x38c5b281ba82c7) (w 0x12410988ad02c6 0x6da0b1c0930b26 0x14ac119816b8216 0x1c3c449854710ca))) (q (q (w 0x33c40f84c70252 0x58c16d82f70186 0x1dc04984ed02d2 0x16a444187f51156) (w 0x21b402488a90426 0x24e3e7859308be 0x22bc34f8e3f0465 0x143445b89d3124e)) (q (w 0x36c449806d00e2 0x151c23f84870a56 0x84c2d488ad0a96 0x117c43680491152) (w 0xbdc40f80931aae 0x274c24e88928187 0x1b3426389630116 0x1fd445580c30e1e)))))) (q (q (q (q (q (w 0x84c2d488ad1106 0x1f3c22f886d0092 0xbdc40f82db0126 0x274c3098c668187) (w 0x21b46ab85a912c6 0x11fc31c80da819f 0x33c36589970a96 0x44408581530072)) (q (w 0x207c061817702ea 0x22b417b827f0506 0x8ec45482130b52 0x24c2c9845f0092) (w 0x5dc08580ce8187 0x21b42d4896306da 0xf40b082868253 0x8cc217842504a2))) (q (q (w 0x58e088810b07f2 0x841a185ef0445 0x24dc1ae835f00a2 0xf4445b893d038e) (w 0x5bc1b6839f0232 0x4a4158816302ee 0x20ec2d488ad1106 0x2564366823b0752)) (q (w 0x11fc49c870f0d7e 0x4a66ab845f10da 0x10b41fc81110371 0x1b4038812916ca) (w 0x22b406180e101b2 0x164c02488a90426 0x6e2061c0930f9e 0xac2094c8ad16ca)))) (q (q (q (w 0x9e408c80f51bc2 0x2564094817702de 0x24e408888930e1e 0x38423f86fb0946) (w 0x22b406188b3193a 0x8ec45482130b52 0x355c22f886d0092 0x30e04987cf0b26)) (q (w 0x8402883391745 0x1afc0e3835d06be 0x152419f870f12b2 0xf4415781b90a56) (w 0x199c1df412987aa 0x8402880f3031a 0x70c1ae835f0a92 0x1a1c4d88997038e))) (q (q (w 0x11fc09486c50d96 0x22dc070850109fa 0xdb41cf827f0232 0x1fd4455817702de) (w 0xea441d85a91106 0x99445482130346 0x355c22f886d0092 0x13b404987cf0b26)) (q (w 0x109401e40f38186 0x1b4038823307f2 0x58413f827901b2 0x42c08880490426) (w 0xa1c0388abc807b 0x1a1c07a412981b2 0x255406788930d8a 0xdc09482f7103e))))) (q (q (q (q (w 0xf40ba811902a6 0x16a445686fb1166 0x12422f823b0426 0x13b404987cf0b26) (w 0x3cc08581110186 0x33e01c8436807b 0x1c40ba823307f2 0x36c13f828300da)) (q (w 0x444085803d01c2 0x24c06184ed01e6 0x2ebc0248213115a 0x22b477b8e18807b) (w 0x191c45340719aae 0xf45d680708127 0x1c6109805d1aae 0x6d40858c691321))) (q (q (w 0x84c02e8d5700de 0x151c5c780e08187 0x3ce29584ed16ca 0x43c0da806d15c5) (w 0xf4109805d13c6 0x278a061c0c31aae 0x1740da806f146e 0x4a66ab803d0426)) (q (w 0x2b9443689d301e5 0x278c6648129198a 0x6e40da846500de 0xf445485a9115a) (w 0x30c022821300ba 0x22cc69e88928253 0x36c368852b12aa 0x43c4f1806f0376)))) (q (q (q (w 0x22b408c81290222 0x2ba43e788a90b52 0x17440f8d57007a 0x30c022821300e2) (w 0x224c732886c8253 0x255418081751166 0x3642958b650df6 0x278c03781bb01b6)) (q (w 0x16a44568111021e 0x3cc43640d98426 0x1bc1b689e30726 0x6e40da816d02de) (w 0x30c022812901b2 0xf445485a9115a 0x84c038805d103e 0xabc13383c680bb))) (q (q (w 0x35bc5c3815280e3 0x1746ab8ae90062 0xabc13883c68187 0x24941ea83d10c6a) (w 0x151c38787070d9a 0x13b41b688b710da 0x5b419a8cc90726 0x1bc06089e302de)) (q (w 0x6e40da852b08ca 0xea42d487f51156 0xf445482130346 0x306061805d1aae) (w 0x30e23f84871345 0xb8c07186fb1165 0x152438784c705b6 0x26440f88930186))))))) (q (q (q (q (q (q (w 0x1fd44558045012e 0x1dc2d488ad1106 0x14ac751886d1552 0x43c4f1806f0376) (w 0x164c06081110216 0xf457487cf00ba 0xf66ab82131152 0xc4202ec4d5022d)) (q (w 0x3af2060c23b047e 0x452061c2a5159a 0xbbc61640d99df6 0x22c5a240f38526) (w 0x12e208ac2e312c6 0x3c7c1694107820e 0xb8c1c4411785aa 0x58610883dc8253))) (q (q (w 0x14c433c8e0f0119 0x1eb445380b9000a 0xb140c9821d00a6 0x47449881dd03b6) (w 0x26dc3628119024a 0x1fd43c58b2106ea 0x6fc03b85a91106 0x76208ec2e30792)) (q (w 0x30ec1068c470fee 0x1b343c88962824b 0x14c46ef85490e1e 0x125c45383c90b52) (w 0x2ebc3d681250ece 0x207c41d8249023a 0xc5a08ecd5700ee 0x369a0b1c6710d7e)))) (q (q (q (w 0x125c2d485490a62 0x22d430988b682d3 0x1c2450c864314da 0x5843b3416982d2) (w 0x47443688a702d2 0x184c45a411d903e 0x23646e98ca50c86 0xf7410b82190f5a)) (q (w 0x113c6f141618f9e 0x140427e879d0cda 0x274c493858314ee 0x190c45a8613116e) (w 0x1e2c01e87ad02fe 0x58443682e30252 0x16a444187f51156 0x20c69b883b0492))) (q (q (w 0x229c40f811d0f9e 0x5ec6c6411d9152 0x1fd43e78d2f038a 0x58641d85a91106) (w 0x27a46238c6f1321 0xf143308161041a 0x1e2c347803d0f5a 0xdd41b9836f0d56)) (q (w 0xb8c74182c913fe 0x1fd44558d5710da 0x20ec12485690b52 0xb6c1ed403d903e) (w 0x84410c88d91a5e 0x15a42d4803d07ba 0x10a01ec11d103e 0x3cbc35682750846))))) (q (q (q (q (w 0xb24355867d092e 0x19d436c404385ca 0x108c0ab84c10086 0x2b1435685490032) (w 0x22a424b84511e5e 0x19f42d488831156 0xb2449886ab132e 0x207c124876705ca)) (q (w 0x108c2608ad28033 0x175c2a480bd04ea 0x11447978ac50d5a 0x1aac4cb867d092e) (w 0xb9416489310e52 0xd8419b88a90087 0x1a9c4d0801906be 0xf43b382e50592))) (q (q (w 0x1fd44558249023a 0x207c41d85a91106 0x22bc30d8e2c8033 0x22a200cc019007b) (w 0x4762d4852b190e 0x22a40abc4970a91 0xb14518835a82c3 0xb8c41d803d0492)) (q (w 0x258c36289b11262 0x16a440f801906da 0x85c51041699aae 0x28dc55387ad15b2) (w 0x22b40bc817f0776 0x279c10c8bc482f7 0x1eb410b80d8831b 0x5ec1dd8a371792)))) (q (q (q (w 0x9243ce817902fe 0x20ec2d4861b115e 0x63446c836d103e 0x355c00c816910da) (w 0x2c7a06ccddf037e 0x34bc6d8861b0512 0x34dc6ab80190b52 0x207c3b382e5037e)) (q (w 0x6366258b1e82f7 0x22c44928ab91709 0x160c16486470d4e 0x63430d88af0492) (w 0xe741c989e7116e 0x34dc172817b11b2 0x207c41d80d90ece 0x5a4436801906da))) (q (q (w 0x36645381bf1aae 0x16e20bdc2991c31 0x297c64788b1104a 0xedc3298093027a) (w 0x186c15b82bd1322 0xf7c4d489e918de 0xe4c4f3820f031a 0x5a44368019073a)) (q (w 0x63606c87cf1aae 0x8444548c550ecd 0x16b463e41b78b52 0x28dc32a8e790332) (w 0xd1c6d98c4d069e 0x186c45781b71476 0x1e2c6ab836d0ba2 0x63400c8e2d116e)))))) (q (q (q (q (q (w 0x5a443680d90f9e 0xaf44968b1e81b3 0x5ec58f418d856e 0xe544f18d57125a) (w 0xaec766417b8736 0xe6c1ca89e302f6 0x355c0b4886d01b2 0xce433140198032)) (q (w 0x18c43a386cd07a2 0x36617582e70ab2 0x241450c85a50add 0x3641ea86c50d92) (w 0x3bc30988b70b06 0x22d42d487f51156 0x160c55c8c7282d3 0x22bc0b488b082f7))) (q (q (w 0x15bc5328c8882d3 0x160c4828a1901b2 0x3c0c52486c50d92 0xd7c0778169053a) (w 0x16a41d488af06b6 0x3c0a06cc8ab0fea 0xa4c0bd40ef853a 0x3bc2e88f031492)) (q (w 0x3644d886c50e7a 0x152a06cc8af0b52 0x1e4406c4169890e 0x6441d88b50c36) (w 0x2daa06cc86d1aae 0x359406c417b847e 0x6de12d8dd081b3 0x6ee24b8cb702ad)))) (q (q (q (w 0x646f380f31dd1 0xb6210ecd5701b2 0x9d60cd81cd1aee 0x582173c57b0e45) (w 0x1dc0e286870e0a 0x1f3c29581790b52 0x341c17385ba82c3 0x1d9c5ea827502c2)) (q (w 0x2eb40d48c2d05f6 0x58614e83b71b1e 0x2e4c01d84ab1769 0x341c41281cd05b2) (w 0x297453185bb1322 0x2a3c0d48f0502c2 0x30b45b58d8f05f6 0x8745d683b717aa))) (q (q (w 0x174406c8de7053a 0x175a06ccd570032 0x224c50c848b16e6 0x26440e28dd10d1a) (w 0x8dc0bc80610f9e 0x2eb45ea876715ce 0xb6c17a82fb13c6 0x1c8c07982d300ee)) (q (w 0x355c00c85a9053a 0x5866f380d9048e 0x2f544c880ab18f1 0x2a14391829d1a36) (w 0x3641238d570032 0x1d9a10ec0931162 0x16a404f88a902ae 0x9d408e889284eb))))) (q (q (q (q (w 0x36412387230a56 0x274c07786cb132e 0x21b404988b1043a 0x355c2d4801902c2) (w 0x17d45af8c88823b 0x474716861b115e 0x91c14e82d305b6 0x1b2450c88b701b2)) (q (w 0x22c410e89d301de 0x640b0886d0126 0xf208ecd570b52 0x4742da85bd1912) (w 0x274c07786c91432 0xb4c16d821d116e 0x21b404988b1053a 0x6406c824702c2))) (q (q (w 0x194a00cc5a91aae 0x36cc61a403d95ce 0x366138858a8127 0x178c16d85811255) (w 0x185461a411d8bce 0x153c52e823b0b82 0x876307865282c3 0x1d62138c09d08f5)) (q (w 0x36cc6268a370b82 0xa1462e8de684eb 0x22cc4f1830907b6 0x186c2f242e78032) (w 0x38b411c85cb0606 0xc5e00c88b3051a 0xa9459580b51891 0x194c32a80670b82)))) (q (q (q (w 0xca430483b70772 0x22cc146831705ce 0x2d66ab8e2d0032 0x194c173c5c11bcd) (w 0x30b414e8de6862f 0x38b418b86091af6 0xcfe00c88b31aae 0x29aa1a1c6751c29)) (q (w 0x1bec3b388a91336 0x195c08e852b08fe 0x274c17388ad0b52 0x18043028607116e) (w 0x38b400c88b31076 0xcfc40f80b510da 0x6418b88b2816b 0x132c0834019816a))) (q (q (w 0x2bdc22b8b28816b 0xb9e21081d6820f 0x359c1b9822117e9 0xc5e12483d512b6) (w 0xcfe27784f30db1 0xefe4268a6f1089 0x108e362873d0dd9 0x137c25f85ed0c05)) (q (w 0xdc5f2442d8e72 0x39c2217c7231062 0x10ce1ef83dd04fe 0x16bc40785571905) (w 0xffc41c847b08fa 0x151c38289c109c6 0x211432986550a56 0x10cc0ef861b0bee)))))))) (q (q (q (q (q (q (q (w 0xeec08c88430652 0xc441f84f70072 0xee476c801917ca 0x1dfa22fc4210f02) (w 0x30e11f80c31b22 0x30c21785c11cfd 0xccc5ef83db0ca6 0xeec22f8ed918d6)) (q (w 0x2302061c3b90202 0x30c0a882a10c3a 0x83c10881cf0776 0x209c4e640c3978e) (w 0x33620a5c14f0296 0x52c70280ad0c36 0x2b4413842f108e 0x15fa0a5cbbd13f2))) (q (q (w 0x2eca0e7c61b0a9e 0x213477686cb132e 0x10be41a847f03be 0x13dc2a589d71439) (w 0x10bc309884b107e 0xb6c3c0801903be 0x33ac061883d08fe 0x4640a7813d1906)) (q (w 0x30e05689f903b2 0x1c55d829d178d 0x10be01c80371ba2 0x170448084ab155d) (w 0x82432b85c50b5e 0x24003819f0352 0x374421781db0186 0x2fca22fc0ad0e46)))) (q (q (q (w 0x212c2a085f7143e 0x20f44218643076e 0x35c0618193053a 0x117c01d8bb514ea) (w 0x2f1c056842f03b6 0x210c2ab8b768187 0xec05682d71962 0x10be06180071576)) (q (w 0x1ac23c810712e5 0xec6e882d7085e 0x2aec658840d081e 0x1ae05680070186) (w 0x1ae035814b178d 0x75a061c6431079 0x25ac425414b9052 0xfbc03a440f8186))) (q (q (w 0xdc2cf80dd01da 0x17a44e68251005a 0x343417f829b05ae 0x121c3ae88491bae) (w 0xb0c23f88150912 0x186c41f806b1072 0x103c061884b0c26 0x15542a68c78885f)) (q (w 0x1e8c21e8531108e 0x7740ef81931406 0x1f9441b884103b6 0x184c4ea884d107e) (w 0x186c42283ff0c3a 0x292c03588391096 0x29c41e842f0186 0x1e8a207c40f139a))))) (q (q (q (q (w 0x2b8429881df1ac6 0x27d4207443d9602 0x20fc41e843d0232 0xffc30e861313aa) (w 0x20e4425861b108a 0x10bc0618a4b00d6 0x12c400f406b978e 0x270407884df07d6)) (q (w 0x1c1432586491402 0x3cc200fc3ff0a96 0x28f2061c04b01a2 0x9bc00b82af0682) (w 0x5741ea80e702b6 0x17044fb4017838e 0x5e00b83d0855f 0x23421a0c90907a1))) (q (q (w 0x3b5c43743eb83e6 0x138c71387d0881f 0xddc427442f96ae 0x4cc41a443d90ce) (w 0x23dc1bb896288bf 0x21c2232c84b10fa 0x186408f44819d0a 0x8e42e585e4890b)) (q (w 0x12c617182c4893b 0x2b242a385051485 0x1e7434382490e0a 0x1dda262c1210386) (w 0x102265c75306f6 0x2c242a9404184de 0x9be30d85f50bf6 0x2bb2277cac302c9)))) (q (q (q (w 0x33b401344f3813a 0x13d412282b911d2 0x13f44f2869b0d32 0x123420e88dd111e) (w 0x295a013c8f7090e 0x16c03a441d8b86 0x125c54a81c480b7 0x28141a2454180fa)) (q (w 0x46c0458487038a 0xc0c1848c1e868b 0x9fc1a78c1e8aa7 0x32422aac3df07ba) (w 0xa0c4c445598426 0x8246fe458b9b52 0xb1c03b808103b2 0xb8c57d87330ce2))) (q (q (w 0xeec1448bad0562 0x10ca2c9c5bd0326 0xeec1058ce3146e 0x164c6fa459f8326) (w 0x167c69488c10b82 0x20f22c9ce890aca 0x1b3459085a58c32 0x81c3998e8f18a6)) (q (w 0x125c3d08be10bae 0x16f43b488c31daa 0x34a42e08aa30562 0x23045d685650b3e) (w 0x3b3c36e45c38326 0x1e6465588b50d6a 0x23cc5f087a1040e 0x170c321811b0eea)))))) (q (q (q (q (q (w 0xac46fb8b7f1546 0x16f44608bad0b82 0x64c2b2859f1a52 0x2f7a2c9c5931d12) (w 0x27ac56445c38c32 0x1dc5518e2d058e 0x2c40ee8c070c2e 0x2d042e180091236)) (q (w 0x14ac5d682b10512 0x23041a586571532 0x159c2cf8d290776 0x81c747820903be) (w 0x3a240c983b90b26 0x64c2c98be10ca6 0x190c74840b19d12 0x389c79a4567983e))) (q (q (w 0x2f7a2c9c7690fa2 0x177e32985c38046 0x1796321869114f1 0x190c6fb8eb71631) (w 0x188c57f811c8bdb 0x194c75a88f70c02 0x36a41828c1f1936 0x17b4253858b0b1e)) (q (w 0x228c26386eb0e1e 0x190c46e888f101a 0x23042e08df70116 0xee40bc8982894f) (w 0xf41a582db0512 0xa340498c3507b6 0x17042538d290ca6 0x37dc04588c11d12)))) (q (q (q (w 0x7142938c1a894f 0x1c3c38289591402 0x190c25388f3190e 0x3052253cdf70116) (w 0x5fc4c1458f86ea 0x10e42ed45ed8f76 0x23da31cc5d70bb7 0x19261c0884b0c32)) (q (w 0x19d608d89631642 0xeea33cc4fb1bd5 0x5fc4c1828914f6 0x3a2408d88c50f76) (w 0xdd43244689992a 0xb5413b87228c93 0x33cc4604699853a 0x29745df469b9d12))) (q (q (w 0x2dac36e86230156 0x26343dd846317aa 0xbdc4798775092e 0x231460f869905f2) (w 0x3a24460829d11a6 0x59a34dc69b179e 0x212c0bc82db06ee 0x6541dd8cf311ee)) (q (w 0x1a6c11d823f16d2 0x7cc74488c1053a 0xddc534416791a6 0x23dc425869b8636) (w 0x8fc5b48195076e 0xb6c34c88d303e6 0x1c8c123829d05aa 0x3a24460816700ee))))) (q (q (q (q (w 0x19446878b6a85ab 0x1dc34c82d5130a 0x230414e88df02ce 0x2f5411941679d12) (w 0xa7434c80a1014e 0x159a16ace891182 0x195234fc8c116ce 0xb5434f86b595ce)) (q (w 0x3a2414e81670fba 0x1ad474441679182 0xba4536824c85ab 0x1b3450c83d314d6) (w 0x14c40ab870f0e12 0x18b449880b10f76 0x20343ba8205092e 0x504126c7dd11ba))) (q (q (w 0x23dc16a82890542 0xcd45b08b6911e6 0x234c46288c11d12 0x1f740b382b11146) (w 0x59c0a088d285ab 0x151c334833e85d3 0x265c22883c3078a 0x9243558931052e)) (q (w 0x1864523884b12b6 0x18543dd88e90a62 0x223c406811b0162 0x228c46988c511ba) (w 0x152219fc1670562 0x28644cb85d70a06 0x19b436486cb0b12 0x125c117837d12c6)))) (q (q (q (w 0xba43ba824d040a 0x223c2d1833f11ee 0xac445188d3118a 0xa8414487dd02ce) (w 0xa6416a8ad904ca 0x8be46f88c11d12 0x23041178b6111e5 0x9365b088c0845f)) (q (w 0x125c3ba861905d1 0x1c2450c8b6b152e 0x59c15888a311a6 0x23cc1178e890fba) (w 0x32aa16ac2d5049a 0x291c2a380df041a 0x1eec5b3853100ea 0x35f404e82e90162))) (q (q (w 0x125c6fb8775153a 0x2314460847f090e 0x1f740b383c911a6 0xb5412688f3045e) (w 0xba60c983ba81bf 0x7f416a80df0a91 0x8bc17487bb0a62 0x234c4628e890fba)) (q (w 0x8be2eb88f281bf 0x6742db8e6b0b7a 0x3a241dd8bd51a0e 0x170411742d59182) (w 0x286416a422f8b7a 0x152403e87090eea 0x68c0df88a3131a 0x59c1588531094e))))))) (q (q (q (q (q (q (w 0x234c06f81f3118a 0x38d457586dc85ab 0xb5423f83bb17aa 0x3a240d18531094e) (w 0x6fc0b382b1118a 0xb5646980df03e6 0x136c23d840d1169 0x7140e1852900ee)) (q (w 0x1cb421c86870dfa 0x140e1098174867f 0xe401788b51956 0x1f423d8775081a) (w 0x9a4164440d80ee 0xaac34683c70d52 0xcf42068983038a 0xcfc36283d506da))) (q (q (w 0x23744068e890752 0x7cc25387bb1146 0x140a134c8d3118a 0x11ec3ba8799005e) (w 0x1f41b681190bca 0x131c1ea81c300ee 0x151c38786cd12b2 0x2f540bc86dd04d2)) (q (w 0x2374447880d0776 0x7cc2538e891146 0x1eec23188d3118a 0x59c158844d08fe) (w 0x9a616a87bb01be 0x195c117c22f1181 0x15243848a19067f 0x59c15888a304d2)))) (q (q (q (w 0x9a646980df03e6 0x5c4024810f0acd 0x5643cc821302ea 0x1dd40e1854b0232) (w 0x25644cb844d06da 0x1ccc3988f330a82 0x16f42e0822f11e6 0x228c4608b670cae)) (q (w 0x37c0f981670562 0x56616a87bb11a6 0x166c0258409086d 0x18441fc8c1f0dba) (w 0x237c088810f0216 0x17340688bb8881b 0x2f2c0dc81bd0dba 0x196a068c213081a))) (q (q (w 0x7140738083010e 0x1b1436386870cfe 0x34474786490cea 0x11346fb877513ca) (w 0xd1424b849108c6 0x19542e285c111e6 0x20344608b670cae 0x228c1e488dd111e)) (q (w 0x37c0f981670562 0x39e23f8e8911a6 0x14bc29681590a7e 0x1eec46988c50a42) (w 0x32ac522415985aa 0x125c013877501a2 0x195c32a85c111e6 0x265c2a4847f16ce))))) (q (q (q (q (w 0x118c36286cb120a 0x35f41e985090a1e 0x1eec0ac84a704d2 0x23042d18e8905aa) (w 0xac445183c9118a 0x234c06f81f302ce 0x98c0658aa082b3 0x11e423a83f901f2)) (q (w 0x16bc068860b0e5a 0x12432b86550b8a 0x9240948799160e 0x307c42588ef11d2) (w 0xf2446f8b690c32 0x56414c82a10562 0x59c46088f31d12 0x34627688d301be))) (q (q (w 0x1b345ed813908c9 0x13d415c871f116a 0x168c06888f7004e 0x1dd423f82b10792) (w 0x121c6fb88c1092e 0x37c0f9816711e6 0x1dc6bc40d191a6 0x151c38784c70cae)) (q (w 0x39c3dd40f983e6 0x3e4290852d0a62 0x12342438df701a2 0x223c40688c111e6) (w 0xac445188c511ba 0x56446980df02ce 0xcfa068c24d08fe 0x59c15888a30e66)))) (q (q (q (w 0x50c0a340e781a2 0x23dc2328dcf09ea 0x182c26b854b183e 0x142c4aa89970c1e) (w 0x19d423c87310f32 0x19542e285af045e 0x22c3ba8df70cae 0x19c4263890300ee)) (q (w 0x23cc06880e70d9a 0xa241508299049a 0x228c06f81f302b2 0x3a241e481670562) (w 0x2374447880d1182 0x13fa068c8d311be 0x1dd40e281c300f2 0x85410b8c951d1e))) (q (q (w 0x14bc29887bb0b3e 0x265c2a4854b0a42 0x223c406822f0e62 0x234c46288df11ba) (w 0x19542aa81df0cae 0x23040688d2916ce 0x3bcc52540799d12 0x1eec64a8e8f0d22)) (q (w 0x1dd410b82110432 0x234c4628079092e 0x15540ef8b6111e6 0x3446948b670caa) (w 0x185c01340799182 0x14c43488547116a 0x8643dd8c951d1e 0x125c3ba82170422)))))) (q (q (q (q (q (w 0x2aac50c87050bae 0x1e4345868d0d0e 0x16f446988c50b46 0x77c5b088f30cae) (w 0x34a45b386550aaa 0x1dd203cc8c101a2 0x14c424b87bb042e 0x23dc2828c3d126e)) (q (w 0xd3c7478c1f139e 0xb6c1ed836d1e72 0x18042aa81df00f2 0x2d8432a8b6711e6) (w 0x231446080d11a52 0x1314425407991a6 0x3a3c3dd802302fe 0x3ce410b8c950562))) (q (q (w 0xf7c6a28cf306da 0x14ac4628e8907b6 0x125c3ba81b100f2 0x234c23f8da911e6) (w 0x2d1c41740d19182 0x37dc0688d291146 0x23cc24b84870eea 0x2304744847f1b52)) (q (w 0x325206fc2db11a6 0x1dd46a28a350d22 0x317447982e5126a 0x23144e7828511ee) (w 0x3ce4747836d01be 0x234c0118b1f0532 0xac44518d2907b6 0x3a2416d88c119e6)))) (q (q (q (w 0x3bcc6a287dc81cf 0x6a417287bb0eea 0xf6c13a8a3711e6 0x307a07cc2db07be) (w 0x3ce474780f901ce 0x8c4258b1f0532 0xac44518d2907b6 0x1524387895919e6)) (q (w 0x230474482db01be 0x1e429588d3118a 0x1c2450c822e81bf 0x273c2a48c3501cf) (w 0x1e429588d301a2 0x152207cc23b01be 0x1e429588d301ce 0x1342f640e781be))) (q (q (w 0x11e403b809d192a 0x39c23f84970eea 0x16bc4798e091bee 0x230474485bd0b82) (w 0x1e429588d3118a 0x51e14482b101be 0x2ddc22b8b1b1305 0x1eec5c9853d02fe)) (q (w 0x230474484a7009a 0x14ac46988c511be 0x134c14482b101be 0x2e0a0acc0790ca6) (w 0x23040588b93150a 0x2c603c88d311be 0x20942d9861514b9 0xa840ac87dd0162))))) (q (q (q (q (w 0x8ec7448c351182 0x1e40a3865309a6 0x33cc07c8d290163 0x176207cc8c11d12) (w 0x119450c862319da 0x234c2a48b3f0e12 0xf2406f80790a56 0x5640a087dc82cf)) (q (w 0x234c0b384970eea 0x23ca0b3c1470562 0x51c64d81670dfe 0xa6407c8ad919e6) (w 0x51e46f88c11d12 0xf6c06880e71b65 0x3e456c81471a52 0x2304744829911be))) (q (q (w 0x3e630c8b6a81a3 0x9c2a341479d12 0x1b143658905132e 0x6bc04c80dc804f) (w 0xeec02486dd033a 0x9c33a879917aa 0x37dc54e81470282 0x307c24b84870eea)) (q (w 0x11fc6d481b111e6 0xac429588d30b46 0x3a24460807919e6 0x9cc1e340dd81a2) (w 0x23cc2eb85d90566 0xfe419e81a31dca 0x134c1e983d50a7a 0x194c3668a1908ae)))) (q (q (q (w 0x39c38787090b6e 0xea446080dd0a92 0x237c46e880d1d12 0x37c03c852b11a6) (w 0x39c01e40dd81a2 0x6520b3ce8901a2 0xc5a0d8c23f0476 0x1854474895b0556)) (q (w 0x193c286857d1262 0xf423287990b7a 0x168c1d483d30cea 0xac406f88df11ba) (w 0x33cc0d8884b066a 0x37dc6be8e8900f2 0xf2406e8167090e 0x6e606888c111a6))) (q (q (w 0x17542c08b1f0c7d 0x183464d8b050b7a 0x1b2c0138a19132e 0x168c0b381b90d92) (w 0x1e429588d31182 0x34406e81b101be 0x237c460872b1d12 0xf6c0118b1e81bb)) (q (w 0xac406880dd1a52 0x234c4608e8919e6 0x32c683847881a3 0x121c3ba8df70422) (w 0x6a4479847f092e 0xf41ee85c101ce 0x234c4608b6b163e 0x34a41dd80d100f2))))))))) (q (q (q (q (q (q (q (w 0x308c41740dd9d12 0x2f5406e8023142a 0x3a2469480d111a6 0x256c30a88e881bb) (w 0x39c3878c350ce2 0xc1c3ba849702ae 0x237c2a98ad911e6 0x34406f80790a56)) (q (w 0x8c42582990512 0x230406e829d0562 0x59e69488d31d12 0x3a3c1bd85051879) (w 0x155447b82190363 0x14ac3298c9b0c02 0x8c425829900f2 0x230406e829d0562))) (q (q (w 0x59c69488d31d12 0x1a240268c948373 0x37dc23c8077013a 0x16bc073847f090e) (w 0x234c2e883130372 0xa6406880df00f2 0x230406e829d0562 0x1360b3823b1d12)) (q (w 0x1f74300820f0361 0x56432988f707ba 0x23cc2e0828d04ea 0x8c4258167009a) (w 0x37414e82990562 0x234c4608e891a52 0x1e62026c0790a56 0x6641c08229188e)))) (q (q (q (w 0x1bec1dc88f7023a 0x1804269834b0c1a 0x2c4329830f15b2 0xf24068807911be) (w 0x230415085c1009a 0x17040ac87dd1d12 0x5842b040dd9182 0x3a2406e8a71007a)) (q (w 0x316a06ec8c10b82 0x141c3ba84ef0872 0x3741828d011dbe 0x14ac46988df1182) (w 0x1341e480d100f2 0x2a142da40dd8562 0x3a2414c8c330b8e 0x3040a341599182))) (q (q (w 0x3740ac83110162 0x51e02680d10792 0x9e36580270cdd 0x4e471a82131329) (w 0xeec50786230282 0x11941c080b10f32 0x51c47b802707aa 0x30418a81590622)) (q (w 0x3a2415880dd11e6 0x14ac46988c10b46 0xf2406880df00f2 0xf42b34027809a) (w 0xa742e082f905e6 0x1b72026ce891182 0x1cbc52e8825036e 0x2c614e85b513ee))))) (q (q (q (q (w 0x28340ca8d930e45 0x121c3ba8df705ee 0x171c073847f092e 0x2f5402688f30162) (w 0x9c161829d175a 0x1e446988c11d12 0x1eba013c11b01a2 0x3b4c0fe807985d2)) (q (w 0x9c32188b90792 0x2c674488c1053a 0x7bc0fc80790fa1 0xf741c68b1e80f3) (w 0xa740ef80b11a52 0x55a058ce891182 0x14ac2de88b91716 0x30943b48a8f007a))) (q (q (w 0x2f5446182db05f6 0x22f41db89fb19e6 0x68c29e40d1853a 0x9cc32983c709a6) (w 0x175c2ec85bd0566 0x3c140ab87091432 0xcf424b83a90a56 0x1841158c4481bb)) (q (w 0x195418c8bdf0d32 0x3ccc1e980dd16ce 0x22ec45e8497167e 0x2c40688d290ff2) (w 0xa745ea83b7175a 0x33cc02688c305b6 0x9c3218e891182 0x9c32188b90172)))) (q (q (q (w 0x5b42688c94809b 0xba410989a7035e 0x3a241d48b930096 0x190c45c852b02f2) (w 0x332c79240d1804e 0x5dc065820d0e46 0x3441fc84cf1682 0x2c45d68c4d0692)) (q (w 0x159c5478f05117a 0x1343b482f705e2 0xedc013864319e6 0x32e74488c1053a) (w 0x27c4130862102a5 0x354022872302e2 0xfe426780cb0192 0x31341a48f0501a2))) (q (q (w 0xbc42b38d03151e 0x2f54026876905ee 0x22f46798bad076e 0x9c32180b1053a) (w 0x31e2026ce891182 0x2445e980b194ba 0x1a6414e82f7013e 0x122c31c846c8123)) (q (w 0x230416d8cf28193 0x2b422340cb9d12 0x30242dd8a670fa2 0x91c41e8a5d0712) (w 0x190c16989f317a6 0x134747829d004e 0x3a2446086990196 0x1b1450080c881a3)))))) (q (q (q (q (q (w 0x20f2064c6c91432 0x7142c7817917f2 0x2940558c950ff6 0x32c1618df71356) (w 0x1da40ff869900ee 0x190c74488c10122 0x1a1c0268e8f004e 0x1dc06586c50192)) (q (w 0x230404887690d32 0x34417c88c31d12 0x231a064c0270c86 0x3241ea838101f2) (w 0x8ec048876903fe 0x230414e80270c86 0x32c0268e8f1d12 0x2974311883c8123))) (q (q (w 0x32543c68c790b1e 0x1fec0538d110156 0x3a3c03b82cf00c2 0x190c67980cb009a) (w 0xa745ea8bad004e 0x1942064ce891182 0x346681825914ba 0x1b143d781f507a9)) (q (w 0xd6c3e889b105d2 0x34441e83750712 0xc6c0648723048e 0x190c45e8091076e) (w 0x3a24460829d004e 0x246065804d1d1e 0x1e84267863f18a5 0x22e45f98b930b3a)))) (q (q (q (w 0x77c46189f104b6 0x1da417a821b0352 0x6a45738c4d05f6 0xbf463b83bb151e) (w 0x2f54612803d0b7a 0xa7467983b7117a 0x18411b819c8193 0x2a3c0d480c905b2)) (q (w 0x2f5417e8c2518ee 0x34a41dd83b719e6 0xa7402680cb0122 0x190c45e88c11d12) (w 0x414706404d804e 0x32631288a68123 0x36c40908123107a 0x39fc19940cb83c2))) (q (q (w 0x3462ef80230b82 0xf7410c80d59172 0x32c74789e707b6 0x13415880270c86) (w 0x2304744828900ee 0x10cc10c8e8e81bb 0x2419389190196 0x2a9c1dd828901ba)) (q (w 0x22f446087af0122 0x13415880270c86 0x32e64a8e8900ee 0x22e409080231079) (w 0x10ca06ec1df1b62 0x3a3c06e83dd068e 0xeec553828916b6 0x9c32188bd1182))))) (q (q (q (q (w 0x376744804d0562 0x37e7448d23163d 0x6a445c85c30ca9 0x4141da80df07ba) (w 0x190c64a80cb01ba 0x1dc02682b1004e 0x6ec46140cb9d12 0x1ca40688327185e)) (q (w 0xb1c3558931132e 0x1da41dd88b90512 0xf740ef8211039a 0x190c45e88c107b6) (w 0x1dc02682b1004e 0x31fc46140dd9d12 0x231c61a8c5d0b7a 0x22e42b3839b050a))) (q (q (w 0xf5c3b48e8f154e 0x2304108820f039a 0x39e74480270c86 0xd1c073843301bd) (w 0x190c45e80cb01ba 0x334c46140cb804e 0x1da455382e50ace 0x190c4608d45039a)) (q (w 0xf7c02682b1004e 0x37674482db07b6 0x159c747838b1e45 0x9c3218e8913ce) (w 0x6a404840e786da 0x32540738aa716ce 0xf6c0ef834701ba 0xc6c06582db07be)))) (q (q (q (w 0x32e74480771182 0x229c06ec621117d 0x231c55b80f98492 0xe2c1cd85ef107a) (w 0x190c45e8ad901ce 0xdb402682b1004e 0x3a2414c89e71d1e 0x290445c411b9182)) (q (w 0x20f446385870bde 0xb2c08d8ccf072a 0x1a2c34689250d52 0x190c0ef83d7038a) (w 0xa2402682b1004e 0x3a3c1b683b902f2 0x3a241db829913ce 0x7b445c411b9182))) (q (q (w 0x46c1ef82db1306 0x13415880270c86 0xee40bc828900ee 0xedc14c89e71d1e) (w 0xc4a09cc8c11d12 0x10cc05c827f04ea 0x1f440e68a3f07be 0x9c32188bd0272)) (q (w 0xedc14c83b9009a 0x325209cc8c11d12 0xb6c0ef81cd1306 0x5e409c83db07ba) (w 0xac41db83b90512 0x32c7448077009a 0x3a2455385668197 0x7ac2c341399182))))))) (q (q (q (q (q (q (w 0x92406e8e268283 0x37641e8e8315b6 0x1341588c951db6 0x190c0658d2900ee) (w 0x2fb445c4147804e 0x59e0ef81d682b3 0x25da0cac6150745 0x188476088b9071e)) (q (w 0x6541cf88c703ae 0x1b2c1248997117e 0x3a240b383d51d06 0x34a4171883d00ee) (w 0x230c0a382b10196 0x4e413f828518ba 0x190c460804d020a 0xd1c1998101004e))) (q (q (w 0x230a09cc31b06da 0xd9409c414798ba 0x171c54385b48273 0x3a2446085670532) (w 0x305c2a088b8832b 0x16f43b4831511f6 0x26423988c300e6 0x29c460485bb0b6a)) (q (w 0x1fec0148a87188a 0xac445e817900c2 0x190c46083bb0472 0x654065804d004e) (w 0x325474483250656 0x230c2c18a28832b 0x231c61a85bd0b82 0xa243118619117e)))) (q (q (q (w 0x230a0d7c32500ee 0x231c45388bf0cf2 0x1864312862314e2 0x6bc0ca41b1950e) (w 0x13415880cb1a52 0x3a2446080270c86 0x3a244f883ba832b 0x31120dcc0270c86)) (q (w 0x6540dc80070152 0x22f44608e89035e 0x13415880270c86 0x229a0cac0cb1a52) (w 0x3a3c1c18a8b024e 0x1e40b688c3177e 0x7442e080a90052 0x1844f881cd147e))) (q (q (w 0xccc1dd8349007a 0x13415888c11d12 0x4e418d80cb1a52 0x9c3218195107a) (w 0x27fa03cce8917aa 0xb8c06e898b06ae 0x2f5474440dd907a 0x5b42c78e8e835f)) (q (w 0xc40148ed305c6 0x17043fd88b91186 0xf403080910352 0xccc1dd8349151e) (w 0x3a2403c8c95035e 0x1dc02682b11182 0x20f409c80cb1a52 0x1e60138643032a))))) (q (q (q (q (w 0x77c0f5816d1d1d 0x5061ba81408123 0x5b40b884351559 0x5cc0638170835f) (w 0x175c22982b4818f 0x1b1439480bd1b8e 0x122c35589310cfa 0x37dc0b38a4d058e)) (q (w 0xc446187691506 0x8a45be80950152 0x1fe445d85a317be 0x34a403b804d0562) (w 0x190c0ca883d0196 0x23041508289004e 0x2f67448079076a 0x1da430a8a2d0085))) (q (q (w 0xdbc76088c71172 0x2c844b18e8f06ee 0xb8c16389310d8a 0xac43fc88851176) (w 0x65441e8d2900ee 0x2f408081670512 0x32c7448079076a 0x10e0138643009a)) (q (w 0x2df461a82430479 0x230c2e081610b16 0x2f419380110086 0xa640138643117a) (w 0x10e74480791182 0x260c38781a50a8d 0x230c17180dd098e 0x1ebc066858b1172)))) (q (q (q (w 0x13b40488e3702da 0x4448c80c70092 0x24193810101fa 0x1fe444288bb117a) (w 0xa2409c804d0562 0x230474480790532 0x10c64a81411d1e 0x9c3218195107a)) (q (w 0x1dc0658d290636 0x144472f8962817b 0x36c44988e270d8a 0x2440b982e3058e) (w 0x2df401880291186 0xccc5ef82290692 0x32540a08e8f017a 0x1e414482a10086))) (q (q (w 0xc6c09c8195107a 0x9c32188c11d12 0x34a403b804d0562 0x190c76d40438196) (w 0x260a03cc0cb004e 0xee41db81790512 0x10c03b8e89017b 0x32c69482e3192a)) (q (w 0x31e03c804d0562 0x2ca066c0650c99 0x2f2059c6fb0936 0x134c0598da905b6) (w 0x22f4744865716fa 0x10c03b804d0562 0x31c46185c1192a 0x1e446080270c86)))))) (q (q (q (q (q (w 0x1e7c2898bf280f3 0xddc0b68175118e 0x25a43fd802906da 0x190c0658d291806) (w 0x23040218519004e 0x3a2403c8193039a 0x106c1a1801a8167 0x11bc05f85490a96)) (q (w 0x280433d89970592 0x1b1436486cb1262 0xdac41e401b8912 0xf541b680b3017f) (w 0x221445d88b90036 0x2a46fb803302aa 0xb841dc81930f5e 0x25a43fd80950ed2))) (q (q (w 0xac446085191806 0x34a40218077009a 0x190c74480790196 0x64c3d740b3804e) (w 0x1da4059816703f2 0x300c4b487fb012a 0x32c69480270c86 0x230403c80430a32)) (q (w 0xdd405f40b39d12 0x24c436283d506da 0xa2401982e1058e 0xedc4f88a3f03a2) (w 0x3a3c0ac80770772 0x34a402180790166 0x9c3218e890196 0x230a019c04d0562)))) (q (q (q (w 0x10e23f84970b16 0x30aa03ccc0303b9 0x16f43d040b38542 0x2a1c53885b51186) (w 0x34a417088b903be 0xac460181db041e 0x2cc3fd8c470ed2 0x1340198c3b1182)) (q (w 0x2fe74480270c86 0x186446384f50191 0x9c32188b9017e 0x14ac2de8b8c817f) (w 0x230c24b8a8f007a 0x2fc1998bdf16fa 0xb8445c81df076e 0x300c0ed820f1a52))) (q (q (w 0x1fec62387690562 0xcc61d88c10166 0x9c321804d1d12 0x13ac27a88a6817f) (w 0x183401784bb118e 0x13b41a981730c1e 0x1e7c0898bf2805f 0x1952017c8b9005e)) (q (w 0x11c0b9879f00ba 0x9c321802f0ace 0x36d4461402f89da 0x2c1c0498a270b82) (w 0x9c32188bd06da 0xa6402682b105c2 0x2892023c8c11d12 0x152c75688bf08fe))))) (q (q (q (w 0x24c44cb82c712b6 0x3852063c6c50d96 0x265c2a3854b0926 0x185445f83170d56) (w 0xdbc1e288c70cd2 0xf541e98a6b1b8e 0x221445d85a3018e 0x3263b482e10ff2)) (q (w 0xea40648047005d 0x22e40ef81930f5e 0x300c0ed820f1a52 0x1fec62387690562) (w 0xed414c82891876 0x23040598079017e 0x190c02680331d12 0xe1c7484047804e))) (q (q (w 0x28cc6fb40c98722 0x1ba44cb8c7b0a96 0x22fc01782c50d56 0x188c123825504be) (w 0x189445380c906d6 0xa641da8047107a 0x34a417080bf0512 0x1da40ef820f1172)) (w 0x300c0c98c4703b6 0x190c61d80790ff6 0xcc02682b1004e 0xbe74488c10166)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,239478555724302879372056982676053456799775627191435274),(12,14362787926),(13,3579405733429425312275255603168833065829146638),(15,1271282688770091462077457424766480533688680471),(17,106115153797167),(18,8377647825138995449960361045000223),(19,1982578),(23,16241647769),(25,1982607),(30,129754922918058),(31,693282995252667918627511648273),(32,9740205157030922625030),(33,8670730876312869281809),(38,1982639),(43,240186966941167111731060932625),(45,918828892453724301),(46,995394484165582994),(53,100067303481398),(56,247606446115881704746322771996),(72,599218595136516155622081962015),(73,136355684122809),(88,73148683092340885102649482),(89,129205166923915),(90,121510397894811),(94,56523849324072777302663182),(96,1080969475833340078),(97,564554158785316605546107904137),(99,3579465630604046765437759105263534749780361248),(100,833266547921461338),(102,14027415695),(103,70125667467947568205463687),(104,40213913716649524423405440646519726127),(105,66498631615052520713519249),(106,40213913716649524423405440646519668783),(108,2271889873848535090615370587144226),(111,16241860778),(115,4908821024858329159071106488066062),(118,842260552030011537),(119,96722736381154319414001696),(120,562165413741641321675455296180960576946210),(121,106115422871725),(122,10551893420373096783894),(124,405371249154711591),(131,70730646945142892467445960),(138,279798327561762288056119066655),(139,8486322025807343861928),(141,73147133363161315359842318),(142,596758433233301089616807788576),(143,16644579511),(146,64684431147822691342467158),(148,34154552728566677006180377),(159,16644522104),(163,1058473467592966234),(164,824252750724522122),(165,55012028466727876987764790),(168,963870386017198219),(171,12987016787981905428497),(172,105563317551137),(175,547232367410423296172934414472),(176,133057082056873),(177,1072112596985051201050039861270),(178,1121528812863488078),(180,12987016787981637378080),(181,66496823744058005826723980),(189,1089973926376087722),(190,85765866643483),(192,711654509138894875),(196,2312420019852856447709170228224006),(197,6863008500583537827867),(198,9187320823554715820205),(215,564567458592767445992035500180),(216,581887133092674443252324368409),(219,1040445325121503367),(221,111234162421333863025606673),(231,1053969871657287846),(241,10551947454772330766350),(242,105563720744993),(270,15839436981),(273,282270278373146871828672757766),(275,8412526042313250930856),(276,94018043199622),(278,124804368777350),(280,14905419600110310195234),(281,92918531571846),(282,95117554827398),(286,1062978719844016334),(290,194621209395299),(293,10847144907794660253702),(295,9150427321111833264248),(302,1035927981531660455),(304,1035927981128999046),(305,1035927981531652230),(309,932325396946477086),(311,16309313723),(312,936862535235395729),(314,8892172918375295860908),(318,8597218666330316988586),(325,2170465435547780508135207559380998),(326,16712081601),(327,6862832853051513225232),(328,10994736881380184383498),(331,19647258394225192691089440),(337,6862972516324592582815),(338,1053937981860438154),(343,1085496716370075823),(344,1425454),(351,130302598029450),(358,616566985757439348351465562283),(371,5903674260600472551478),(372,102815747006621),(394,1080969475564880016),(401,11289920815357093109778),(408,7121280982050149761170),(409,1089971177462849682),(416,19647258430245742634549270),(433,1116998273120755879),(435,827001978482396661619754393617),(436,1117019163707097185),(449,1859799),(452,2398324453952576544793),(464,9039881982802352586920),(467,1116994424628682904),(479,931005871429744064899861381174),(483,247606446115881701997610811420),(487,11806425149670160793647),(496,869290946692645017),(501,1080925487582421023),(502,2434136767347830231678982132613144),(506,9150670557278187004060),(507,129207784399021),(512,1094477524124123270),(513,12027736546106405347334),(514,62568515887658852229988495),(515,1053956125546889354),(519,864778000343449633),(523,26297162157915291007500302),(526,616566986015747811328042590413),(528,716156463526002742),(529,1020135437826175646525613670425),(531,9150612000586352615581),(534,123323051700608133906350132),(535,846815671117875965491073966150),(537,1026926829993549984),(542,9150449853946866901047),(544,12175328519691929477130),(546,8671005660219421368459),(549,13245271208861257801798),(552,15200626076826045120544),(559,7084369427269700280343),(560,435806883542358030672054009992),(563,35365286459710967164330002),(576,864774695634083871),(578,1581239),(583,122407908650548009959440401),(586,12987016787981636984849),(588,2028478670243140771177216585777168),(589,1085492868750647503),(590,1117025214175510701),(592,8892195431967533416464),(599,153824246800682805358604214570015801966618),(600,11142342363015744405542),(603,827043686533867342118183862342),(611,71946493676246668789299004826024402958),(613,9150269686871960772624),(628,896316391606640786),(631,75264524660125464578752590),(633,968387730009694353),(643,129206173704365),(646,1121521666105114777),(647,29319845722916825407553568),(650,65287897906425678936473735),(654,9150675063626861543596),(679,16242262243),(683,130307833077937),(684,65289410557456870878118033),(686,32947139713123221101887532),(688,124806650757288),(689,16175112400),(691,133052987965608),(696,31435871654537908059422734),(699,8597119600884155211944),(706,62871558931738411075223692),(707,16926990841650492131713038),(709,132506923434153),(710,1121528814205984944),(713,4340886313113640291566213705056288),(714,12618090908207934758934),(715,9150512907648506642489),(718,1080992019110232232),(719,1026926830463213725),(720,1117024664621359272),(722,16710844470),(723,1085462078800461854),(724,14362001441),(735,34155991763778153507848224),(743,1080994218401956012),(749,1058448728514207819),(752,129756198166666),(769,1675403390463148084),(789,1020120928945452853645913292880),(790,1020099166546597742856454406176),(791,7626485626920758319577906935300162),(795,1085497266461343889),(800,932333094467510411),(808,129207784300717),(813,14351864145614343323654),(814,8486466158039661658246),(815,14499438098204019736582),(816,14315123789751604543522),(817,2312442300355490579888528234397714),(818,122406174417886809864421391),(819,15089733908562725388294),(820,15089887040847405711394),(821,1508763056686546982),(822,34155991687204313848217632),(824,3547439),(828,299615645461887267888804659225),(832,3514649),(833,3547417),(834,1292558934397468686),(835,3383583),(839,3514655),(840,3579078225696647274521),(841,14499591230488700059682),(842,14794739135668052885538),(843,269902968788123804504984715298),(844,1058448728514699406),(845,54103894832584708849975328),(846,720663362091032723),(849,3186987),(850,2629935),(852,3481903),(854,34155991687194967395319822),(855,3186995),(857,215418191336774992334095114254),(859,2892087),(860,16624574910307145563291670),(863,3547447),(864,1085496716705530001),(865,80273610948675),(870,3547457),(871,3318087),(873,14942313105852063088706),(874,465523393786755840861655188370248951742470),(875,711649014735487006),(877,1035908187906162790),(881,1121528814205984976),(883,3481935),(884,3514703),(887,102816082534539),(888,11437373169657520209951),(889,3449175),(891,3514711),(893,1085492868750647441),(897,1080944184179867760),(901,1062978719843991756),(902,702641815480746012),(904,1116972981198831736),(905,16309387445),(907,132506923507913),(908,1445708812874612768),(909,31435871654542306642878486),(912,968361891486376071),(913,1058448728514674830),(914,1396214294534086678),(915,1053922586415644778),(922,123616354638624696635285538),(923,1819518578539003956),(925,122408203798455938494070850),(927,12618036865563303231567),(928,109412615340170),(932,1026919683100868776),(933,132505983885488),(934,7896026202252887867535),(935,2941271),(936,36573843362462369485094944),(941,72846340947973834312122568),(946,927847086018904097),(950,810742502202146832),(952,15704653840),(958,864793393640513569),(974,16926990787607296603275286),(975,134700644655253),(976,34156139337730741036646417),(979,864776900026572833),(992,1117024663345430617),(993,1121528809910419486),(998,4340945741489597362302450498011150),(1004,1053947876525031457),(1008,34155991763780352531103776),(1009,102816283877533),(1011,450658537199416747288189943862),(1012,837749804301860922),(1014,864771402066083904),(1015,1445717610041311280),(1017,927821796849270862),(1021,80273610948698),(1023,80273610948704),(1025,4464634531228745654297),(1027,106689880549023540245159958),(1029,86441553801710807428620317),(1033,24181431311140196295327758),(1035,34155991763778151360233489),(1038,932333094467453073),(1040,15704965174),(1042,121509860958346),(1044,6715331001493094449206),(1045,819690869933482013),(1046,1116992773347090489),(1066,963872582959571002),(1070,837768498281513018),(1072,1917114),(1082,1031429878388105249),(1084,8633941003392942563361),(1101,927840490828922958),(1103,15705161806),(1120,1982698),(1132,963870386419859479),(1142,16108044400),(1148,8633918497494803005611),(1150,12322934001327489499206),(1153,11142342353119804121105),(1154,3383655),(1155,2629919),(1157,132504104575136),(1158,1364647868610920486),(1159,1117019159009239136),(1160,1117019161626460249),(1161,69518842983037269615321177),(1162,3088695),(1163,871584749913088801011032358944),(1164,6420237140058287759494),(1165,12550594707),(1166,1058459725644046478),(1167,1950094376537817120),(1169,12550815771),(1170,3449209),(1171,299615645461891771489036132384),(1172,1445722008624889912),(1174,16712098028),(1175,837722313356206107),(1176,3383599),(1177,1697910392007360544),(1178,299615645461932312132019552281),(1179,36574286124865180886564896),(1181,13872496542763753201752),(1182,29319698112917294823981078),(1183,279803768576604364068803043350),(1184,10588822942266880737311),(1186,7969714103204348854407),(1187,36573843430029008950460454),(1188,8855473062466563088465),(1189,8855148803293056737310),(1190,3427974836415235819003942357270562),(1191,3481959),(1192,8412692695292820635790),(1193,3023207),(1194,1026937277300465809),(1195,36574286124867380446887992),(1196,3547423),(1197,11142297321521979711530),(1198,11142675620042320863246),(1199,71635164107590728847581198),(1200,1085496712611577990),(1201,11806425149669892284448),(1202,1080949679992873053),(1203,14206428078128464511811598),(1206,8670739917045080899614),(1207,932333094467477639),(1208,1040432130981970062),(1210,105563720646689),(1211,106393368057717874364260432),(1212,1094477525801844870),(1213,932354531118497878),(1214,11437526296992653131814),(1215,132504104665257),(1216,5030631862444457987391903245279264),(1217,14508844018487257410519054),(1218,8412526041763293757582),(1219,16375980203),(1220,132506923630800),(1221,19647258394216945615552526),(1223,932341340871843994),(1225,869296444452053046),(1227,3514721),(1228,2892097),(1230,1085473625417785504),(1231,255041945181199821217651351566),(1232,3449143),(1234,240188176272891670371462545434),(1236,120959232483488),(1238,1445681871819423758),(1239,229),(1240,3383607),(1241,36574286084320138514333728),(1242,240186664156269352916145717279),(1243,19647073926779507122053142),(1244,1544765462205054998),(1245,195611453197918226425913270294),(1246,1292580927314640918),(1247,26599578080272879938953242),(1248,3383639),(1249,3088727),(1250,2547999),(1251,151046518514938761147261861910),(1252,1292563332980850710),(1253,7896026205551691227270),(1254,819735405792378934),(1256,106114617548960),(1258,1117010367546597430),(1259,2892119),(1260,1116998272918749241),(1261,932341339932188702),(1262,932347937941610635),(1263,932341891634380959),(1264,869297544769192109),(1266,14315123807345938333762),(1267,869297544836251801),(1268,842261101920067731),(1270,1589797059895279630),(1271,7084265876919165763648),(1272,842260551895662682),(1275,1062978718233223343),(1278,1094504467595583658),(1280,3383631),(1281,29319698112943136233275424),(1283,26599578080260235488075790),(1284,13208413754460270542886),(1285,19647110820264355939139598),(1287,121508115734677),(1288,14508844000472858901004302),(1289,927847086958428193),(1291,8855414550312466382990),(1292,3481969),(1293,75264635327079107953885337),(1295,131955691233424),(1297,1103483625746464920),(1299,11806208971939372072977),(1301,7084382987553988771984),(1302,1035877396009836583),(1303,1035927975893524519),(1304,12549775403),(1307,102816753819802),(1308,31131869222130632009891854),(1309,9150454355355659141272),(1312,13872496542762679066649),(1319,936862532081139847),(1320,36573843362457421347078166),(1321,72846451628415734097707150),(1322,16175161437),(1324,13872496542762075086873),(1325,108202661326189092844003375),(1326,16242229475),(1327,932333094467453063),(1328,958573),(1329,129207784136843),(1333,96718529974000387191210001),(1334,111225640025575111036100625),(1336,132506923581610),(1337,15839363228),(1338,1058448728581857422),(1339,299615645646426766220542205984),(1342,134156593750236),(1343,1616822506151526422),(1344,7084261359569871495198),(1345,1080969473349263407),(1346,2040035),(1348,1117027414004408500),(1349,279794095952431733781381193750),(1350,19647258430258388293386262),(1351,14765433011),(1352,96218677321870),(1353,1085481323139809415),(1354,1292595222710714416),(1357,1855617744771940408),(1362,217903743965704388027491803161),(1365,3449191),(1367,936862535503962271),(1368,8855301946026721869968),(1369,74962293209726508034818248),(1370,1026942225639661710),(1371,13872496542762007986201),(1373,8634008580482332352650),(1375,87421711687819),(1376,1094477526070542490),(1378,12987016787981636993041),(1379,13614206086488030568480),(1380,12986944727638752886809),(1381,6715398548333900587023),(1383,16107651184),(1384,26599578134303431016529942),(1386,29319808829440772280672285),(1387,29319845722898681519357974),(1388,1026919682631098536),(1389,16926990841650492131688462),(1390,1085497268072095913),(1391,93469629595694),(1392,29319698144468883111936022),(1394,106115221397657),(1395,134702725243050),(1398,968361341327909006),(1399,12987052816778589241376),(1400,10551893412126692425745),(1402,113808983597127),(1404,26296202859679909463449626),(1406,94018647244934),(1408,29319845722928921377816598),(1409,1094503917571096746),(1413,8670996659617572446408),(1414,819684821210210321),(1415,10551929453568162258970),(1416,289712427268365160154757873716),(1417,13208413754460270772294),(1418,36574286156395326617550880),(1419,1085492868750573725),(1422,100949475365906288218857546),(1423,1089973926577488042),(1424,96718234826095207838384153),(1425,596758433233301074223644999712),(1426,102265051635847),(1427,34155069322960886986653713),(1429,74962403921718345767469234),(1430,12952477745),(1431,12618009843415447429145),(1432,792729753094414482),(1433,1085496717980844236),(1434,1855604000876593208),(1435,1544855626588028984),(1436,87971601694743),(1437,10552235715936553009183),(1438,1062978719844114637),(1440,125359158263965),(1441,1116998272919207993),(1444,1058448727910498350),(1445,132504104468625),(1446,1002758937318736161087940681743),(1448,132506990485680),(1449,819754099772031030),(1450,299610809352780439751368302624),(1452,7627032798534148582955071864234054),(1453,869297543963713689),(1454,1121523865061335224),(1456,16175161564),(1457,1085473625417654417),(1458,125359158403281),(1459,15772385453),(1460,16711909557),(1461,1089973926376145066),(1462,1612416766616059942),(1463,132506922590289),(1464,4888625281937021904537754388250764),(1465,1998957),(1466,10551785325185745502233),(1467,129757674610888),(1468,53199119357155448965939336),(1469,16376537261),(1470,16376537323),(1472,932333094467485841),(1473,71335294353922738880110792),(1476,569517707961641409315949715604),(1480,1117025214511390934),(1481,14832705692),(1482,2398328957001978265617),(1483,13577348635934461657136),(1484,10551929453568162258958),(1485,819741997224173593),(1486,106115221397649),(1487,1053939631262097546),(1488,1058460275534192779),(1490,1589806406348177440),(1491,86441553801713007995387935),(1492,102816418201768),(1493,792729753027223687),(1494,129205167055002),(1496,8486322025257252274310),(1498,936862535235526815),(1501,133603213615274),(1503,1058470171071824010),(1504,106114214731921),(1505,106115020095641),(1506,106114483224721),(1507,12483739702),(1508,133603213394067),(1510,932341891634348177),(1512,869295894964723857),(1513,1040428282691272873),(1514,12550750355),(1515,86871888756769),(1516,702614320642777113),(1519,1103514961828012178),(1521,1950085030084952078),(1524,788210208669253766),(1525,968361341193633882),(1527,7711671320714378879023),(1528,968376734960574611),(1529,16376299676),(1530,11031603344631304355874),(1531,8855432564711244300430),(1533,132504104665261),(1534,1445686270402904102),(1535,1035927976296177703),(1536,5030634340139770394386162236645518),(1537,716156463526002778),(1538,1040445877024710791),(1541,927828394320977935),(1542,12322888959833724805134),(1543,13577312602188029493265),(1544,12617969311018801094687),(1545,106115020071065),(1547,62871226962395530910769183),(1548,26296202859679909463449614),(1549,12322934001327489499150),(1550,279805884750272098667825020966),(1552,8412584591307564245127),(1554,68915892971992665942253714),(1555,58337386136415646721384502),(1556,788217906391621767),(1558,102816149790890),(1559,8892357570357997478059),(1560,810742502202261534),(1561,136355684114605),(1562,136355684122804),(1563,864790096045736000),(1564,7084337941660231131200),(1566,36574286124867380446691360),(1567,69520872336584250657857686),(1568,7084391984856363483200),(1569,8486466157489234174016),(1571,87421443252359),(1572,121510397894802),(1574,102816753819818),(1575,1080977169931051089),(1576,716157561896435770),(1577,1116976276981891161),(1579,36574175471427282584936465),(1580,102265051127866),(1581,29319845682389375690997777),(1582,132506923630768),(1583,968361891486474387),(1584,58034896418080613427060769),(1585,788217356300238983),(1586,118210386403480),(1591,102815075917963),(1592,7600878270131204579382),(1593,134156526633132),(1594,9003092074696912765099),(1595,8855306452925152616608),(1596,8670987641421523443850),(1600,6457072074813548388382),(1601,96768768532615),(1602,7416487435122425118868),(1603,12987016787981905813536),(1604,13577348635934797389872),(1605,111225640025577860217970735),(1606,8892141388778314014750),(1607,134705611301043),(1609,279803768576604373966018437152),(1610,16241639454),(1611,15704768542),(1612,12483543070),(1613,16712040629),(1615,8486466158036507517062),(1616,9150404799260976144438),(1617,136349643120727),(1618,136353804386393),(1619,7896134288640320413774),(1620,1914087023150120998),(1622,8892199937224012447774),(1623,127004197142558),(1624,1053956125748215946),(1625,98967590600800),(1628,8892199938323725557814),(1630,8855364996965891448886),(1631,918845935957803149),(1633,7121262966551994310710),(1634,65288783476248604570755208),(1635,7600878300365559554063),(1638,9150454355355390812312),(1640,108202698242195238399959087),(1642,114912791191690),(1643,579425459516324627911827079302),(1646,7084252339176946802713),(1647,720663362090942603),(1648,8892389113697733558444),(1649,106115221414045),(1650,1085481323139948679),(1651,927820695659610193),(1652,1117010367815032890),(1656,1116991675178483832),(1657,129205167063215),(1658,711654513434615946),(1659,1067478468093370536),(1660,1053945129088696492),(1661,702640713217318928),(1662,1062971021718888604),(1663,16175038637),(1665,8412557571359201657000),(1667,914333540103209116),(1668,9150548930945954291766),(1669,1400667318371532822),(1670,1085463728873529489),(1672,8670811983992216232071),(1673,68915893003520062491336849),(1675,8486430102296889712670),(1676,58035339139943329654644769),(1678,15680196381248863199246),(1679,8855148803289835233310),(1682,4464580488031405129753),(1683,102816082665619),(1684,16241918016),(1685,8486430115490425069607),(1686,1616818657659502606),(1688,86871620321313),(1689,9150422813660022513722),(1690,188030850195478),(1692,9150620988537844391975),(1693,1094476967924981783),(1695,12322780866295170981919),(1696,100949106358957323512569887),(1697,11437373169657520111647),(1698,106114684543121),(1699,11806425149670160719904),(1700,11437247068317056942099),(1701,23878056036510077672480790),(1702,786491),(1703,8634040080387332194393),(1705,8855301948225745174700),(1706,106114617442449),(1707,14362820694),(1708,1860004240370647062),(1709,792729753027199111),(1710,10551749296938616569873),(1711,10551893412126692392977),(1713,102815075917981),(1715,747805852612901954708832616486),(1717,123617129618052973334986786),(1718,932347937874485393),(1720,8486367051903113371681),(1722,788217906391629969),(1727,1085496716705767594),(1729,8855473062466562695215),(1730,96768768655375),(1731,10588940058399664103456),(1733,11437733493362508881970),(1738,106115153739823),(1739,13577312604388260708369),(1741,16712098012),(1742,14765465781),(1743,299615645461932311582263738393),(1744,117581244339748101828427814),(1746,16309256405),(1748,132506923434160),(1749,8892357580805170086086),(1750,586820152796741659992583954464),(1751,9003105606939358675099),(1752,14508844018487257410486286),(1753,15839207605),(1755,105563317993505),(1756,134156593750109),(1757,113652751966364216383176756),(1758,65288746582760457151651976),(1759,932341891634348167),(1760,14508844000472858901004305),(1761,1116958684795871261),(1762,96768164479022),(1763,11806208971389213605905),(1765,215418191336774992334095114257),(1766,932341341543014539),(1768,932341341542989959),(1770,1116946039942357079),(1774,68915671611059932532818076),(1778,136126905203972540194504757103782497804303),(1780,67132504457827065467285634022837059613),(1781,299615645461891771488432029721),(1782,4888645084745856537483413293563936),(1783,15704752156),(1784,74054860457265503704383520),(1785,1917024),(1787,16242032718),(1788,15705047104),(1789,132506923171921),(1791,9150404794861318774800),(1792,792356585258722879859044245536),(1793,34155733428283682287116320),(1797,864778000075071521),(1801,1072180898969682281343115059214),(1803,1916995),(1805,128655344189494),(1806,1523808),(1807,12483428368),(1808,4316911943906366947368),(1809,12886425664),(1811,963870381855465495),(1812,8929282580404407533741),(1816,102264380407942),(1817,8117346603139205382289),(1818,86871888846983),(1819,55616380669045303061651592),(1820,842257802512646278),(1821,106114617417873),(1824,1026941673333424296),(1825,8117382631936224346265),(1826,58035339135439730027274273),(1827,1085496718115086536),(1828,842259452384034912),(1829,136355683663981),(1831,702640713217089569),(1832,864776896872423488),(1833,93698650647388621143105574),(1834,113643491624268673533354039),(1835,8154420235271450837128),(1836,13208332681419566997542),(1837,132506923598000),(1841,74960116241692341310070841),(1844,11437823592292419944470),(1846,7637740263871517638790),(1847,299615645646426766219938103321),(1848,1026919682966642856),(1849,6862891410292029530143),(1851,106114684543129),(1852,134156526633141),(1853,16644915320),(1854,15705358438),(1855,1080963428250927248),(1856,7084387477404552478753),(1857,34154552733070276633559054),(1859,12483493912),(1860,1982650),(1861,711652310518341665),(1863,16241590296),(1864,98967590600794),(1865,15436562534),(1866,15704719384),(1867,711654513232846881),(1869,8855473044873370263623),(1870,9150512885652569923662),(1871,106394327265865868990152736),(1873,106114483200145),(1874,102266662387880),(1876,106114483216529),(1878,927820694115704847),(1879,91282754745880577390796838),(1880,8855139800492855271457),(1882,1117025214511497416),(1884,13825949774),(1885,968370137823649937),(1886,64684246680382504472526987),(1887,8855504605810728960144),(1888,842260551761551505),(1889,34155991763778151293124625),(1890,788217356233130129),(1891,8855279415932480438384),(1892,69520134529876093897367686),(1893,8670987630975021990044),(1894,1121499123767738538),(1897,864777996384026657),(1899,711654509071835169),(1901,105563720204321),(1902,1085466478122246234),(1903,1085496717645291693),(1904,279803768724178321057532600345),(1905,1080977166776877137),(1906,132506923376816),(1907,8855364983771751915550),(1909,864776896872398881),(1910,96723215973969593341706272),(1911,8892199926227621052449),(1912,134155251425436),(1914,8486322008206566809616),(1915,8966144543353965183130),(1916,1094477525533565062),(1919,614076596982460083579682824349),(1920,842269349062525062),(1921,96720965439677298989531168),(1922,1058467422225785007),(1923,8855473083357954695207),(1925,128658296324187),(1927,594269252609454745176567570470),(1928,255039526444008785631066185753),(1929,1116979577060073505),(1930,819741997962543137),(1931,5030413952051843145608768050888736),(1932,12618036865013211848726),(1933,4665484102188652763256395961466894),(1934,3691789782859409328379071029248014),(1936,75264044855604722401665196),(1939,10551749296938616537105),(1942,12322785372643577421855),(1945,34155733432787281914495008),(1946,14508844018487257410486289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc591849f19a9 0x37ac46185c11d6a 0x34a40fa838109f6 0x47c3d788a7118e) (w 0x340c3f186250c32 0xbc747804d0562 0x2cc31188bf14ba 0x22f474488c10532)) (q (w 0x27c2023c0270c86 0x1e61dc836b04aa 0x11c03c83b503b9 0xcc01386430292) (w 0x11e74488c10166 0x16f40ef8e6f1a51 0x76c08f88c71186 0x22fc30c8a710b6a))) (q (q (w 0x134158862314ba 0x5340178e8f0066 0x190c0238bd50ff6 0x3a2446080b3004e) (w 0xdd45fe8b20808f 0xc4a03cc3c902b2 0x2fe1ed83dd0422 0x2a2c03c812701f1)) (q (w 0x230c05f8d2902b2 0x2f7c11d823f16fa 0xedc5ea8b6b0636 0x3a2402682b11182) (w 0x11c41e802f1d1e 0xee203cc0270c86 0x37c45be40cb81a2 0x392c3d040dd96c2)))) (q (q (q (w 0x1da406e88c31cfe 0xf6c10888b905b6 0xdec0ef804d1182 0x20f40178e8f118e) (w 0x3760138643008e 0x3e62f785f31005 0x26c4080ca9b16f9 0x3e4545835d1186)) (q (w 0x49c27d80dd1a52 0x231c310837b114e 0x23040ed861503be 0x3a3c019804d0562) (w 0x190c023883d005e 0x1a9425840dd804e 0x33945c141139642 0x2df42d984d3104a))) (q (q (w 0x47e05985c10cae 0x110c0ee819314e5 0x178474480331182 0x16cc74488c10166) (w 0x7dc45c41399182 0x77c0e981930f5e 0x24c43948d968283 0xb6c18382c50ed2)) (q (w 0x34a41ed80bf1172 0x4e42de81410226 0x22fc124811f1186 0xac445e80dd14ba) (w 0xbc7478033009a 0xa641448047107a 0x9c32187fb00f2 0x37674488c10166))))) (q (q (q (q (w 0x1b142f989c1165d 0x32a089cb211516 0x2fc1ee83070396 0x230c0898d2907b6) (w 0xbc747804d0562 0x1e414c8047107a 0x3745f588a70232 0x190c74488c10166)) (q (w 0x2ddc4c44079804e 0x29743f18b930aea 0x195c5be811f17be 0x22f445c80790b82) (w 0x9c32187fb008e 0x11e74488c10166 0xbc013864302b1 0x2fe0ef83dd00f3))) (q (q (w 0x32e0cc891b03b9 0x3a2401980bf008e 0x49c2d288c6808f 0x229c27b84e3124e) (w 0x301463283fb117e 0x3ccc6fb847f08f6 0x1fec0178e8f1c06 0x230405980330196)) (q (w 0x1b144e082e31d12 0xdb4694807912c6 0x190c02682b1008e 0x9c32188c3004e) (w 0x11a466a850680f3 0x594371858d1d22 0x24c31e8a5d02c2 0x17045be811f1b66)))) (q (q (q (w 0x22e205fc0b3117a 0x32c3fd80bf00f2 0x2cc01980270c86 0x1e60238e891182) (w 0x13a432985af08f9 0x2fe0ed8a231236 0x194c32a85af17ed 0x10c49b40cb96fa)) (q (w 0x18ec1d288c718a6 0x1da40658601069e 0x7dc58f80bf0422 0x23046fb88b90046) (w 0x3a3c019804d0562 0x1ebc023836d005e 0x3a2445e80790b3e 0x231a011c0270c86))) (q (q (w 0xd3c2b3839b1e2e 0x11c1b6802f0c02 0x8443b4848903be 0x9c32180791172) (w 0x2b1c2eb402f8046 0x230c2de852b05ca 0xbc5be86530caa 0x84445c87690912)) (q (w 0x9c32188c103be 0x8c03c804d0562 0x36c5c984a8805f 0xac2e282bf0caa) (w 0x9d46d9834f1cfe 0x7641ef843313e2 0x13414c802f03b6 0x11c46080b30066)))))) (q (q (q (q (q (w 0x190c45e80790b3e 0x8c2348e89004e 0x8c06f80468047 0x7b46298ad68047) (w 0x5e429588b90057 0xd3c51b83950caa 0xe2c1c28e90805f 0x11e2c1871a8087)) (q (w 0x13ec07c89b9085d 0x11c45f897b0c42 0x134158847d07f6 0x325441e81210066) (w 0x190c46188c70046 0xc6c0734047804e 0x11c6fb808b0236 0x77c62e80930b5e))) (q (q (w 0x10cc142839b04fe 0x13415888bd0ace 0x3a3c1b68023192a 0x3a2414c804313ce) (w 0xbc01386431182 0x3a3c021883d0242 0x3254013864313ce 0x230474482990046)) (q (w 0x195c10e853c805f 0x3a4423c891d0b5e 0x2e7418380d71bee 0x3cd46d887690116) (w 0xac401386430242 0x8c64a8033009a 0xb6c46082990512 0xbc1ee81df07b6)))) (q (q (q (w 0xc9c61740439d12 0xee453680d11186 0x22fc49881790e52 0x1f431082c71306) (w 0x8643b485931172 0x22f446080431d1e 0x8c64a804d0562 0x77c1ed82db0512)) (q (w 0x20f4744802f07ba 0x164a021c0270c86 0x13415883070c2e 0xf6c16d82890046) (w 0x231c01783dd03be 0x11e01386430086 0x37dc23b85770c7d 0x22e474784cf1dc2))) (q (q (w 0x8642d78bf30a56 0x18345b48b9d01ae 0x11c74883131936 0x10c463828d1186) (w 0xac40138643107a 0x8c64a8033009a 0xf741ed88c10532 0x190c6ca8e89005e)) (q (w 0xbe02682b1004e 0x13415880d51181 0x3a240178bd5076e 0x37a021c0270c86) (w 0x185c4534047805e 0x14ac382802b1592 0x4845ba8a8f0d0e 0x22e4747883d16d6))))) (q (q (q (q (w 0x2e7410c8d130f5e 0xf6c1ee804303be 0xedc1dd8179008e 0x190c45e8e89005e) (w 0xae0118c95004e 0x2f7c017cb7d0181 0x10e1db8bd516d6 0xbe5ef802f0665)) (q (w 0x3bc2023c1211515 0x11c74781731c6e 0x2df432a88c3062a 0xac401386431182) (w 0x8c64a8091009a 0x37da03cc02b1a52 0x22e4713891d127e 0x13b454486170a1a))) (q (q (w 0xc540238e8f02e6 0xac445e88c11186 0x190c41e8033009a 0x8c64a8091004e) (w 0xb32023c02b1a52 0x58461a823d16ca 0x11c2e086570b16 0x3f4738828100f2)) (q (w 0xc6c017891b064e 0x9c321883d117a 0x2304026802b0086 0xddc08e402f9d12) (w 0x128c64d88c70123 0x22c3b48df71dba 0x190c74480bd00fa 0x325402682b1004e)))) (q (q (q (w 0xb6c0158d290046 0x23045be86010b82 0x8c01386431db6 0x6a40af40938056) (w 0x2fc48e853c817f 0x2f40458df712aa 0x194c32b84d31db6 0x325401982b1117a)) (q (w 0xc541dc82db0046 0xbc04983110502 0xa640138643107a 0x2304744804d0086) (w 0xd646ac40cb8056 0xf141e982970d8a 0x346332831d0462 0x67467a80e500f2))) (q (q (w 0x1fe444288bb0f5e 0x13415880270c86 0xac6948023192a 0x3a24150828905b6) (w 0x2fa03cc1791182 0x37dc03c853912aa 0x283c76d80bd0116 0x9c32188bd0c9e)) (q (w 0x8c64a80330562 0xc5406083b905b6 0x24c188828104ca 0x23047448299009a) (w 0x35c06940798056 0x22f423c895509ae 0x37dc76d84ae81a7 0x3a241d481a301a6))))))) (q (q (q (q (q (q (w 0x13415887f91176 0x34a40118c950066 0x5e401386430056 0x34402340d38caa) (w 0x33d43cf80bd01ca 0x34c3d78ed7033a 0x32c2d780790caa 0xc5418882650502)) (q (w 0x5e404988c30182 0x221445d802f0772 0x8c64a82b10ff2 0x9c321883d1a52) (w 0xa64150828905b6 0x3a24026802b0086 0x9d476e402f9182 0x190c0178d531456))) (q (q (w 0xac0218299004e 0xbe4608e89009a 0x45437080590881 0x960128d3f0906) (w 0x1247138dc10ed1 0x10e1cf82870c2e 0x18345b48ab50c7d 0x199411882a71d22)) (q (w 0xd841b783730642 0x229c7138d431422 0x221445d88bd0c2e 0x3b6c321883d0ff2) (w 0x11e3218e91072e 0xa1c0f780490ed1 0x11a02cc39f0086 0x17c412404787ee)))) (q (q (q (w 0x171c5b382c10b6e 0x171450d405f8532 0x1e61cb8c9b0c1a 0xcc023805f0acd) (w 0x1e4171856914ba 0x317446181291d1e 0x9240118c95005e 0xac694804d0562)) (q (w 0x9c32188bd107a 0x296a023ce891182 0x17e124808b1a5a 0x24744aa850d16b9) (w 0x1f43b4809388f6 0x17c6fb8edb1422 0x229c71383610be2 0x3a3c023839f0c2e))) (q (q (w 0x317446182e30252 0x325401988bd1182 0xbc0158d290046 0x20f402682b10492) (w 0x58a023c0270c86 0x229c71389591676 0xb8c2ec86170e66 0x110c23f84ef1186)) (q (w 0x92445e847d08f6 0x3b6c2348581107a 0xdd41af405f8562 0xb241e681c6817b) (w 0x15bc38f867112b2 0x9241b0835f0be2 0x32e30b8e268183 0x17c6fb808b0182))))) (q (q (q (q (w 0x230474480470b02 0x34a40118c950066 0x20f402682b10056 0x3252023c0270c86) (w 0x9c32180230196 0x24c1cf8e908183 0x17c3b483f700f2 0x3d40e38df700fa)) (q (w 0x230474488b91da6 0xac40138643117a 0x8c64a8033009a 0x15a452e802b1a52) (w 0x30402386bd0d1e 0x24e0f78f2680bf 0x32e46186c11bed 0x3a3c0f5812901ea))) (q (q (w 0x304049876900be 0x230402386bd0d1e 0xac6948023192a 0x1341588249005e) (w 0x11e0138643107a 0x230407a89630195 0x1341588b950ed2 0xac6948023192a)) (q (w 0x1b1476d80270c86 0xd7c35e89b10d1e 0xac4124802f0046 0xac6948377009a) (w 0x17e0138643107a 0xb8403e89ad144d 0x16042c181468127 0x129431b870a8183)))) (q (q (q (w 0x3792065c5c11b52 0x19b428084fd089e 0xb8c4938a771d06 0x22ec45c80cb1186) (w 0x24c3b487f9110a 0x3b6c060824906ee 0x297402388c700be 0x13415888c10ad2)) (q (w 0xac6948023192a 0xbc0138643107a 0x17e1718f32808f 0x24e1bb8615118d) (w 0x34a402682b100be 0x190c01580231da6 0x9c32188bf004e 0x121c23d8df680bf))) (q (q (w 0x11c02f803308fe 0x22e40138643107a 0x230a023c0270c86 0x22f446080471cb6) (w 0x11e01780270c86 0x190c45e8e5b1181 0x2e2202fc02f004e 0xe7c32a861709aa)) (q (w 0xddc6d640cb8c16 0x32a068c8c7186a 0x3b6c0688b0b0a26 0x22fc52e88c3117a) (w 0x1c7c5b640cb8476 0xec26380d100b2 0x37dc209808b1db6 0x22ec460823b0196)))))) (q (q (q (q (q (w 0xfec01787f9110a 0x4a474782e3008e 0x325402682b10492 0x34a402f88c30046) (w 0x190c45f883d0056 0x38a47484059804e 0x1c7c76d891e8197 0x11c1fd83771412)) (q (w 0x134158824905c6 0x34a402f88c30046 0x9c321883d0056 0x34430b88c681a3) (w 0x34e0138643117e 0x1e413180430195 0x230474484290812 0x3a3c023802f117a))) (q (q (w 0x37dc06888c70252 0x9240698e271a96 0x230c171883d117e 0x34a4013864300be) (w 0x325402682b10056 0x1e406540438046 0x230474480590b3a 0x9240948e8f117a)) (q (w 0x8c64a804d0562 0xac694805f1186 0x22fc06888c7107a 0x1da202cc0270c86) (w 0x10c0ef81ef01c2 0x190c02c84250856 0x8c64a8033004e 0x11c017802b1a52)))) (q (q (q (w 0x28040128f2c805f 0x9617183d50d8a 0x25ec71385950de1 0x27040128df70816) (w 0x168c1ea86c51362 0x32543fc88851182 0x11c1fd883d0046 0x190c02f88c305c6)) (q (w 0xac40158d29004e 0x960178569009a 0x190c01580231db5 0x24c0124043804e) (w 0x190c41e802f0086 0x960158d29004e 0x1ccc2ec402f8c32 0x22c24384c70087))) (q (q (w 0x188c52e404785c6 0x9202fc02500b3 0x2a4c41240798c46 0x22e41b48eb50cae) (w 0x190c012802f0066 0xa842e085b3004e 0x2304744805f14e2 0x13d42df405f80f2)) (q (w 0x13ac23f8079914e 0x22f4204895108f6 0x121c03c409387e2 0x12ec0498df70c4a) (w 0xb8c012803307e2 0x3b4c02682b11a52 0x22fc2c1802b0046 0x1e600480270c86))))) (q (q (q (q (w 0x24e37c874716b1 0x1ebc213811102e5 0xfec04986cd1bd2 0x1234022847b0da6) (w 0x16fc3b4847f0922 0x189445384f51d86 0x11c6fb8b0b097a 0x26042c1814300f2)) (q (w 0x22e47698623117e 0x1fe444288bb117a 0x231c0118c950066 0x23040178c330192) (w 0x17c46182e3004a 0xac69480270c86 0x9402c804d0562 0x22fc33c88a6805f))) (q (q (w 0x18643118625118e 0x13415880270c86 0xbc74781eb004a 0xac6948023192a) (w 0x18d416d80c0808f 0x22fc6d8838109f6 0x18643118289118e 0x71c34589250362)) (q (w 0xac401386431182 0x3a3c0f58025009a 0x34a40118c95005e 0x188c600402b8056) (w 0x128c76e89891936 0x22c3b48df70c6e 0x13415888bd00fa 0x940118c950066)))) (q (q (q (w 0x190c02388c30b82 0x92019c8c1004e 0x48c01540258c4a 0x3a3c0198025114e) (w 0x32540138643005e 0x86407140238046 0x4cc4de8b98804b 0xae1798748804f)) (q (w 0xbe1ff81ed1549 0x1f5c46681ed0f25 0x1f4c0f584808067 0x1e4a023ce0b0f1e) (w 0x1f5c45788cd0d22 0x116c65f404d917e 0x17e43a88ca80b3 0x1e66278ce711a1))) (q (q (w 0x24e13c8a3715b1 0x2f4c2bf85ad039d 0x32656e82530b22 0x13dc065c12709c5) (w 0x263c07f81da81a3 0x25c464f40d3815a 0x6a468340d580ce 0x3761db83bb151e)) (q (w 0x37e23e845508f5 0x11ea072c2111039 0x24a44b140e7813e 0x3f627a893a81f3) (w 0x151a088cbfd12c5 0x456295811389ea 0xf4208dc08b098d 0x2bc208fc15b034e)))))))) (q (q (q (q (q (q (q (w 0x1382091c2ed152a 0xd02094c8b11a9e 0x4e63e8886f081e 0x23020a0c56519ed) (w 0x21e477541438c3e 0x52632387d8828f 0x21840a387e31da6 0xbf463b414d9be6)) (q (w 0xee40338b9f0866 0x5341db83df135e 0x1a720a6c86103be 0x2bb40924159840e) (w 0x57e30c8ecc824b 0x2dda0b0c5631565 0x156c06c4163935e 0x59614684ee81b3))) (q (q (w 0x1a4206ac06101a9 0x122c091416783da 0x6561098b708247 0x13208fc1f5023d) (w 0x20400d40338066 0x13631483688037 0x48a06ac00701a9 0x7ec00d412383de)) (q (w 0x138471086328037 0xe641c9800a833b 0x2adc3008b2a834b 0x23040948795095a) (w 0x356a0d3c8f109b2 0x4f463141b18156 0x132407484668373 0x29640ad835d0676)))) (q (q (q (w 0x1a0c27d812706f6 0x270439e86f90d7e 0x230430d88e481d3 0x191c30d88be837b) (w 0x2aec44f83ff037a 0x13ec07484e307f6 0x5342f586131cf6 0x49c460819b0752)) (q (w 0x1c9a0dec1431042 0x6f474a41cb8c8e 0x2b246f941bd8772 0x69c28d8745132e) (w 0x39ec1bd80e90252 0xedc15282bb125a 0x53446085eb0c8e 0x49c0de83a909b2))) (q (q (w 0x66c74a81431042 0x47c56488b88253 0x1d143668683132e 0x2cac30086330e8e) (w 0xf6c2708df9095a 0xe9c27d837b01d2 0xa9415d892d1cf6 0x53446085eb173e)) (q (w 0x49c0de83a909b2 0x66c74a81431042 0xedc09487e30f5e 0x72c4f8411f8772) (w 0x2d432a41298332 0x30f430080b59656 0x230432387b70a62 0x50c4108377029a))))) (q (q (q (q (w 0x2d446041a79cf6 0x14dc249894c816b 0x2b641e283c30a6a 0x18244d98c3d126e) (w 0x1ebc3b480b50c02 0x22f43fc88851176 0x37e427a8377034e 0x4a4614820f1be6)) (q (w 0x13640a68ec50772 0x50c410811f0fc6 0xa4c14d86131cf6 0x4f40e540b59182) (w 0xa6c05a81371806 0x227a05ac3b7023e 0x29ac063801b0152 0x22ec3d7876905c2))) (q (q (w 0x53427a81a7110a 0x20840aa87e309b2 0x4a462382b10286 0x47c05a83b90336) (w 0x23044968df31cf6 0x6c73b8df88037 0x2d408f8cf90576 0x2d447c401b8512)) (q (w 0x1164224401b8036 0x218400d83b6816b 0x31e2c18d248037 0xbf473c411f8492) (w 0xadc2198cf90c12 0x21841db89af07be 0x9bc6d741559182 0x30f20d3c3b90caa)))) (q (q (q (w 0x2c3c68b41bd89ea 0x3a43a384e312b2 0x39ec74a84fb156e 0x236446085eb1042) (w 0x3be410d41cb89b2 0x9e40e581b1179a 0xbd41ed836d13ce 0x195c15d814119f2)) (q (w 0x55400d814d0286 0xee40bc83b70752 0x186c30286090c02 0x37ca0a0c8c1034e) (w 0x279c6518e7b187a 0x2b6417a83db06da 0xedc4d7814d19f2 0x69c30286090c02))) (q (q (w 0x5560a0852b1182 0x213469c81330f39 0xac46f981bd0fbe 0x5544f0829306da) (w 0x181430d81410a56 0xee40bc81a70c02 0x5340a188c1076e 0x39ea0a0c8610036)) (q (w 0x1f120aac8c10c26 0xce406c41cb9502 0x18c431983d1083e 0xb7417189250d8a) (w 0x30643458687043e 0x22c07a89bb1416 0x4cc78c40d98266 0x73e2b5840281eb)))))) (q (q (q (q (q (w 0x73e0e780f709c9 0xf0c02880210445 0x2e645878d430de2 0x1b344ac86bf07a2) (w 0xc8c00081ce8043 0x1b3c39c86af1b76 0xf1411886690cc2 0xf441ea82670672)) (q (w 0x26843628d430de2 0xddc099868b0d0e 0x746133819c839f 0xf441ea84f9078a) (w 0x1be43a386c5039e 0x8457c879d0d0e 0x4cc1bb817f1016 0xf5419c807083a7))) (q (q (w 0x2c3c34386c507a2 0x248c0998af90f3a 0x23042f581d300e3 0xddc43083a9029a) (w 0x5046fc81431042 0x201400d8c9702aa 0x74e323888b11ae 0x21841d4814d00e1)) (q (w 0x5540a08df906ee 0x50c410801b192e 0x191c46b880503c3 0x10ec25a852883ff) (w 0x1ac439d83230a66 0x99c34a8231033a 0xf441ea83c3078a 0x1be438087470d8a)))) (q (q (q (w 0x8457c879d0d0e 0x74c0ff817f1016 0x191c40288d71116 0xea40a688c10bd6) (w 0x5046fc837710c2 0x6c64b813302aa 0x92a0e9c1431042 0x3dc27283ff01b2)) (q (w 0x13c430183230002 0x67439c86b10d42 0x99c33486950d26 0xf1434386c507aa) (w 0x2be43ce8b0f0786 0x22ec3fc81330272 0x843a386f90346 0x2182000c377110a))) (q (q (w 0x406cc1790772 0xea40a688c10bd6 0x37e40a1882110c2 0x6c64b81550282) (w 0xea40a6807103a6 0x5046fc837710c2 0x208400d8c9702aa 0x74c45d87f90286)) (q (w 0x22ec3fc81e08003 0x7441ea407183a6 0x1a1c0e786c509f2 0x2be43ce8b0f078a) (w 0x1be43a380d90272 0x403881a30042 0x74c3fc88851176 0x37e41bb8c970266))))) (q (q (q (q (w 0x21841d481551042 0x17ac0a1801b0282 0x3612000c14d1182 0x187400c401b85b6) (w 0x8646081430002 0x1c61ff866b1819 0x1e3a06cce8110b1 0x13a09cce9717b2)) (q (w 0x13e0b981710432 0x6820a0c295022d 0x3c4c43f414d80c2 0x5c60e587de82ab) (w 0x23d20cec43d1065 0x72e424887b06ee 0x21ea0e7c3811269 0x21dc43f87851b3e))) (q (q (w 0x315a0e8c87110d6 0x306c67341d386f6 0x3a746f541e188da 0x22744508789114a) (w 0x1f6c04588a083ff 0xae17c802a8427 0x85e1248f0b145d 0x51c0f98d63192d)) (q (w 0x51e6fc886103be 0x208210dc40505b1 0x8c010832d042e 0x26c459a421790c2) (w 0x8a10ec97d06ee 0x342c1b0422b8c3a 0x1c8c0cc8740845f 0x8f674d88a0846f)))) (q (q (q (w 0x90e42281330fad 0x92e123824915bd 0x9362678b650eb5 0x1daa129c6130045) (w 0x1e9c3d8887103f2 0x21ec243886a83f3 0x966243886284ab 0x96e0ef83e112e9)) (q (w 0x97e022820d02dd 0x362131ca7f0add 0x388c74382031a9a 0x22844cf88e684cb) (w 0x3044638824284cf 0x137c68b84e109be 0x227464488a48487 0x1cfa134c5d7090e))) (q (q (w 0x4fa0b4c16913ae 0x254c589413f84a6 0x96c69842759912 0xbc417b8c3084b7) (w 0x325c64c8cf30503 0x77c6aa8046850f 0xa5e6798c96852b 0x792143c23b050d)) (q (w 0x3442150c1df1aaa 0x313436b816d006e 0xea4161896d17aa 0x1bbc3ea80c3192e) (w 0x2de2061c297021e 0x349c36b8097008a 0x1bbc06182811862 0x77c14a82870542))))))) (q (q (q (q (q (q (w 0xffc099871a8187 0xa1e68483be8503 0xa5604082e5133d 0x21ec43b8b9710fd) (w 0x5d41a6816e852f 0x5fc0c087a482eb 0x3820bec17d10ae 0xc6c010405b80b6)) (q (w 0x60627d842282ff 0x20f2150c4851475 0x1a64158418b8316 0x139429281c8854b) (w 0x1bac37289590de6 0xae64e281c8856b 0xee41dd83290865 0xb060968d48857f))) (q (q (w 0xb3646083290041 0x3692169c3f30839 0x7f43c242d58a72 0x1ec20fec7790f1e) (w 0x2be43e941f583ea 0x347434642dd907e 0xc3e6af848900fe 0x3434614813715f9)) (q (w 0x29c2188cec51aea 0x296c1448a830a9a 0x19c455582cb0592 0xc5612486eb0dca) (w 0x304427a861310fd 0x25d45cc868b0de6 0x1dc05480990f92 0x1d8418a83668133)))) (q (q (q (w 0xc5430f8834862b 0x27bc158861d10da 0x2403b80a7012a 0x310a18ac61b10ee) (w 0xef418d822f0132 0x20d409981790a4a 0xa4204cc86d0c3e 0x198433186a30006)) (q (w 0xb2419b826d0552 0x2684354836106be 0x2640e4868b0d1a 0x168c2f580770512) (w 0x4cc32587eb10e6 0x92443683150f92 0x186c43b861f106a 0x72419b81888007))) (q (q (w 0x1aac4d0868f06be 0x9241658a390d4e 0x26400188708133 0x192c30f88350266) (w 0x21a42f580771c46 0x21bc18a87c9002a 0xac430d887710da 0xc3c30f845e8007)) (q (w 0x21c4435876103e2 0x21b400180970156 0xc543e4861b10ee 0x2cf459940038c3a) (w 0x257c2dd40158b82 0x391c4c440998b66 0x25409e81d48313 0x9b630f8022845f))))) (q (q (q (q (w 0xaa63b9807d0fb5 0x22bc4758aef1199 0x1e6c0f587de861f 0xc561f587da83d7) (w 0xac218bc031149d 0xb8c2df43199522 0x231c0b387de863b 0xc8645b88d50f36)) (q (w 0xc8e00380a51d91 0x982192c23b1561 0x136016827b009a 0x6460c8808f03a9) (w 0x2352105c20b19bd 0x98641f878f1a4a 0x24d213dc0a50e21 0x39fc1ed432b86f6))) (q (q (w 0xb944f68156865b 0xcd618686c08667 0x80c1c0850500ad 0xffc27a84e280af) (w 0xcfe22786968673 0xd0e01b80310e45 0x32a1a2c37b06bd 0xa7457340cb89f6)) (q (w 0xd660b185e686a7 0xd4c5be436596a2 0x138c57a854a86a7 0x1a2c34386f30e0a) (w 0xda60f48d5e86cf 0x3a2c0ef8d6304c9 0x7f61e481fd0f1e 0x6ee39487050375)))) (q (q (q (w 0xdae6ae807d12b9 0xe060e680a70801 0x33cc61683b50041 0x122c49b883e870b) (w 0x121463988490c02 0xf7c0ef83db06da 0x281c1ff8f1a870f 0x21343ae83870192)) (q (w 0x26bc79085871942 0x187400c831b1e3a 0xf6c1b683df03be 0x186c68b40c9890a) (w 0xd7435e86f709c6 0x3243ef87c509f6 0x36fc01a87cd1e3a 0x3bdc18d89791756))) (q (q (w 0x1dc16883850772 0x33cc1ef81df06da 0x3c8400c8c2d0536 0x23641ed89af01e6) (w 0x69a064c61d090a 0x9e41da8ba90c12 0x322049c9af0126 0xa6c04982d70702)) (q (w 0xf7c1ed80f3185a 0x1d7403f88388127 0x3cc4f3809280ff 0x182463a409387b6) (w 0xbd41778ba91776 0x24e011809305fa 0x12140bd82991181 0xadc3028ccc8193)))))) (q (q (q (q (q (w 0x28ea0bdc485130e 0x12141ee83df031a 0x3afc666418d847e 0x8e424286571b36) (w 0x145c4a2897884f3 0xedc3298b930c0e 0x10cc1ce82bd141e 0xf741ef8c6f057e)) (q (w 0x26bc107859f1352 0x1f7a14dc0c9047e 0xb740de884d15f2 0x1ddc0f888d485a3) (w 0x245437842d78fbe 0x7c427a875d0c66 0x4cc03e82b885eb 0xbd441f876b0de2))) (q (q (w 0x252c27a89568573 0xb4416b82b90fa6 0xedc329831b0c02 0xe7415e81790a56) (w 0x2f144d4843306da 0xf741ef890b057e 0x32411f89af0032 0xa6c04984850562)) (q (w 0xafe56581c48573 0x252c3a38af912b2 0x14ac49b863319fe 0xb4616e82d109ea) (w 0xc6c1db82990041 0xa6c049801905a2 0xdb415c821903be 0x306214cc485073a)))) (q (q (q (w 0x20fc3b587d300fa 0xc6c32b852b037a 0x5e41dd83b90576 0x24c15880190532) (w 0xae410c81df0536 0xafa14cc48506da 0x1e843ed42bb95f2 0x256415d8d1f0eae)) (q (w 0xb7408984f50e1e 0x14ac18d83bb02f2 0x2dec0d389870b7a 0xa6430086530caa) (w 0x121415880c90032 0x8640ef829b0126 0x34e214cc36d0572 0x1a2c4d08d430c36))) (q (q (w 0x1ddc099807d038e 0xe7414c884d0fbe 0xac4064801906da 0x77c14d8093090a) (w 0x194a14cc2b90432 0x27841ed82bd0bee 0x208214cc0c90532 0x37cc0de8e9506f6)) (q (w 0x115c2dc829b9cf6 0x180430385f90a7a 0x194c496852b0352 0x2fec18082bd04f2) (w 0x24c242801907b6 0xedc1dd818d03be 0x5ee064829902f6 0xa640bd86130749))))) (q (q (q (q (w 0x121411f82390192 0x1dac79a87d28193 0x234414a889682f7 0x208c466883f0ed6) (w 0x2c7c196418d80f2 0x2b6a0d4c48516d6 0x1dba13ccdb11462 0x1d4c3bb8ef5018e)) (q (w 0x1e4a14cc2a900fa 0x9e469c824906f6 0x1f5a13cc2991422 0x1f143ed87df023e) (w 0xdb46a142b98ef6 0x1a2c1ed82491342 0x9e40e382db1b06 0x9e624282b90532))) (q (q (w 0xa2414cc9a11cd1 0x9240e389670d16 0xd1c0d380228577 0x12141ee8a3b069e) (w 0x34ac06342bd84a6 0x20e444e88a50f12 0xca40d342bf9142 0xb5e01182d18c12)) (q (w 0x2334468858304c1 0x20f2130c8d517fe 0x17dc31342dd82ce 0x28bc1b0883c85eb) (w 0x27040e184e10a4a 0x1c3c38289590d7e 0xc0615c82610a8e 0x148439e8633118d)))) (q (q (q (w 0xdb43788af91362 0xae413c830707b6 0xb743c04279890a 0x14ac32a860104f2) (w 0x77c652831b0602 0x32416b8ba9057a 0xac415c88d904c2 0x121400c82530126)) (q (w 0xc8407e88c284f3 0x146c32a86010066 0x249438285470a56 0x70c568868b0d0e) (w 0xae413c83b902f2 0xaf40ef8ca511b2 0x94c04982b104c2 0x195a019c4850032))) (q (q (w 0x12ac2d782799726 0x73423d847d01be 0x167c1dc8cf9076e 0x19520e6c211135e) (w 0xa6a15cc48505ea 0x11ea14dcc730c02 0x2fcc50f89790152 0x8c14d80b30bee)) (q (w 0x3240e682b90a56 0x64129809303be 0x8444d7859f090a 0xd7a054c033057a) (w 0x309c24b82490996 0x1c1474f8211090a 0x252437c89c10d7e 0x2a41fd8ae109c6))))))))) (q (q (q (q (q (q (q (q (w 0xac413081df194a 0x121400c82530126 0xcc10889af0b3e 0x49c42440b3857a) (w 0x29b43c941cd8f2e 0x1d7214dc79b0ea6 0x49c426884514da 0x146c3b442b98536)) (q (w 0x265c26f8547158a 0xae439487311382 0x2cc05483fb039a 0xac413081df194a) (w 0x121400c82530126 0x2a615e80330422 0x9a2059c2b90399 0x23ac6c18a5914c2))) (q (q (w 0x8f41ff829b108a 0x286449280b315c2 0x1e42a587090e0e 0xcc10880a9057e) (w 0x121400c82b104c2 0x94c15e81df194a 0x30bc72d40338126 0x3a5413782d114e2)) (q (w 0x2a601989af0046 0x20841688cb91cb5 0x2a409380230167 0x121400c8033135e) (w 0x256c05d8a388153 0x33e4467831b0516 0xb445d483091cb6 0x1dac084803f0c4e)))) (q (q (q (w 0x26bc2cf82110f62 0x232446680c90126 0xdec0ae815b110e 0x77c46a8485107e) (w 0x19cc020895a807f 0x1f41dd865f0512 0x1e7415d817900a2 0x106c00e803f0fa6)) (q (w 0x57427184e101d6 0x1aa434086f702b6 0xdec1af86bb0d7a 0x1ff4443883f0f1e) (w 0x77c46a8bff119a 0x329415e80330562 0x24c242801904a6 0xb44313401d8152))) (q (q (w 0xdb41ed83091752 0x151201fc0c9090a 0x17dc23f86550a56 0x396c1428cf90bd2) (w 0xb445d4830907b6 0x24c4d784850c4e 0x1af44cb80418192 0x77c124803f06be)) (q (w 0x94c65280330562 0xaf400e80a90126 0xc6c30081a6807f 0x1afc492835d1482) (w 0x10438787070c4e 0xfc475837b090a 0x329415e803303be 0xfe00e80a904a6))))) (q (q (q (q (w 0xd7c5d4836d12fd 0x1c3c31386bf05a2 0x2a40ef80c90082 0xfc3c98249003a) (w 0x329415e80330562 0x76049848504a6 0xcc00e80b30c4d 0x762428253135e)) (q (w 0x74019c61b0045 0x14741a58c72803b 0x16bc06e403f99f2 0x10467e86568083) (w 0x2b1467d85468083 0x170402085b28153 0xb442bd88c10167 0x9dc5d4825d0626))) (q (q (w 0x8641ed848516b6 0x3244f383dd041e 0x13a05dc01d0126 0x38d44e58c85049a) (w 0xd2401e85dd0afe 0x2cc67c83b5151e 0xc245d482d10c4e 0x2d6c4d78485051a)) (q (w 0xf7405d820f07b6 0x7404980c913ce 0x104425584788167 0x15fc2e285af1232) (w 0xfe313803f16d6 0x16bc4c180990fb5 0x302c76580998512 0x2bc255847b00f2)))) (q (q (q (w 0x5e41588a630b8a 0x33e417a8c7281bb 0xfc30d841501ba 0x1e46058098807f) (w 0x16bc642847d0133 0x2bc1198bd501f6 0xfc1f785cf14c6 0xfe4e581790562)) (q (w 0x2e7c2d7865d0131 0x18540af80671232 0x5e416d82b1007e 0x38d418982831cfe) (w 0x77c1ed8b5b090a 0xf7405d820f0432 0x7404980c913ce 0x17dc5ef403f8166))) (q (q (w 0x2e4c1fc4067820a 0x19c67c85b308ae 0xfc32b865309a6 0x3245ad89af090a) (w 0x5ea01fc01d0126 0x1c3c0b981190a92 0x302c5f1843108fe 0xa245c881891312)) (q (w 0xd4473f80411b56 0x30d429584d315ce 0x2d6c4d786570ca6 0x77c1ed82db0562) (w 0x279c1ee820f0432 0x10600e80930192 0x1042e085ad0351 0x2a1452e85750af2)))))) (q (q (q (q (q (w 0x86401f826f0a9e 0x24c06489e707ba 0x24c40dd403f803a 0x3bd435c40419206) (w 0x256c01987d680cf 0x1f6c3e981bb1262 0xa2424287c50eae 0xcc03340998776)) (q (w 0x1214020875d0266 0xc6c1dd82890562 0xaa435940418772 0xac424280411092) (w 0x1daa020c3bb0512 0x264020883f1b96 0xa2416d82b1090a 0x133c02740418776))) (q (q (w 0x1c29e8b9302a6 0x194c5be85c9173e 0x39041a583270692 0xee40208309185e) (w 0x864107803f0776 0x279c1ed83dd03be 0x24c064801d16b6 0xfe2428019135e)) (q (w 0x10635386f30da9 0x21243b9808104cd 0x3bfc485404f88d2 0x121411f823917f6) (w 0x18240114067851a 0x2660f187a28127 0x2282057c30d17a1 0x17d4011404f809e)))) (q (q (q (w 0x2ee24582948167 0x2352064c621007d 0x198a06ec7bd03ce 0xdbc25980f7078a) (w 0xd8427283d306e6 0x268437986c510fe 0x1e7434586870192 0x91c1fd8133161e)) (q (w 0x1ef416c847d109a 0x35445b80dd118e 0x1f7c0cb80a500d2 0x6dc12787110c42) (w 0xea40bc881111c2 0xc8a052cb3105b6 0xa6434540c984da 0x21340bc8133161e))) (q (q (w 0x8ac45b824704da 0x29406487111ba2 0x196402e81728193 0xd8c50b8c8f1dda) (w 0x294c32885c710fe 0x8c1948cf1184a 0xc6c1b089b10d8a 0x64c52f83b701ae)) (q (w 0x324203847b0fbe 0xb6c136884d11c6 0x2f5459882cf048e 0xec0168037000e) (w 0x2945d881b70776 0x2f54598826d059e 0x9ec16c405d8776 0x1765ea805d1ba2))))) (q (q (q (q (w 0x37340558bd50e21 0x2f5406440a59522 0x21fc17d87768193 0x5b43cd81eb03d2) (w 0x1bbc3888037005a 0xd2406481df01ba 0x2cc40528cf1068e 0xeec1db821b037e)) (q (w 0x7bc064402d97aa 0x3cc178887f0eee 0x2f541dd8b31005a 0x371c6d08660805b) (w 0x1b3448283c3078a 0x136c38787050a1e 0x26942a484b309ba 0x83c46a887f0a62))) (q (q (w 0x1ddc02e81270f36 0x10e423f80d703be 0x22dc52f884d0b46 0x11ec463824711d6) (w 0x95c3de840708fa 0x6dc11580370076 0x93c0cd819305b2 0xb6c01687df13b6)) (q (w 0x23841dd81791662 0xb65ea80a51022 0xda202ec3290045 0x1ccc3cd89590242) (w 0x23d42d08c0f02e6 0xe0c01f40a58b02 0x2df419280a50afe 0x33cc16d802d114a)))) (q (q (q (w 0x213458f87770686 0x186c5b583490476 0x186c3118bdf053a 0xd4c01540a58fbe) (w 0x48a015ccf311c6 0x21fc0f78b270bb6 0x23d40588329184a 0x22940bc88e30056)) (q (w 0x1f7c5d68cf3020a 0x29414e802d0eee 0x29c04b80350052 0x4146798711059e) (w 0xa741db8bad00c2 0x25e446040299cf6 0xae00680090042 0x6201ac1fd0f09))) (q (q (w 0x27f401140618c3e 0x2c62ff8022814b 0x8a064c5510045 0x17e401140d592f2) (w 0x3762fd802281af 0x8a075c6070045 0x17ac31340f38bfa 0x3ee2fb802281ef)) (q (w 0x8a082c32f0045 0x36bc0114109925a 0x48e5e480228243 0x8a0adcd3b0045) (w 0x3be4011415d9606 0x5ce77b802282bf 0x8a0bdc4010045 0x2cac01141899582))))))) (q (q (q (q (q (q (w 0x69e2f58022832f 0x8a0d4c2d50045 0x1c4c01140038006 0x8e0308022836f) (w 0x4fa030cdff0ec1 0x256a0ddcbc706ee 0x63c0fc41cd855a 0x78e6e188d4831f)) (q (w 0x7a60918f010775 0x1c050829f1761 0x7ae6ea88b8800f 0x280a0f7c9c90391) (w 0x10840a54219890e 0x8ee07782b08297 0x9363ae8bc516b5 0x256433882e506d5))) (q (q (w 0x1d745658098849f 0x210c24f84a31682 0x160c5b985d28133 0x25540758033108a) (w 0x264424824f0eba 0x1c3c38489591432 0xb0c23f88430a92 0x9343c040998a56)) (q (w 0x7b40f888350f46 0x9360ef81f303ce 0x1c1441c8cc71c25 0x9342a480990e1e) (w 0x11fc426883d178e 0x20fc129852b0f8a 0x1e8c0fb883e8133 0x95e2cf8bc6849f)))) (q (q (q (w 0x7dc3e288350f46 0x20fc42181ed0406 0x264c1ee41f78f02 0x2c343ae425d9d52) (w 0x99e0fb81df04ba 0x1f12137c1e7107d 0x20ac41a826f04ce 0x1f1412b883484cf)) (q (w 0x20fc42181f1040a 0x273212bc2670f46 0x6460c885590216 0x2d040c88abf0841) (w 0x6b42ac41919086 0x2d040c8822f027a 0x25405f413d9086 0x1b421040bf845e))) (q (q (w 0xb9a0c8c1d501b6 0x2fc4148191011e 0x2d04025813d16ca 0x3a8c4c940bf9086) (w 0x2fc78a883507ba 0x99c3d182570eba 0x386a05fc1df03ee 0x20d41ee899316ce)) (q (w 0x77c3e28f15049a 0x273209ec83f017e 0x23c04a882902d6 0x20a2062c1d9018a) (w 0xe82062c0c5188e 0x97c0b6865504fe 0x1b441481ab0842 0x97407080db0322))))) (q (q (q (q (w 0x2540a540c5818a 0x2d4a04ac0c5011e 0x1244148e331c86 0x77c09e8095008a) (w 0x9743e24049817e 0x1e8c415826f106a 0x1e02024c1df0092 0x330a04ac049049e)) (q (w 0x3166718d451b3a 0x31441a8203107d 0x2540248781017e 0x12602487811736) (w 0x12602482570eb9 0x2466fc80911cf5 0x387a04ac0330939 0x2fe7118e1d040a))) (q (q (w 0x8fc1818e7105d2 0xd92062c2410472 0x31404a40db8b96 0x77c48581f912ea) (w 0x25418280da812b 0x3162e58108812b 0xddc0de40db812a 0x8ac6f98df90032)) (q (w 0x14ac06d813d86aa 0x172c32986010cae 0x38720a5c0c51cf6 0x265c2a48069077a) (w 0x1b2c23f849b19aa 0x4761bb83d5023a 0x47608e83b71c45 0xf54325836f078d)))) (q (q (q (w 0x1c7c3668e011b8e 0x126c2f185810ade 0x1ddc69c8c5b114a 0x21fc46388eb11aa) (w 0x35c08e88e11022 0xac453880a50a9a 0xc141798e710872 0x52c72d850705b6)) (q (w 0x90411c823f06aa 0x3140d180db054e 0x180432b852b0352 0x19e03385cb0ca6) (w 0x172c32b8b9306b1 0x2b543e340a58606 0x1e9442b885910aa 0x292062c3550032))) (q (q (w 0xa4c08b40a580ce 0x1174048411d8472 0x172c32984d30a7a 0x33fc052806701b6) (w 0x14f40758b7c8123 0x19c67f80911dbe 0x2dea033c5cb0212 0x396a033c0670c02)) (q (w 0x8ac01f409185fa 0x36e2468542814b 0x3b6c0db85c10291 0xc1403780e28213) (w 0xc2c2cc85e880df 0x12c084806f0022 0x17c0238b410df6 0x17e29c81df12ea)))))) (q (q (q (q (q (w 0x6bc1c983990021 0x6d407f89af0213 0x2d2c69880730216 0x14ec02f828d012a) (w 0x1eca02fc00d03be 0x42e46587d503ce 0x1bec1fc804b0049 0x192c3d24025861a)) (q (w 0x4220a4c13b007e 0x943d78149021a 0x1d2a0a4c00d00ea 0x192c062414b861a) (w 0x42409dc13b007e 0x79c08688b911aa 0x42c09c8149004a 0x77c5eb814b00ea))) (q (q (w 0x1241468095001a 0x52602f81e5090a 0x434084813b0fa1 0x169c3e98e97004a) (w 0x42c0a580750292 0x12141468049012a 0x3402f81e517ae 0x1140bb400d83be)) (q (w 0xe64007405f834a 0x4361ec81098726 0x133c26a805f0dae 0x94025805a80bf) (w 0x3a5c02f86fb07f2 0xc34085800d0fa6 0x2540ef8bd70296 0x1c3202dc1e5051a)))) (q (q (q (w 0x118202fc7ff03ce 0x1140128e570062 0x4e4086807500be 0xc340a5809500b6) (w 0x7945eb810b051a 0x4a012c00d03be 0x2a022c7ff03e2 0x43c02281a5133a)) (q (w 0x6845a58073036a 0x2d6c29d800d03be 0x16e1468095004a 0x77c02d810907b9) (w 0x3bba02dc28d012a 0x16e02d805f83be 0x1d60f98ee51bf1 0x4260f987171bf1))) (q (q (w 0xd3c1a38b7d0041 0x43c08481770217 0x7cc03a830b186e 0x25d4023804b00de) (w 0x1ffa03ac1df004a 0x6cc036816f028a 0x514724814c8213 0x32cc0878175036a)) (q (w 0x42460b81950616 0x77c023804b00de 0xfe44ba86fb00ea 0x9429c853b001a) (w 0x1774067410980b6 0x5d46628db302a6 0x341858cb31b7a 0x77c012804b00de))))) (q (q (q (q (w 0x5bc01887fe80df 0x305c07081b300da 0x12c0ef810900de 0x25d437d8075008e) (w 0x14e429d800d07f2 0x37ca037c05b004a 0x1bec03a806f0e2e 0x14e402d897507f2)) (q (w 0x325a02dc0250a76 0x14e429d83f90e2e 0x2da037c05b004a 0x1b41358c810a2a) (w 0x1b607180e10366 0x1b4646810b1989 0x11c37d804b00de 0xfe400681df12ea))) (q (q (w 0x9429c853b00b6 0x1b66098cac8097 0x4341ec81a50dad 0xa3402f809500da) (w 0x340ef805b0096 0x7d2006c9af004a 0x337443840258406 0x1d7a012c035004a)) (q (w 0x22e2025c7a503f6 0x37e202dc7af03ce 0x31040c440038006 0x1940ae8df880bf) (w 0x19600187ed00c6 0x21dc05d822b10d9 0x1d8402f883500ca 0xc3f6808f00c6)))) (q (q (q (w 0xe61c89ef1032 0x121c07884bf0e7d 0x31843ff405f9382 0x1fb2031c0a1014e) (w 0x4e00987ff040a 0xa42032cca7112d 0x270c31a406d855a 0x1d60f9887a80df)) (q (w 0x195204ac2e51b81 0x40c25c84cd1892 0x28bc0f880948143 0x28204ac7691186) (w 0x11436b40a189ce 0x1f1c0f68782808b 0x28e051820a816f 0x3a008c9af0021))) (q (q (w 0x26bc005400f935e 0x33e4d787488017 0x126a071c9af1841 0x26bc1134103935e) (w 0x42e4d78ddc8213 0x5ca086c9af15b1 0x26bc37d410f935e 0x4ee4d789848273)) (q (w 0x5920a2c9af12a9 0x26bc58b4149935e 0x5364d782d28297 0x2420a9c9af1cb5) (w 0x49c1a24091935e 0x59617e83de82bb 0x5ae44181331a69 0x54a0b6c64b1109)))))))) (q (q (q (q (q (w 0xddc1ea816f85b6 0x21445d3888482e7 0x5b60b6885082eb 0x36da0bbc1f1110d) (w 0xc5c64184a305fa 0x34c0ed86c312de 0x21a20c4c0ad03be 0x17a416d82fd07aa)) (q (w 0x152c31a847f0b02 0x270436687050e7a 0xf8c27a84df0df2 0x22440c4888707ce) (w 0xcc1aa800704a6 0x1dc39181748313 0x5d61f383e3004e 0x1d8a0c8c72302d9))) (q (q (w 0x5d40c8809f02ee 0x256435f8d43048e 0x1f2c0998d350df2 0x15b20bac8830312) (w 0x1b9c4a7846b16de 0xfa41f283e30dea 0x13d4129889082ef 0xf9c0bb84df110e)) (q (w 0x220c0ba888107c6 0x5d611580331112 0xd6c18d83b702d9 0xfa42b9871f0d7e) (w 0x5d440d824907c6 0xb120c4c0331112 0x19c40c4828902de 0x206c12485730e3e)))) (q (q (q (w 0x22241f483e302ea 0xb843b141758066 0x17041ed863710d2 0x19c44ad818985b6) (w 0xf8c12485730e3e 0xdb4019888907d2 0x8ac441419182ea 0x27c3e5825b004e)) (q (w 0x29d408b89df00ee 0xcc1aa83e707c6 0x5244484027853a 0x9c17e886906ee) (w 0x206c14e80279afe 0x45e0ba84690322 0x1ba42358489110d 0x15b417f871d0ec6))) (q (q (w 0xf941f1858104fa 0xcc444835507d2 0x8ac69a4191853a 0x1b94555857306ae) (w 0x6444c4847f08d6 0xfa41f283e302ee 0x5de019888902ea 0x256c23582db1bf5)) (q (w 0x1c7c38e86710dd2 0x5dc40d82490ae6 0xf941f181171102 0x45e019888907d2) (w 0xdec4348b630f0d 0x34d20c8c36d06ee 0x656576820d1672 0x1e1c1ba80af10d1))))) (q (q (w 0x2043e58763032a 0xf942388d3f00ee 0x1c7437b86e906da 0xfa440d82490ae6) (w 0x2be019888907c6 0x83c4f4896f0d85 0xddc1bd88690f0e 0x22045d081491122)) (q (w 0x1f40c482c8832b 0x52444881910ec6 0x1f2c38f867106da 0xa244408d7f032a) (w 0x9242b980af022e 0x222440d83e307d2 0x3ec1750066 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704932439),(1,58035339139938382456430656),(2,14647012050793696149510),(3,8671005642625087955083),(5,98967590600839),(6,132505983500321),(7,98967590600843),(8,98967590600851),(9,7084207329024163233825),(10,1085496717980967118),(11,239478555724302879372056982676053456799775627191435274),(12,14362787926),(13,96218407903247),(14,117660697714840),(15,1271282688770091462077457424766480533688680471),(16,1917106),(17,1753174),(18,105563586494497),(19,40047760251841148817117313637598830647),(20,1116995523670302840),(21,15705006227),(22,9150517408498885935224),(23,255044967790932804961032200217),(25,231),(26,105563317084184),(30,129754922918058),(31,14362878139),(32,412439344547089440561368749610893110755334),(33,1945617168411000880),(34,5829828732011913723937),(35,105563720712225),(36,12214255649),(37,6862891436133170233377),(38,1035919732711039073),(39,39881505337842623694847602782835703855),(43,36573585072016539659739153),(44,111611974221965),(45,85767947034655),(46,12550840499),(47,4605263154588083785193258374979610622590205986),(48,9150449851753615007760),(49,7084337941660231131169),(50,963883580156223566),(51,16174653495),(53,100067303481398),(54,10994750418568285085706),(55,1544801199621603384),(56,31435871731116696058249230),(58,8855301908088200896543),(60,131955220938833),(62,72846451538347589773058103),(63,7600878292668978028559),(72,132506923311279),(73,2007221),(74,4868347812305910068331294738341910),(76,8154402232967904018479),(80,1728663),(81,932351236409368715),(82,1581243),(84,106391228158818840012849184),(87,8892114313298372403255),(88,134155586912434),(89,2007267),(90,130307833028746),(91,6862900447730471485473),(93,34155954825249060334985233),(94,11437274089914821189654),(95,105565599694881),(96,8670762414705407221850),(97,6899870500373311791134),(98,64684394249832591952134199),(99,36574175471421784959795225),(100,15772475619),(101,12618117929805699014681),(102,14027415695),(103,98968060395688),(104,12618009843414642122777),(105,932341340871843987),(106,102816350814342),(107,16443531443),(108,864793393237540897),(109,12987016787981905887309),(110,1859763),(111,113813212414094),(113,869293696008708231),(114,932351236409311377),(115,936862535235526801),(116,849263441162063704976221536281),(117,2007253),(118,842260552030011537),(119,96722736381154319414001696),(120,562165413741641321675455296180960576946210),(121,1728691),(122,103366957998188231465033759),(123,1117019165787865203),(124,299616552525263421529146122272),(125,2007219),(126,113643491678320666228826199),(128,15201202613447603978296),(129,132505379938511),(130,12550824083),(131,70730646945142892467445960),(132,810744701695393960),(133,6899893026069574566044),(134,98967590625448),(135,102816082624666),(136,279794095989347741577211330592),(137,12987052816778924843040),(138,12987503189936136970272),(139,8892389092249269887018),(141,71946493708433412669367604883407241247),(142,8486344547104082747565),(143,36574175471421784959868953),(144,1099002568724856987),(145,12550619283),(146,6899798440030495686742),(148,8633918487047965851782),(156,132505379938449),(157,810744151738220686),(158,70729244542179443948838944),(159,1523832),(160,71032878224385271357874344),(161,1917111),(162,116562259992721),(163,128655746146337),(164,1121528814138654798),(165,132505379864733),(166,9187564045424532250829),(168,963870386017198219),(169,16175161520),(170,1116998271308333089),(171,12987016787981905428497),(172,87421711753363),(173,102258473951255),(174,11437526309087280939033),(175,102816082534534),(176,9150670557827942711496),(177,15839404232),(178,132504104591520),(179,436899197472727065),(180,279805582297415733729571758112),(181,1540348724801626143),(182,1523779),(183,16175161393),(184,9150449851754554531870),(185,96722957958226299228446752),(186,1085496707309305911),(187,72846451443765394153168951),(189,102814673092742),(190,837756402578743323),(191,1916979),(192,1020135437826175645975857856537),(197,837769589873172507),(198,594280739692488682296818008151),(199,7084265881867237064737),(203,9150684067526239469746),(206,9150449853955188408377),(211,115),(212,1745053),(216,932341891634372743),(219,1933493),(220,788217356300263559),(221,102266795728953),(222,36574286124867380379582496),(229,9150666030035837517881),(230,91277921235013572783104045),(231,299615645461932312132623532057),(232,5030631862445306798845111413702688),(233,36574175471427282517827601),(240,100952906644960378473758734),(241,136347495669789),(242,105563720744993),(244,102816082509958),(245,136345482371159),(247,16624574865262352122691598),(252,105563586428961),(254,83567246057496),(255,41210936217151951820151936521968410656),(265,8855364983772758269967),(267,128658295873575),(268,34155733468823776722993184),(269,7637758287067730985106),(270,66495384587222947348234278),(273,282270278373146871828672757766),(276,94018043199622),(277,215),(278,124804368777350),(280,14905419600110310195234),(281,92918531571846),(282,95117554827398),(283,581891969423525057927769604234),(285,96722736381093845670412320),(286,8855473096552094556231),(289,846820507706706249576388157522),(290,194621209395299),(293,765690008891220007),(297,249),(298,8855365002463449587776),(300,8855274878243026100282),(304,614090803521047506708350033967),(305,31435871780642546117820438),(306,105565599760417),(308,911198830801286066893874798640),(310,183),(312,936862535235395729),(314,36574175493948582075613232),(316,15839338652),(320,257522661221303457866307723295),(323,7626800098753644282063944331755574),(327,6862832853051513225232),(331,911198831170329078187952701488),(336,1116998822540869784),(337,6862972516324592582815),(338,1058448728111824942),(343,1085496716370075823),(344,1425454),(346,101250895091998261088796686),(352,11437373171306787553299),(358,15705006261),(372,102815747006621),(391,106394622747093496196890656),(392,8892118861434395500689),(394,1080950779504238625),(396,93469830922286),(398,279805884528870633537433624608),(401,8486434621845811880075),(405,299615645461932312131952443417),(408,7121280982050149761170),(409,279803768724034196522601160718),(410,1085496716705669265),(412,103367622153040725921095702),(415,269902968788146322503121567778),(416,19647258430245742634549270),(417,1058448728514551943),(434,16175169712),(435,710640149700285549333606301718),(452,2398324453952576544793),(483,247606446115881701997610811420),(487,11806425149670160793647),(496,869290946692645017),(502,2434136767347830231678982132613144),(506,9150670557278187004060),(507,129207784399021),(515,1053956125546889354),(523,26297162157915291007500302),(534,123323051700608133906350132),(546,8671005660219421368459),(549,13245271208861257801798),(552,15200626076826045120544),(578,1581239),(583,122407908650548009959440401),(586,12987016787981636984849),(588,2028478670243140771177216585777168),(592,8892195431967533416464),(600,11142342363015744405542),(603,827043686533867342118183862342),(611,71946493676246668789299004826024402958),(633,968387730009694353),(643,129206173704365),(647,29319845722916825407553568),(683,130307833077937),(686,32947139713123221101887532),(688,124806650757288),(696,31435871654537908059422734),(706,62871558931738411075223692),(709,132506923434153),(715,9150512907648506642489),(724,14362001441),(735,34155991763778153507848224),(789,1020120928945452853645913292880),(790,1020099166546597742856454406176),(791,7626485626920758319577906935300162),(795,1085497266461343889),(800,932333094467510411),(813,14351864145614343323654),(814,8486466158039661658246),(815,14499438098204019736582),(817,2312442300355490579888528234397714),(818,122406174417886809864421391),(819,15089733908562725388294),(822,34155991687204313848217632),(824,3547439),(832,3514649),(834,1292558934397468686),(835,3383583),(839,3514655),(845,54103894832584708849975328),(846,720663362091032723),(854,34155991687194967395319822),(859,2892087),(863,3547447),(870,3547457),(874,465523393786755840861655188370248951742470),(877,1035908187906162790),(883,3481935),(884,3514703),(888,11437373169657520209951),(889,3449175),(897,1080944184179867760),(904,1116972981198831736),(908,1445708812874612768),(909,31435871654542306642878486),(912,968361891486376071),(913,1058448728514674830),(914,1396214294534086678),(922,123616354638624696635285538),(923,1819518578539003956),(934,7896026202252887867535),(935,2941271),(936,36573843362462369485094944),(946,927847086018904097),(950,810742502202146832),(952,15704653840),(958,864793393640513569),(992,1117024663345430617),(993,1121528809910419486),(1008,34155991763780352531103776),(1011,450658537199416747288189943862),(1012,837749804301860922),(1015,1445717610041311280),(1017,927821796849270862),(1023,80273610948704),(1027,106689880549023540245159958),(1033,24181431311140196295327758),(1035,34155991763778151360233489),(1040,15704965174),(1042,121509860958346),(1046,1116992773347090489),(1066,963872582959571002),(1070,837768498281513018),(1072,1917114),(1101,927840490828922958),(1103,15705161806),(1132,963870386419859479),(1142,16108044400),(1150,12322934001327489499206),(1154,3383655),(1155,2629919),(1158,1364647868610920486),(1159,1117019159009239136),(1160,1117019161626460249),(1161,69518842983037269615321177),(1162,3088695),(1163,871584749913088801011032358944),(1170,3449209),(1171,299615645461891771489036132384),(1175,837722313356206107),(1176,3383599),(1177,1697910392007360544),(1182,29319698112917294823981078),(1184,10588822942266880737311),(1187,36573843430029008950460454),(1188,8855473062466563088465),(1191,3481959),(1196,3547423),(1197,11142297321521979711530),(1200,1085496712611577990),(1201,11806425149669892284448),(1202,1080949679992873053),(1207,932333094467477639),(1210,105563720646689),(1211,106393368057717874364260432),(1214,11437526296992653131814),(1220,132506923630800),(1221,19647258394216945615552526),(1223,932341340871843994),(1227,3514721),(1228,2892097),(1231,255041945181199821217651351566),(1232,3449143),(1240,3383607),(1242,240186664156269352916145717279),(1243,19647073926779507122053142),(1247,26599578080272879938953242),(1248,3383639),(1251,151046518514938761147261861910),(1254,819735405792378934),(1256,106114617548960),(1258,1117010367546597430),(1260,1116998272918749241),(1262,932347937941610635),(1266,14315123807345938333762),(1268,842261101920067731),(1275,1062978718233223343),(1280,3383631),(1284,13208413754460270542886),(1285,19647110820264355939139598),(1288,14508844000472858901004302),(1289,927847086958428193),(1292,3481969),(1297,1103483625746464920),(1302,1035877396009836583),(1303,1035927975893524519),(1308,31131869222130632009891854),(1320,36573843362457421347078166),(1322,16175161437),(1325,108202661326189092844003375),(1329,129207784136843),(1333,96718529974000387191210001),(1336,132506923581610),(1338,1058448728581857422),(1342,134156593750236),(1345,1080969473349263407),(1349,279794095952431733781381193750),(1350,19647258430258388293386262),(1353,1085481323139809415),(1365,3449191),(1367,936862535503962271),(1375,87421711687819),(1380,12986944727638752886809),(1383,16107651184),(1389,16926990841650492131688462),(1391,93469629595694),(1392,29319698144468883111936022),(1394,106115221397657),(1398,968361341327909006),(1399,12987052816778589241376),(1404,26296202859679909463449626),(1408,29319845722928921377816598),(1415,10551929453568162258970),(1416,289712427268365160154757873716),(1417,13208413754460270772294),(1418,36574286156395326617550880),(1422,100949475365906288218857546),(1425,596758433233301074223644999712),(1426,102265051635847),(1430,12952477745),(1432,792729753094414482),(1434,1855604000876593208),(1435,1544855626588028984),(1436,87971601694743),(1441,1116998272919207993),(1444,1058448727910498350),(1446,1002758937318736161087940681743),(1449,819754099772031030),(1450,299610809352780439751368302624),(1456,16175161564),(1470,16376537323),(1472,932333094467485841),(1482,2398328957001978265617),(1484,10551929453568162258958),(1490,1589806406348177440),(1493,792729753027223687),(1494,129205167055002),(1496,8486322025257252274310),(1498,936862535235526815),(1503,1058470171071824010),(1504,106114214731921),(1505,106115020095641),(1507,12483739702),(1514,12550750355),(1515,86871888756769),(1524,788210208669253766),(1527,7711671320714378879023),(1528,968376734960574611),(1530,11031603344631304355874),(1531,8855432564711244300430),(1535,1035927976296177703),(1537,716156463526002778),(1544,12617969311018801094687),(1545,106115020071065),(1550,279805884750272098667825020966),(1556,788217906391621767),(1567,69520872336584250657857686),(1568,7084391984856363483200),(1569,8486466157489234174016),(1571,87421443252359),(1576,716157561896435770),(1580,102265051127866),(1582,132506923630768),(1583,968361891486474387),(1596,8670987641421523443850),(1601,96768768532615),(1603,12987016787981905813536),(1604,13577348635934797389872),(1605,111225640025577860217970735),(1609,279803768576604373966018437152),(1611,15704768542),(1612,12483543070),(1618,136353804386393),(1620,1914087023150120998),(1623,127004197142558),(1624,1053956125748215946),(1625,98967590600800),(1630,8855364996965891448886),(1635,7600878300365559554063),(1640,108202698242195238399959087),(1643,579425459516324627911827079302),(1648,8892389113697733558444),(1649,106115221414045),(1652,1117010367815032890),(1657,129205167063215),(1661,702640713217318928),(1668,9150548930945954291766),(1675,8486430102296889712670),(1676,58035339139943329654644769),(1682,4464580488031405129753),(1685,8486430115490425069607),(1688,86871620321313),(1689,9150422813660022513722),(1692,9150620988537844391975),(1696,100949106358957323512569887),(1697,11437373169657520111647),(1699,11806425149670160719904),(1706,106114617442449),(1707,14362820694),(1713,102815075917981),(1715,747805852612901954708832616486),(1717,123617129618052973334986786),(1718,932347937874485393),(1720,8486367051903113371681),(1727,1085496716705767594),(1731,10588940058399664103456),(1733,11437733493362508881970),(1742,14765465781),(1743,299615645461932311582263738393),(1748,132506923434160),(1755,105563317993505),(1756,134156593750109),(1759,932341891634348167),(1760,14508844000472858901004305),(1762,96768164479022),(1768,932341341542989959),(1782,4888645084745856537483413293563936),(1783,15704752156),(1785,1917024),(1788,15705047104),(1803,1916995),(1806,1523808),(1807,12483428368),(1809,12886425664),(1811,963870381855465495),(1816,102264380407942),(1820,842257802512646278),(1821,106114617417873),(1826,58035339135439730027274273),(1828,842259452384034912),(1831,702640713217089569),(1832,864776896872423488),(1833,93698650647388621143105574),(1834,113643491624268673533354039),(1836,13208332681419566997542),(1841,74960116241692341310070841),(1846,7637740263871517638790),(1849,6862891410292029530143),(1853,16644915320),(1854,15705358438),(1859,12483493912),(1865,15436562534),(1866,15704719384),(1873,106114483200145),(1874,102266662387880),(1876,106114483216529),(1878,927820694115704847),(1879,91282754745880577390796838),(1880,8855139800492855271457),(1882,1117025214511497416),(1884,13825949774),(1885,968370137823649937),(1886,64684246680382504472526987),(1888,842260551761551505),(1889,34155991763778151293124625),(1890,788217356233130129),(1891,8855279415932480438384),(1901,105563720204321),(1905,1080977166776877137),(1907,8855364983771751915550),(1910,96723215973969593341706272),(1920,842269349062525062),(1921,96720965439677298989531168),(1922,1058467422225785007),(1923,8855473083357954695207),(1927,594269252609454745176567570470),(1928,255039526444008785631066185753),(1933,4665484102188652763256395961466894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea40fd8a550a91 0xdec434878715ca 0x1d8c443889106ee 0x1f423f84a30292) (w 0x35fc38e899706da 0x2bc08b82891102 0xf8c1f482490ae6 0x5d401988891036)) (q (w 0x5dc013888080fb 0x5d408b828900fa 0x2242013ce1702da 0xcc12988891626) (w 0x256a03ec3e907c6 0x1c7c33886bf1ca6 0xfa41f182491626 0x2be013888d05c6))) (q (q (w 0x224405780331111 0x2be40d886904a6 0x1c7437488fd110d 0x5b405280ae822f) (w 0x94c2c18890815f 0x241423f87290bb2 0x91c01d8573176a 0x29d43918bb105b6)) (q (w 0x2144323888b053a 0xfa41f188850c96 0x9c446888906aa 0x1f2057c0af015a) (w 0x1f2c0b586f5129e 0x9c446822b015e 0x224408b8b1280fb 0xfa41f283e304a6)))) (q (q (q (w 0x2204013888d1112 0x20da013c03300fa 0x71a013c02704da 0x1b344ac83d50036) (w 0x1f601f88708037 0x502057c1390bcd 0x148c10c41178472 0x2e940ab413982d2)) (q (w 0x14b45884141840a 0x105a0abc0270a5e 0xad423885230a4e 0x2d340e141698116) (w 0x2d820b5c027038e 0x39644004015802a 0x2eb20b6c21f044a 0x21ea0bacb0f02f2))) (q (q (w 0x24543194177862a 0x48e0918ace8313 0x48c0c8cec7159d 0x3ac42a341238012) (w 0x9240ae419592ca 0x2c651180b08343 0x76567822b0039 0x18cc2a3833b02ad)) (q (w 0x1a1c20c89250e0a 0x26fc49e8af90d16 0x7cc0abc133161e 0x212446d887b0396) (w 0x9c00241a591ea 0x6ae0138666800b 0x196a0d6c02713c9 0x9c32f41af804e))))) (q (q (q (q (w 0x756013862e8367 0x15720f3c0270cc9 0x9c11141f5804e 0x3c601380f083ef) (w 0x131a105c027091d 0x9c00b4219804e 0x88e0138498802f 0x7a113c02707d9)) (q (w 0x9c08d401f804e 0x9e013805e8237 0xcc202fc1bf02f9 0x3464722417d890a) (w 0x78623481e0845f 0xba11bc2371759 0x6bc0d6402f89ee 0x29c2d58bf6835b))) (q (q (w 0x1cc0da8121045a 0xf843b640738c82 0x1f6a090cc1313a2 0x39cc3e3407580ea) (w 0x338c6ce82a0835f 0x2c0078044836b 0x3e5178eae8017 0x21dc3b782051199)) (q (w 0x8e66b888cc808b 0xac211fc77d1c39 0x8a4174409f813e 0x3b40a7820917e2) (w 0x2afc71840ed957e 0x3b4104872118be 0x53e052886081db 0x34c1584147828e)))) (q (q (q (w 0x2b405081da8483 0x1afc39281968143 0x151c0de870f0c02 0x6f614982b0832f) (w 0x2c8a126c52b166d 0x7c570424f88fe 0x3260648014803f 0xac212bc1750561)) (q (w 0x241c0ba425b9e06 0xac2077c2b101de 0x53c6fc4175975a 0x1a3c362801684bb) (w 0xbbc08b40178d02 0x24bc45c425f890a 0x476179811c84cf 0x219a005c0110015))) (q (q (w 0x45a008c833018a 0x24c5be40c585e2 0x45e4a08b988127 0x6ae12281ab0e29) (w 0x1e1211fc1bf047d 0x44c42c426b8196 0x12c4404426f90ce 0xbb40a0421f843e)) (q (w 0x1764159833e8283 0xdf41bf83cb1912 0x304441942778b06 0x44c38289c104da) (w 0x4fc1158d5719d2 0x216442b85210a4a 0x389c0dd8a8c84f7 0xeb4115826d0316)))))) (q (q (q (q (q (w 0x9ee13d864b0762 0x2c7213ec7050225 0x33a40ab427f8dce 0x215c42d822b1aae) (w 0x2164433826d1066 0x125c176866c82af 0x9b40ce81568507 0x195a0abc1a704f6)) (q (w 0x10a40b040b5816a 0x389a0b0c5c11312 0x271c1a042858456 0x9b45e381bb050a) (w 0x55e13d81570c96 0x388a04bc0970561 0xf520abc23f02ae 0x96442941bb85d6))) (q (q (w 0x6ee1b981ba847f 0x29c467082b702a5 0x1d4c10a812082a7 0x2c17d81088243) (w 0x77c4e88c1307c2 0x4260a388ce8017 0x7bc0e483af0d09 0x205c5968806828f)) (q (w 0x389c3b481eb092a 0x160c1158e3b1aae 0x3a4c567805f027e 0x192c1298033090a) (w 0x17e24282670316 0x3b8c24b80e71c3d 0x26fc49e83fb08fe 0x8ac6ab8e2703d6)))) (q (q (q (w 0x22e41298485159e 0x1214325805f107a 0x39e11281aa80bf 0x28bc2c1890d0595) (w 0x39c7498acf027e 0x32a2097c12f0382 0xd8404386bb01ce 0x4fc5178a390b06)) (q (w 0x4bc0c5ce93159e 0x61c0c183b10766 0x4be32586450b46 0x6ae099822b1aad) (w 0x21c041831f01cd 0x160c0a383610ade 0x3a4c567813f145e 0x70c34589a11556))) (q (q (w 0x168c242812f0356 0xcc02f82b1029e 0x12145e3864b0c8a 0x4860908bd680bf) (w 0x484097c1df1aa9 0x17c0f681f1037e 0x4840c582b08243 0x4cc0a785a30066)) (q (w 0x1214024822b0b52 0x61c02f864b0c8a 0x99c1d983b10306 0x34c40058bd68243) (w 0x252005c1bf025e 0x8ac2d481330066 0x2c15884850092 0x22fa04ac05f0c96))))) (q (q (q (q (w 0x1d3c504412f8066 0x51423d83fb09c6 0x4fc02d81eb0352 0x1dc0458eb9159e) (w 0x2540978249028e 0x12411585a90266 0xac40908253090a 0x387402f864b0016)) (q (w 0xd941848ea48017 0x2f1c03385c10126 0x2c0a7805b890a 0xd7c19b81f68017) (w 0x144124808706c2 0x304c1cc885c80a3 0x440b3878315ca 0x6fc42b822b1aae))) (q (q (w 0x2c1298859090a 0x460a7803304be 0x71a02fc00b02b5 0x256435f81c300a2) (w 0x138428d826e812b 0x1c3c1158d5719d2 0x69c42b80950df2 0x17c42f82b104a6)) (q (w 0x2c24288330022 0x304c75240118066 0x2dc02fcbc11d46 0x440d781f10ebe) (w 0x2e00581bf10b2 0x18d2008c06f0195 0x6cc33b406f86f6 0x37c039408d811a)))) (q (q (q (w 0x288c0da81b7069a 0x38c01c8ce30122 0x2fa40cf8c291906 0x97c00381db02fa) (w 0x12144c780ad01a6 0x39b2039c2530066 0x3a1a048c0d3000e 0x92c0cf8d2500be)) (q (w 0x2e0422282a301fe 0x3aa46aa80e5013a 0x3a4c1158d57027e 0x2c64c88610066) (w 0x1cc76182b080bf 0x3a4c2c1805f1c3e 0x8ac6ab84f50066 0x38740058c9910c2))) (q (q (w 0x2cc5be40b7827e 0xcd403981530167 0x218464c80b7159e 0x320c0ed40738016) (w 0x1214056809105fa 0x1cc2428bc6816f 0x34e0058c9880e7 0x37e37c86bf0341)) (q (w 0x2c5409c87f9004d 0x355c27a83ff0c56 0x3a4c24385830456 0x1cc0d38eb9159e) (w 0x9e0198e1d027e 0x9c00ac0b30029 0xac2013c86100e6 0x9241644073955e))))))) (q (q (q (q (q (q (w 0x1d543da808105ca 0x3262071c7ab0f72 0x2e013800b041e 0x1d7c43381d310bd) (w 0xcac74340e58f06 0x39432588c71d26 0xcc0138211003a 0x387a072c00b01a6)) (q (w 0x844072801d092e 0x94c013800b01a6 0x1bc433400b9c3a 0x16c005401d8f06) (w 0x2c944c7400b829e 0x1dc0ec40278122 0x1be14e82b080b7 0xac2055c0ab0561))) (q (q (w 0x29c15840e584a2 0x3fe17c82b0814f 0xac204dc09b0561 0xbdc15840ad815a) (w 0x4be16183128243 0xac209cc9f70561 0x2fa415841459762 0x53e61482b0828f)) (q (w 0xac20adcb310561 0x2ed4158418398f2 0x62e6e882b0830f 0xac20a9c2c302a5) (w 0x3c14158410f821e 0x6ae6aa82b0833f 0xac209dc13b0561 0x1ac15841af87c2)))) (q (q (q (w 0x6ce67982b080d7 0xac20dac2af0561 0x29d415841b79d76 0x70676282b0837f) (w 0xac20dcc1b90561 0x30c15841b18362 0x71e10d82b08187 0xac20e9cbab0561)) (q (w 0xc4415841eb846e 0x7be19182b083db 0xac20f8cdbf0561 0xb0c0c641f78686) (w 0xa601482b0831b 0xac2016c02d0561 0x3c04158415f82be 0x47608e82b0841f))) (q (q (w 0xac20f4c1e90561 0x18c1584007800e 0x5960b282b080c7 0xac200dc01b0561) (w 0x284158421184be 0x24604882b08143 0xac2062c0c50561 0x9c15840b7816e)) (q (w 0x85611585a8804f 0x12140be80b119c5 0x11f401385b103be 0x25bc01b803915be) (w 0x904050809103b6 0x2c0ef8485015a 0x28c3f4402781a6 0x25bc02f804b02b2))))) (q (q (q (q (w 0x9242c18d250f06 0x216442f886710c6 0x2c0ef8027042a 0x4bc1ef403781a6) (w 0x5640518233046a 0x7ec74387af12de 0x17c12487691a4a 0x3a4c70e864b0b06)) (q (w 0x77c01b813f159e 0x9c069800b042a 0x6bc5e18ea4804f 0x387470f82011d0e) (w 0x2c0ef82110356 0x2f0c5e08ea4806f 0x34c754800b03be 0x2b3c0638e868073))) (q (q (w 0x387a025c249027e 0xe475c8acf0176 0x3a4c00582150096 0x54a013c027006e) (w 0x77c00a80b70166 0x94c01380d30016 0x762005c03310c2 0x8ac0ef81d70e9a)) (q (w 0x12140058bc6804f 0x2c0ab8c988017 0x34cc499801c806f 0x216407681b718b2) (w 0x82402680e0803b 0xb6c62c847f1b8a 0x265c1ea854715de 0x39543a387450d9a)))) (q (q (q (w 0x1d7c00e801910aa 0x67442788590506 0x219c2c1800b06aa 0x7601b80ad10be) (w 0x77c06c814f0121 0xdc1aa800b003a 0x249c1158ce8803b 0x2c1aa819d109e)) (q (w 0x11fc2ec403990ce 0x1d0c1fd8a1908f6 0x3954147804b928e 0x8ac10a820510aa) (w 0x7412482e30072 0x219c427819d0b06 0xd5442c885f10c6 0x76234800b02ae))) (q (q (w 0xd72026c00b1c45 0x1ebc35f82091672 0xf041d58e1f0e8e 0x160c3a882831caa) (w 0x230c27a864b06ee 0x192c11580191d26 0x2b41aa804d003a 0x99202fce1d006e)) (q (w 0x17c0ef8091029e 0x17e01b83550016 0x6427a89271d25 0x2b3c1bb83550456) (w 0x24670e805f009a 0x160c04e804b0c69 0xb8c5178e93017e 0x2b3c1bb83550016)))))) (q (q (q (q (q (w 0x387410a84f50c96 0x7401b805f0122 0x51a00ec13f009a 0x26c0e08c47026e) (w 0x73c14187830ebe 0x12e42f823f0b06 0xa0c60181c11c3d 0x3a4c6cf85831d0e)) (q (w 0xddc025864b1d72 0x741aa8007009a 0x3294008404b806e 0x3872008c8a90f1e) (w 0x51a025cacf0096 0x70405f405f80c6 0x7f40a7805f026e 0x2460ef800b0406))) (q (q (w 0x4dc0eb81c1031d 0xffc008814f0ffe 0x23344688897121e 0x85402683770122) (w 0x2c02581df0456 0xdc1aa8007003a 0xebc0884011827e 0xb8c124803912b6)) (q (w 0x3a4c4b186c51262 0x1341bb8acf0022 0xb0400286de8073 0x112c35f86e9096e) (w 0x154044871f0e3a 0x30740388a090c96 0x21ac62185830492 0x21dc438887b04aa)))) (q (q (q (w 0x16005884f0fd6 0x214c1e783ab12f9 0x1d1c1ff86cd0d7e 0x160c1248e55128e) (w 0x3a4c56784f506ee 0xe41158215000a 0x12e2d1801d0022 0x112c27884f90359)) (q (w 0x251c0968135010a 0xffc38d857119a2 0x2ffc44b890f05c6 0x1ff446488cd11a2) (w 0x85400283770096 0x168c1aa80390456 0x1609f8011003a 0x58a008c161030d))) (q (q (w 0x142e08011093e 0x12846d44011806e 0x13d400f847f0912 0x21dc438886b1886) (w 0x76005884f0fd6 0x7e27a824f15dd 0x1b2c4cb80399c3a 0x4400e837702e6)) (q (w 0x1411580190b82 0x17a008c355034e 0x7b40a78e4f0d3a 0x38740ef820303fa) (w 0x1c0058011009a 0x4fc1aa8037000a 0x8ac01c80188023 0x265c1bb85c106aa))))) (q (q (q (q (w 0x1402681730d96 0x58423d401d827e 0x12e251809d0073 0x7401b800b017e) (w 0xc2c44d4037800a 0x40202ac7650126 0x19c02a8a5b120a 0x251a02ac377042a)) (q (w 0x31742c08eb907fe 0x13d4749824900aa 0x153410a83770016 0x4401b8e1d02a6) (w 0x4fc026801d000a 0x2e34e81f8800b 0x12008cc4304d5 0x7a002c03304a6))) (q (q (w 0x7a00ec1731332 0x128c1384037932e 0x1561068150809b 0x77c031800b1b6d) (w 0x14430400b8136 0x17e66b8406800b 0x2f1a031c14d0291 0x11a40314005800a)) (q (w 0x16136800480c7 0x29400240718752 0x72c07788b2810b 0xf24424822b0fb6) (w 0x1740024089800a 0x1be037800480bb 0x12048c0d50009 0xed4002409b8336)))) (q (q (q (w 0x28e0c980048143 0x12052c1990009 0xeec00240b1876e 0x2de0de80048167) (w 0x1205dc1050009 0x1c43f340bf93d2 0x34e09c8004818f 0x314206acbd50009)) (q (w 0x310400240d980e2 0x3b60c1800481c3 0x359a080cb490009 0x1c41e3410580e2) (w 0x4de7248004825f 0x1209cce390009 0x96c002413f9d82 0x43e0878004828f))) (q (q (w 0x120a4c19f0009 0x42c002414d82f6 0xf601e80048217 0x12092c1250009) (w 0x6d400241518366 0x55e152800482a7 0x120b0c23b0009 0x6fc002417b87ee)) (q (w 0x60e038866282fb 0x12074c07101d1 0x30c00241298252 0x63e16680048187) (w 0x120c9c1eb0009 0x7dc002419983de 0xfe01f80048337 0x12015c02b0009)))))))) (q (q (q (q (q (q (q (w 0xb400240298052 0x6766b18004805b 0x120cfc22f0009 0x83c002415f82be) (w 0x1b6038806c8357 0x1208ec11d0009 0x35b400241ad83d2 0x6ce4ee8004835f)) (q (w 0x12001c0030009 0x5d4002407d80fa 0x6d612b800482eb 0x142002c0ef0009) (w 0x1c404a405180e2 0x25618c813a80e3 0x6c2077c12103a5 0x3d445240ff81fe))) (q (q (w 0x275427a87df11d6 0x101a07ac0190486 0x2ac0f881218076 0x395400d87468277) (w 0x8c2c180e50266 0x39f40d5810d06ee 0x208412e8c970456 0x2dc015818f11da)) (q (w 0x6e0378e7b00de 0x25d40af80ef021d 0x37ca011c08503ca 0x2cc011806f0036) (w 0x8e3238eda8037 0x22443d402b8212 0x1bc05080208113 0x2ac09040a18036)))) (q (q (q (w 0x2c406a8091038e 0x33c06e817a8167 0x1dc0ab80b100ba 0xa5a05bc179038a) (w 0xb6c23d847f0c5a 0x71c0ad80ab0076 0x286405880bb0122 0xb40cc868d0d0e)) (q (w 0x2c402e80948077 0x1d5c04fc09f018a 0x5c43e485830506 0xb401d80b70fae) (w 0x6c04280a10112 0xee05081990166 0x2cc042809f12e9 0xee0cc80a10076))) (q (q (w 0x6204fca6301d9 0x2ce0da80a18456 0x19640348149088d 0x35c13485bd01a6) (w 0x28640a880b105b6 0x27c03780b30d1a 0x2d4c02e80b080d3 0x1dc03f8157018a)) (q (w 0x147c6c3407f80de 0x20e403f8813038a 0x5e40348cbd107a 0x19b416d815080d3) (w 0x3b9c0b887c90b06 0x21404480690fae 0x107c296822680d3 0x15bc2a4854b0266))))) (q (q (q (q (w 0x2aac382831b06c2 0xe2405884511342 0x91c16d868b0d0e 0x4040be80b3090e) (w 0x213443f88a5118e 0x23843ef802911d6 0x1bc042808900d2 0xec00d809f0a9a)) (q (w 0xddc57c80188053 0x208464b822b0636 0xa473d802104ba 0x9fa014c01b02f2) (w 0xce458086f50a3e 0x121c1ff80c30266 0x1d4509897509ea 0x8540aa82391db6))) (q (q (w 0xa41158049007e 0x1400c40298076 0x21411589d910e2 0x32ca002c83f1be6) (w 0x3140ab80b100ba 0x4dc04b8df300de 0x8ac01f81e512ea 0x6c01487d3000a)) (q (w 0x3342c5400584a6 0x54c01e8561012a 0x4740378a710b82 0x52a014c0050037) (w 0x57c0d480ab1526 0x24407f810a8077 0x664010818f0076 0xee0028029023a)))) (q (q (q (w 0xc6c0e389b11b15 0x51c05880d50d8a 0x9340cb403d86ee 0x4cc27a83770672) (w 0x227c73e8e7b01e6 0x64010825d1042 0xa401d8c970456 0xee12980291be6)) (q (w 0x77c08481650045 0x9b400280290076 0x8e11580f6800b 0xa5a014c37702c1) (w 0x61c23f80850036 0xa400380ad0326 0x1c3c38486cd1432 0xb6c035822b12ee))) (q (q (w 0xb40ba80a502b6 0x66c18c818b187e 0x61c23f806f028a 0x1400380ad0326) (w 0x6c01e807c8037 0x14035822b005a 0x209432c401b80de 0x35c2b085c70a0e)) (q (w 0x29c0ab80b100ba 0x56c00d809f045a 0x1bc0038175014a 0x41c05a4007800a) (w 0x2b4658822b00e6 0x6c2ab81628037 0x2b402f813b1962 0x1400381990456)))))) (q (q (q (q (q (w 0xa607480ca8037 0x1cd2016c1b90359 0xf544be842d02da 0x1b3435f89c1120a) (w 0x1c141e283c30abe 0x44c5aa813d0e1e 0x9741bb80210636 0xee27a8e7d07fe)) (q (w 0x1fe4078870512ed 0x33ec29885350912 0x37bc623814f0076 0xb4051809b0252) (w 0xffc27a80291d2a 0x208444f8e7d1cf6 0x6c011822b0032 0x37cc0028085000e))) (q (q (w 0x67c06c4007800e 0x940ec814f0037 0x77c042819d0016 0x94c1368005000e) (w 0x1e1438848800b 0x12005c01110fd 0x1ccc13b40058066 0xaac5fa81048023)) (q (w 0xab45fa806c8047 0x12c40118d46805b 0x1fba011c2e30376 0xb8c2588023005a) (w 0x88410f87ea8077 0xfe0b78a0a807b 0x57427d837b0311 0x764047813880bb)))) (q (q (q (w 0x1a6104819c80bf 0x4e4106808f1d79 0x1540ec406b80be 0x21ea02ac08f03ba) (w 0x2f43c440038006 0x564009406d9a56 0xc404e81f91b6e 0x77c0d981d703b2)) (q (w 0x20fc01787808027 0x45a018cadb1e36 0x1f6c10988491e0e 0x74413081ff1926) (w 0x329401980471686 0x94c002822b0032 0x1e14017887680df 0xbe3e4887110d6))) (q (q (w 0x225a01fc08b007d 0xfc3c4889502ce 0x1f7c07480d080e7 0x1dec3e987c51a2e) (w 0x324017807300eb 0x1bc115801911b2 0x2d0c0d38005008e 0x3c4443b402f84a6)) (q (w 0x1e143e4883510d6 0xbe136802e80df 0x1ce3c483751071 0x2a03ec2531059) (w 0x2e3c2887701be 0xcc03782531685 0x2a2a037c047000a 0xc6c018407f82fe))))) (q (q (q (q (w 0x14045807d0002 0x5a018c8d90032 0x45c35e89b10106 0x34ac039806500da) (w 0x22643f887891072 0x8ac00c88d90062 0x11c01780050066 0xcc03a401780de)) (q (w 0x1fc3ed80670f86 0x1f14115801911b2 0x11c03780170ef6 0x5e002802f034e) (w 0x5e00b802f0285 0x532017c19d0049 0x28c02a80270012 0x2a004c0251b6e))) (q (q (w 0x64129887f0066 0x2e41a80050456 0xe00180e103b1 0xd2005c26d0015) (w 0x73442640258406 0x130420f891303ea 0x324c134866d1222 0x24c41718917090e)) (q (w 0x265c3648a190d8a 0x23d2013c9630d96 0x21243cb823d0052 0x9840d381ff004e) (w 0xcc1308025000a 0x2d0c2d1800b000a 0x96115801904a6 0x20fc013c12700fd)))) (q (q (q (w 0x9c41c40318f1e 0x23b40188c930f12 0x8ac00c8009194a 0x1401282531686) (w 0x2e00a800b002e 0x227c74a83ff0051 0x69c0198e7d1cf6 0x6400580091042)) (q (w 0x9b400b82530456 0x21c40b3886e8013 0x64005c7c90f0a 0x146c516401584da) (w 0x1384003854706be 0x26c44e08925132e 0x6436286c70d96 0x59c0608d24800f))) (q (q (w 0x1e5c47a88e71e0e 0x258c16d87db1092 0x6413080071dda 0x94c5a18ca511b2) (w 0xcc1368005002a 0x47c43f40158456 0x1e1441a887b10ee 0x213469c8388802f)) (q (w 0x17046d48b2305b6 0x1f4c00e87de804b 0x1da2013c5c10f8a 0x94251876b02ce) (w 0x1e6c6f68752804b 0x2c0138b95004a 0x236400c85c1194a 0x5411580631686))))))) (q (q (q (q (q (q (w 0x2413680050066 0x8743878114802b 0x39ec6f9831b00e2 0x69c0008e7d042e) (w 0x59c41f4001800a 0x325c0008781107a 0x236400c8ca50016 0x94c1158033002a)) (q (w 0x282000c04704da 0x94c1368005002e 0x36e4564400b8066 0x17435e8601132e) (w 0x8ac00c887102ba 0x94c43f87850016 0x20d401988770492 0x2e12e800504da))) (q (q (w 0x1a40d086b70329 0x258c54188e711ea 0x2d0c09380071dda 0x98465280010016) (w 0x6400282530066 0x1e4a003c26d0456 0x1c3cd8797124e 0x2d0c0198005194a)) (q (w 0x8ac005826d04a6 0x1ddc17089b6800f 0x68418740159a72 0x1b2c23f89b1132e) (w 0x540b98b230d8a 0x5600c85c1024e 0x543cd801d0f1d 0x12c2e08019194a)))) (q (q (q (w 0x2d0c00080050456 0x2c136803304a6 0x20fa00ac0070012 0x1d74591847f00ae) (w 0x249c424804b0b82 0x2114426822b1a12 0x400280150f02 0x9b401982531686)) (q (w 0x2fba00ac00b0012 0x60427d89b7032e 0x26c473d82170a56 0x64093835d0caa) (w 0xc6c115800504da 0x3a5401080fb01e6 0x2413682531686 0x1c01980150016))) (q (q (w 0x1c1368820800f 0xbc0004007802a 0x6042800703be 0x8a003c0810665) (w 0x249a004c6c506de 0x1f6c3ef800b89ea 0x1f240b887d30fae 0xb84057875c802b)) (q (w 0x2c3a00bc00505b6 0x1a1c4d8801d80a2 0x8e09981a7000a 0x1aac4d0868f0039) (w 0x4cc0d380050d4e 0x304428d8112803b 0x13d403886f90e1e 0x21bc11580190266))))) (q (q (q (q (w 0x20d4438887f10ee 0x94c0198005034e 0x8c00e8008804b 0x34e446a8a11136a) (w 0xb8c47088eb1022 0x44a004c133000a 0x2c3c46688bf0a42 0x1b2c3438023132e)) (q (w 0xddc4b18a0b0d8a 0x8ac00c81330012 0xb8c12980330b46 0x10a004c005004a) (w 0xb8c41c8cbd0236 0x262a00ec8410fca 0xb8c10c8a0b0022 0xa615982748023))) (q (q (w 0x8c41fd850f01ce 0x5ac23d8521030a 0xdfc1be847f0386 0x2754493831d06ce) (w 0x21c041822b0032 0x168c0d3801100ee 0x21043f2800505c6 0x464268583107e)) (q (w 0x1d1c089852d03a9 0xfec014402f8e1e 0x79c23d80e70462 0x8646a380770106) (w 0x1244246802f0d9a 0xc741bf837d08fe 0x27540958131124e 0x74008822b0032)))) (q (q (q (w 0x20f4422884d0b06 0x243f28841107e 0x168c0d3802505c6 0x261298033000a) (w 0x94c00480150141 0x9f2004c0050066 0x69408b85210046 0x72c4738f070032)) (q (w 0x23d43e088c311a2 0x69c3ed822b1092 0x94c0198009000a 0xffc0b4400984da) (w 0x23ac46388a50266 0x8ac00c8005109a 0x225a008c03304a6 0x5cc01f86cb006e))) (q (q (w 0x562e0813306ee 0x36a4075809914f9 0x170400282db002e 0x350429180f4802f) (w 0x5c10c86eb0df2 0x1f94129822b0032 0x20e4422883f1082 0x5441e8005198e)) (q (w 0x1411580190022 0x18dc3bb40118066 0xe200ac2db05c2 0x28443bb80770946) (w 0x34e409980151b82 0x2ffa00ac5c1109a 0x26c44cb8d43003e 0xddc0b986c50d96)))))) (q (q (q (q (q (w 0xa9c09740178b82 0x143c1bf837d1cc6 0x40c2958b230b16 0x1e8c04981a90cae) (w 0x21043f282530b82 0x68c13c8eb4803b 0x20fc01985c1003a 0x76129822b13aa)) (q (w 0xb6c17086370eb9 0x6400a8017003a 0x1401280110456 0x2412980330b82) (w 0x5c401380a08023 0x2412980110f92 0x160c787400984da 0x6140e4401190f6))) (q (q (w 0x98c38f818312b2 0x35ac38a82450ade 0x304200ac37106f2 0x1bcc07e81d5097e) (w 0x124424686a7124a 0x5416f86ad0592 0x9242c18a51034e 0x5609984f5000a)) (q (w 0x12d42b7874f1821 0x8c438a81e7048a 0xdc41bc81a71ad6 0x4cc002824914a2) (w 0x1b5428d80da802f 0x1cc44e089971822 0x256a00ec1330e52 0x1764156844f0082)))) (q (q (q (w 0x5c16f801d1912 0x160c00a80870106 0x5600284f50266 0x362e0800d0cad) (w 0xcc11c80151db5 0x168c3f5887310e2 0x5dc1298155042a 0x88a00ac009001a)) (q (w 0x286464585d9089e 0xa041fe86bb09e2 0x243c38d835f14a2 0x2324019823917fe) (w 0x540f9837705c6 0x1244ba80b90266 0x5dc1298155042a 0x560028009001a))) (q (q (w 0xb244ad80530119 0x4d409683ff0ce2 0x395452889470e8e 0xb8c27a82490b06) (w 0x32bc3e987d702e2 0x5dc00a87bf0f92 0x141298155001a 0x1244ba80b9034e)) (q (w 0x261368009042a 0x45459a400d84ba 0x13d435e89b1132e 0xddc00c831b0de2) (w 0x39ec11580211be6 0x20841298009001a 0x50c0048c970012 0x24015400d8012))))) (q (q (q (q (w 0x1543814009801a 0x360918c470322 0x77c009896f0035 0x1dc243899e8027) (w 0x76436d87f3018e 0x311c106800500aa 0x5600c8001027e 0x26c114822d177d)) (q (w 0x15400a87fe802f 0xc1718017002b 0x311c09f822b001a 0x240008005041a) (w 0x924008401d8066 0x20d443b887f10d6 0xb421f81e08023 0x9a42cb8273067a))) (q (q (w 0x258c01e800f058e 0x19c45008a1907a6 0x1c14384855b0d9a 0x2a0c05485bf0e1e) (w 0x1a007c01100f2 0x1ef446387770a62 0x2272003cd39114a 0x160c2988997190e)) (q (w 0x258c33680e30d96 0x2114316893106ee 0x3c2df8ead0b06 0x2a0c2d1800709ea) (w 0x640c6801100f2 0x7400282530456 0x81c0ce40078066 0x1c027400f8002)))) (q (q (q (w 0x2a0c03c822b0032 0x3c0198005003a 0x13d452840078012 0x464124858306ee) (w 0x1c440018125001a 0x6cc06c86db139a 0x27427981db03b2 0x141068c47027e)) (q (w 0x4601980090002 0x160c24b8e510fc1 0x21dc43f887b0ec2 0x760028a8310e2) (w 0x9cc1b786710075 0x5043f0807b0e1e 0x1ddc0f183330a92 0x23844088d390f7a))) (q (q (w 0x29ac3b7401f909a 0x1c3c2c186cd108a 0x7c27a8aef0b7e 0x1ddc030800a803f) (w 0x2a0c00f8949092e 0xcec10587368017 0x249c088866d0986 0x1dac4668bff01f2)) (q (w 0x20fc46a89d9121e 0x168c0d3800b1192 0x3c00e822b0032 0x1412980111506) (w 0x2e00480070066 0x1ee4298871914d5 0x23443e0877311ea 0x8ac00588c31092))))))))) (q (q (q (q (w 0x140038011003a 0x2400782530066 0x17c04d8128800f 0x41068c47027e) (w 0x1a6c410400b8012 0x460108e7b042e 0x1c0058a8304ba 0x1e019800504a6)) (q (w 0x36000822b0019 0x6c0008c470029 0x311c006800305c6 0x4c1158033000a) (w 0x400381df017e 0x28c02d40038012 0x7e43b28079133e 0x4c00180451506))) (q (q (w 0x1c0ef82150092 0xcc0048001000a 0x2bb404789608007 0x1e000813f188e) (w 0x311c003801700d5 0xc0058001027e 0x1642c240078012 0x6cc32e8415046a)) (q (w 0x13cc0d7804d0946 0x311c09f8007013a 0xcc0048001041a 0xfd45b040018006) (w 0xc0048253001e 0xb843b840038066 0x94c001825d0022 0xe0008033000a)))) (q (w 0xc0fc81df0339 0x21413680090002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h59 h61 h94 h95 h97 h109 h112 h123 h125 h126 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4005,(R u1 Z9 1),(R u1 Z9 1)⟩,Z795,Z1768,Z2965⟩,⟨⟨Z310,Z4079,Z310,Z310⟩,(R u82 Z1008 82),Z2013,Z3437⟩,⟨(R u65 Z446 65),Z1222,Z2240,Z3741⟩,⟨Z628,Z1413,Z2647,Z3923⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u109 109),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z340,Z4110,Z340,Z340⟩,Z1069,Z2044,Z3500⟩,⟨Z518,Z1251,(R u61 Z2286 61),Z3794⟩,⟨(R Z670 u109 109),Z1442,Z2699,Z3943⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4042,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z912 82),Z1877,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z380,(R Z4128 u109 109),Z380,Z380⟩,(R Z1126 u94 94),(R u34 Z2128 34),Z3602⟩,⟨Z545,(R u18 Z1305 18),Z2448,Z3861⟩,⟨Z735,Z1503,(R u126 Z2781 126),Z3962⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4060,(R u65 Z231 65),(R u65 Z231 65)⟩,Z967,(R u98 Z1944 98),Z3321⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3670⟩,⟨Z594,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3903⟩,⟨Z778,(R (R Z1657 u95 95) u128 128),Z2904,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,Z1779,(R u126 Z2998 126)⟩,⟨⟨Z319,Z4091,Z319,Z319⟩,Z1023,Z2020,Z3462⟩,⟨Z471,Z1226,Z2252,Z3761⟩,⟨Z633,Z1424,Z2664,Z3928⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z3071⟩,⟨⟨Z344,(R Z4115 u112 112),Z344,Z344⟩,(R u18 Z1077 18),(R Z2058 u112 112),Z3540⟩,⟨Z524,Z1268,(R Z2298 u47 47),Z3826⟩,⟨Z701,Z1447,(R u61 Z2720 61),Z3947⟩⟩,⟨⟨⟨Z184,Z4046,Z184,Z184⟩,Z935,(R (R Z1903 u97 97) u109 109),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z385,(R Z4133 u112 112),Z385,Z385⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3617⟩,⟨Z550,(R u82 Z1322 82),(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨(R (R Z750 u31 31) u47 47),Z1606,(R u126 Z2793 126),Z3966⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z972 18),Z1958,Z3328⟩,⟨⟨(R u1 Z414 1),Z4155,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1199,(R u123 Z2216 123),Z3686⟩,⟨Z606,(R u123 Z1383 123),Z2594,(R Z3908 u109 109)⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R (R Z2910 u119 119) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z811,(R Z1794 u97 97),Z3015⟩,⟨⟨Z329,Z4099,Z329,Z329⟩,Z1048,Z2028,Z3467⟩,⟨Z498,Z1230,Z2259,Z3765⟩,⟨Z646,Z1428,Z2680,Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1838 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z349,Z4119,Z349,Z349⟩,(R u18 Z1089 18),Z2068,Z3559⟩,⟨Z530,Z1282,Z2333,Z3831⟩,⟨Z712,(R u61 Z1466 61),Z2745,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4051,(R u1 Z205 1),(R u1 Z205 1)⟩,Z949,(R u34 Z1922 34),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z391,(R Z4137 u112 112),Z391,Z391⟩,Z1167,(R u98 Z2157 98),Z3632⟩,⟨Z562,(R u82 Z1334 82),Z2525,Z3881⟩,⟨Z761,(R (R Z1629 u31 31) u64 64),Z2859,(R Z3971 u109 109)⟩⟩,⟨⟨⟨Z288,(R Z4070 u112 112),Z288,Z288⟩,(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),Z3339⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1211,Z2226,Z3716⟩,⟨Z614,Z1398,(R (R Z2619 u55 55) u59 59),Z3913⟩,⟨Z786,(R u98 Z1736 98),(R u61 Z2930 61),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4019,(R u1 Z90 1),(R u1 Z90 1)⟩,Z820,(R u34 Z1800 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z333,Z4106,Z333,Z333⟩,Z1058,Z2033,Z3493⟩,⟨Z512,Z1234,(R Z2271 u112 112),Z3787⟩,⟨Z656,Z1437,Z2692,Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),Z1852,(R u123 Z3100 123)⟩,⟨⟨Z353,(R (R Z4124 u109 109) u112 112),Z353,Z353⟩,(R u82 Z1108 82),(R (R Z2112 u97 97) u109 109),Z3575⟩,⟨Z541,(R u18 Z1293 18),(R u126 Z2374 126),Z3849⟩,⟨(R Z720 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z2751 u125 125),Z3957⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4056 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z961,(R u98 Z1937 98),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨Z400,Z4144,Z400,Z400⟩,(R (R Z1181 u95 95) u119 119),Z2170,Z3641⟩,⟨Z575,Z1355,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1653 u94 94) u95 95),(R (R Z2884 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨Z302,Z4074,Z302,Z302⟩,(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),Z3385⟩,⟨(R u65 Z434 65),Z1215,Z2231,Z3724⟩,⟨Z618,Z1403,(R u123 Z2634 123),Z3918⟩,⟨Z791,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2947,(R Z3997 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4006,(R u1 Z12 1),(R u1 Z12 1)⟩,Z796,Z1769,(R Z2990 u62 62)⟩,⟨⟨Z314,Z4081,Z314,Z314⟩,(R u82 Z1009 82),Z2014,Z3439⟩,⟨(R u65 Z447 65),Z1223,Z2241,Z3756⟩,⟨Z630,Z1414,Z2652,Z3924⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4025 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z341,Z4111,Z341,Z341⟩,Z1070,Z2047,Z3517⟩,⟨Z519,Z1260,(R u61 Z2293 61),Z3813⟩,⟨Z671,Z1443,Z2700,Z3944⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4043,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z914 82),Z1881,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z382,(R Z4129 u109 109),Z382,Z382⟩,Z1129,(R u34 Z2131 34),Z3613⟩,⟨Z546,(R u18 Z1306 18),(R (R Z2456 u47 47) u64 64),Z3862⟩,⟨(R (R Z747 u31 31) u47 47),Z1512,Z2782,Z3963⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4061,(R u65 Z232 65),(R u65 Z232 65)⟩,Z969,(R u98 Z1948 98),Z3324⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3680⟩,⟨Z595,Z1369,(R u98 (R u82 Z2583 82) 98),Z3904⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z806,Z1789,(R u126 Z3003 126)⟩,⟨⟨Z320,Z4093,Z320,Z320⟩,Z1027,Z2021,Z3463⟩,⟨Z486,Z1227,Z2253,Z3762⟩,⟨Z634,Z1425,Z2670,Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4029,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z3086⟩,⟨⟨Z345,Z4116,Z345,Z345⟩,(R u18 Z1081 18),(R Z2063 u112 112),Z3542⟩,⟨Z525,Z1273,Z2329,Z3828⟩,⟨Z702,(R u61 Z1454 61),Z2732,Z3949⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,Z940,(R u34 Z1911 34),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z387,(R Z4134 u112 112),Z387,Z387⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3618⟩,⟨Z551,(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨Z751,Z1617,(R u126 Z2794 126),Z3967⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4067,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z973 18),(R (R Z1979 u47 47) u55 55),Z3333⟩,⟨⟨(R u1 Z415 1),Z4156,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1200,(R Z2218 u111 111),Z3688⟩,⟨Z607,(R Z1388 u95 95),Z2604,(R Z3909 u112 112)⟩,⟨Z783,(R u34 Z1723 34),Z2912,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4014,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z814,(R Z1795 u97 97),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z330,Z4103,Z330,Z330⟩,Z1051,Z2029,Z3488⟩,⟨Z501,Z1231,Z2265,Z3773⟩,⟨Z647,Z1432,Z2683,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z901 82),(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z350,Z4120,Z350,Z350⟩,(R u18 Z1094 18),Z2076,Z3560⟩,⟨Z531,Z1285,Z2338,Z3832⟩,⟨Z715,(R u61 Z1467 61),(R (R Z2747 u119 119) u125 125),Z3954⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4053,(R u1 Z206 1),(R u1 Z206 1)⟩,Z950,(R u34 Z1924 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z395,(R Z4138 u112 112),Z395,Z395⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3633⟩,⟨Z564,(R Z1337 u94 94),(R Z2537 u97 97),Z3895⟩,⟨(R Z771 u95 95),(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4071,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z985 18),Z1988,Z3352⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1212,Z2228,Z3719⟩,⟨Z615,Z1399,(R (R Z2620 u55 55) u59 59),Z3914⟩,⟨Z787,(R u98 Z1739 98),(R u61 Z2931 61),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z825 u112 112),(R u34 Z1803 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z334,Z4107,Z334,Z334⟩,Z1063,Z2040,Z3495⟩,⟨Z513,Z1235,(R u61 Z2282 61),Z3789⟩,⟨Z658,Z1438,Z2693,Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),Z1854,(R u123 Z3101 123)⟩,⟨⟨Z359,(R Z4125 u109 109),Z359,Z359⟩,(R u82 Z1109 82),(R (R Z2115 u97 97) u109 109),Z3577⟩,⟨Z542,(R u18 Z1297 18),(R u126 Z2375 126),Z3854⟩,⟨(R Z721 u94 94),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4057,(R u65 Z221 65),(R u65 Z221 65)⟩,Z962,(R u98 Z1938 98),Z3317⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,Z1182,Z2174,Z3642⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨(R (R Z775 u95 95) u111 111),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2897,Z3977⟩⟩,⟨⟨⟨Z303,Z4075,Z303,Z303⟩,(R u82 Z999 82),(R (R Z2009 u111 111) u119 119),Z3395⟩,⟨(R u65 Z437 65),Z1216,Z2233,Z3726⟩,⟨Z620,Z1404,(R u123 Z2635 123),Z3919⟩,⟨Z792,Z1746,(R u123 Z2953 123),(R Z3998 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4007,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z797,Z1777,(R u126 Z2992 126)⟩,⟨⟨Z316,(R Z4083 u109 109),Z316,Z316⟩,(R u82 Z1011 82),Z2016,Z3445⟩,⟨(R u65 Z449 65),Z1224,Z2242,Z3758⟩,⟨Z631,Z1421,Z2653,Z3925⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z342,Z4112,Z342,Z342⟩,Z1072,Z2053,Z3536⟩,⟨Z520,Z1262,(R u61 Z2295 61),Z3817⟩,⟨Z681,Z1444,(R u61 Z2705 61),Z3945⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,(R u82 (R Z916 u66 66) 82),Z1894,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z383,(R Z4130 u109 109),Z383,Z383⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3614⟩,⟨Z547,(R u18 Z1308 18),(R Z2457 u47 47),Z3863⟩,⟨(R (R Z748 u31 31) u47 47),Z1514,(R u126 Z2787 126),Z3964⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4062,(R u65 Z233 65),(R u65 Z233 65)⟩,Z970,(R u98 Z1949 98),Z3325⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,Z1192,(R (R Z2196 u47 47) u59 59),Z3683⟩,⟨Z597,(R u123 Z1371 123),(R u98 (R u82 Z2586 82) 98),Z3906⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,Z808,Z1790,(R u126 Z3004 126)⟩,⟨⟨Z322,Z4095,Z322,Z322⟩,Z1038,Z2025,Z3464⟩,⟨Z489,Z1228,Z2257,Z3763⟩,⟨Z643,Z1426,Z2678,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z3091⟩,⟨⟨Z346,Z4117,Z346,Z346⟩,(R u18 Z1083 18),Z2064,Z3543⟩,⟨Z528,Z1274,Z2330,Z3829⟩,⟨Z704,(R u61 Z1457 61),Z2733,Z3950⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,Z941,(R u34 Z1916 34),(R (R u61 Z3149 61) u62 62)⟩,⟨⟨Z388,(R Z4135 u112 112),Z388,Z388⟩,Z1158,(R u98 Z2151 98),Z3619⟩,⟨Z555,(R u82 Z1328 82),Z2488,Z3872⟩,⟨Z752,Z1623,(R u126 Z2799 126),Z3969⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),Z3335⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1202,Z2223,Z3691⟩,⟨Z612,Z1394,(R (R Z2615 u55 55) u59 59),Z3911⟩,⟨Z784,(R u34 (R Z1729 u2 2) 34),(R u61 Z2918 61),Z3988⟩⟩⟩,⟨⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z815,(R Z1796 u97 97),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z331,(R Z4104 u109 109),Z331,Z331⟩,Z1053,Z2030,Z3489⟩,⟨(R Z509 u66 66),Z1232,Z2269,Z3774⟩,⟨Z650,Z1433,Z2690,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z351,Z4121,Z351,Z351⟩,(R u18 Z1095 18),Z2077,Z3561⟩,⟨Z532,Z1288,Z2342,Z3842⟩,⟨(R Z718 u94 94),Z1490,(R (R Z2748 u119 119) u125 125),Z3955⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4054,(R u1 Z207 1),(R u1 Z207 1)⟩,Z951,(R u98 Z1932 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z396,(R Z4139 u112 112),Z396,Z396⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3635⟩,⟨Z565,Z1341,(R Z2538 u97 97),Z3896⟩,⟨(R Z772 u111 111),(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3974⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4072,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z986 18),(R (R Z2005 u111 111) u119 119),Z3359⟩,⟨⟨(R u1 Z424 1),Z4163,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1213,Z2229,Z3721⟩,⟨Z616,Z1400,(R u123 Z2622 123),Z3915⟩,⟨Z789,(R u98 Z1740 98),(R u123 Z2940 123),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z829 u112 112),(R u34 Z1810 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z335,Z4108,Z335,Z335⟩,Z1064,Z2041,Z3496⟩,⟨Z515,Z1239,Z2283,Z3791⟩,⟨(R Z666 u109 109),Z1439,Z2696,Z3940⟩⟩,⟨⟨⟨Z139,(R Z4040 u109 109),Z139,Z139⟩,(R u82 Z909 82),Z1866,Z3113⟩,⟨⟨Z377,(R Z4126 u109 109),Z377,Z377⟩,(R u82 Z1115 82),Z2117,Z3578⟩,⟨Z543,(R u18 Z1299 18),(R (R Z2377 u109 109) u112 112),Z3858⟩,⟨(R Z723 u94 94),(R (R Z1498 u94 94) u125 125),Z2753,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4058,(R u65 Z225 65),(R u65 Z225 65)⟩,Z965,(R u98 Z1942 98),Z3318⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,Z1184,Z2185,Z3649⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2898,Z3978⟩⟩,⟨⟨⟨Z308,Z4076,Z308,Z308⟩,(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),Z3397⟩,⟨(R u65 Z440 65),Z1217,Z2235,Z3733⟩,⟨Z621,Z1407,(R u123 Z2640 123),Z3921⟩,⟨Z793,Z1754,(R u123 Z2954 123),(R Z3999 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,Z804,Z1778,(R u126 Z2997 126)⟩,⟨⟨Z317,(R Z4085 u112 112),Z317,Z317⟩,Z1021,Z2019,Z3460⟩,⟨(R u65 Z450 65),Z1225,Z2247,Z3760⟩,⟨Z632,Z1423,Z2655,Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R u123 Z3068 123)⟩,⟨⟨Z343,(R Z4114 u109 109),Z343,Z343⟩,Z1076,Z2056,Z3539⟩,⟨Z522,Z1267,(R u61 Z2296 61),Z3823⟩,⟨Z690,Z1445,(R u61 Z2708 61),Z3946⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,Z917,(R (R Z1900 u97 97) u109 109),(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨Z384,(R Z4131 u109 109),Z384,Z384⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3616⟩,⟨Z548,(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1525 u62 62),(R u126 Z2788 126),Z3965⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4063,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z3327⟩,⟨⟨(R u1 Z411 1),Z4154,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1197,(R u123 Z2212 123),Z3684⟩,⟨Z598,(R u123 Z1382 123),(R u98 (R u82 Z2587 82) 98),Z3907⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R (R Z2909 u119 119) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,Z809,Z1791,(R u126 Z3010 126)⟩,⟨⟨Z328,Z4097,Z328,Z328⟩,Z1039,Z2027,Z3465⟩,⟨Z497,Z1229,Z2258,Z3764⟩,⟨Z645,Z1427,Z2679,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4031,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z894 18),(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z347,Z4118,Z347,Z347⟩,(R u18 Z1087 18),Z2065,Z3553⟩,⟨Z529,Z1280,Z2331,Z3830⟩,⟨Z706,(R u61 Z1465 61),Z2736,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z190 u66 66),(R Z190 u66 66)⟩,Z948,(R u34 Z1917 34),(R u126 Z3220 126)⟩,⟨⟨Z389,(R Z4136 u112 112),Z389,Z389⟩,Z1161,(R u98 Z2154 98),Z3620⟩,⟨Z556,(R u82 Z1329 82),Z2513,Z3875⟩,⟨Z755,(R (R Z1628 u31 31) u64 64),Z2802,Z3970⟩⟩,⟨⟨⟨Z287,(R Z4069 u109 109),Z287,Z287⟩,(R u18 Z982 18),(R (R Z1983 u47 47) u55 55),Z3337⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1210,Z2224,Z3706⟩,⟨Z613,Z1395,(R (R Z2616 u55 55) u59 59),Z3912⟩,⟨Z785,(R u98 Z1735 98),(R u61 Z2919 61),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4018,(R u1 Z89 1),(R u1 Z89 1)⟩,Z817,Z1799,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z332,(R Z4105 u112 112),Z332,Z332⟩,Z1057,Z2031,Z3491⟩,⟨(R Z510 u66 66),Z1233,(R Z2270 u112 112),Z3784⟩,⟨Z652,Z1436,Z2691,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),Z1850,(R u123 Z3099 123)⟩,⟨⟨Z352,Z4122,Z352,Z352⟩,(R u82 Z1103 82),Z2089,Z3572⟩,⟨Z539,(R u18 Z1290 18),Z2344,Z3848⟩,⟨Z719,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4055 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,Z960,(R u98 Z1936 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z399,Z4143,Z399,Z399⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3639⟩,⟨Z574,Z1349,(R Z2539 u97 97),Z3897⟩,⟨(R (R Z773 u95 95) u111 111),Z1649,(R (R Z2883 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨Z300,Z4073,Z300,Z300⟩,(R u82 Z997 82),(R Z2006 u111 111),Z3384⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1214,Z2230,Z3722⟩,⟨Z617,Z1401,(R u123 Z2628 123),Z3916⟩,⟨Z790,(R u98 Z1742 98),(R u123 Z2942 123),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4023,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,Z1065,Z2043,Z3498⟩,⟨Z517,Z1247,(R u61 Z2284 61),Z3792⟩,⟨(R Z669 u109 109),Z1440,Z2697,Z3942⟩⟩,⟨⟨⟨Z158,(R Z4041 u112 112),Z158,Z158⟩,(R u82 Z910 82),Z1867,(R Z3123 u128 128)⟩,⟨⟨Z378,(R Z4127 u109 109),Z378,Z378⟩,(R u82 Z1121 82),(R u34 Z2125 34),Z3579⟩,⟨Z544,(R u18 Z1303 18),Z2446,Z3860⟩,⟨Z724,(R (R Z1499 u95 95) u125 125),(R Z2778 u62 62),Z3961⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,Z966,(R u98 Z1943 98),Z3319⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,Z1186,(R (R Z2191 u47 47) u59 59),Z3665⟩,⟨Z593,(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3902⟩,⟨Z777,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2901,Z3979⟩⟩,⟨⟨⟨Z309,Z4077,Z309,Z309⟩,(R u82 Z1007 82),Z2011,Z3434⟩,⟨(R u65 Z443 65),Z1218,Z2236,Z3735⟩,⟨Z622,Z1412,(R Z2643 u119 119),Z3922⟩,⟨Z794,Z1763,(R Z2963 u125 125),(R Z4000 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
