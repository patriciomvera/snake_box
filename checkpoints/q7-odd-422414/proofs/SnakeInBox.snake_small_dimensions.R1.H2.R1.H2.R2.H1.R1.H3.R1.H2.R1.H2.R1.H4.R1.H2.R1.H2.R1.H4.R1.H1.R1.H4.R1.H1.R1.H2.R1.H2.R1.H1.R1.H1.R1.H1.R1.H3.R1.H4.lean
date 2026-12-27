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
private def s2568098 : Store4 := (node (node (node (node (node (lf 155659) (lf 1433647) (lf 1585320401323098144) (lf 105563585773596)) (node (lf 113811198713999) (lf 12416639155) (lf 7718330419) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 113812943986823) (lf 3391773) (lf 133055269191766)) (node (lf 106113677910161) (lf 132505178546321) (lf 3506535) (lf 106113677910161))) (node (node (lf 11208302727) (lf 62126769446957) (lf 1892455) (lf 113260301500446)) (node (lf 97317584773263) (lf 9150449853405433594008) (lf 2040039) (lf 113262180548666)) (node (lf 102814874558603) (lf 15638012041) (lf 3277107) (lf 16643981408)) (node (lf 1417385) (lf 7852499029) (lf 3449251) (lf 1417385))) (node (node (lf 2885902347) (lf 132504104607913) (lf 136905372803241) (lf 12885426211)) (node (lf 12013756563) (lf 1532077) (lf 1693419987324829752) (lf 12885729344)) (node (lf 88521357615247) (lf 14832738507) (lf 3178821) (lf 136355683172466)) (node (lf 2751782921) (lf 1540278906820018198) (lf 113259361976336) (lf 2751782921))) (node (node (lf 43432789811215) (lf 3557187605) (lf 15906726093) (lf 16644333688)) (node (lf 87421443301523) (lf 106115221553312) (lf 3187075) (lf 117661569302606)) (node (lf 53328528793617) (lf 62127843434573) (lf 3490135) (lf 53328528793617)) (node (lf 129205167038635) (lf 6241869899) (lf 105563317338136) (lf 129205167038635)))) (node (node (node (lf 1335431) (lf 1360112928808026126) (lf 106994141370980030466244642) (lf 10469720092)) (node (lf 96217938911367) (lf 66524279136309) (lf 134706483716307) (lf 117659958689846)) (node (lf 17044376608779) (lf 1035945575462789254) (lf 3490079) (lf 1876058)) (node (lf 864779649611399312) (lf 50033618231379) (lf 3375473) (lf 864779649611399312))) (node (node (lf 11208417415) (lf 97318524526737) (lf 1612345298024710182) (lf 10604027934)) (node (lf 7674638256168252850312) (lf 3959840795) (lf 1990871) (lf 12483076154)) (node (lf 837755303000948874) (lf 50033081278475) (lf 3424567) (lf 16242221170)) (node (lf 56628540203047) (lf 16443416787) (lf 3187075) (lf 56628540203047))) (node (node (lf 11476787339) (lf 8855301943827497320616) (lf 7315742819) (lf 14362001443)) (node (lf 954862087519248530) (lf 12953428125) (lf 942187) (lf 131954281152576)) (node (lf 87971601793166) (lf 1695823) (lf 3162439) (lf 87971601793166)) (node (lf 12416524455) (lf 66526963769431) (lf 15369109520) (lf 12416524455))) (node (node (lf 25840603750407) (lf 12416622771) (lf 1657386792527921232) (lf 11677491246)) (node (lf 118208171548823) (lf 811075) (lf 3326211) (lf 126457662455886)) (node (lf 35736342732817) (lf 62127843434513) (lf 3375457) (lf 35736342732817)) (node (lf 129205167022219) (lf 6107521051) (lf 10201284632) (lf 129205167022219)))) (node (node (node (lf 89070240874630) (lf 96768768688270) (lf 827491) (lf 133051376877596)) (node (lf 6420178585566483398790) (lf 66524279136281) (lf 2007157) (lf 15369420854)) (node (lf 32437673615379) (lf 7047159881) (lf 3326245) (lf 16241279066)) (node (lf 1368227) (lf 102158438020455122562727954) (lf 3506545) (lf 1368227))) (node (node (lf 9740205152083657170950) (lf 132503030849705) (lf 1908841) (lf 131951999451166)) (node (lf 3422740499) (lf 12550758555) (lf 1761463) (lf 131953878499386)) (node (lf 10805813403) (lf 113263389532298) (lf 3350935) (lf 131956831289446)) (node (lf 100616656707719) (lf 14564368533) (lf 85771570872336) (lf 100616656707719))) (node (node (lf 13624500363) (lf 92487031319405306755432466) (lf 129758144512202) (lf 786467)) (node (lf 47830836387863) (lf 1417373) (lf 876603) (lf 14362001475)) (node (lf 18144022470681) (lf 1504245711217672206) (lf 3440975) (lf 18144022470681)) (node (lf 11879653513) (lf 66526963769429) (lf 133050571571216) (lf 11879653513))) (node (node (lf 87420906365067) (lf 2007221) (lf 132507057856689) (lf 11677728814)) (node (lf 100615985488007) (lf 1745097) (lf 3514795) (lf 136353267253326)) (node (lf 53328528744465) (lf 62127843385361) (lf 3514795) (lf 53328528744465)) (node (lf 3288703019) (lf 53332555817037) (lf 131951596797976) (lf 3288703019)))) (node (node (node (lf 1543626759) (lf 26941189365777) (lf 1876195) (lf 100066161770526)) (node (lf 1187857) (lf 101717107875993) (lf 16443662517) (lf 133053121708086)) (node (lf 87421711769747) (lf 13490512009) (lf 3440943) (lf 15435874400)) (node (lf 434221) (lf 7852433491) (lf 3342709) (lf 434221))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 66528037642313) (lf 11678277678)) (node (lf 10403094675) (lf 12953542813) (lf 66527500640313) (lf 113262583201856)) (node (lf 1288047087694594070) (lf 7315529805) (lf 3473729) (lf 133056611369066)) (node (lf 8486285992611741450374) (lf 48934106587159) (lf 100065222246416) (lf 8486285992611741450374))) (node (node (lf 1171471) (lf 133603213598867) (lf 1941613) (lf 16107462768)) (node (lf 47832446984211) (lf 175926222979104) (lf 2007261) (lf 15704342595)) (node (lf 18144022437905) (lf 114363102478478) (lf 3342675) (lf 18144022437905)) (node (lf 1400875) (lf 136903761928345) (lf 10939990040) (lf 1400875))) (node (node (lf 96216999387271) (lf 1396146674501828646) (lf 132506722107568) (lf 128654538260526)) (node (lf 1253401) (lf 125358554317000) (lf 3244303) (lf 15369683030)) (node (lf 88521357631633) (lf 132505178595529) (lf 3342691) (lf 88521357631633)) (node (lf 11879686315) (lf 14832803997) (lf 10940022812) (lf 11879686315))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417126) (lf 1585320401323032608) (lf 10469531676)) (node (lf 96217938911371) (lf 828762948696850582) (lf 7718199347) (lf 105565330604086)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 3359007) (lf 136353804124246)) (node (lf 106113677893785) (lf 941365585509941392) (lf 3539303) (lf 106113677893785))) (node (node (lf 10134610055) (lf 62126769446953) (lf 1612345848116297798) (lf 117658348077086)) (node (lf 7674566190327676371080) (lf 9150449853405433495704) (lf 2040023) (lf 117660227125306)) (node (lf 102815008776339) (lf 1663051) (lf 3309875) (lf 15705350250)) (node (lf 1482921) (lf 7852433429) (lf 3473785) (lf 1482921))) (node (node (lf 5033517067) (lf 132503030800529) (lf 132506789159081) (lf 12886237248)) (node (lf 14161240211) (lf 1532061) (lf 16712114409) (lf 15369502784)) (node (lf 720663361889681550) (lf 15906480331) (lf 3227973) (lf 720663361889681550)) (node (lf 3825606697) (lf 972895731106496662) (lf 117657408552976) (lf 3825606697))) (node (node (lf 43433863553039) (lf 7852171315) (lf 15906726061) (lf 100067235512366)) (node (lf 100615582834835) (lf 581699) (lf 3227907) (lf 13825163342)) (node (lf 53330676293663) (lf 53331750412361) (lf 3539287) (lf 53330676293663)) (node (lf 102816082649227) (lf 6241869851) (lf 10201096216) (lf 102816082649227)))) (node (node (node (lf 1204363) (lf 97318524510351) (lf 133606435250403) (lf 10469769244)) (node (lf 113810124955783) (lf 35737953558553) (lf 16309313747) (lf 12214550582)) (node (lf 32437673631771) (lf 5436416071) (lf 3522847) (lf 15435874394)) (node (lf 352291) (lf 47834460741651) (lf 3441009) (lf 352291))) (node (node (lf 13355901063) (lf 132503030849709) (lf 15638257891) (lf 15369224222)) (node (lf 1543675923) (lf 3959775259) (lf 1990839) (lf 15369453626)) (node (lf 1286173) (lf 99740291233316286277107722) (lf 3473719) (lf 16643981413)) (node (lf 100617059377319) (lf 14295916693) (lf 3416479) (lf 100617059377319))) (node (node (lf 13624270987) (lf 8855301943827363070096) (lf 130307900334283) (lf 14362632278)) (node (lf 1237015) (lf 1581229) (lf 942171) (lf 133053792796736)) (node (lf 87971601760398) (lf 1504246261309063238) (lf 3244363) (lf 87971601760398)) (node (lf 11342766217) (lf 53332287348761) (lf 126453501706256) (lf 11342766217))) (node (node (lf 43433863536647) (lf 1482931) (lf 1657386792527921200) (lf 113261375242286)) (node (lf 100615582834823) (lf 696397) (lf 3350935) (lf 128656685744206)) (node (lf 53328528777233) (lf 62128917192781) (lf 3440993) (lf 53328528777233)) (node (lf 6862972516324592599178) (lf 12765561280206010400794) (lf 10201333784) (lf 6862972516324592599178)))) (node (node (node (lf 1105927) (lf 96768768655502) (lf 860261) (lf 136349911810076)) (node (lf 7600770206283894702214) (lf 66524816023577) (lf 13724904574675183108148) (lf 126456051843126)) (node (lf 32437673615371) (lf 5973286921) (lf 3162411) (lf 16643981402)) (node (lf 1400995) (lf 133604958691475) (lf 3539313) (lf 1400995))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 66528037642343) (lf 133051511095326)) (node (lf 5570224147) (lf 102816283967642) (lf 1117025763931635894) (lf 133053390143546)) (node (lf 1302559) (lf 128656552321162) (lf 3375425) (lf 133056342933606)) (node (lf 100617059360903) (lf 14832803989) (lf 86871082516496) (lf 100617059360903))) (node (node (lf 15944059559947) (lf 133603213615283) (lf 129758144512170) (lf 1335392)) (node (lf 30238247673863) (lf 1581121) (lf 745531) (lf 737347)) (node (lf 18144022470673) (lf 114912858300615) (lf 3457359) (lf 18144022470673)) (node (lf 15637815465) (lf 66526963769417) (lf 136349106503696) (lf 15637815465))) (node (node (lf 96216999387275) (lf 16443154581) (lf 132506990739664) (lf 11677769774)) (node (lf 118208171532423) (lf 1745101) (lf 3547567) (lf 14362034262)) (node (lf 53330676293657) (lf 62128917192721) (lf 3539297) (lf 53330676293657)) (node (lf 7315234859) (lf 53332555816989) (lf 133051108442136) (lf 7315234859)))) (node (node (node (lf 2617368583) (lf 35737416622097) (lf 1908965) (lf 102265185058846)) (node (lf 82209907429036952849072136) (lf 106115288703129) (lf 16712114389) (lf 136351656640566)) (node (lf 87421711769739) (lf 14564335817) (lf 3457327) (lf 15704342624)) (node (lf 10773348927599370633250) (lf 6241853525) (lf 3252619) (lf 10773348927599370633250))) (node (node (lf 1812062219) (lf 132504104607917) (lf 136905372803303) (lf 12214255651)) (node (lf 10403111059) (lf 1581243) (lf 1693419988130267224) (lf 117660629778496)) (node (lf 1288047087694594062) (lf 5436448781) (lf 3506497) (lf 136355146301546)) (node (lf 8486322021408760414342) (lf 1540279456911474758) (lf 102264245534736) (lf 8486322021408760414342))) (node (node (lf 25839664226315) (lf 6863008549520194945170) (lf 13429720636300764741676) (lf 16241279011)) (node (lf 30238650327047) (lf 175926222913568) (lf 1941725) (lf 16107044931)) (node (lf 35736342749209) (lf 114363102445710) (lf 3359063) (lf 35736342749209)) (node (lf 90068884532266470469812234) (lf 1117012018962530504) (lf 95667712540696) (lf 90068884532266470469812234))) (node (node (lf 113809185431687) (lf 1396146674501828630) (lf 1990771) (lf 131953073193006)) (node (lf 84628054252200188107210772) (lf 1630279) (lf 3457297) (lf 126458199326806)) (node (lf 106113677910173) (lf 114912858284177) (lf 3359079) (lf 106113677910173)) (node (lf 1417387) (lf 14832738461) (lf 95667980976156) (lf 1417387))))) (node (node (node (node (lf 1138823) (lf 1360113478899417102) (lf 1585320401054597152) (lf 113260167282716)) (node (lf 113810124955787) (lf 1515577) (lf 16443662563) (lf 12214362166)) (node (lf 1269787) (lf 118211393151111) (lf 3440927) (lf 786522)) (node (lf 106113677861009) (lf 1080978823225868432) (lf 3244397) (lf 106113677861009))) (node (node (lf 11208351879) (lf 62126769446929) (lf 1612345848116297766) (lf 10603937822)) (node (lf 7674638247921714299016) (lf 1531963) (lf 2039991) (lf 12482986042)) (node (lf 102815008776331) (lf 50033081294923) (lf 3326259) (lf 16107044965)) (node (lf 1026919682631073954) (lf 14564368595) (lf 3506553) (lf 1026919682631073954))) (node (node (lf 13624254603) (lf 132504104607889) (lf 9150634525732254580904) (lf 1335363)) (node (lf 7748434236364146507923) (lf 12953493661) (lf 16712114393) (lf 126456722931776)) (node (lf 720663361889681550) (lf 13758980237) (lf 3293509) (lf 720663361889681550)) (node (lf 7046897705) (lf 1777753) (lf 9664413712) (lf 7046897705))) (node (node (lf 25840603750411) (lf 7852204085) (lf 16175177933) (lf 102266258800686)) (node (lf 87421443301511) (lf 614467) (lf 3285391) (lf 13825212494)) (node (lf 35736342732825) (lf 62128917192783) (lf 3359067) (lf 35736342732825)) (node (lf 129205167055019) (lf 6107586635) (lf 113259898847256) (lf 129205167055019)))) (node (node (node (lf 1335435) (lf 792729753094504590) (lf 1053968771944571042) (lf 128653330300956)) (node (lf 113811198697607) (lf 66524816023607) (lf 16309313715) (lf 12214599734)) (node (lf 50029859676187) (lf 4899528713) (lf 3178789) (lf 15704342618)) (node (lf 417827) (lf 63228026216531) (lf 3457393) (lf 417827))) (node (node (lf 13356032135) (lf 106114751783081) (lf 15504007335) (lf 126454441230366)) (node (lf 3422724115) (lf 12550824107) (lf 1892567) (lf 126456320278586)) (node (lf 10478164982626875818004) (lf 129206509478091) (lf 3506487) (lf 16644874360)) (node (lf 96218610196615) (lf 14832836821) (lf 3383707) (lf 96218610196615))) (node (node (lf 11476885643) (lf 1466419) (lf 130307900334251) (lf 737315)) (node (lf 30238247673875) (lf 1581213) (lf 942139) (lf 136352327729216)) (node (lf 87421510402190) (lf 1504246261309063182) (lf 3342667) (lf 87421510402190)) (node (lf 15637749927) (lf 66526426882121) (lf 128652524994576) (lf 15637749927))) (node (node (lf 43433863667727) (lf 1515701) (lf 1657386792527724592) (lf 117659421818926)) (node (lf 100615985488019) (lf 11953940565911115726914) (lf 3449251) (lf 131955220676686)) (node (lf 53330676293661) (lf 62127843418129) (lf 3473761) (lf 53330676293661)) (node (lf 8633859947400709554314) (lf 1810525) (lf 126454038577176) (lf 8633859947400709554314)))) (node (node (node (lf 2617319431) (lf 96218677297294) (lf 893029) (lf 10940039198)) (node (lf 7600842263877932630150) (lf 101717107974297) (lf 16712114419) (lf 128655075131446)) (node (lf 50029859659787) (lf 14027399367) (lf 3309867) (lf 827488)) (node (lf 1466531) (lf 117661972979858) (lf 3178869) (lf 1466531))) (node (node (lf 92919001325703) (lf 132504104607919) (lf 62129454243913) (lf 136350046027806)) (node (lf 3422773267) (lf 12953542837) (lf 2039929) (lf 136351925076026)) (node (lf 18144022454287) (lf 1679437) (lf 3408193) (lf 136354877866086)) (node (lf 127005875364007) (lf 16443416725) (lf 10939924496) (lf 127005875364007))) (node (node (lf 24740957921293) (lf 102816619585683) (lf 129758144315562) (lf 15436374118)) (node (lf 47832447000599) (lf 35737953509409) (lf 16443613405) (lf 786499)) (node (lf 35736342749213) (lf 114912858300559) (lf 3490127) (lf 35736342749213)) (node (lf 15637881001) (lf 66526963769369) (lf 85772107743256) (lf 15637881001))) (node (node (lf 113809185431691) (lf 1499191) (lf 132506990739632) (lf 15369355310)) (node (lf 118209782210711) (lf 1876173) (lf 3383707) (lf 14362083414)) (node (lf 53330676293649) (lf 132505178595533) (lf 3162467) (lf 53330676293649)) (node (lf 7315267629) (lf 53332555767837) (lf 136349643374616) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 62126769446959) (lf 1941733) (lf 105563719991326)) (node (lf 82209907429036952849055752) (lf 106115288604825) (lf 9150688575524852891828) (lf 105565599039546)) (node (lf 102815008792731) (lf 15638077641) (lf 3506479) (lf 16107044960)) (node (lf 1384611) (lf 7852466261) (lf 3375481) (lf 1384611))) (node (node (lf 2885804043) (lf 132503030833297) (lf 132506789404841) (lf 12215148598)) (node (lf 12013723795) (lf 1532085) (lf 1693419988130267192) (lf 12885639232)) (node (lf 1288047087694561294) (lf 7315628109) (lf 3522881) (lf 133057014022256)) (node (lf 8486322024707295297670) (lf 1540279456911474710) (lf 105562780467216) (lf 8486322024707295297670))) (node (node (lf 25839664226311) (lf 8929043885775664726162) (lf 16175177963) (lf 16241680498)) (node (lf 47832447049751) (lf 1441187618644951072) (lf 16376496348) (lf 16241279043)) (node (lf 53328528793625) (lf 113813011087502) (lf 3424599) (lf 53328528793625)) (node (lf 102816082665643) (lf 6241869907) (lf 100065759117336) (lf 102816082665643))) (node (node (lf 96217938927759) (lf 1396146674501730326) (lf 7852679251) (lf 133052584837166)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 3424537) (lf 128657222615126)) (node (lf 88521357598865) (lf 132505178595473) (lf 3424615) (lf 88521357598865)) (node (lf 15906218155) (lf 121510263619740) (lf 100066027552796) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 1360113478899384334) (lf 1859683) (lf 117658213859356)) (node (lf 113811198697611) (lf 35737953558581) (lf 16443662547) (lf 113261912113206)) (node (lf 17044376608787) (lf 127007486173319) (lf 3473695) (lf 827482)) (node (lf 864779649745649808) (lf 1728595) (lf 3342701) (lf 864779649745649808))) (node (node (lf 13355835527) (lf 106114751783085) (lf 1612345848116068390) (lf 10603986974)) (node (lf 7674638256168252850316) (lf 3959840811) (lf 1990887) (lf 12483035194)) (node (lf 711654513434574986) (lf 58829979639883) (lf 3359031) (lf 16241279077)) (node (lf 1368103) (lf 14832804051) (lf 3539321) (lf 1368103))) (node (node (lf 10403045515) (lf 7084346957107568115856) (lf 1925227) (lf 13825761358)) (node (lf 99516339658901) (lf 1581237) (lf 1121530463204868280) (lf 128655746220096)) (node (lf 87971601793174) (lf 14832771277) (lf 3342661) (lf 87971601793174)) (node (lf 11879653543) (lf 66526426882133) (lf 9664462864) (lf 11879653543))) (node (node (lf 43433863536651) (lf 7852171285) (lf 16175177901) (lf 105564793733166)) (node (lf 100615985504407) (lf 680003) (lf 3293443) (lf 15369617486)) (node (lf 53328528777241) (lf 53331750412305) (lf 3318163) (lf 53328528777241)) (node (lf 129204361715851) (lf 6107586587) (lf 117657945423896) (lf 129204361715851)))) (node (node (node (lf 1335443) (lf 96768768688294) (lf 1089997568963535010) (lf 131951865233436)) (node (lf 113811198828687) (lf 66524279136297) (lf 1099011914909499570) (lf 12214640694)) (node (lf 50031738724379) (lf 5973352521) (lf 3260709) (lf 16107044954)) (node (lf 811043) (lf 50033618214931) (lf 3482023) (lf 811043))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 1044962122311188646) (lf 128653464518686)) (node (lf 1812127763) (lf 12550824091) (lf 1892535) (lf 128655343566906)) (node (lf 10478164982626875817996) (lf 129206509461643) (lf 3522871) (lf 128658296356966)) (node (lf 127005338443943) (lf 16443449557) (lf 83572547584016) (lf 127005338443943))) (node (node (lf 13624369291) (lf 32439284424723) (lf 129207851638955) (lf 1335386)) (node (lf 30238650343447) (lf 1482909) (lf 876635) (lf 13825065027)) (node (lf 1318945) (lf 1504246261309030414) (lf 3359055) (lf 1318945)) (node (lf 12416589993) (lf 66526426882073) (lf 131951059927056) (lf 12416589993))) (node (node (lf 81605370651179753903570950) (lf 1482901) (lf 1657386792259289136) (lf 11677679662)) (node (lf 118208171532435) (lf 1679561) (lf 3482023) (lf 133054732320846)) (node (lf 35736342700049) (lf 62128917192777) (lf 3490145) (lf 35736342700049)) (node (lf 8633913990596238000266) (lf 53332555817045) (lf 128653061865496) (lf 8633913990596238000266)))) (node (node (node (lf 4764803079) (lf 1450033) (lf 958565) (lf 95668115193886)) (node (lf 7600842271574514024582) (lf 106115288719513) (lf 16443662549) (lf 131953610063926)) (node (lf 50031738740763) (lf 15638012103) (lf 3359023) (lf 1876064)) (node (lf 1859747) (lf 1744981) (lf 3309941) (lf 1859747))) (node (node (lf 92919001391241) (lf 132503030849681) (lf 66527500755017) (lf 11677319203)) (node (lf 10134659219) (lf 12953542829) (lf 66528306077753) (lf 12885450816)) (node (lf 17044242358287) (lf 7315497035) (lf 3440961) (lf 131957099724906)) (node (lf 127005338427527) (lf 1761367) (lf 95667175669776) (lf 127005338427527))) (node (node (lf 918828892453707914) (lf 133603213631667) (lf 129207784521898) (lf 15704809578)) (node (lf 30238650327059) (lf 175926222979120) (lf 2007277) (lf 15435874371)) (node (lf 53328528793629) (lf 114363102478534) (lf 3539279) (lf 53328528793629)) (node (lf 8560118009301034123400) (lf 136903762026649) (lf 86871619387416) (lf 8560118009301034123400))) (node (node (lf 87420906365063) (lf 31339772698647) (lf 132506990543024) (lf 126455514972206)) (node (lf 7896026202252887867526) (lf 1876181) (lf 3326217) (lf 14362124374)) (node (lf 88521357631641) (lf 114912858316945) (lf 3309923) (lf 88521357631641)) (node (lf 7315234829) (lf 53332555702301) (lf 86871887822876) (lf 7315234829)))) (node (node (node (lf 4765048839) (lf 62125695688721) (lf 2007269) (lf 10603749406)) (node (lf 88520417992841) (lf 136901614182553) (lf 2040051) (lf 12482797626)) (node (lf 102814874558611) (lf 15638143177) (lf 3522863) (lf 16241279072)) (node (lf 1417379) (lf 5973385237) (lf 3424633) (lf 1417379))) (node (node (lf 5033287691) (lf 106114751733905) (lf 136905372803273) (lf 12483584058)) (node (lf 14161207443) (lf 12550774941) (lf 1693419988130136120) (lf 12885688384)) (node (lf 1288046537603203086) (lf 14027432139) (lf 3547567) (lf 136355548954736)) (node (lf 1384489) (lf 1540279456911376406) (lf 9664225296) (lf 1384489))) (node (node (lf 25840603766799) (lf 3825639475) (lf 132507057873101) (lf 16643981347)) (node (lf 47832446984199) (lf 12953460897) (lf 3162371) (lf 16643981379)) (node (lf 35736342749201) (lf 1712209) (lf 3473751) (lf 35736342749201)) (node (lf 129204361732267) (lf 51133398278171) (lf 102264782405656) (lf 129204361732267))) (node (node (lf 113810124972175) (lf 1396146124410372118) (lf 7852679219) (lf 136351119769646)) (node (lf 7969822186296669536392) (lf 98530627489893313900199942) (lf 3522841) (lf 131955757547606)) (node (lf 106113677910169) (lf 132505178579089) (lf 3457383) (lf 106113677910169)) (node (lf 1450157) (lf 1585320401323098192) (lf 102265050841116) (lf 1450157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199a3a1c41508b5 0x16f23a2c21f044a 0x1d163a285b7043a 0xbe23a3c3650695) (w 0xc541ac47498636 0x1d14237474b86ba 0x1d3e2d6857a8e9b 0x16b428147518a66)) (q (w 0x14623aac5330ea7 0x1d662be87578b42 0x1d6e38c84330e41 0x10cc3aec3d50bd9) (w 0x1d862d685328ebf 0x17c23b1c75505b5 0x1d9639f871d07aa 0x14f23b3c37706b1))) (q (q (w 0x1da616e853d89e6 0x1d7639a875d0e31 0x142416e84f10a75 0x1db62d0859e8ed7) (w 0x1dc625e876f8a6e 0x16842c5477385ba 0x16b428b458b8b3e 0x167c2d0856a8eeb)) (q (w 0x12ea3bcc4050eef 0x1d4c2b4477b8866 0x1dfe2d6859c8efb 0x16723c0c5ad0ad1) (w 0xdcc2e547838e9e 0x13bc2bf47858e62 0x145e3b085168f0f 0x16223b0c77f0a4d)))) (q (q (q (w 0xdec17c477f8b5a 0x13cc285437786ee 0x150c2cd858486f7 0x85222dc2ed08b6) (w 0x6a4101454383ca 0x1e2610e82dc8b0b 0x1e2e38783f30c1d 0x1e3628d858f0a0d)) (q (w 0x1a923c7c0e50295 0x1d323c8c4cf09a2 0x57c2e3474d8866 0x5dc303479382c6) (w 0xf5437985e707e6 0x53c20284030792 0x101425c846e8f2b 0x14cc2b4858905ba))) (q (q (w 0x65412c80108973 0x1bcc181870a8f2f 0x3d607a814c8f33 0x15ea3cdc28d04f1) (w 0x11523bfc4690efe 0xb623cec2110096 0x13d627a879f8a66 0x4f23d0c45d08e5)) (q (w 0x6923d1c2db0eaa 0xb0c34e47a58536 0x23c0a447a7859a 0x1eae32580108f53) (w 0x1eb6331808f0d0d 0x14ec3d7c5710add 0x154a3d9c4030f63 0x15c42aa45538b1e))))) (q (q (q (q (w 0x14a23dac51d0aab 0x1df420147b789da 0x15a42d685648f73 0x193e32780108acb) (w 0x423d9c7b305b5 0x194c00846438c86 0x18fe31f80108ca7 0xb6a3d2c29d0f49)) (q (w 0x23c37147bb8f62 0x21437147bd8cde 0x13bc28d47bf8c9e 0x1f0629c82070a37) (w 0x12fa3e1c5ad0a4d 0x1f0c29947c58ede 0x14b23e4c27d0f8f 0x142413e87cb89e2))) (q (q (w 0x107420f84dc8f9b 0x15762d0855c8f9f 0x1f4e1df87d18a0a 0x16743eac5ad0ab5) (w 0x1f663db85048faf 0x1f6e23784f30b25 0x1f2e28487cb04fd 0x147a3eec63d0021)) (q (w 0x1f7e10384f389e6 0x1aec344828d0e05 0x1a241e4869a8fc3 0x1f542b447e38d1a) (w 0x13c627885088fcb 0x1a3435f828d0e41 0xad411681a48a13 0x1a8c37c864b0cda)))) (q (q (q (w 0x2140a447e783fe 0x23c10847e9824a 0x1fb609280108fd7 0x143c12884e50a41) (w 0x1be432581a489cb 0x14862a082ec8a1f 0x13ae0cd84eb0a21 0x48c288c0e1028d)) (q (w 0x192e32587ec8fdf 0x1fb610387750ad1 0x1a0431e87ef0021 0x1fc604286428c7b) (w 0x1fce09281230c9d 0x5323fac1e5041d 0x1ae23fbc1250106 0x48c00847f18fe2))) (q (q (w 0x79422a47f9824a 0x1ff6047814c8ff7 0x153a3ffc7c105b5 0x200e2b488018b5a) (w 0x141a402c57d084d 0x13b440248078aa6 0x14a63ab852889db 0x1c323abc7d30279)) (q (w 0x1e463c886af09a6 0x109a0dac1b50429 0x1dac09e48058866 0x202631c80108ed7) (w 0x842323c6470021 0x1e3409e480b83c6 0x6440dc480d840e 0x11d418e84448373)))))) (q (q (q (q (q (w 0x13bc2c6480f88ee 0x19b41e4867e9023 0x11a42c584c09027 0xc1e183835a8b17) (w 0xa8615181a30541 0x91a151c21b05b9 0x6a43854815839e 0xd6a40cc68b102f)) (q (w 0x14a4104481b86be 0x20762d484de8a53 0x207e0cd80030a1a 0x16ea25ec4310979) (w 0x2086350861b00fe 0x208e3f980770b89 0x322412c3d5097d 0x128c38043b18762))) (q (q (w 0x12a43814827893e 0x20ae41387411053 0x20b634484ab0e01 0x20b425884a90d31) (w 0x81428b82da905b 0x138426f8002905f 0x138618a830889bf 0x1302418c02b06b5)) (q (w 0xd62419c27d0ec2 0x7ba270c35d09c2 0x64c10a41ef83f2 0xa342fa48358322) (w 0xa3433348378516 0xde417c48398cc6 0x20f614884be9077 0x10a2412c2911049)))) (q (q (q (w 0x1064207483f8352 0x22c0a54841832e 0x2116277852a9087 0x211e026804f08ad) (w 0x115a424c45908a5 0x1e6a425c0490096 0xb72426c2dd0f8e 0x87c237484f851a)) (q (w 0x10cc260485186e6 0x215622e845290a7 0x1372277c4ef0a71 0x79410848578922) (w 0x13be277858c90b3 0x117426e485b85ba 0x217e22e838490bb 0x103a430c28d0c39))) (q (q (w 0x103a431c4a1093e 0x9ea432c4ab095e 0x219e16c87c78f8e 0x84242bc45910ad) (w 0x842434c1fb03fe 0xa40dd486b838e 0x21b61088215038e 0x96a2bfc8450afd)) (q (w 0x96e255848f04d6 0x2116045808f1011 0x173a3c7c08b0f1d 0x874437c67b0436) (w 0x1d1443748718402 0x21ce3ea858890df 0x15f243ac2910d99 0x22c3f848778b42))))) (q (q (q (q (w 0x74c22247f18d72 0xbe243cc47308ee 0xf3c25f43a7874e 0x21f612682b290f7) (w 0x15fe213857f04f9 0x147a43fc08f06b9 0x1764008451f8fb6 0x1f6e13682e08bb3)) (q (w 0xbb4001881d0a81 0x6760ce80108a83 0xaca40ec0710291 0xebc26e488184ae) (w 0x103620c840c875f 0x1012441c7bb0801 0x15c42c8488586e6 0x221e1e584008b23))) (q (q (w 0x2226331805f0b71 0x11fc272c4e50335 0x134c387488b84c6 0x4e43e883bc911b) (w 0x22463be8400911f 0x103e25484ad081d 0xc9619283290a81 0x224e13d87d90279)) (q (w 0x11d23e2c7c505b1 0x200c1ff48958482 0x226621d8478912f 0x226e1df87e50809) (w 0x150244ec1170271 0x101244fc38f0712 0x1de4260477d8efa 0x8523bcc43307aa)))) (q (q (q (w 0x5f40a5486b90d6 0x16462c8856e9143 0xdcc0ba88850e9a 0x11a23a6c6670b6e) (w 0x1992451c43506de 0x125c17c48a589a6 0x1c40be8142914f 0x1014401834a8287)) (q (w 0x13d627a85029153 0x117433d45038272 0x1f6413d48ab8866 0x199c16685fa8fb3) (w 0x22be1f383bc915b 0x16b4285855b0272 0x22c62b985690a7e 0x22b23bec77d0271))) (q (q (w 0x4e2456c16302ae 0x108a3e9c0dd0fa6 0x1012455c5811156 0x8fc170436386c6) (w 0x15dc20484229167 0x1e5c0fe81ea916b 0xfcc16185fa916f 0x151e2a382ec9173)) (q (w 0x10cc21187830981 0x149a45dc6770cf6 0x1dfc21145278f02 0x1e0603f885e8eff) (w 0x123422b8049116d 0x11c15988a490bf 0xf7c1ff48b78122 0x157c2b6813f077a))))))) (q (q (q (q (q (q (w 0x11a42c6858f0a0e 0x22dc1be867b0866 0x19dc22c861701ba 0x11343c0835f00b2) (w 0x12ac331885f091e 0xbcc31c8813092e 0xc241ab835d0cda 0x12a4338849f0cfe)) (q (w 0xd942c543df8cde 0x5cc44d444d8866 0xd943bf458b81aa 0x15c42b047818866) (w 0x3741df88ab0ac3 0x1654249877a90bf 0x15d42c785a90b46 0x11a414484090b1a))) (q (q (w 0x10cc1b2844d0f02 0x19cc31b86690cf6 0x11741cb8459088e 0x11ec40984ab0cc6) (w 0x163633f866d05fa 0x19c23d2c7a505c1 0x19ac254849f0b1a 0x19921efc67707be)) (q (w 0x20e4226458d8576 0x1e5c197866b0576 0x117433d84d30cca 0x12ac33b84590ce2) (w 0x123c337849f0cfe 0xf7e1ef844b092e 0x19c2226c53f0a5d 0x127c25483df1026)))) (q (q (q (w 0xd64013835687bf 0xd7417d877e804f 0x9c1af838500f6 0xbf43c043858866) (w 0x19c433d83850cd6 0x14be013866a870b 0x1dfe234859107fd 0x1dfc1af83650a5d)) (q (w 0x115c0fe81eb1172 0x19ec1c28433080e 0x1433b84590c72 0x19b4179845d0ce2) (w 0x204c33783df0cfe 0x7f6254849f0ce2 0x20e430b81810295 0x15dc20488bb10be))) (q (q (w 0xd6c2b382fb0056 0x16dc176807b0a8a 0xd7c1b7837306d6 0x111c33986370cd2) (w 0x1ee33d86630cee 0x96e31c88b904b5 0x19ec03d84330efd 0xb8203dc67708b2)) (q (w 0x117403d438583aa 0x7f4225833104b6 0xbcc23d86711026 0x12ac0038005072e) (w 0x125c24f867f0cda 0x7f6254866f07be 0x7f212dc8af027d 0x1fc30b41fd894e))))) (q (q (q (q (w 0x9c18443df8b6e 0xf14200402786ae 0x7f423082f886af 0x21cc1dd41fd8cea) (w 0x112e1b282fd08d2 0x165a297c0dd0271 0xbb424985450ace 0x13041b582650aef)) (q (w 0x167445184690976 0x108a3c0c4330b12 0x9143d2485f8866 0x57433385b70bb6) (w 0x18e40a7816302c2 0x1fe40a147a58cea 0xaec03d874d0022 0x176c30b86651172))) (q (q (w 0x32c06a80dd09a6 0x1e042d6855b077a 0x19a4409844b0cd6 0x198c22c86730c72) (w 0x19fc33d84330cda 0xe4c33786710cee 0x19d423082f9072e 0x129c0fe838708f6)) (q (w 0x117424f84a90956 0x10d42b388b480f7 0x64001889f09ce 0xeec1df8329071e) (w 0x153c2ad8747069e 0x15a42b885ad0b02 0xd9417e83ff0ade 0xefc3f283fe83fb)))) (q (q (q (w 0xbb62a282ec8653 0x15441ff83e10e8d 0x15f42d685a10ad2 0x13721c9c3650af6) (w 0x7d422d443587da 0x15163bb84ba8897 0xf7e0b1817507bd 0x741c783890649)) (q (w 0x10a41a583bb086e 0x16042a7855b0846 0x15bc2b485710b5a 0xc9617e83ff0652) (w 0x58433382450b6d 0x37413d438f82c6 0x11440288330886f 0x1dbc16c454f88a6))) (q (q (w 0x10d4192457b8982 0x15f633986370cd2 0x684407474d8cde 0xe3e33a87a5071e) (w 0x20e23c0c4070af9 0xab40f5458d8b1a 0x1144247805103f6 0x5b42bd47a588a6)) (q (w 0x22923fcc6671072 0xfe42fd87f90576 0x1ec33d843309ba 0x204c33f84ab0cee) (w 0x1fe6254849f0ce2 0x1e0633587810a9d 0x1994159844f06b9 0x227417d810500b2)))))) (q (q (q (q (q (w 0xe3c1df877d027a 0x10c423a487381ba 0x5d416e84c1042e 0x176a44fc6671072) (w 0xb84260817f0522 0x2254120843103aa 0xb2c1638617034a 0x142c2ad889f10e6)) (q (w 0x14fc2d6853b0b4a 0x15bc2b985690ae2 0x1e941f6848d07fe 0x1e041be85b709ba) (w 0x18e43fc887906be 0x198c33b807b0cea 0xbcc33f866d0956 0x12a424f86711026))) (q (q (w 0xd1c26e450b8cde 0x7f4335832d004e 0x19cc31b8669086a 0x19ec19a866d088e) (w 0x1d320fec66f0cee 0xcfc3358451080e 0x7f443c835f06ea 0x142c17c86711026)) (q (w 0x19dc03d847b0cea 0x127c33f84a90cda 0xcd617e834a83fb 0x229a21ac2fd0e8d) (w 0x154421a866b065a 0x19d43bd859f0b42 0x229a285c3230922 0x142c33d8879067e)))) (q (q (q (w 0x121422886711026 0x19dc03d867503fa 0x12a424f867f0cda 0x10ec23941fd894e) (w 0x142e17d834e8877 0x10322adc28b05b9 0x6440de440d832e 0x127620f849c837b)) (q (w 0x7aa12ec19504b9 0x64c0f641eb8326 0x6ee0c881ba83db 0x21ba222c41b0889) (w 0x214422456f85a6 0x167e0cb88628ae3 0x21920f7c19303dd 0x65c20745ad832e))) (q (q (w 0x124e20b8492881f 0x76a195c2e50655 0x634128418b8316 0x946173839083b7) (w 0x102217fc2e305fd 0x20d44364391831e 0x18e620b888a8813 0xc922c5c3cb0b15)) (q (w 0x139c00143258792 0x13a6274800289cf 0x66a001c4e30005 0x16ac280419b8a1a) (w 0x13f62d084fc89c7 0x13fa27dc58f09f5 0x16a42ba44ff8a7e 0x14362d485488a03))))) (q (q (q (q (w 0xa289c5a90a25 0x159c27340038b36 0xbb62b382ec89cf 0x149227bc53109ed) (w 0x14c427445258a62 0x6460c8801089d3 0x420cbc1970021 0x65400841938326)) (q (w 0x67e0cf8010832b 0x42298c6450021 0x1954008453f8c2a 0x159e32e80108a93) (w 0x422bac6590021 0x1984008458f8bf2 0x168632b80108b37 0x692008c5b50021))) (q (q (w 0x340d240098012 0x3e00781a4801b 0x69620882e90721 0x6421c8c18d0c71) (w 0xc9c19a4411805a 0x340048194866b 0x16ae01180f68b53 0x16d615981fb03d9)) (q (w 0x11b22fcc53d05b5 0x18e616d861589de 0x14ba322c4e70a45 0x201c09d4655821a) (w 0xda4408846c8caf 0x197602481ec8cb3 0x198616e876f0981 0x11dc23982170862)))) (q (q (q (w 0x3c00488088e9b 0x195c1a6476f801a 0x1e0600381288caf 0xd6a3d2c53d05b1) (w 0x1fe602580050612 0x642403c0270666 0x11742a74809804a 0x21163d28562906b)) (q (w 0xe12431c0770295 0x32c0a5486583a6 0xb8410b846e90db 0x16742608285096e) (w 0x12de2ce84bb0b12 0x11ba437c1050a5d 0x1272439c2dd09de 0x1142445c4dd04e2))) (q (q (w 0xd7c2be48958682 0x102c244867710f2 0x1ec33f8675080e 0x19d43b7448983fa) (w 0x1dbe0b688828afb 0x15f244fc1ff0af9 0x11cc42e843d0932 0xcfc1a081e110f2)) (q (w 0x19d42a7845108a6 0x20e426048a380f6 0xbe2453c2450862 0x19ba1fcc3f907f6) (w 0x22e445243fb8996 0xebe1d683ae914b 0x22ae18b831508e5 0xc7623b831d08e9)))))))) (q (q (q (q (q (q (q (w 0x124a457c40b08a1 0x22d625d84c104ca 0xd2c01f801909d1 0x9442ac88b7869e) (w 0x2ce1dd83bf0166 0xb84163823f0af9 0xfc19542518596 0x112a2acc34f0696)) (q (w 0x10cc234846f067a 0x22ee3d884008897 0x11f43bd48bd85b2 0x22dc2a648bf8776) (w 0x11f41de48b78ab2 0x230606e886688fb 0x1372461c48508a5 0x110c44f48c588b2))) (q (q (w 0x21743d0831d0932 0xd7c1b2867b08ba 0x21e422184728933 0x101c19286768887) (w 0x22e424c854f094e 0x18dc334867308ba 0x1266177866f0692 0xe241ff87771169)) (q (w 0xffa1c4c4cb07ba 0xeec2ae856b1172 0x69428085950712 0xbf421983930846) (w 0x19ec1b284a70cee 0x134c33281fd0932 0x133c33c84cb0cfa 0x122445143898cde)))) (q (q (q (w 0x19b433f83490932 0x19f426986651026 0x19bc26786790996 0xd2c1f083fe8727) (w 0x157c2ae85530ad6 0x129c33e44898776 0x19da24cc66f0996 0xd94244849905fa)) (q (w 0xe241c383930cf6 0x19bc409866d0cfe 0xe4e16183fc8713 0x19940fe82ef05e2) (w 0x19e4265867d09a6 0x12661c4866f099e 0x102c45783410a9d 0x16dc2ce88a68b2b))) (q (q (w 0xd9c3ea87a108ee 0xbf424483bb06be 0x117425585950cee 0x19e4265867d0692) (w 0x19da2cac66f099e 0xd9424482fd094e 0x12641c385950cf6 0x19f4409866d0cfe)) (q (w 0xe261c4866f0996 0xacc244c26b04b9 0x1d0c17588b48933 0x99427585870b32) (w 0x1dec26081f50386 0x15ac408876d08de 0x10cc1ff877f0ada 0xc6c18f87a083eb))))) (q (q (q (q (w 0xc6e3b882d884cb 0x19bc26584a90cf9 0xbf41dd43898712 0x40c05b80c88b0f) (w 0xe2433840b78202 0x165622f84508713 0xf5e1ec83d705f1 0xeb61d683470e91)) (q (w 0x11e21ecc4310f41 0xfec33e466586be 0x1d0e3d8840487f7 0xe261c4849f07f5) (w 0x19e633c84cf0cdd 0x1d2603f81790291 0xf6a3bfc07f0291 0xf6e22e8265075e))) (q (q (w 0x10022cac32d0b29 0xbc41fe47778eee 0x9460c2825085e3 0xf6244fc0dd0279) (w 0x94441c43d986be 0x22b430b4251850a 0x228e0a780cb0296 0xbfa3b3c32d0ecd)) (q (w 0x176a00fc425003e 0xbfe0b8857101c2 0x9a1bac3751075 0xbe241dc2ef065a) (w 0x99622e8265075e 0x22721d7c7690ae5 0x4642fd489d81ba 0x229e12c82b28bf7)))) (q (q (q (w 0x176c16f826f0205 0x15f426082850522 0x8ec218831f0642 0x40e18e84730482) (w 0x185c2db82ff028d 0x53c18e838f048a 0x17ea11dc3df0cce 0x185c2db857102d6)) (q (w 0xc741c7823b048a 0xe9a11dc3df0cce 0x122c26e84510682 0x19d40fe807b090e) (w 0xa4412885da80f7 0x37412d41fd8cc6 0x16403f866f0c2e 0x228c17d83be84a3))) (q (q (w 0x1ebc200825106b6 0x16742d2837b0faa 0x16dc0fe84c10b4e 0xe24335835f06e6) (w 0x204c33684ab0cc6 0x19dc33d84330952 0x7f624f867f094e 0x1db4268858d0981)) (q (w 0x7f40fa83ff0ad6 0x18dc339867b0866 0x129c33b84ab08f6 0x127c33f84a91026) (w 0x1304081883883eb 0x10c4200856b0eda 0xde41ad84730476 0x129c22e807b1156)))))) (q (q (q (q (q (w 0x12a440984ab0cc6 0x7d433c849f0cfe 0x19c41fd83890cd6 0x40e176859680f7) (w 0x10120fac5910809 0xbec40d41fd8792 0x9462a284048477 0x19ba00fc01f0845)) (q (w 0x1ee338807b114a 0x221412dc59108dd 0xe341de426f86e6 0xc7e219846e85ff) (w 0x52a190c0ed028d 0xb0c2fe438980fe 0x133c34a438d87e6 0xe9e0b6868c871f))) (q (q (w 0xaca1efc2930d35 0x1340c943fb83ca 0x122e205845687ff 0xaca2a2c16b0d19) (w 0xa4c45e457183d2 0x145c102457d87aa 0x100c2b283ea8b1b 0x15961f9876e87d7)) (q (w 0x1f72135c26b0565 0x1646348800f001a 0x16422dbc3670b71 0x1e410945918012) (w 0xe561d283948bb7 0xe9643581bb0429 0x8522fdc7950d19 0x1d5a0f7c21303de)))) (q (q (q (w 0x23c1ad463781a2 0x103424784b28cd7 0x19be19f8332881b 0x19ce09281230fb9) (w 0x115c22983430661 0x40e08188b48ceb 0xb822c8c6910b21 0x1a0233bc23f053a)) (q (w 0x198233cc68b09a6 0x109a330c21d0866 0x6ea33dc4c10f06 0x604170467f839a) (w 0x6be0d7820e8eaf 0x16da3b7c1ff08ed 0x16de33187ad00fa 0xa6e14d829d0b21))) (q (q (w 0x1272331c10d0275 0x124a1d4c4870752 0xcdc23444878b2e 0x16042aa83610696) (w 0x17da19bc74f0b12 0x147c103449d82d6 0x165e3e482dc8a3f 0xd6a3c1c0bd0329)) (q (w 0x1eb643f866f8cde 0x85224cc1e30931 0x165a3e4c1930322 0x3bc32745978516) (w 0x5cc2f4481381e6 0x1c741be85c69037 0x51a41cc21d0436 0x76443e487f81de))))) (q (q (q (q (w 0x66a451c20304fe 0x8742ad48a58a26 0x145e28b82028ab7 0x22ae29987c304f1) (w 0x22b6002800b01ed 0x193a457c1a90e31 0xc1a45cc0e101ca 0x15440f43078116)) (q (w 0x10fc239405380a6 0x114c1a1845680ab 0x18c03685b2903f 0x188402f85c0918f) (w 0xbf41a748c7918e 0x22be457868c9193 0x16f2465c0dd0779 0x233635f861d02c2))) (q (q (w 0x224a467c0cf0ed5 0x13b42a848d181ba 0x234e17e843509db 0x1ca400680090acd) (w 0x8b4113800891ab 0x8b411385a891af 0x34004863e91b3 0x2240a548db8d56)) (q (w 0x64410748dd81ca 0x237e00680090326 0x84410780471011 0x236e00788da9013) (w 0x14fa46fc00f11bd 0x3c3158009001a 0x3c32148e18c56 0x1b0c0ee81e30012)))) (q (q (q (w 0x2396044864291c7 0x239e07081230299 0x6e2472c08311c9 0x6e60a58843011e) (w 0x23a609181250c85 0x23ae36282fd0d75 0x19d2476c4a70952 0x72410748ef8b5a)) (q (w 0x5f443148f1839e 0x200e401840491e7 0xbdc20e83fd09b9 0x114a1fec41f05ea) (w 0xdcc376446388c6 0x48c32948f586ce 0x1de247bc6a7024a 0x17fa47cc17106e6))) (q (q (w 0x11d247dc6a707e6 0xc9c1a648fd88ba 0x21fe08c887e91ff 0x22403e80830021) (w 0x240e044814c9203 0x24163c180950299 0x3f2483c2fd0d0d 0x39401a81010762)) (q (w 0xec60f286748203 0x176a484c4a70819 0x1e410645db835a 0x84a106c22f035a) (w 0x2382485c0230052 0xc2486c2310456 0x11d200ac313002a 0xd94201490f839e))))))) (q (q (q (q (q (q (w 0x11ae219846a9223 0x90c4704913843a 0x1eec2024915847a 0x18cc2658624922f) (w 0xc4c00b80309233 0xd9c04d8405069e 0x9c6138885c802f 0x1892189c4cf0c5d)) (q (w 0x189248dc61b09a6 0x132431943138626 0x73c263491d893e 0x1104239847909aa) (w 0x247e264862e89ab 0x18ac1d689218f42 0x231c3ef43ad8882 0x126c20183750ae6))) (q (q (w 0x187426381750352 0x9040e785b30c2e 0x18ac10b8915121a 0x185e1af86190882) (w 0x135430b88fd123d 0x1284319862d075a 0xfb431384a5093e 0x247431743ad8882)) (q (w 0x18ca26ac44111fa 0x162c2eb46179242 0x18840c380b705fa 0x185c1af83750586) (w 0x1874263849b0c4e 0x245412081cf03a2 0x127c220862b09aa 0x128c31184a50c32)))) (q (q (q (w 0x247a05bc4a10c5a 0x18cc05b84c510ba 0xaf447083ad093e 0x61e2668632816f) (w 0xbe205bc0b71235 0x1ed410343818702 0x1a6c1e785dc875b 0xf241e785ea898b)) (q (w 0x17d41e5872089ab 0xf542f344d589aa 0x135626a87030dea 0x1c7a2c5c7870849) (w 0x1e7230bc5f30796 0x734109462b83ce 0xccc3a5462f83a6 0xbf444d474b85de))) (q (q (w 0x16cc0ba86268f3b 0xd9434347938f26 0x11402b47b58d2e 0x8e411f8590808b) (w 0x164603686868473 0x167a3efc16d0f65 0x10642d6459f8832 0x103e20c840e8b5b)) (q (w 0x233214bc2970535 0x61433b429b8f26 0x560e08014830b 0x1520e0c00f0b51) (w 0x394479405586f2 0x4060d181008b53 0x40224cc00b0931 0x5cc2be4101800e))))) (q (q (q (q (w 0x19de04787ac8afb 0xbf41b38063069d 0x10b424688408f27 0x231e35588da8f5b) (w 0x109a3c0c0050f01 0xcfc19848cd85fa 0x106c20e847491b7 0x1d2e3a5830891c3)) (q (w 0x14427048f38cee 0x24560b38600921b 0x51a48ec11b0291 0x1440f5491f81ce) (w 0x1b920f5c45308a2 0x14fa490c5c706d2 0x20c2491c08d010e 0x10cc3a04925811a))) (q (q (w 0x3c3e449278e66 0x8b446b800d1253 0x3c2cd492b844e 0x24b63968009001a) (w 0x24be002832f09c1 0x24006800f032d 0x3c0c844198832 0x131626286888323)) (q (w 0x41e084810709d1 0x842084c1b10505 0xc8c22a41b1846e 0x24ce42585429263) (w 0x2ca49ac2fd0c41 0x35441940b385fa 0x168249bc291079e 0x1c8c007800d0012)))) (q (q (q (w 0x3c00481928e47 0x3400486469273 0x1a1a373c6e7001e 0x81a49dc6e90352) (w 0x1d64212493d8eb2 0x42e08586088eb3 0x231a49fc4c90d65 0x127c46a82bb099a)) (q (w 0x3a4a0c2cb058e 0xb34165894107fa 0xf5c26343fd858e 0x134426687389283) (w 0x250c49f86ae9287 0x127c47e82bb0d5f 0xff61fe82410882 0x179a085c1170215))) (q (q (w 0x15fa49fc0dd019e 0x24329457f8352 0x17da4a1c00d001e 0x1a22087c10f022e) (w 0x24fe49f85dd01a2 0x5660ac815d0b8d 0x250a4a2c00d0021 0x3c46a49438e2e)) (q (w 0x1a6c0d4873491ab 0x25260368350928f 0x37413e494b85fa 0x87442d8912929b) (w 0x118e0f0846290b7 0x14cc4a7c21d05b5 0x254e06a859692a3 0x20324aac24f04fd)))))) (q (q (q (q (q (w 0x134c382495780da 0x86c02f876a92b3 0x1496292859892b7 0x1d1643887450d91) (w 0x29c05181d10491 0xa2c3e3855a814f 0x6c603e81b083a3 0x84a124c4d30de5)) (q (w 0x132c37947c7835a 0x81c01e818a90e3 0xf4c1b1495d8406 0xa3c14484ea86c7) (w 0xa3e08e87488513 0x32275c1190a21 0x1f40a445118582 0xcf619e845a8e93))) (q (q (w 0x84222dc0731015 0x46c40e480b810e 0x8c4115850e92bf 0x117c196845492c3) (w 0x2596203884892c7 0x24424b3c0590425 0x1f824b4c7530ad2 0x36c26f496b893e)) (q (w 0x10f621e88fc92db 0x19fa124c2490d45 0xfcc3ef496f804a 0x25c60b686f48fbf) (w 0x12f24b9c3650ef1 0x35c4b644bd8eda 0x25d624d837492db 0x139e034806509cd)))) (q (q (q (w 0x11da4bbc2cd0c0d 0x24fc311497988ba 0xe061bf838092f7 0x21724bec3f30de5) (w 0x13bc489497f87da 0x260614682d889df 0x213a322c64503b5 0x1f0c3cf484f8436)) (q (w 0x1e363c682088f3f 0x2724c1c05f1019 0xb9c1e040318062 0x84c03d409d85c6) (w 0x63405a8644930b 0x3743ec852e816b 0x19161ee888e831b 0x20fa3ecc08710d5))) (q (q (w 0x23410a483f85fa 0x17041b285ce911f 0xf2439f48f591ea 0x261e201840106e6) (w 0x219a4c4c3c90e25 0x8424c5c28b01aa 0x1862114c1dd0452 0xf7c2ee45918b22)) (q (w 0x21d42f043df906e 0x3542eb4837906e 0x4f243ac3b7127e 0x3449c498d80da) (w 0x1c3426487109273 0x263e26586ca8e1b 0x224632a83f31121 0x2646007800d024d))))) (q (q (q (q (w 0x1c3426584cf0e71 0xb0415e89428e1b 0x264e26587008e73 0x1944cac96d0a41) (w 0x266626786fc932f 0x1d324c7c98f0d79 0x98c05a499b86fa 0x144615e8510933b)) (q (w 0x1c8a4cfc4cf0c19 0x133c38d4723899e 0xdf412189789343 0x2696264873c9347) (w 0x132446ac72911a9 0x8741b28916934f 0x1cf4265870e9353 0x1b8c26586ee9357))) (q (q (w 0x1b8c26786ea935b 0x1af426786c68dd7 0x26c61af8978935f 0x26ce2e9828d0b71) (w 0x26d616d82d90436 0x1cda4dbc4c90d31 0xed406444c98992 0xd1c1c140b98172)) (q (w 0x24443d88788868f 0x26ee1f987b29373 0x200409d83e90699 0x133c39b49bd86f6) (w 0x264415949bf8e1e 0xfd42a349919272 0x267c304454787ee 0x1b4c26786d8933f)))) (q (q (q (w 0x270e26785c49383 0x271638284d30d4d 0x109a4e3c4d30b89 0xeb446449c9927a) (w 0xa3445e43ad8352 0x134c35e48bd8792 0x104c25d49cb8d3a 0x3743454413882e)) (q (w 0x96c20144178de6 0x12ee3b1813a84b7 0x1062322c3e30c89 0x19142004763857a) (w 0xdf44bc46459162 0x273643887009163 0x273e0028007024d 0x25124c8c1c11321))) (q (q (w 0x1a024a2c009001e 0x134c38449d1822e 0x134c38946ab8d56 0x48408f865293a7) (w 0x14a6294827e93ab 0x275e0b681750b61 0x2ca4ecc0e30a7d 0x2332059c8010faa)) (q (w 0xf2426048cd8352 0xe3c34549db851a 0x26664cc86f2871f 0x277616d87b11221) (w 0xb4616882cf118d 0x181208dc11b0285 0x1d4441f414382da 0x2684382460585ae))))))))) (q (q (q (q (q (q (q (q (w 0x1e9e3d386008ea3 0x18024d0c1570c01 0x48432149df87e6 0x74c0fc893893c3) (w 0xb2c163841893c7 0x198a4f3c24113cb 0x16c23dcc3f30f72 0x1c4a4f4c15702c2)) (q (w 0x1c2a4f5c73b099e 0x1e424f6c72f099e 0x270c2e649ef8576 0x27a424e85b28b9b) (w 0x270e4e385ba893b 0x5e2a384f7002d 0x22424e3c1530c15 0x134c359489182ae))) (q (q (w 0x5742f046b38996 0x134c2ef49e982c6 0x133438849f18bd2 0x175a4f9c6b30d4a) (w 0x17ca4fac16302e6 0x19124fbc5e90996 0x193a322c0d10796 0x27e6007800d0012)) (q (w 0x27ee35684d30e15 0x17a62f484cf0bdd 0x27f60ae81570ba9 0x27f42eb81670bed) (w 0x27fe17e873093fb 0x28062f283d50de1 0x27e20c3c1870c35 0x231c26989f98e12)))) (q (q (q (w 0x280e1ea86b4918f 0x2512459c1811165 0x280c2ef49458b92 0x28041b287649407) (w 0x175a3b2c4010806 0x16ba502c16102e2 0x16ce50285b302ba 0x281637180630b89)) (q (w 0x281e2f881670c1d 0x27ca0f5c45d03d5 0x282e15d8a098956 0x64600680090321) (w 0x283635084d30dc5 0x1a8a446c88d0d61 0x23ec3524a0f899a 0x12c4507882c91f7))) (q (q (w 0x10cc4284a0f84ea 0x200e1e4880290a3 0x2e2137c21f04dd 0x23c49140b984e6) (w 0x1d16100874484e7 0xb4243ac27510e9 0x5e44af42d18586 0x203e470880e9247)) (q (w 0x256a19ec4150679 0x104c081441582be 0x104e0ab87b88207 0x3b607880ed0325) (w 0x1ee6387846b0e25 0x16c62e283f30b61 0x17124adc2bb13e5 0x7e40f6495f86e6))))) (q (q (q (q (w 0x2846166812883f3 0x232249ac9350c59 0x54c3314a138aa6 0xadc15a892c82a7) (w 0xbfc17e870a942b 0x2743684a17877e 0x1bf41e785ee813b 0x1fd60d587f49433)) (q (w 0x1a8e35183c90d4d 0x12742e389c70c4d 0xbb61b882ec893b 0xbb20a8c1510c15) (w 0xf2438e42ed86da 0x1ad21b6c73f0dfe 0x8b417043718d46 0x286e1f98712938f))) (q (q (w 0x1982315c4590c55 0x27d430e4a1d8526 0x5c42de49f593d2 0x28860918320943f) (w 0x240647281751201 0x49447481730bb1 0x27d40a789010292 0x28860a789f51442)) (q (w 0x288e34e81730bbd 0x53c07389010295 0x289e0be87ee944b 0x28960a787ef1449) (w 0x24ba514c07d1141 0x28945104a2b80ea 0x28be255898e945b 0x55c300811f13c1)))) (q (q (q (w 0x28ba4f0c8e90c3a 0xb0c2ea4a2f9416 0x1c2c26587329463 0x27dc14986611467) (w 0x28d6517807b0956 0x28d425583d513ed 0x5b40b98a30946b 0x20ba518ca2f146a)) (q (w 0x244a51ac2b303b2 0x1db4408877b10ae 0x220c29b853907da 0x1ec519821d05b6) (w 0x1c323bdca2f0956 0x215e2558841108e 0xf2425584b11399 0xb0c2fb477b8ef6))) (q (q (w 0x5b40a78a31123e 0x244e517877b02c6 0x28c609281210bed 0x163a4ecc0e713b1) (w 0x14fa2c7c123023a 0x28c42c785f7023e 0x1dec0b681631226 0x12ac4d5477b945e)) (q (w 0x145c16d477b8ef6 0x7d60fa846e8a2f 0x1d603a832f06b1 0x1e441af83731386) (w 0x244e1e48a0e865f 0x20744d5ca1f0bc1 0x193a48fc14f123e 0x2822507c63f09a6)))))) (q (q (q (q (q (w 0x27640a3477b8ef6 0x18722ecc5d90a7e 0xfcc48849a19342 0x14424ecc6f30c0e) (w 0x24cc22981ab083a 0x2104386851183c6 0x24ce0f182b304ae 0x1a7426684ab0d95)) (q (w 0xd941978a0c943f 0x11a410b862a865f 0x10142b6881108de 0x1e444fd8433065e) (w 0x61e2558186865f 0x1dec4998913065d 0x954159432f90ae 0x12ac2b3446983ca))) (q (q (w 0x244e32784cb0c57 0x24ce0ca81930565 0x24cc31f84cd0c55 0x24ce255870c8c57) (w 0x1dec3158a0908d2 0x277c35e462b865e 0x6ac478828293bf 0xaf4160841d001e)) (q (w 0x210438681e508a6 0x6ae05d80c10956 0xcbc31589131412 0x58c2fb432f8ef6) (w 0xb0c2fbc9a102da 0x244e5108a250c57 0x268635c81630c41 0x288636281630c59)))) (q (q (q (w 0x14fa2ecc1730bb1 0x17dc4f0811f02c6 0x28b65168a08944b 0x244c50f8163030d) (w 0x244e0b189ca830f 0x282c1978a2d030d 0xe405141878ef6 0x1cf428884c88073)) (q (w 0x78c15982571082 0x1334255873c8147 0x28e051832f8d62 0x11a439b84ab1349) (w 0x1dec051832f0aea 0x6ac2ba40a3830e 0x1dec051832f10ae 0x12ac3a040a3830e))) (q (q (w 0x28e05187130996 0x166a0c3c9d30d69 0x21520d5c123024a 0xa0a197c1970326) (w 0x38c14c88fd039a 0x15f444189f7042e 0x184446a83f30507 0xf241618255057a)) (q (w 0x215441681e90326 0x1acc38686cb0582 0x12ac26582751082 0x1c32264c0a31416) (w 0xa0e4f982550506 0x31414980e313ed 0x12441d483b50f8a 0xa0c1f6885d1116))))) (q (q (q (q (w 0xaf437989f90792 0x7a432784b104aa 0x1c3442a82c108ba 0x31635e884113e6) (w 0x38e42a81fb03d5 0x282c26484ab0189 0x6542da40c58146 0xa0e47586b883d3)) (q (w 0x1c3442082b110a9 0x28e4f980c50146 0x13e027804709c1 0xcc2051c4ab0145) (w 0x5cc2d740c586aa 0x39c40e835582ea 0x190a1d4c14f123e 0xc840a383a90bb2))) (q (q (w 0x163a190c14f0266 0xea64f0812502da 0xed62fb81211449 0x18ac264c9131235) (w 0xc860518a0b0642 0x144650583a91411 0x282c05183b50991 0x28e05183210a22)) (q (w 0x275c300816b0b79 0x144604787c88643 0x106e20d841d08e5 0x10763c4821d0f81) (w 0x218a2bec87512f5 0x3a4514458f81e6 0x7260e482e08bb3 0x180609181250ae9)))) (q (q (q (w 0x1a0a315c1e30749 0x564313477b906e 0x1b920acc5b30bd6 0x58c35e45b39342) (w 0x1ae40ba85c0903b 0x207431245c18dca 0x20de11b85bc903b 0x215e31281550c11)) (q (w 0x171a40dc81b0d79 0xd561aa85eb02de 0x27e2431c81d0e09 0x11d211ec243047a) (w 0xd943874875870a 0xa744e3488b8dc6 0x182c0aa862691d7 0x4e22fbc5f70d7e))) (q (q (w 0x117418e49138f9a 0xbc617782f0863b 0x247e35e816d0c11 0x1afa16bc21d05ad) (w 0x27e21aac3551356 0x50c35c47238e46 0x25ee1ef82dc8287 0x64a2dac7970b69)) (q (w 0x6a434b49a183c6 0x133c39749a58e62 0x1f363e6898c9357 0x14da224c44908d5) (w 0x5b436344fd89fa 0x147a363c4cf0c1a 0x16f43a2836900c6 0x33c3e6451f8d92))))))) (q (q (q (q (q (q (w 0x228607488a08f9b 0x18d20a1c1430dc9 0x1f324e3c72102c6 0x15f430c47cd8352) (w 0x6a4294457d927e 0x18de03686368a53 0xf023e8c7d10781 0x2344349493f85fa)) (q (w 0x6ea468c6fb0c5a 0x25bc1084025804a 0x18409e496f841e 0x278602f813c93a7) (w 0x51c06180470acd 0x1b41a740c38296 0x1e2427e80fa9413 0x7402084e889fb))) (q (q (w 0x4ec1038205015e 0x1b43a98775131a 0x106233876e803b 0x51a057c7430545) (w 0x159a102c11d02f2 0x46c2d481470232 0x1dc03885668237 0x5d408d85d08e87)) (q (w 0x5cc2f9816d0c22 0x46e0a781630c66 0x38407289230acd 0x17cc30885d10236) (w 0x5cc0b681750c66 0xae44f9411b82c6 0x159a3b7c11b0d96 0x27ca2b3c0e501c2)))) (q (q (q (w 0x4943594a1f823a 0x159c03881490e22 0x59c0b585f30ba2 0x1ace0a7876f0c22) (w 0x1dbe0ab82cd0c21 0x1b2c3598a258c66 0x51c51246b38236 0x1acc08d86cb029e)) (q (w 0x46c3b786ca944b 0x1d0c09189f28237 0x287c308816b0ba2 0x289408d86330296) (w 0x2d208dc6b3029e 0x4942b84115822a 0x46e08d871e8ae3 0x1c42359c46108a9))) (q (q (w 0x14ec3d7840107e6 0x18442f982930f12 0x46c0a5817902fa 0xdac2bb46cb80fe) (w 0x100421c83a104ce 0x1ebc26084bf080a 0x13f429b853b0eda 0x27ca133c2930f12)) (q (w 0x5f42b38149024a 0x1b2c06582670be6 0x1fc08d86dd0e4e 0x12bc34c42678cfa) (w 0x15cc29e8789051a 0xd940fa8405124e 0x1d0408d82670dde 0xf0a133c67d043a))))) (q (q (q (q (w 0x52c06180590a16 0x2004074817d0b52 0x87408d83650972 0x30c1c486ee8187) (w 0x1c042f980e902fa 0x99c1e283c907aa 0x76a061c67d0e82 0x24c2074c4930a4a)) (q (w 0x5fc0a3426788b2 0x31619f80c48743 0x23541e1c43d1081 0xdf415e82c10a9e) (w 0x1cf422e897906fe 0x85c10d821d0ba2 0x184221cc9f30e1a 0x12b438044938586))) (q (q (w 0xcb435944b98792 0x142e15e89f289fb 0x149628287b71299 0x159e44780870329) (w 0x21ea2f9c66f06b9 0x1f541df466f8fae 0x21ac006467d8b3a 0x1afa359c1e310d2)) (q (w 0x1f4409f46cb8f26 0x45c08687a68ddf 0x1d0e41b8666822f 0x1dbe00680091251) (w 0x7b432e80051219 0xbe421d883a83db 0x201a02ac05506ea 0x226423c8465087e)))) (q (q (q (w 0x242221dc97908ee 0x1dea232c48f0b5a 0x126c263448f87be 0x168424f89a68cbb) (w 0x34004893910aa 0x1aba3bdc419001e 0x24e2357c84110aa 0x10419988550a16)) (q (w 0x9c26e87f90682 0x10fc22084c308e2 0x10ec2cf849f0836 0x1e8438640278946) (w 0x9e250849f004e 0x1c32020c7391389 0x127c4f94341893e 0x107c4ba443b857a))) (q (q (w 0x5d410b87b2883f 0x1c5c2e488e107da 0x131a21fc6c30f9e 0x1dea238c441121e) (w 0xd7c1be843f0876 0x10ee26d84d908e2 0xb040fd849f0d5d 0x107c42e41fb8876)) (q (w 0x128401381fb0682 0x114419f854e804f 0x9c24f89ac83f7 0x33c0ad8596804f) (w 0xcfe24183c0819f 0x554032896d0271 0x10ee22c87fa883f 0x25aa21fc37d08ed)))))) (q (q (q (q (q (w 0x100c37a44718956 0x59c37a44c386be 0x1366303829d0bce 0x16a44918a270f55) (w 0x17264b886ba8b3f 0x1362357c2b50491 0x143c11f82e10572 0x53c12482b70d5e)) (q (w 0x188a15cc5c9047f 0x5cc0b185e70b3e 0x1aec15c86070dea 0x25da11fc23f0492) (w 0x170c0ba86bb02d6 0x92211fc23f0dea 0x133c37942b98586 0xece1d980c889b3))) (q (q (w 0xade15a82b70a1d 0x8743c4806d0b19 0x167e15d86ba8b1b 0x961088025041d) (w 0xada2e4c21d019d 0x26e403742b79166 0x26400183f309f2 0x62401e86070de6)) (q (w 0x5340a58203023a 0x32c06980cd0eea 0x156c14585970a66 0x8fc36886490bce) (w 0x874169813300b2 0x16a43258148819b 0x1e22069c8e702fa 0x100c2b9853d08e2)))) (q (q (q (w 0xb4c11f83f31326 0x34c2e183730de6 0x6a406682b90c0e 0x92402c866d0d12) (w 0x13cc22688a2819b 0x100c1f989768ab7 0x1c0a2f3c373047e 0x132c4288701093e)) (q (w 0x179e2f3856d1022 0x1bcc2f382b70b85 0x19b412480cd0d76 0xade15d8248819b) (w 0x257413c819903b5 0x1e2429987750f86 0xce44ca4199843a 0xf4c1e8891310e6))) (q (q (w 0x1f84330843310b6 0x132c380849f0e06 0x87415c8607021a 0x192437b82b70d76) (w 0x1a240d4823f0da2 0x19b4066862300ca 0x148c0cc40cd8de6 0x33437a41998a2a)) (q (w 0x1aec10e87fe819b 0x19b434481a9047e 0x33412482bb03b7 0x1bec25389cc819b) (w 0x1bd2066c0cd0573 0x145611f83ed1222 0x181a291c3730805 0x1bd429182c312fa))))) (q (q (q (q (w 0x14ec3d782490b86 0x19b406682850f12 0x276403745e7847e 0x2c400184f90586) (w 0x9f413c803d0032 0xae40d481db0406 0xb4c34486d10c92 0x14cc3e18775043a)) (q (w 0xa143c4853b0f5e 0x26411f866d019a 0x1bd412481330bce 0x132c26781988033) (w 0x9f406b86f309ce 0x1b4432481a903b6 0xb4c12482a50d12 0xa143c485330f86))) (q (q (w 0xf611f866d019a 0x1bec26584a70e01 0x1bcc00c8623007a 0xc6a00cc2490b3e) (w 0xf611182210722 0x1d3c40884490849 0xf416e85330a72 0x2c424f87030866)) (q (w 0x1bec37e8701047e 0x10944b2846a80df 0x10cc3a78811007a 0xb6441585330a72) (w 0x9f4058806f03ca 0x8fc15286fb04f2 0x101201ec23f0f3e 0x11c401e406f86ca)))) (q (q (q (w 0x643448701094e 0xf643886bb0492 0xf204cc1b7111d 0x83a01ec2490576) (w 0x80415281e50fce 0xf40d382490032 0x127c4e640b19332 0x1bd429185c2819b)) (q (w 0x1b8206bc23f0102 0x150c1f680d70a2a 0x14ec3d7803d034e 0x1bf406687e105b2) (w 0x6405886bb09b2 0x11aa06bc249047e 0x129c37d8485118a 0x83c10b80d7139a))) (q (q (w 0x1c0c01e81a703ca 0x1f8416c85391022 0x1aec26c86fd019a 0x92411f80190162) (w 0x116423582b881af 0x14e440880d708a6 0x33438187e105b2 0x1bf40f2820f042e)) (q (w 0x69c05886bb09b2 0x8fc1248019007a 0x85c21887728033 0x14da01ec47708e6) (w 0x1fc1ad40b1897a 0x4f406d8106819b 0x21744cc40d78276 0x6de00c86ff0333)))))))) (q (q (q (q (q (q (q (w 0xfb426d84c308ed 0xb6429d87af036e 0x273411f849f0fc2 0xaf44b082b70d76) (w 0x6de00c86ff0492 0x1f8423a80b105b1 0x124424a84d70e06 0x92415e8961036e)) (q (w 0x273400c86ff047e 0x151a058c2b70d76 0x209400b41b789ee 0x18c1b1821b0806) (w 0x1ebc37085c30dea 0xe04400876d09f6 0x14e429d835f06ea 0x181c01e85330a6e))) (q (q (w 0x1bdc16184d705b2 0x124437c823f0da2 0x125424b87030fc2 0x273400c86ff0d12) (w 0x19b415b86bb0492 0x110a00bc1bf0162 0x1bd420184a706be 0x1be411f83ed09b6)) (q (w 0x14ec3d78199096a 0x6437f89cd05b2 0x20ac15b86bb047e 0x5c4b589cd08f6) (w 0xaf415b89cd0a1e 0x5e12482c10492 0x6634d88530d25 0x150c1fd80290f05)))) (q (q (q (w 0x2c615d8678807b 0x3cc07784990fb9 0x129c20440ef8952 0x23ca0ccc1e30932) (w 0x26dc0edc08f094e 0x66401e869501de 0xf633987fd011e 0x25ec29d87af0bf5)) (q (w 0x1a0c1af814f0d36 0x10143f282fe81df 0x127c34c868d0796 0x177400b814f01de) (w 0x2c4345835f042e 0x3cc072890b124a 0x23c3fe81490196 0x19dc0f286788163))) (q (q (w 0xac014888f000a 0x14098812881df 0x3bc0a580b1000e 0x4a2079c08f0a86) (w 0x1c002817b0576 0x53c4dd868c8253 0x4a4341868b06be 0x85c058811d0bfa)) (q (w 0x3cc016866b10b2 0x19e404780ef0296 0x7bc01685f281df 0x3ce077808f000a) (w 0x19dc01682b1111d 0x1405880ef01e6 0x2c401e86788163 0xefc248866e807b))))) (q (q (q (q (w 0x1a6c262848f081a 0x229a058c0170bba 0x132c34a869903ca 0x132c34540ef899e) (w 0x4a644b833481e7 0x32c15d80bf0161 0x4a42db88e7029a 0x79434a868b071a)) (q (w 0x80409188a704b2 0x12a424f87e30d1a 0x1a64253869305fa 0x3cc416803d0d0e) (w 0x81417780568163 0x840148445014a 0x84c23c87dd035a 0x8a40d8823703c6))) (q (q (w 0xd9c1b285b90d2e 0x1a1c100835f0b6e 0x127c253868d007a 0x29605880f30d32) (w 0x1a5419284070761 0x22a42fe832707e6 0x52c0a6814f023a 0x1a3431d86850d1e)) (q (w 0x12a424f87e30d36 0x1a64253869305fa 0x3cc416803d0d0e 0x1f74044868b014a) (w 0xe3419440b18162 0x32c3fb80b08253 0x1f8c346868b0252 0x1a4c17e84a9093e)))) (q (q (q (w 0xf43438699094e 0x19e405280f3105a 0xbac1c588b6807b 0x20043ea80b30776) (w 0x10142b484d309a2 0x11743fd40a585fa 0x3ce42b86bc8163 0x4a635a828d0d39)) (q (w 0x184a098c0dd0d05 0x1afa0aac6cd02aa 0x12242b8419993d2 0x81643e843683df) (w 0x8860d08467101d 0x6ba111c21d0405 0x99401342598462 0x99603f88a0804f))) (q (q (w 0x12e43998927003d 0x143428083c9034a 0x1c9c36e83d10a42 0x1d041b2836b061e) (w 0x15622f8054803f 0x9e64bc81d30f41 0x27e215bc2c313e5 0x263a15cc8d50996)) (q (w 0xa2c46742eb8576 0x11b4191843a85df 0xc6e1e78a1c85ff 0x79410881c70a85) (w 0x135c263801e8423 0x114c39e840106ae 0x210447e88770ad2 0x6bc0e685050ea6)))))) (q (q (q (q (q (w 0xfcc209866311e2 0xb0c16086111322 0x1c443948447041e 0x27cc38681e50e3e) (w 0x104c249401f8266 0x8bc39e85d106e6 0x1c7c38888d50462 0x27cc00f82c113e6)) (q (w 0x27cc15e871f02c6 0xc9e146884c803f 0xb043b74335849a 0x7c02c82110a16) (w 0x7e4f9870d0e52 0x1cf410b83f313b9 0xb0c12c81af0c22 0x26b41d881751082))) (q (q (w 0x1f4041808f0ba2 0x79438f87110422 0xae212cc9f30e1a 0xd5e15e89f30582) (w 0x27cc00f863304b2 0xfcc3dd8522803f 0x17440ba82b70c22 0x7c061871e84b3)) (q (w 0x1a640d485168187 0x46c2508733094a 0x46e00f807b0872 0x1c4408d80c304b1) (w 0x7c03d84390e3e 0x184208dc1d90c66 0x9e41af82c30fbe 0x24e408d873d04b3)))) (q (q (q (w 0x1ca438689f303c2 0x1ec21c871f0e22 0x235208dc50b003e 0x1c344f982c104b2) (w 0x1ec21c871f0e22 0x10e43dd41e1803e 0x185a12cc01f00f6 0x209c20080a702fa)) (q (w 0x184416083f300ae 0x13f403f80c3056e 0xdcc4d685d100ea 0x1c44386835f06ca) (w 0x18cc00f82d30e3e 0x78439e811b13e6 0x96420182590a16 0xb0c30883f302da))) (q (q (w 0x15e38f871113e6 0x1ec1f984390f65 0x15c0b18711003e 0x2ac2a040758e3e) (w 0x194034833b073e 0x198c09c812f025a 0x14d4187875309c6 0x58c16d88830a66)) (q (w 0x196c03a810d07e6 0x10e438887270dba 0x1c7c02b801f00f6 0x27cc17589f30926) (w 0x8ac15e82b8803f 0x182202bc9f30462 0x1c140b680758586 0x29e4f9801f0996))))) (q (q (q (q (w 0xbaa055c16900e9 0xec2053c9f3014e 0x20403981af1082 0x30e10881e5045e) (w 0x105c40884a30f71 0x246416d87a30a72 0x1c3c22c87eb044a 0x23f4229884b0762)) (q (w 0x6bc0e688410e16 0x263c0f2820f0fea 0x84402c80a70576 0xb0415c80c30b8a) (w 0x132c4f9870d057a 0x25043dc411b803e 0x786229845909ae 0x1c24420870b103e))) (q (q (w 0x12b420b425983ca 0x23c48c87a3095e 0x204412c821100b2 0xaec4c782db0a72) (w 0x85c02b81d3014e 0xb0415c88f10236 0x7c26581e5057a 0xd3212cc9f30e1a)) (q (w 0x26b415bc36905fe 0x14e4400881104b2 0x15c16d870f0a66 0x30c2e2811b042e) (w 0xb0415c821100b2 0x29c15d898f057a 0x27cc386801f0996 0x46e1ab89f280af)))) (q (q (q (w 0x23f42e282250e1d 0x46c0e6898f0186 0x132c10b820f0576 0x27cc38681e5003e) (w 0x18940478330839b 0x33c40f84571096 0x6bc0d3868b1082 0x7c265820f0fea)) (q (w 0x73402b89f703ca 0x9664f9870d0422 0x20442998801056d 0x11a434542b78a72) (w 0x193c09d82ef020a 0x1ef4043808d1232 0x1640e68201135a 0x30c2e2816f0422))) (q (q (w 0x7c26589f30e1a 0xadc3a9805713ee 0x84402c81cd0a66 0x27cc38680c30b8a) (w 0x132c12c82310e1e 0x17140b782db003e 0x1c3400f84cb0186 0x73402b89f713e6)) (q (w 0x15e4f982eb0236 0x6a420b84ad0e15 0x1a2c20e88930187 0x1ec48c886302df) (w 0x256c4c7805900ae 0x1c120e6c01f0996 0x53c0a342599036 0xa8625082a0856f))))))) (q (q (q (q (q (q (w 0x289c382895f0f29 0xa7c3898147095a 0x6a43d7870b0542 0xadc16e841d0a76) (w 0x874345805913e6 0x73403d895b131e 0x73c0ea88fd0e1e 0x1c3402b80c10236)) (q (w 0x97405e801f0996 0x736126828504d2 0x7320eac8fd0e1d 0x13bc4a741cd8502) (w 0x1c4c385870f08b2 0x1294257885508a6 0x1c3416188570b5a 0x15c03d801f0996))) (q (q (w 0xab44f9895b131e 0x196429c425d93e6 0x116422e82db0e1e 0x171422a80ab0436) (w 0x193c3df80710096 0x7c265870d13e6 0x256c4c7805700f6 0x1404588ee8157)) (q (w 0x954156825d0156 0x132c384870d13e6 0x95624480ab803e 0x21043d6842b03ad) (w 0x241433a809f0142 0xd7c3d0870e813f 0x276c3ca88850862 0x1bcc38987050792)))) (q (q (q (w 0x1db43d784ad0942 0x6a429b853b0e16 0x171410d87ff05b6 0xadc08d809f00fe) (w 0x2c06080bd028e 0x1ec3868255000e 0x256c4c7805900ae 0x132c055868b039a)) (q (w 0x9dc3ff409f803e 0x1a2c10e816f0f46 0x2844d1870e8143 0x25c161811b10ae) (w 0x27cc003800b0122 0x1ec00f84cb0e1a 0x256c4c7805900ae 0x27c48c80ab049a))) (q (q (w 0x27cc15680ab0912 0x7c26588628123 0x41451a409792b6 0x253c29987530276) (w 0x1ec4f9821d012e 0x256c4c7805900ae 0x31204fc9190122 0x85c21e40a18096)) (q (w 0x11440ec8841105e 0x46c13c80a108aa 0x263c02c805700f6 0x2ae386845d12b6) (w 0x7c265809f0e1e 0x86c51a4097812e 0x48c51382b70b8a 0x40408d409f80f6))))) (q (q (q (q (w 0x22e404f864f050a 0x15c02c895b131e 0x2442b8801f0996 0x25c08e81410e1a) (w 0x6dc00a40c593e6 0x26c2018405061a 0x13ec3d78207069e 0x14e429d87751002)) (q (w 0xb7200ac3670a66 0x1c1c3828015018a 0x22c4d680f90da6 0x86c51a811d0c12) (w 0x27c32780770b8a 0x1ec38685711172 0x263c048805900ae 0x132c4f9809712b6))) (q (q (w 0x4743044015803e 0x171400a82b702d2 0x22e404f864f00ee 0x16402b801f0996) (w 0x2442b8895b131e 0x564f9870d012e 0xda41a6826708d9 0x2004408808b135a)) (q (w 0x14e43f988230562 0x8744a78a350a66 0x5412c80ab0e1e 0x256c4c78091012e) (w 0x132c38689f300b2 0x5602b807b003e 0x1ee2048c2790e1d 0x6a422c868b094a)))) (q (q (q (w 0xc1c420870b08a6 0xd94382409784f2 0x1c3c1e188548137 0x1c1204fc217043a) (w 0x128425684d5080a 0x215413c884106be 0x2ae00f84cb0e1a 0x1bcc43d847f1315)) (q (w 0x12b4389868b091e 0x1db426584a10b5a 0x1ec04f82db0a6e 0x27dc12c870d00ae) (w 0x46c15882bb131e 0x3164f9801f0996 0xd7c183809b1359 0x212204dc01f0996))) (q (q (w 0x1fcc04d846d018a 0x2ac38785391022 0x27c16d853b0f5e 0x964386805700f6) (w 0x46c15882bb131e 0x26e00f84cb13e6 0x14e4408884908d9 0x14ec3d780ab0e1e)) (q (w 0x15c03d809f05b6 0xaec4c782590e1a 0x21044f9811b0562 0x31600f84cb0136) (w 0x1bca080c4530e19 0x1294182868b12a6 0x115c198835b012e 0x40422c84610f72)))))) (q (q (q (q (q (w 0x210438580c506be 0x20443d780ab0136 0x96416d85390a76 0x27c3f9801513ee) (w 0x27cc15d898f0562 0x132c02b807b0236 0x24204bc70d003e 0xba048c35f06e6)) (q (w 0x210446d8353085a 0x117442a827908aa 0x7dc27b8030805f 0x11bc188833d0a8e) (w 0xe6c017870f08da 0x1ebc04884050806 0x14e429d881109f6 0x16a40a785c505b6))) (q (q (w 0x22e401a814b0e0a 0x4c04f809701f2 0x1c3422387f30562 0x15c03d86d30e0e) (w 0x132c1618609002a 0x27cc15d898f003e 0x532017c11b037e 0x128438940319172)) (q (w 0x11fc385887b0123 0x1a2c4c5828b0352 0x53440980ed0de6 0x1db40ec85170996) (w 0x87404bc2db0a6e 0x23f422084b28137 0x204c0768217087a 0x26c387814d012e)))) (q (q (q (w 0xacc01889f704b2 0x132c3868571005e 0x5402b807b003e 0x27cc15d898f0236) (w 0x285c1e58704805f 0x54386892f135a 0x25e00f84cb0de6 0xa4c1e7847d10f5)) (q (w 0x1bcc04b84a10e26 0x122407880f50c9e 0x540a680cb017a 0x1db429987d5055e) (w 0x27dc12c82db0a6e 0x46c01782ad013e 0x7c265805700f6 0x27cc15d898f0e1a))) (q (q (w 0x53407381ee812f 0xabc04b803111ce 0x7c265870d005e 0x27e2017c9f3002a) (w 0xcaa018c299052a 0xd842c6854d0086 0x1ffa00ec01d1292 0x1ec036898d0186)) (q (w 0x1d4c345891900ae 0xb0c42b82db0a66 0xbc00f84cb13e6 0x10e4ad898f042e) (w 0x1ee404bc4a3082d 0x114c240845904fe 0x210421481d910aa 0x1ec21081a90b0a))))) (q (q (q (w 0x1dd4345891900ae 0x2044299874f0f86 0xb0c42b82db0a72 0xbc00f84cb13e6) (w 0x1c344ad898f042e 0x24614680908137 0x3741e08483086e 0xbec04d870b0f32)) (q (w 0x1f543e1868b1232 0xb0c42b82db0a66 0xbc00f84cb13e6 0x26b44ad898f042e) (w 0x414102409b8086 0x1c4c227852f051a 0x12b4250835d0de6 0x21540f0409f885e))) (q (q (w 0x33c0ec89f709fa 0x210438581a90b0a 0x10c4d6809b013e 0x1d4c3ba87c31022) (w 0x71c16d85330a72 0x46c42b81cf03a6 0x1c344f982170586 0x5402b807b0e12)) (w 0x256c4c7802f1232 0x10e00f84cb0d16 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1982607),(11,14362787926),(12,931005871429744064899861381174),(14,20741591632326512252636050021638707652823126771419338772840479),(15,1982578),(18,8486322025807343861928),(19,75264524660125464578752590),(23,1982623),(24,833266547921461338),(28,62871558931738411075223692),(30,100067303481398),(32,1376352),(33,16241836209),(34,918845935957803149),(39,8486466158036507517062),(41,16616688715103144019930474951534026758),(42,616566986015747811328042590413),(43,1982639),(55,12987016787981637378080),(58,12550094876),(61,1425454),(72,1040380996308377655),(75,1121496368813432855),(76,1040445325121503367),(78,188030850195478),(80,14027415695),(81,9150620989088540336225),(82,1271282688770091462077457424766480533688680471),(83,1982497),(87,240186966941167111731060932625),(88,1085496716370075823),(89,562165413741641321675455296180960576946210),(90,282270278373146871828672757766),(91,1121528809910419486),(92,134700644655253),(102,936862535235395729),(103,2398324453952576544793),(105,64684431147822691342467158),(107,8296213649545309759541139105619982),(113,1085496717980680366),(116,35365286459710967164330002),(119,56523997470041351245226038),(121,864778000343449633),(129,7626485626920758319577906935300162),(131,123615100178952994481725446),(132,6789226075724801294471),(133,85765866643483),(135,711654509138894875),(138,2312420019852856447709170228224006),(139,864741160529420315),(141,1982632),(148,9150449853946866901047),(152,7084369427269700280343),(161,927847086824210465),(168,702614320642777113),(169,10551947454772330766350),(170,9150449837458353037343),(172,86871620321313),(194,106114214731921),(195,16644522104),(197,10994736881380184383498),(198,26296202859679909463449626),(200,1026919682631073959),(201,94018043199622),(202,98416089710726),(203,124804368777350),(204,864774695634083871),(205,14315123789751604543522),(206,92918531571846),(207,95117554827398),(210,194621209395299),(213,9150427321111833264248),(215,1040428282691272873),(216,1085463728873529489),(218,1040432130981970062),(220,69520872336584250657857686),(221,1035927981128999046),(222,1035927981531652230),(224,1026919683100868776),(228,869291496448516256),(232,279794095952431733781381193750),(234,1058473467592966234),(237,601709589149281074296187338886),(244,70729060313450381449445510),(245,8892389113697733558444),(246,70730646913613844503167147),(250,34155991763778153507848224),(252,1053939631262097546),(253,1062978719844016334),(254,12987052816778589241376),(262,788223404620783751),(264,1058448728514699406),(272,1117025214175510701),(273,11142342363015744405542),(276,842269349196734606),(284,7121262966551994310710),(285,113808983597127),(286,1085466478122246234),(287,14362001441),(292,14362820694),(296,36574286156395326617550880),(301,34155991763780352531103776),(306,968387730009694353),(309,102816485294234),(311,34155991763778151293124625),(312,132506923532469),(313,932341339932188702),(316,132506923434153),(321,8486466157489234174016),(324,123617129618052973334986786),(327,932347937874485393),(331,869296444452053046),(333,105563720646689),(337,11806208971939372072977),(348,133052987965608),(360,11275575354),(363,1441214007528063023),(374,122407908650548009959440401),(376,14832705692),(393,15704768542),(397,299615645461887267888804659225),(398,132506923376816),(399,13577348635934461657136),(400,864776900026572833),(402,1349335297463611990350640413746811213680492578),(403,36572404367797585294180384),(404,29319845722928921377816598),(407,1085496712611577990),(410,54103894832584708849975328),(411,13245271208861257801798),(414,32947139713123221101887532),(415,12618090908207934758934),(416,2040042),(419,995410430440046736),(426,105563317993505),(438,1117024663345430617),(440,1117010367815032890),(442,1085492868750647503),(443,1026937277300465809),(445,3547423),(448,1085492868750647441),(450,1049444827861950624),(452,932333094467453073),(454,6899901992032109551670),(455,15704965174),(457,121510263619771),(458,119311374639250),(464,869282149592932502),(466,8486322025257252274310),(467,819690869933482013),(468,58035339139943329654644769),(470,255041945181199821217651351566),(471,1589806406348177440),(472,8670987641421523443850),(473,995394484165582994),(474,58035339135439730027274273),(491,1121521666105114777),(492,132506922590289),(493,1117025214511390934),(495,1116992773347090489),(501,240188176272891670371462545434),(508,125359158263965),(509,1058448728716075162),(510,16712081601),(511,94018647244934),(519,1859799),(520,109412615340170),(522,2398328957001978265617),(523,963870381855465495),(524,124806650757288),(525,16175112400),(526,34154552733070276633559054),(527,529526884168629542562048714466003387629583),(538,100949475365906288218857546),(539,11437373169657520209951),(542,1085496718316142761),(543,1085497266461343889),(549,500915750973232424705161973518060919259202),(550,3547447),(557,842269899086766219),(561,129207784399021),(562,74962403921718345767469234),(565,13577348635934797389872),(579,1819518578539003956),(581,1094503917571096746),(583,1116998272919207993),(590,86871888756769),(603,1020120928945452853645913292880),(605,2398292919958622126094),(610,9150548930945954291766),(612,864793393640513569),(618,136353804386393),(623,14351864145614343323654),(624,8486466158039661658246),(625,3416349),(626,2312442300355490579888528234397714),(628,15089733908562725388294),(629,720663362091032723),(630,1508763056686546982),(632,3514655),(633,3547439),(634,157784281120800),(638,129206509478058),(639,3547417),(641,2398328948755641090070),(644,1116998272918749241),(648,7637740263871517638790),(649,3186987),(651,2398292928205697630240),(653,3481903),(655,594269252609454745176567570470),(656,14315123807345938333762),(657,12987016787981905428497),(658,10588822942266880737311),(659,2892087),(660,31131869222130632009891854),(663,10551929453568162258970),(664,80273610948675),(670,3547457),(671,711649014735487006),(673,1058448728514674830),(674,819684821210210321),(675,123314123386407213708361757),(676,1035908187906162790),(679,1062978719843991756),(681,3481935),(682,3514703),(684,827043686533867342118183862342),(685,1072112596985051201050039861270),(686,3449175),(688,3514711),(690,3579078226248617820189),(691,62568515887658852229988495),(695,1080959577744744497),(698,1080944184179867760),(699,289712427268365160154757873716),(701,4464580488581832179744),(702,963870386419859479),(703,31435871654542306642878486),(706,11142297321521979711530),(707,12618036865563303231567),(709,1914087023150120998),(711,968361891486376071),(712,7600878300365559554063),(714,1085496717980852429),(715,19647073926779507122053142),(717,1116972981198831736),(720,1053922586415644778),(724,87421443252359),(725,7896026202252887867535),(728,702640713217318928),(729,927847086958428193),(730,73450877460084016599351430),(736,927847086018904097),(740,34154552728566677006180377),(742,15704653840),(748,968370137823649937),(749,792729753027223687),(756,15704719384),(761,1053956125546889354),(763,105563720744993),(764,238048629882912),(768,8855279415932480438384),(770,2089330851720873443147043565862959),(778,1445717610041311280),(789,69520134529876093897367686),(791,128104850071694),(795,217903743965704388027491803161),(796,4169450593402942259232),(798,450658537199416747288189943862),(799,837749804301860922),(801,864771402066083904),(802,3579078225696647274521),(803,927821796849270862),(809,80273610948704),(810,86441553801710807428620317),(811,24181431311140196295327758),(814,1121523865061335224),(816,299615645461891771489036132384),(818,132506721845329),(821,936862535235526815),(826,1058470171071824010),(827,8634008580482332352650),(828,12483739702),(829,36573843430029008950460454),(830,1697905443869343766),(831,1049465169229701254),(849,963872582959571002),(853,1876154),(857,8412557569709665534091),(867,8633941003392942563361),(869,827001978482396661619754393617),(883,927840490828922958),(885,15705161806),(887,26297162157915291007500302),(902,1982698),(913,128654941454504),(929,8892195431967533416464),(930,1080969473349263407),(931,12322934001327489499206),(932,788217906391629969),(933,579425459516324627911827079302),(934,596758433233301074223644999712),(935,3383655),(936,1917024),(937,3383583),(938,2629919),(939,869295894964723857),(940,1364647868610920486),(941,1117019159009239136),(942,1117019161626460249),(943,69518842983037269615321177),(944,3088695),(945,124807120519336),(946,871584749913088801011032358944),(947,1058459725644046478),(948,1950094376537817120),(949,19647110820264355939139598),(950,3449209),(951,8412526041763293757582),(952,1445722008624889912),(954,3383599),(955,1697910392007360544),(956,299615645461932312132019552281),(958,29319698112917294823981078),(959,932333094467485841),(960,102265051635847),(962,8855473062466563088465),(963,3481959),(964,11806425149669892284448),(965,1080949679992873053),(966,1292558934397468686),(967,932333094467477639),(968,1917114),(969,100949106403997718168330257),(970,106393368057717874364260432),(971,1094477525801844870),(972,932354531118497878),(973,11437526296992653131814),(974,255044967790932805512935505942),(975,170978420654112),(976,132506923630800),(977,2398292919958622093326),(978,238048629948448),(980,932341340871843994),(983,3514721),(984,2892097),(986,8855364996965891448886),(987,3449143),(989,194068164771872),(992,1445681871819423758),(993,3383607),(994,4464634531777360625696),(995,792729753027199111),(996,788210208669253766),(997,1292563332980850710),(998,255039526444008785631066185753),(999,1876188),(1000,1292580927314640918),(1001,26599578080272879938953242),(1002,3383639),(1003,3088727),(1004,932341341543014539),(1005,106115020226720),(1006,819735405792378934),(1009,1117010367546597430),(1010,2892119),(1012,932347937941610635),(1013,932341891634380959),(1014,1589797059895279630),(1015,842261101920067731),(1016,7084265876919165763648),(1017,842260551895662682),(1018,8670811988390934077609),(1019,842269348257251467),(1021,1062978718233223343),(1022,932341340804694166),(1023,2398292928205429145614),(1024,3383631),(1025,12359863518272464486432),(1026,13208413754460270542886),(1028,792729753094414482),(1029,932341891634380939),(1030,14508844000472858901004302),(1032,3481969),(1034,7084382987553988771984),(1035,1035877396009836583),(1036,1035927975893524519),(1038,864777996384026657),(1039,129207784546474),(1040,6862832853051513225232),(1044,136355750281302),(1045,8053997654),(1048,936862532081139847),(1049,36573843362457421347078166),(1050,1085496717980844236),(1052,7711671320714378879023),(1054,13872496542762075086873),(1055,108202661326189092844003375),(1056,16242229475),(1057,932333094467453063),(1058,188570606698528),(1059,129207784136843),(1061,129207784038539),(1063,96718529974000387191210001),(1066,132506923581610),(1067,711654509071835169),(1068,1058448728581857422),(1069,299615645646426766220542205984),(1070,134156593750236),(1071,13208413754460270772294),(1072,7084261359569871495198),(1073,105563720204321),(1074,128106058031264),(1075,2398328961401299927062),(1076,11745468558),(1077,96218677321870),(1078,87971601694743),(1079,10552235715936553009183),(1081,34155991687204313848217632),(1082,8892393599154747941024),(1083,3449191),(1084,74962293209726508034818248),(1085,13872496542762007986201),(1086,102815746965555),(1087,968361891486474387),(1088,1094477526070542490),(1089,3579082729848245190688),(1090,12987016787981636993041),(1091,12986944727638752886809),(1092,6715398548333900587023),(1093,1080977166776877137),(1094,16107651184),(1095,932341341542989959),(1096,29319808829440772280672285),(1097,16926990841650492131688462),(1098,1062978719844114637),(1101,29319698144468883111936022),(1102,86441553801713007995387935),(1103,10551929453568162258958),(1104,968361341327909006),(1106,11031603344631304355874),(1107,1094477525197996179),(1108,29319698112943136233275424),(1109,1445686270402904102),(1110,963870386017198219),(1111,1035927976296177703),(1112,1085496716705530001),(1114,113652751966364216383438932),(1116,716156463526002778),(1117,1445708812874612768),(1118,36573585126071831024295968),(1119,7627032798534148582955071864234054),(1120,26296534905579585849786399),(1121,1103515515208163498),(1123,102266662387880),(1124,12322888959833724805134),(1125,12617969311018801094687),(1126,108202698242195238399959087),(1128,4665484102188652763256395961466894),(1129,279805884750272098667825020966),(1131,8412584591307564245127),(1132,68915892971992665942253714),(1133,114912791191690),(1134,788217906391621767),(1135,8412526042313250930856),(1137,58035339234529919429312576),(1138,7084337941660231131200),(1139,842260551761551502),(1140,7084391984856363483200),(1141,869290946692645017),(1142,1094480267869478976),(1146,1080977169931051089),(1147,716157561896435770),(1148,36574175471427282584936465),(1149,102265051127866),(1150,132506923630768),(1151,12322906976431257542670),(1152,58034896418080613427060769),(1153,788217356300238983),(1155,7600878270131204579382),(1157,96768768532615),(1160,12987016787981905813536),(1162,7084252339176946802713),(1163,3579064711051689197600),(1164,16241639454),(1165,12483543070),(1166,720663362090942603),(1167,864776896872398881),(1168,927820695659610193),(1169,87421711687819),(1173,8412584591307564245134),(1174,1116991675178483832),(1175,8671005660219421343883),(1177,1917111),(1178,8486430102296889712670),(1179,4464580488031405129753),(1180,1026919682631098536),(1181,8486430115490425069607),(1182,1616818657659502606),(1183,12618036865013211848726),(1185,98967590600800),(1186,810742502202146832),(1187,9150620988537844391975),(1188,12322780866295170981919),(1189,100949106358957323512569887),(1190,11437373169657520111647),(1191,1441214007527989280),(1192,1855545173246074912),(1194,11437247068317056942099),(1195,23878056036510077672480790),(1196,786491),(1197,1982657),(1201,1085496716705767594),(1203,96768768655375),(1204,10588940058399664103456),(1207,8597218666330316988586),(1209,299615645461932311582263738393),(1212,132506923434160),(1213,96723215973969593341706272),(1215,134156593750109),(1216,1441218405574565920),(1217,14508844000472858901004305),(1218,96768164479022),(1219,871584749912597875665628561425),(1220,1116946039942357079),(1221,3210026233041166532633),(1222,10551893420373096783894),(1223,16241918016),(1224,68915671611059932532818076),(1227,136126905203972540194504757103782497804303),(1229,4888645084745856537483413293563936),(1230,289712426013869455805281026054),(1231,15704752156),(1232,842269349062525062),(1234,8855473083357954695207),(1236,34155733468823776118824992),(1237,128658296324187),(1238,16242032718),(1239,15705047104),(1240,132506923171921),(1241,9150404794861318774800),(1242,96723215973965195295186976),(1246,1072180898969682281343115059214),(1247,16108044400),(1248,1916995),(1249,12483428368),(1250,1523808),(1251,1116979577060073505),(1252,31435871654537908059422734),(1253,12886425664),(1255,86871888846983),(1256,6863008500583537827867),(1257,10551893412126692392977),(1258,842259452384034912),(1259,702640713217089569),(1261,113643491624268673533354039),(1263,864776896872423488),(1264,10551749296938616537105),(1265,1049464069583937707),(1266,15235293352),(1267,132506386440369),(1269,16644915320),(1270,15705358438),(1271,1917121),(1272,12483493912),(1273,1982650),(1274,864778000075071521),(1275,16241590296),(1276,98967590600794),(1277,15436562534),(1278,711654513232846881),(1279,8855473044873370263623),(1280,9150512885652569923662),(1281,9150422813660022513722),(1282,927820694115704847),(1283,8855139800492855271457),(1284,12322785372643577421855),(1285,1581239),(1286,13825949774),(1287,102264380407942),(1288,869296993066958986),(1289,15680196381248863199246),(1290,1116998823010697336),(1292,8634040080387332194393),(1293,1116958684795871261),(1294,299615645461891771488432029721),(1296,8486367051903113371681),(1297,7084387477404552478753),(1299,842260551761551505),(1300,788217356233130129),(1301,8671005660219421368459),(1303,1499200),(1306,463043377573595008880301309966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568098,get4 s2568098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc20b89830b89 0xde14f81d70946 0x6a4036893d107d 0xddc1eb865c8137) (w 0x171404fc35b0ece 0x26b4431880d00be 0x105c13f84810136 0x46c14f84a30de6)) (q (w 0x1c3c10e85c913ee 0x54384870d11fa 0x256c4c7802f1232 0x15c03d81a90086) (w 0x26e00f84cb0d16 0x105c1bd886f0ab5 0x11bc25185930de6 0xd7c013870f043a))) (q (q (w 0x1c241ae835b065a 0xd24218868b0352 0x9f2055c07b10c6 0xb5409e40bd8516) (w 0x160c279837b040e 0x9fc13e8481084a 0x26b403680970352 0x27cc04d84310156)) (q (w 0xbc48c80150e1a 0x15c03d895b131e 0x26e00f84cb0d16 0x132c01780971231) (w 0xa7c4fc4097803e 0x171423182bd013e 0x4f44d6805f0156 0x27cc382881d131a)))) (q (q (q (w 0x7c26587090e1a 0x246400a805700f6 0x21044ad898f005e 0x26c29684f10842) (w 0x57c4f0409f812e 0x1c3c45889ac8157 0x56c2e4898d0187 0x2ac2e2809f13ee)) (q (w 0x26c29684f1012e 0x263c01789190e1a 0x1ec0d4804312b6 0x7c265868b00ae) (w 0x26343c480c2812f 0x1ec20a85c50e1a 0x263c017891900ae 0x218c00f84cb12b6))) (q (q (w 0x14b43e184f10a66 0x6a4021802f04fa 0x263c146805700f6 0x7c265868b12b6) (w 0x17c3e082a28137 0x10cc0ea409f8436 0x10fc2a740ab8862 0x30e22e897906fe)) (q (w 0xf4c1e88339132d 0x198442d841d10e6 0x1c14061870f043a 0x171432686d30e0e) (w 0x2ac0d4828d013e 0x25c389809b10c6 0x1ec38684211082 0x263c017891900ae))))) (q (q (q (q (w 0x7c265868b12b6 0x41c20f40978086 0x35c1fb80690a42 0xc443a986090a8e) (w 0x1e2443985330586 0x87432686d30e0e 0x1ec4f980910736 0x20744c7891900ae)) (q (w 0x7c265895b005e 0x27e29e894e8137 0x1c2c04d84030ae6 0x207402b807b131e) (w 0x7c265895b005e 0xd941ad89ac8137 0x245a061c01506be 0xbc40e80c30136))) (q (q (w 0x1ec4ad898f043a 0x132c345809700ae 0x7c2658705003e 0x1c3c21e811a8137) (w 0x1c3404b870b0136 0x25e021801f0996 0x21040fd835308a1 0x11744bc811b087a)) (q (w 0x26e04b80430e1a 0xbe424d829f098d 0x13f4218871307ae 0x1d3c4d68427100a) (w 0x145c299806d03b2 0x46c42b894f0ffe 0x1c2438689f30586 0x27dc10e809705f6)))) (q (q (q (w 0x15c03d81a90b92 0x26c387802f1232 0x132c345895b131e 0x7c265870b003e) (w 0x31616089f88187 0x20142c188630ed1 0x87404b82fb051a 0xbc02b807b0352)) (q (w 0x256c4c7809b0e1e 0x35e00f84cb0d16 0x1c2c06b84a30e25 0x312073c01f0996) (w 0xc0415e81bd006e 0x25c02189f3062e 0x35c38985c913ee 0x39c20b8957135a))) (q (q (w 0x874345870b0352 0x7c265809b0e1e 0x15c03d895b131e 0x171201bc02f1232) (w 0xdc0a7815f0152 0x132c06183150632 0xbc48c8015003e 0x25c021895b131e)) (q (w 0x200400e8a08806f 0x7610e82dd0a66 0x1e6420b833f086d 0x1f5400e89ad0606) (w 0x111c16e85330f86 0x246432686d30e1a 0x25c17d868b005e 0x132c04d870f043a)))))) (q (q (q (q (q (w 0x1ec4ad898f003e 0x24401b842100ae 0x132c3458037014e 0x764ad898f003e) (w 0x164c2374037894a 0x10e10e83650bf2 0x24600e84af1081 0x42204bc4af0039)) (q (w 0x27cc00e811b055a 0x1c4c38280a301d6 0x7401b82c10062 0x24442a801f0996) (w 0xc604b870d13e6 0x27c2b185a7117d 0x7d41af835b05f6 0x26b425886f30792))) (q (q (w 0x12bc38584330086 0xbc00a8705103a 0x87400e80370e26 0x7c26580310e1e) (w 0x15c03d895b131e 0x1c2c18d86f2802b 0x129425784b10e26 0x15c03d801f0996)) (q (w 0x544fb815b003a 0x256c4c7802f1232 0xb0413c82b88063 0x27cc1e5840506be) (w 0x544fb815b0e1a 0x256c4c7802f1232 0x7c26580310e1e 0x132c4f982bd0e0a)))) (q (q (q (w 0x4f43a98569003e 0x246400a89f702b6 0xde4ad898f005e 0x26b421f82bd0479) (w 0x27cc02f806d0b8a 0xbc48c805700f6 0x132c018870f08ba 0x72018c70d003e)) (q (w 0x34401b401d8962 0x27dc018801d0de6 0x246400f84cb002a 0x1f4444f4015805e) (w 0x8ac0e0401d81ba 0xbf40ae8636803f 0x189c0ad8198805f 0x112018c9f50bd6))) (q (q (w 0x248438e4037868a 0xb0c2fb404391ea 0x15e06a83be808b 0x1c0ed405f8796) (w 0x2ec0a540918016 0x13a04bc08f0f52 0xe22027c04d036a 0x2041ad409b8302)) (q (w 0x29e3b88788813f 0x1002061c8ab0f11 0x3940ce40c58792 0xef2068c14d11ce) (w 0x140a06bc6fd1432 0x39e31286bd01e6 0x1e4416186c7123d 0x1e4415d875101d7))))) (q (q (q (q (w 0x3c60bb84ea81db 0x21e2069c8a101a5 0xff401340f38836 0x13e023804e804f) (w 0x28a07ac15d0c89 0x1402740a3896a 0x3e604186b2809f 0x21ec080c49108c9)) (q (w 0x1c3406b85ef070e 0x267206bc73b076e 0x253421b84bf0036 0x2343e3401b8076) (w 0x4260728902820f 0xb64471822f0311 0x46e1de85630a7a 0x119424887c5135d))) (q (q (w 0xf3c109811b070e 0x3dc01485e913d6 0xaf416183b701da 0x1c34159849f091e) (w 0x32c0a482bb1266 0x23b433e40f7829a 0x27ac1e784bf0f8a 0x124404886eb0bd2)) (q (w 0x32c07b80bf08ca 0x123c1db80ed029a 0xaec499870d093e 0x354077868a8123) (w 0x1c342328387077a 0x27ac1e783b71266 0x14cc24887d50326 0xf3c4d782d90f8a)))) (q (q (q (w 0x78c07685e913d6 0xaec499848f0566 0x1c3424f80910112 0xe8c05680e88123) (w 0x20f407d827b04c6 0x13fc1e780d50522 0x1f542ce8563089a 0x1c34253872e815b)) (q (w 0x3a6253870a817f 0x1bac17e80bf099e 0x2b41df82fb0cee 0x11ec24f89eb079e) (w 0x1c3409282a501da 0x2fe499838f01aa 0x17a2077c4cf0b41 0x35a048c091017e))) (q (q (w 0x14dc3ea876d093e 0x26bc14582d90a66 0x354076870d0576 0x133c2f48933071e) (w 0x9f40d480e8817f 0xa2c16c85330f86 0x1c3405f82bb135e 0x354048807b01da)) (q (w 0x2462f48933071e 0x10c41af847911e9 0x1db43d789db0f2a 0xa3416c85370a76) (w 0x1ff44d7820b0ea2 0x3b40a383a1029a 0x27ac499838f076e 0x244514870d093e))))))) (q (q (q (q (q (q (w 0x48c07787f2817f 0x2fe15880be81af 0x38445c80e501dd 0x2fe04881e3017e) (w 0xaf4044886b0e45 0xacc09280d70582 0x10c433289be81d3 0x1ebc4ed806f080a)) (q (w 0xb6429b853b0eda 0x3a2077c28d0792 0x3bc3a840bf817e 0x7b44d780e98dd6) (w 0x127c4f582c10576 0xedc076870d094e 0x3de05f8933071e 0x138450281a91355))) (q (q (w 0x26bc2538a350a2e 0x1440a482bb02fa 0x7e4002804d0092 0xedc076870d042e) (w 0x2fc03d8933071e 0x13607b81d90122 0xd6426e83430665 0x1004375849107da)) (q (w 0xf24077835f0f8a 0xedc0a587510f2a 0x4043e24051851a 0x3a2077c3c5072a) (w 0x14ec3d780510116 0x1c3424f89eb136a 0x1ec499838f01da 0x16a407282bb135e)))) (q (q (q (w 0x134159812501ae 0x1c32028c091017e 0x22e4f580ed01de 0x32405c83ab08c9) (w 0xa3401a808b01fe 0x1444f58815048e 0xb0407285a9093e 0x49409180d7135e)) (q (w 0xaf402682b30576 0xb0c048838f017e 0x1e441db89330e1a 0x1462198936809b) (w 0xb043b1408b8352 0x2e61a089ea8123 0x24fa05fc8610c31 0xa3427a40c981ba))) (q (q (w 0x1832077c65501d3 0x1e4407680ef0586 0x27bc4d78933071e 0x133c02683130172) (w 0x3de1e4875081df 0x1d607780750f21 0x14cc3e180f70035 0x1b4c3d285a705b2)) (q (w 0xe3c05c828d01de 0xc4c4f789af1266 0x3b43c882a5009a 0x227a00dc70d08f6) (w 0xe3c05c801b01d2 0xc4c4f789af1266 0x4ac07380ed009a 0xc4c06e80ef00ea))))) (q (q (q (q (w 0x2e41c789af051a 0x6e499804d13de 0x5a026c21712cd 0x1c34499801b0952) (w 0x1e4415d89ae80eb 0xbf427688c88173 0x3a651186a681cf 0x3b64fe81510bd5)) (q (w 0x3be1d8884b0421 0x7ec23b89e308e5 0x20d407bc81f08be 0x40626986b081f7) (w 0x24a08dc1df0049 0x1b32095c0070016 0x2fc31a4141938e 0x4a60948680817f))) (q (q (w 0x1a5c364828d0e7d 0x56e149877882a3 0x1b342f089730d91 0x5be35f86b90d8a) (w 0x28720c4c29111f1 0x1bb42f286f11402 0x1b437641998dd2 0x8c400f419d8c62)) (q (w 0x6d60658866803f 0x6de0d489ab1031 0x3aa0dec5670429 0xe3a075c7910576) (w 0x5403a8257036e 0xa343cf41b78f22 0x12a400a41c18f36 0x74e162849c839b)))) (q (q (q (w 0x7562a181230821 0x18b20ebc9ff0dd9 0x171a0edc69301ba 0xc8430586bf02d2) (w 0x1b241b286b882d3 0x7861b286b083bf 0x78e0a788eb0535 0x27c40b9895901d1)) (q (w 0x127c00a41ed9396 0x1bb41d6873083df 0x232c48381da83ef 0xeec49a83bd0776) (w 0x1ba423586f083b7 0x161a0fcc46d06ca 0x61a037c06f0fca 0x78c0ac418783de))) (q (q (w 0x246c15d804482b3 0x78e4fe8626808b 0xeb200cc4c50031 0x17ca0fdc063043e) (w 0xc7c3664205800a 0x17fa105c6c90d8a 0x42c352810d021e 0x43612680748217)) (q (w 0x72087c9d10d15 0x1ea11ec35107ca 0xf9c09f42558422 0x15441bd855d0782) (w 0x3644aa42578aae 0x1c34129807484b3 0x156179805484a7 0x17542f5816d0bc1)))))) (q (q (q (q (q (w 0x5960b2860a84bb 0xd9c0308a130a0d 0xb4102426793a6 0x8160478215074a) (w 0x6c446e80e107fd 0x21520d8ca290e92 0x20fc0ec8745080e 0x13cc43b8209040e)) (q (w 0x9a60d485570aa2 0x91e4bc8279048d 0x9a62de82690d95 0x1aec13484ab0d05) (w 0x1dc3f8807b0952 0x1b1400380590112 0x40c54077894e 0x7c40cd84e50a26))) (q (q (w 0x9f4103825f0386 0x141c3db851b04fe 0x16408b813f0a0a 0x1904360844708f6) (w 0x1dc30e80dd09a6 0x12ac34181a90d76 0x452000c4a70d8a 0x13c413e813f04be)) (q (w 0x14a428c851d0f6e 0x37400081a90412 0x16426984ab0d06 0x187400986b708f6) (w 0x1b1435d86bd00ee 0x4c2000c07b094e 0x16f40b082670956 0x1e404686bf0d72)))) (q (q (q (w 0x129c36286bb0002 0x625480770c3a 0x20d2009c79707f5 0x5203bc45d112a) (w 0x7f438c41158956 0x5208bc6fb0e6a 0x8c4184131894e 0x70e435807a8337)) (q (w 0x18aa0f8c21d03e9 0x6ea133c005010e 0x8601081cb0146 0x6ea051c17b1239) (w 0x1f40c082130392 0x5ee0038a0b0466 0x1a342f589370e41 0x72e14887788393))) (q (q (w 0x84e10f87ed0a45 0x2ba10fc2451161 0x2be0b9829307aa 0x9a617e83c9077d) (w 0x91e4bc81ff048d 0x9ee01480230a85 0x15a140c29104f9 0xad41254057879e)) (q (w 0x10120d1c1ff0346 0x15742b483bf0476 0x9fa11dc5050ea6 0xb0c0f6424b90fa) (w 0xa4e169825d84ba 0x1862e980610de1 0x171c38e81fb0dc9 0x10c33887190d1a))))) (q (q (q (q (w 0x1c7421981c8852b 0x72639088af0e32 0xa6644285b10801 0x1a5c2e7806303ed) (w 0x54c2fe41f78692 0x916122875682a7 0x520fbc1f70dd9 0x230c26e429f890a)) (q (w 0x7ee1b481fa8543 0xa8e30981570e41 0x83c39f867f11f9 0x3743d18217044a) (w 0x20436685d31056 0x1a6c1d282bb00b2 0x1c03a84cb022a 0x18d415180c10e26))) (q (q (w 0x306210811f0246 0x30606081310e69 0xaec29982db0d99 0xa8c34d852f0ea6) (w 0x18d4090804f0e06 0x2640d5859b095a 0x13e4048217020a 0x49a04cc11504cd)) (q (w 0x21ac152813305a2 0x13c04c859b011a 0x23c09e8634809f 0xaf4496409980b2) (w 0x69c125412190d2 0x1e8c3db8217041e 0x166c31a85050182 0x21c047808d0132)))) (q (q (q (w 0x1b3434d812100b2 0x52043c115142a 0x3060608099914e 0x21ac3ec808d0b36) (w 0x202c046819e8243 0x9ac49681ff10d2 0x13a046c0c10242 0x220a027c08d0182)) (q (w 0x1b341f983eb0772 0x3542fa817f0e42 0xc8c1af814f010e 0x1c4c38188430d36) (w 0x6cc309835d06b6 0x8540e68029005a 0x18d413981ab023a 0x4144048217009e))) (q (q (w 0xa60608121011a 0x27aa027c2c11259 0xda431c84590ff6 0x174c366873f02be) (w 0x12c10b88d9003e 0x1bc410a820f00e6 0x18d415988a70052 0x1ce396826b01f2)) (q (w 0x20a2043c7cb13a5 0x1bc40af808701ba 0x3e431a82b3049a 0x69c34d872d04d6) (w 0x6ec0e3845b0ba6 0xa40398881000a 0x1cc15d86cc80e7 0x83c0d6804e80e7)))))))) (q (q (q (q (q (q (q (w 0xfa4389404f84d6 0x174c09d8369069a 0x8343a9880100c2 0xb6c39f892d0a66) (w 0x13c10b801f03fe 0x18d401486f10e5a 0x24b200fc26b0566 0x57c15f85d3041a)) (q (w 0x9ac366801f02aa 0x21a200fc2bb0c6a 0x21ac496404f8112 0x1e5c00f8089009e) (w 0x54159826b00e6 0x154c17e823c803f 0x4ec25485070e06 0x1cd442087130d36))) (q (q (w 0x8440d787f500b2 0xa43788091045e 0x18d40aa810503ca 0x24446d8278809f) (w 0xaec02740618162 0x794098801e809f 0x1b340af84ba80e7 0x202410b81a311ae)) (q (w 0x16431a80930256 0x11c08280290e5a 0x21e2e981e500e6 0xec2046c0890355) (w 0x1e42cd811f009e 0x7940148047010e 0xec2027c073011a 0x794014804700c2)))) (q (q (q (w 0x11e4f5804f00e6 0x1c03a87970e19 0x12ac00b404f8016 0x1ce205801480c3) (w 0x5203cc7970029 0x125c00a4087891a 0x24e23d84b2811b 0x52060c48b0029)) (q (w 0x220400a40f98b6a 0x48623d8014823f 0x52000c0010029 0xa8400a40138026) (w 0x560308014824f 0x61a030c9b30b79 0x1612095c679051a 0x4640b4415583e6))) (q (q (w 0x52c0a3807f0233 0x286c390415f829e 0x6ae04783828347 0x1404181e70749) (w 0x6be4c48704800b 0x22a20d9c7cb027d 0xaec34141c786ca 0x16e4444815283cf)) (q (w 0x1a441bc837d07f2 0x96c10e81e682a7 0x1a5c09886930866 0x100c2b9837b02a6) (w 0x54e1f6820106be 0x26f20f3c16303cd 0x15cc2b486870b22 0x19e40f3840302a6))))) (q (q (q (q (w 0x18641af869b0d16 0x54e34681ef07da 0x79e2fe82c30cf1 0x59e2ee868d02ce) (w 0xa5c3ab82c70471 0x15142dc420d8596 0x1a320b3c167041a 0x59c30c420d82ae)) (q (w 0x79c1d38683041a 0x836098822082cf 0x272c4e281751385 0x7bc0ff820c841f) (w 0x1a8c448861a83ff 0x5c2ff86a50d4e 0x774012420d84ea 0x279c0f542158342))) (q (q (w 0x74c14d41eb91fa 0x194c0b0801083a7 0x3b609980ec8443 0x1afa0b2c17302c9) (w 0x59612e8165122a 0x8e62ff816b0b75 0x55e30481570e09 0x47a000c001135d)) (q (w 0x3044d7411f91d2 0x432180490096 0x7ec0e686ba8097 0x47c341804b0d8a) (w 0x190c03880490b7a 0x23943f886670002 0x2cc1cc85868003 0x1dba024c7d506ca)))) (q (q (q (w 0x2404329404b8c5e 0x190a041c0830112 0x46008865302ea 0xbdc3e783930d55) (w 0x7cc0c540c185ea 0x62e3eb84c0823f 0xb6a11ec1630d91 0x88429f424b8ade)) (q (w 0x28e04280a28443 0x3de2ca80c101ed 0x32007c0c1001d 0x304004400d8182) (w 0x9ce06083748013 0x24aa14bc0c111bd 0x3044c842a18182 0xab606089388547))) (q (q (w 0x1dba15ac0c10701 0x30401342b78182 0x6460608190804f 0x3ea02ac0c100a9) (w 0x30402540fb8182 0x30606a82808097 0xa0636880dd0139 0x1b4a15cc4d30da5)) (q (w 0x1a7a15fc69f113a 0x58436a42b98572 0xdf411a835485a3 0x14c43c7819b1216) (w 0x23c0a780970296 0x8d416e86b68337 0xd7c2188479042e 0x15a42ce84050982)))))) (q (q (q (q (q (w 0xeec2b187d50a7a 0x1b5417382e30792 0x140f786df0336 0xafa0cdc13104ea) (w 0xb8c00e80590a86 0x150c15c42bf85ce 0x20416885be85ab 0x25340d382bf05aa)) (q (w 0x2742b1837b089a 0x1b440cd861f01ba 0xd2c1ec84228337 0xb8c2af85530f0e) (w 0x1b7a15fc2e905ca 0xeec36a83c903de 0x1b3c17182e7057e 0x4c436b86d10336))) (q (q (w 0xa3c301419b839a 0x58c0b685bf0c3e 0x1b7c4c086d502ea 0x14f41a48963004e) (w 0x160c15c82bb0d6e 0x6a417182e90852 0x4c436b819b0cd2 0xd7c13c809082db)) (q (w 0x21540b686cf0696 0xae42c0855505ca 0xb8c17481a90852 0x4c436b819b0cd2) (w 0x86c21f85be82db 0xaec1a586b70d9e 0x80c10b897906be 0xae422e816d03b2)))) (q (q (q (w 0x160c2c084f30aaa 0x66c33481a90852 0x1b5c17482e505c6 0x86c2df416d8262) (w 0x117415d843f0d6e 0x160c2798585042e 0xba417181a90852 0x1b420cdc1310dae)) (q (w 0x187c0ac801d039a 0x943f580590102 0x9d417382e310b2 0x1b7a00ec1e50262) (w 0x8d435b828d004e 0x79400ec963003a 0x5b41a4819b0cd2 0xd2c1b386d4804b))) (q (q (w 0x8dc2c085bf0aaa 0xb8c218896f0846 0x1b5c13a82e905ca 0x2720acc1e50262) (w 0x21dc2148277039a 0x1e841af834b0aa2 0xb9417182bf02b2 0x4c436b816d05d2)) (q (w 0xd2c10b89b082b3 0x160427985550b0a 0x19a40d484290b06 0xb8c01286cf02b2) (w 0x4c436b82e905ca 0x5f4436809c804b 0x91435b409d9142 0x16fc04e85e30516))))) (q (q (q (q (w 0x252402c80630c3e 0x155414282e506a2 0x6a421485810ac2 0x1b5c17182e90cd2) (w 0xaec35b409d8262 0x258c01386df051a 0x27401281d90d9e 0x74367409d82da)) (q (w 0x940ec809d02b2 0x764e082b902da 0x7bc36b885f0dbd 0x9617482e30262) (w 0x160c04ec53d05ad 0x1b6c17482e310be 0x1b5a0acc28d003a 0x7bc36f81590262))) (q (q (w 0x1b520acc6690d6e 0x5b62c085550e8e 0x56615c82bb02b1 0x11bc0f784330dbd) (w 0x19ac3a7835f0b12 0x85c0d3802d0852 0x79442c8543074a 0x134c34f84cf0db2)) (q (w 0x9d417482e30da6 0x23c00e86db0dae 0x1e1c012402d82b2 0xb430f82810abe) (w 0x9600e86db039a 0x7bc36f816d10bd 0x1b5c17482e505c6 0x94367801d0db6)))) (q (q (q (w 0x454342401d8262 0x13409e401d803a 0x9629e837b05ba 0x6ea016c2b508ed) (w 0x13603d85430422 0x844434826b056d 0x68408d415983ca 0x1bc1f281c68237)) (q (w 0x5d41d7852280df 0x66e1e4801682db 0x741f883ef0aed 0xf941f486ee8343) (w 0x69e036825706a2 0x1de07d807704e1 0x14bc02c810502b1 0x5f412540fb913e))) (q (q (w 0x71e3b084be8377 0x173c3c581ef130d 0x289c0a781770e3a 0x1cda0bbc88d0fde) (w 0x402101c6ed11fe 0x16402182030026 0x1c3fe8a29029a 0x2004070870f0016)) (q (w 0x289c04a88e68203 0x2e0058007111a 0x1fc070815f0495 0x6ea04ac53d0d92) (w 0x2c04a8145029e 0x3841d086c90202 0x5dc2b9853d0ad2 0x2232005c1cd0dfe))))))) (q (q (q (q (q (q (w 0x1c00580958c02 0x1e2c50384008017 0x5160d480c08203 0x6820afc2bb1119) (w 0x15a425f840104c6 0x14143a9830b0eda 0x14bc3e9877d031a 0x5440b1817781ba)) (q (w 0x1cfc34b87250d92 0x68600e832482c7 0x13a2001c01d0005 0x7422541bb803a) (w 0x84600e85208407 0x40a11bc01d09bd 0x740294103803a 0x91600e833c80a7))) (q (q (w 0x2ca05ac01d0169 0x7417640b3803a 0x29600e80a48497 0x42a00ec01d0091) (w 0x3b40f140498266 0x42e1d483b481db 0xba0eac1d502b1 0x8dc108402f8796)) (q (w 0xb24475894483c7 0x8f43184211858a 0x240068220846f 0x172c0ba87188013) (w 0x288438c400d8d8a 0x8f626489c48443 0x95e10b84770e89 0x283a040c08100f5)))) (q (q (q (w 0x5e42c7887f1246 0x80c48842718586 0x7760ee807a8407 0x226a13bc35f0e99) (w 0x1cc03b40a5814a 0xb643aa80fa80e7 0x56403d40fb80f6 0x282c113811a82b3)) (q (w 0x85611582148237 0x1ad2004c00f0011 0x9ca007c681041a 0x149444f420d811a) (w 0x6940dd85788457 0x6ee2d885c6834b 0x178211ec1330479 0x8940b6428180ae))) (q (q (w 0x454465868082db 0xdc406285690faa 0xf9c0c381cd0492 0xa1635386a507c6) (w 0x43c20b812b10cd 0x134c15481cd022a 0x15a4062410f850a 0xad62a98434850b)) (q (w 0xf4c40887af0405 0x15ec29c853b07a2 0x80e1b284331302 0x5de124837102ed) (w 0x8961b9822510e5 0x1ad435481cd02ed 0x4a435386810d4a 0x5de090810f022a))))) (q (q (q (q (w 0x11743d0831701e5 0x140c0e684168573 0x5dc26981150256 0x43e11e89cb021e) (w 0x842095c1e10d41 0x220bbc5af0306 0x8b4119822703a6 0x1c6a004c14f05c2)) (q (w 0xa9c3c640eb81d6 0x12209fc1b3027e 0x27c4e14049859a 0xbec1af888b06e6) (w 0x105c0d787d30efa 0x282c44681cd0492 0x124345870503de 0x69204fca0b09a6))) (q (q (w 0x1d641044183831e 0x22340c388190866 0x36c09b818313f6 0x14ac0c1858a81b7) (w 0x14a4219827f00d2 0x27ec44681871032 0x44415482ab01b6 0x134c26684470226)) (q (w 0x3740e6824881b7 0x19412781828223 0x4fc13f842500d2 0x22340c388190866) (w 0x14143db887713f6 0x282c06d81110272 0x27c03d89ef088e 0x19e426984cd0262)))) (q (q (q (w 0x5dc24e40659416 0xa5c14e80ec813f 0x53c00487db059a 0x4cc08d809f0466) (w 0x5740b0813113de 0x27e098870a8013 0x19426982cd02ad 0x734505841680cb)) (q (w 0x11dc1af81fc81b7 0x1d4c2b4818708ba 0x92402480db0272 0x27bc2698235039a) (w 0x134c06d40ed80ca 0x2064036813e81b7 0x282c2698679141a 0x44603d80db0262))) (q (q (w 0x8ea089c0ed0092 0x20640d7813f00b2 0x44c0e682490cf2 0x1ec02480db0272) (w 0x7bc0988a0b01da 0x2714004804989a6 0xaac294809e8013 0x37426981350552)) (q (w 0x1240b381cd047e 0x2403d8a0b138a 0x27c0048110813f 0x2410f89c28013) (w 0x27bc4e2804902c2 0x97c05a400980ca 0x6a4034827f04fa 0xb34007403b8076)))))) (q (q (q (q (q (w 0x7bc5058133039a 0xec09e40098012 0x3e1bd844d0272 0x1302024c18b00ad) (w 0x1450840658522 0x4c450587a9012e 0x25c002851080d3 0x28ac05d8a10812f)) (q (w 0x4c40e6809b0efe 0x26e004891b0f22 0x270c034826f00f5 0x4c44fd84330136) (w 0x1e440e682490792 0x61c4e280091236 0x7ac43289e4813f 0x22340ff806901c6))) (q (q (w 0x243c8891b013e 0x8d4485814a80d3 0x27e505808f012e 0x51205ac0091235) (w 0x7205dc563089a 0x12dc128806f0c9a 0x73412483c905fa 0x22344fd83650866)) (q (w 0x61c0348121141a 0x21d200ec131138a 0x117403b89e50482 0x1e44034801d00df) (w 0x240bf891a803b 0x6243564009803a 0x1a62ef85bb0d6a 0x1c4c4fd81cb13e1)))) (q (q (q (w 0x6040af806909a6 0x2405a8131003a 0x57c1b989c28013 0x7405a81810012) (w 0x6aa004c9c503de 0xc7447e804b01ee 0x38c11a82c712f2 0x61c03289f08097)) (q (w 0x177c03286b480d3 0x10c43b6806880cb 0xb7c20088fd0ad6 0x103c42e84d507da) (w 0x7fc1fe804b053e 0x2d40c0817f0012 0x264e289ef003a 0x7604b87810f51))) (q (q (w 0x1ea025c0590291 0x6b403d406983ca 0x226044807a81b7 0x1ea076c23100f5) (w 0x23c03d407d80fa 0x3de117807a811f 0x1ea088c3a500f5 0x1f2403d41138cee)) (q (w 0x4d646e807a8267 0x1ea09bc80900f5 0xa8403d41398762 0x4fe3fe807a827b) (w 0x1ea0abc90b00f5 0x223c03d415d8cd6 0x586114807a82bf 0x38a0bbc20103d1))))) (q (q (q (q (w 0x1fdc03d40e38402 0x3e610080f882ff 0x1ea0c0c74900f5 0x23ac03d4183856e) (w 0xf601e807a8313 0x1ea058c0b100f5 0x28a403d418b8bb2 0x426084807a831f)) (q (w 0x1ea083c10700f5 0x6f403d40ef81de 0x6ae2ed807a834b 0x91a0d6c1d500f5) (w 0x5ec03d41af8402 0x6ce102807a82f7 0x1ea0d8c1b100f5 0x99c03d40138026))) (q (q (w 0x72e13d807a837b 0x1ea0e9c2010529 0x11c03d401f803e 0xa6014807a808f) (w 0x7aa0eac9a100f5 0x85403d41e18402 0x16002807a83cb 0x1ea041c08300f5)) (q (w 0x46c03d4025804a 0x25e04b807a8237 0x1ea04fc09f00f5 0x73411f401d803a) (w 0x4f4162801c80f7 0x23c04b814b02ae 0x2d4004814f1416 0x3c4051863e803b)))) (q (q (q (w 0x177c3c7809b0472 0x1ac40d48433126e 0x1ec35386ad0d6a 0x2d4004814f003a) (w 0x216042892e803b 0x17140b582cd0c11 0x744e284d30136 0x284200ec009029e)) (q (w 0x231a04dc18102f6 0x5c44f88189058e 0x46c04d89c51386 0x240a78a0b000a) (w 0x614463409b816a 0x27c2051c2cb058e 0x6a40c3888d00a2 0x22340fd89c280a3))) (q (q (w 0x1ec02880a3141a 0x7404d89fb0012 0x27941208384803b 0x1bc04f80e303c2) (w 0x2d4004814f03fe 0x4c43c881ef003a 0x51c2d581488013 0x19e200ec1cd029e)) (q (w 0x246a004ca0b0012 0x192028c009021e 0x62c47d8a030eee 0x2a2032c6a704e2) (w 0xd7c4c281790042 0x10040fe821711f6 0x169429e87af05ba 0x5c35189db0b4e))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c11285bb00ca 0x2413a81290d3a 0x23c35686b50866 0x4d404b402180a2) (w 0x24010814f01d2 0xdc2010c05104ea 0x4a434e8661039a 0x19635a800904ea)) (q (w 0x20441ad835f08dd 0x1be33d85a305f6 0x5d435189db1042 0x87403281cd00f6) (w 0x4a421980210352 0x1ab435886b50d3a 0x2408782750d4e 0x244e540218692))) (q (q (w 0xa34219857a8137 0x5c4fd870f0792 0x26c01084d3039a 0x7b204fc9c504ea) (w 0x27c0a78097026a 0x25e02882750012 0x10cc03f806f0981 0x87440c89fb041e)) (q (w 0x223414682750012 0x271403d83c909a6 0x840288097013e 0x4ca010c1870136) (w 0x1f40c785a901c2 0x56c11285df0b76 0x1be356812b0866 0x89445c818f1385)))) (q (q (q (w 0x27ec4b9843313e2 0xa3403784d3141a 0x8413a80050136 0x1354024406f80a2) (w 0x2712024c6f50bd6 0x4ca037c88d00de 0x63c10740978106 0xa4c09a809701c2)) (q (w 0x27e0a7800902e6 0x3840a3818f0231 0xbf402481350ca6 0x1c6438e86e50eb6) (w 0x1ec04d828d013e 0x24037814f039a 0x14413a80050042 0xa9c0614049830e))) (q (q (w 0x8740d480650b0a 0x27ec3c485330eea 0x26c146888d0092 0x964001854a80cb) (w 0xcdc22685550ab2 0xfc03585830b02 0x234c073880509a6 0x1ae414184330352)) (q (w 0x1b1435f86c903be 0xe004869d0c82 0x10cc4ed809d0b4d 0xc4fd888d051a) (w 0x12403281cd00f6 0x78a01fc4470042 0x19c19b83c7079a 0x233433d80d901be))))) (q (q (q (q (w 0x87417e857f1392 0x1c7445786e50eb6 0xfc32887150e32 0x73403d8003051a) (w 0x84223827500ca 0x572001c1870092 0x22f44e240218572 0x23442e809b07da)) (q (w 0x73400b802104e6 0x8613a80510006 0xd7c1b3874312f1 0x1ae414183c9014a) (w 0x1a7432086c50d7e 0x9dc0fe403f8012 0x1964e280498792 0xa344c0853b0f5e))) (q (q (w 0x5c22e8021007e 0x9d40908003039a 0x275c27580968043 0x5cc14981b1026a) (w 0x8404d89c5029e 0x14400180050012 0x5a010c18704ea 0x117413a81cd00ca)) (q (w 0x260429d87af051a 0x1b9201fc0030136 0xfc0c34065907e 0x19e15c835a807f) (w 0x83c035c37d00fe 0xc01f80510012 0xb3c12186e680a3 0x85c30281430b82)))) (q (q (q (w 0x1be146807b03fe 0x10c450682fd0cf5 0x27ec0d4806f11fa 0x1ec14680090792) (w 0x1444e280e3080e 0x26c01f80030042 0x13ac0b44003830e 0x8614182808013)) (q (w 0xe09881ef0005 0xfe4c087b10091 0x332028c7af0091 0x5f4456406f86fa) (w 0x20c0048354812f 0x1e42004c07d029e 0x1d2c2f940038006 0x9e02a802680fb))) (q (q (w 0x9a001c0030cf1 0x45400140278692 0xa02ac2a50007 0x3ec37f40838576) (w 0x1a5c0e6863102a2 0xa04dc00305a6 0x1a4001409d857a 0x1e603c800280d3)) (q (w 0xa04fc1250005 0x47400140a3855e 0x2a60918002814b 0xa05ac2c30005) (w 0x77400140cd8566 0x386160800281bf 0xa071c2b10005 0x15431e40e78fde)))))) (q (q (q (q (q (w 0x43e1c6800281d3 0x23da04cc0990005 0x23a4001411980aa 0x47647380028237) (w 0xa091c1390005 0x2754001412582c2 0x4ae0bb80028253 0xa099ca270005)) (q (w 0x3e4001413982fe 0x4f6151800281f3 0xa069c0d30005 0x95400140b18162) (w 0x24604880028287 0x2b2068c0d10005 0x35c00140ad80aa 0x3be077800281af))) (q (q (w 0xa0abc2530005 0x4c001415b835a 0x5860de80028027 0xa0b5c1cb0005) (w 0x7c001404f809e 0x5c61358002803f 0xa023c0470005 0x42c00140298052)) (q (w 0x5d60ea80028217 0xa08fc055023d 0xa3c001417783ca 0x5ee3f4800282f3) (w 0xa000c0010005 0x564001404d809a 0xe07d800282b3 0x3a01dc0550075)))) (q (q (q (w 0x70c0c1400f80aa 0x3de07b81aa80ab 0x1bc2076c0ed020d 0xf2431a87350192) (w 0x32600b81db0fc6 0x3744ed80250b4d 0xa3400a843301b6 0x7344f68175055a)) (q (w 0x26fc1c780b90626 0x1a406f804f02ae 0x17da012c06913d6 0x37e041804f816a) (w 0x37c03480250ea1 0x38406d8190804b 0x5c40668195034a 0x2660b080250132))) (q (q (w 0x1e7206dc06913dd 0xd9400a83c901ba 0x27ac37581cd13da 0x2644df838f0626) (w 0x133c43140fb80d2 0x36c07d80eb020f 0x36e034875100d2 0x52043c08701dd)) (q (w 0xc4c0e6828d1182 0x1b2200ac38f0172 0x21c00a409b8136 0x334126801f0132) (w 0x2d409e80830bee 0x5606d80e102e2 0x16402680b5139d 0x66a00fc1050276))))) (q (q (q (q (w 0x1540408299039a 0x13605a809d01c2 0x21e01487530ad2 0xb6429d87af0099) (w 0x21c00f80bf0c3a 0x20c012809b0052 0x28c03a401f802a 0x7e06f8015003e)) (q (w 0x242012c8470245 0x21e02c804d8286 0x244435c40998276 0x15a405a898113be) (w 0x41404c87530a66 0x25a2051c083004a 0x21c32b813b07c2 0x28c3da868b0d0e))) (q (q (w 0x1872043c025020a 0x188431680bf0406 0x111c04386190c52 0x132043c0830136) (w 0x540128087008e 0x63400b4047803e 0xc4c0e6824d051a 0x27ac03a80b9071e)) (q (w 0x11e00a8105008e 0xca42af83e10569 0xbf402280dd04d2 0x8dc2d983c906ca) (w 0x1ec0a0822110c6 0x7c02381670106 0x1afc0018016803f 0x1d4404181cd0a12)))) (q (q (q (w 0xe00f86270d1a 0x1d440b5826d01f9 0xcc07b8943018e 0xa6c0948081024a) (w 0x53c04180310bee 0xe00f80150006 0x26428484f50d7d 0x1d4408280250106)) (q (w 0x7c313800301be 0x9e2001c1ef002a 0x27420c80550142 0x5dc03488550162) (w 0x4f200fc003002b 0x55c05a807901da 0x7c0bb816100ea 0x211413440038006))) (q (q (w 0x27b44f580dd051a 0x5c05c838f0dd6 0x7c0018313039a 0xe0f7801f0ea2) (w 0xc0758083020d 0x24a001c115003e 0x2240ac401f839a 0x82a009c0050026)) (q (w 0x5741af8083002a 0x2604002808f02b6 0x15cc2b6853d1022 0x85c01e81cd0f2a) (w 0xa400980a9026e 0x5ac0e1815f0372 0x5741af80690222 0xc002808f02b6))))))) (q (q (q (q (q (q (w 0xc04781c30082 0x224026401580d2 0x2a400a8025032e 0x1600180050026) (w 0x1f401580e3027d 0x6cc08981cd011e 0x4e001800502c2 0x4e200ac0ad00ad)) (q (w 0x9340848079036a 0xa645e80b8804b 0x193405985690f29 0x16c41f983f506ce) (w 0x267c2d481350052 0x94052809f01ae 0xbf41e480150bd2 0x1bac4f689eb051a))) (q (q (w 0x5c03a80b9071e 0x14009801f039a 0x1600287510006 0x4d4009c10b0231) (w 0x2d400481650292 0xc002814f0106 0x1a5a001c1ef022a 0x8436640058032)) (q (w 0xe09880028013 0x6642a809d0831 0x18540f988a5023d 0x7e10e8223129e) (w 0x3041e78291038d 0x524038812a8043 0x25c0a440258006 0x1b22015c071029a)))) (q (q (q (w 0x2f42f240018002 0x20e410340339276 0xf61af8403115e 0x5a41aa80f10021) (w 0x51c0a4802300fe 0x332008c14f02f6 0xbc2ee40238326 0x11644988d10d1a)) (q (w 0x67434b89a50455 0x7240cc89a90c62 0x4c4018848f02de 0xc0e6801709aa) (w 0xbc362404783de 0x187435f86b90bc2 0x13627a898c805f 0x179437180f50dc9))) (q (q (w 0x2b402f4055809a 0x189c30c89350c6a 0xbc02a80578bae 0x73400b857d00e6) (w 0x4840018031008e 0x1b12017c1ef091e 0x187434186b90f9a 0x45401740478bc2)) (q (w 0x17941458686805f 0x17e0f783de80ab 0x178436280bb0011 0x11c0f7848e8013) (w 0x11e01880030262 0x112034c10d03a1 0x1b402f801b049a 0x1162be80170006))))) (q (q (q (q (w 0x1a1c02a879f0065 0x4c40e6857d008a 0x11c018802f0006 0x2dc09880568067) (w 0x15f4034863103fe 0x175c30c81cd002e 0x48401880470066 0x24ca019c003005e)) (q (w 0x592017c033005e 0x1c07c4033816a 0xd54052802b003a 0x22003c00302ca) (w 0x5c0f786cd0262 0x263418003039a 0x6000811b0291 0x972004ca2f0011))) (q (q (w 0x55434d401d82e6 0xe6c188875f048a 0x26a40fc88730eba 0x1dd410e876506ca) (w 0x1ebc29c88110a66 0x1cfa022c7890a76 0x1a5c2f881d7002a 0x7240908199008a)) (q (w 0x4c40e4801d0006 0x123c22380090006 0x760e6801703de 0x1a34022c0d500d1) (w 0x11434340478bd6 0x26fc02389a90bca 0x73400b800709aa 0xbc001801d03de)))) (q (q (q (w 0x19408b401d8012 0xd7c3a787af0802 0xb6413c85330a76 0x21740b2809107da) (w 0x1dc203829f016a 0x123c26a80090006 0x7bc0e68131002e 0x43c0d04045803a)) (q (w 0x1dc3a6840706be 0x1a4c34d868b08ba 0x18ec34786870d1a 0x123c004804502ce) (w 0x73409884d5002e 0x52004c01d03de 0x27ac37585e905fa 0xe3c090813113da))) (q (q (w 0x73400b8009000e 0x1e08a802f03de 0x178435f80f50d79 0x45400b80098c3a) (w 0x9f41ee8816802b 0x1ebc1de80050802 0x14ec3e187d50eda 0x1600b85330a6e)) (q (w 0x269407a80ab126d 0x1a5c2f8873f0e62 0x25ec3c482170c62 0x15f400b81c9000a) (w 0x540f7848f09aa 0x73409881150006 0x1b1404586cc802b 0x762f086830d92)))))) (q (q (q (q (q (w 0x85c34d8947019d 0xbe22e89790e9a 0x1864313803f0c69 0x3d42e2404588ba) (w 0xbe017837d0b8e 0xbc2fa899b0b5d 0x13540048045082a 0x123c2be801708ba)) (q (w 0x4c400a81cd004e 0x5600381150006 0x6dc4f5824d0381 0x1a3200dc0030036) (w 0x6c2ee868b01ea 0x5400b80090626 0x4540f781cd0262 0x73400b40098062))) (q (q (w 0x454001801d002b 0x221a00dc13103de 0x14b424887af12fe 0x5c35f80c10042) (w 0x1b342f0801b039a 0x4c436281a903de 0x2e400181150d06 0x51429381008037)) (q (w 0x1e24398873f016a 0x6c24780d5000a 0x7bc09881c909aa 0x4540e680170006) (w 0x17c433085ec800b 0xc26a80050bea 0x4540f7848f0262 0x165a002c1cd0036)))) (q (q (q (w 0x764a385d30436 0x1f0c3d78145022d 0x1d34299853b06be 0x117406a801d1302) (w 0xfc2f5401d802e 0x5c26a801d0bea 0xc0e6806b08ba 0x4c40f7848f0012)) (q (w 0x14003801b022a 0xd7c057868c800b 0x1ac22e85b90e9a 0x73426286610d2e) (w 0x142ee86930d36 0x7bc24780090006 0x6c00381150262 0x4544c58016800b))) (q (q (w 0x17a403a824d039a 0xe3a003c0050036 0xcc0028007022a 0x18c10940058106) (w 0x261e48660800f 0x189c31686310c6a 0x16e200dc61d017e 0xc10b821b005a)) (q (w 0x1f0c01d852e803b 0x37409080030ea6 0x232c1ee80c48043 0xf2400785630ae6) (w 0x1af40e6801701ba 0x1a0c35f86cd0d8a 0x7bc09880030242 0x20340108950801f))))) (q (q (q (q (w 0xc10e8735128e 0xf8c062402781ba 0x1ebc29787190e16 0x14cc29d87530042) (w 0x9c14687890ed6 0x4c40e6801701ba 0xc007821d03de 0x3141f78102804f)) (q (w 0xdac2fc85730b4e 0x5c3f181f106de 0x1a4c34d8433039a 0x874013868d0d16) (w 0x4c40018121001e 0x6c00a402783de 0xc09881ef004e 0xf8c01082848037))) (q (q (w 0x269400b81630456 0x1c3c38e81510e62 0x73434b873f06da 0x6c00181210c62) (w 0x6e08a81ef0262 0x1bc406e82fd034d 0xc34d87350e26 0x4c40f781cd002e)) (q (w 0x14ec02886e48043 0x3741468981009a 0x54c42e402788ba 0x85c00e8979011a) (w 0x32200ec45d0006 0x155c2b1894b07ca 0x73400b801d0bf2 0x1a1c349868d03de)))) (q (q (q (w 0x84013868b0006 0x4c400181cd002e 0x86c21f85d2803b 0xdf40334021842e) (w 0x260c40685d300b2 0x1a6c4a380dd0042 0x124457402188ba 0x14ec3e187af129a)) (q (w 0x117414689810a66 0x1a342b281e6804f 0x7bc0e687e30d16 0x86c21f85b8805b) (w 0x84013802d042e 0x3c00e81cd002e 0x7bc098845d0006 0x11400a400f8036))) (q (q (w 0x7bc007861d017e 0x147a007c1150036 0x3a00ac6c90866 0x6e05c800f809e) (w 0xa3400b824d1181 0x6c4f581cd00ea 0x3c1c781ef001e 0x3c499800f0626)) (q (w 0xac2ba400f809e 0x2e00585a9012a 0x53c008878f0025 0x1641b283ac8023) (w 0x5242a4864701d2 0x16a40be80030056 0x6e00b80050266 0x27c0c981970ce9)))))))) (q (q (q (q (q (w 0xac00d8652803b 0x410e801d0037 0x16a409981cd0016 0x3c002800302fa) (w 0x6a400a40218262 0x1a0c36286cd0d72 0x1d143dd8298802b 0xfcc0034015802a)) (q (w 0x1bc430987130ba6 0xf2400a4007928e 0x73400b81d3000e 0x4c4010800303de) (w 0x10c0e6801703ee 0x4c400180210e8a 0xf244194007816a 0x32c0d48433051a))) (q (q (w 0x166c00080d30016 0x5ec08c85490fba 0x1fc132814b0292 0xc0be85a90266) (w 0x56098800f000a 0x10cc1b989df04b5 0x1b1436686c90b7a 0x8600187450d7e)) (q (w 0x71414384f3003d 0x5b412d805b0ae6 0x174c0d182130806 0x1cac32f89470c26) (w 0x213c2e5401f8d36 0x15cc219853d0d26 0x7c1e481fd03ea 0x174c0308008803f)))) (q (q (q (w 0x1d1400f878506e6 0x98c12584868013 0x19840618873073a 0x171c38c88af014e) (w 0x1a3439085090eb6 0x111c09080090e2a 0x2d401081cd002e 0xc0f780150e8a)) (q (w 0x213a004c0070262 0x1cfc30783f31176 0x1a5c38e836d0b9e 0x840e680090e1e) (w 0x4c40018007002a 0x35a003c0b503de 0x16a40998025013e 0x26007800502fa))) (q (q (w 0x27ac0db8335071d 0x1d1405c801580ea 0xc0f780070012 0x73400540078262) (w 0x16a400d400b800a 0x410e8013000a 0x4c400185a90016 0x53c0738011039a)) (q (w 0x60078005000e 0x10c1d680a50095 0x343a281690b82 0x1ec0b380110002) (w 0x140018007029e 0xcba000c131001e 0x4cc2d488a100e2 0x1e40114007800a))))) (q (q (q (q (w 0x16a4003801d0056 0x400480050266 0xdc01c4007801e 0x5ec2708309033e) (w 0x9940bc806f06fa 0x16a4099800700fe 0x4c4007800502fa 0xd1c07940078002)) (q (w 0x1dc14f885d05e2 0x40f780b508ba 0x1e4a004c131000e 0x1ae436683671006) (w 0x2e35f86c50b7a 0x1d4410d81bb0051 0x244f5838f002a 0x73400b800b016a))) (q (q (w 0xc098800703de 0x22d414485988013 0x9cc21883970982 0x85c10c825711fa) (w 0x2e22e81210006 0x10c407f81cf11f9 0xecc01a842501ca 0x6408e8407032e)) (q (w 0x1642298127013a 0x2c2c2820703b2 0x15ac279874f0eda 0xf2406285730ad2) (w 0x1b344ef81ff0352 0x1a0c35f86c50b7a 0x1400186410d82 0x21400b80b5000e)))) (q (q (q (w 0x7341ed845d0262 0x4004800f03de 0x217410681ae8017 0x984029400d8006) (w 0x364082812d025e 0xc9c13e81bf01a2 0x22bc020805900ba 0x142430585c71072)) (q (w 0x1c54328868d0e42 0x138c3d78403007a 0x14d429d87750f86 0xc00589b50a66) (w 0x7340428017000a 0xbc4079835f07da 0x7bc05a8007001a 0x422e8009001e))) (q (w 0x86c2e640018262 0x7bc00080b9002a 0x600381310006 0x1c00080b502d1) (w 0x83022a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2568098 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1129,(R (R Z2458 u47 47) u64 64),Z3946⟩,⟨Z336,(R u123 Z1371 123),(R u61 Z2930 61),Z4034⟩,⟨Z616,Z1779,Z3452,Z4121⟩,⟨Z811,Z2056,Z3791,Z811⟩⟩,⟨⟨(R u65 Z117 65),Z1197,Z2594,Z3969⟩,⟨Z387,Z1443,(R u127 (R u123 Z3049 123) 127),Z4053⟩,⟨Z652,(R u98 Z1841 98),Z3559,(R Z4139 u112 112)⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3861,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1226,Z2691,Z3987⟩,⟨(R u65 Z449 65),(R u126 (R u94 Z1535 94) 126),(R (R Z3096 u59 59) u64 64),Z4071⟩,⟨Z752,(R u98 Z1936 98),Z3632,Z4165⟩,⟨(R u18 Z973 18),(R (R Z2196 u47 47) u59 59),Z3906,(R u18 Z973 18)⟩⟩,⟨⟨Z309,(R u18 Z1296 18),(R u126 Z2787 126),Z4014⟩,⟨Z539,(R (R Z1657 u95 95) u128 128),Z3318,Z4103⟩,⟨Z786,Z2014,Z3722,Z786⟩,⟨Z1058,(R u61 Z2284 61),Z3925,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1155 u31 31) u55 55),Z2513,(R Z3951 u109 109)⟩,⟨Z343,Z1398,Z2946,Z4039⟩,⟨Z620,(R Z1796 u97 97),Z3465,(R Z4126 u109 109)⟩,⟨(R Z829 u112 112),Z2065,Z3826,(R Z829 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1211,(R (R Z2620 u55 55) u59 59),Z3973⟩,⟨Z404,(R u61 Z1466 61),(R u127 (R u123 Z3056 123) 127),Z4057⟩,⟨(R Z669 u109 109),Z1867,Z3575,Z4148⟩,⟨Z935,(R u98 Z2151 98),Z3866,Z935⟩⟩,⟨⟨(R u65 Z232 65),Z1230,(R u61 Z2705 61),Z3995⟩,⟨(R Z510 u66 66),(R u94 Z1540 94),(R u63 (R u61 Z3135 61) 63),Z4075⟩,⟨(R (R Z774 u95 95) u111 111),Z1958,Z3642,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z998 82),Z2229,Z3911,(R u82 Z998 82)⟩⟩,⟨⟨Z317,(R u82 Z1316 82),(R (R Z2880 u55 55) u64 64),Z4020⟩,⟨Z545,(R u34 (R u1 Z1669 1) 34),Z3327,Z4108⟩,⟨Z791,Z2021,Z3758,Z791⟩,⟨Z1069,(R u61 Z2296 61),(R Z3930 u109 109),Z1069⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1179 u95 95) u119 119),(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨Z347,Z1404,Z2965,Z4043⟩,⟨Z630,(R u34 Z1813 34),Z3496,(R Z4130 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2089,Z3831,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1215,Z2647,Z3977⟩,⟨(R u1 Z420 1),(R u94 Z1481 94),(R u127 (R u123 Z3063 123) 127),Z4061⟩,⟨(R u94 Z700 94),(R (R Z1900 u97 97) u109 109),Z3613,Z4154⟩,⟨Z951,(R u98 Z2158 98),Z3896,Z951⟩⟩,⟨⟨(R u65 Z239 65),Z1260,(R (R Z2747 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z519,(R u126 (R u94 Z1546 94) 126),(R u63 (R u61 Z3139 61) 63),Z4081⟩,⟨Z778,(R (R Z1984 u47 47) u55 55),Z3683,Z778⟩,⟨(R u82 Z1008 82),Z2235,Z3915,(R u82 Z1008 82)⟩⟩,⟨⟨Z328,(R u94 (R u82 Z1332 82) 94),Z2898,(R Z4025 u112 112)⟩,⟨Z555,(R u98 Z1736 98),Z3337,Z4112⟩,⟨Z795,Z2030,Z3763,Z795⟩,⟨(R u18 Z1077 18),Z2331,Z3936,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1185,(R u98 (R u82 Z2577 82) 98),Z3964⟩,⟨Z353,Z1428,(R u126 Z2998 126),Z4047⟩,⟨Z645,(R u98 Z1829 98),Z3539,(R Z4135 u112 112)⟩,⟨(R u18 Z894 18),(R u34 Z2125 34),Z3849,(R u18 Z894 18)⟩⟩,⟨⟨Z185,Z1222,Z2664,Z3982⟩,⟨(R u65 Z437 65),(R u94 Z1529 94),Z3091,Z4067⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1917 34),Z3617,Z4159⟩,⟨Z966,Z2174,Z3901,Z966⟩⟩,⟨⟨Z300,Z1280,Z2753,Z4010⟩,⟨Z528,(R (R (R Z1629 u30 30) u31 31) u64 64),(R u126 (R u94 Z3222 94) 126),Z4093⟩,⟨Z782,(R (R Z2008 u111 111) u119 119),Z3706,Z782⟩,⟨Z1023,Z2269,Z3921,Z1023⟩⟩,⟨⟨Z332,(R (R Z1363 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),Z4029⟩,⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3385,Z4117⟩,⟨Z805,Z2043,Z3774,Z805⟩,⟨(R u82 Z1103 82),(R u126 Z2374 126),Z3942,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1151 u31 31) u55 55),(R (R Z2459 u47 47) u64 64),Z3947⟩,⟨Z340,(R Z1388 u95 95),(R u61 Z2931 61),Z4035⟩,⟨Z617,Z1789,Z3460,Z4122⟩,⟨Z815,(R Z2059 u112 112),Z3792,Z815⟩⟩,⟨⟨(R u65 Z125 65),Z1200,(R (R Z2615 u55 55) u59 59),Z3970⟩,⟨Z401,Z1445,(R u127 (R u123 Z3050 123) 127),Z4054⟩,⟨Z656,Z1852,Z3560,Z4144⟩,⟨(R u82 Z907 82),(R u34 Z2137 34),Z3862,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1227,Z2692,Z3988⟩,⟨(R u65 Z450 65),(R u126 (R u94 Z1536 94) 126),(R u123 Z3099 123),Z4072⟩,⟨(R Z771 u95 95),(R u98 Z1937 98),Z3635,(R Z771 u95 95)⟩,⟨(R u18 Z981 18),(R Z2218 u111 111),Z3907,(R u18 Z981 18)⟩⟩,⟨⟨Z310,(R u18 Z1297 18),(R u126 Z2788 126),Z4017⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z3321,(R Z4104 u109 109)⟩,⟨Z787,Z2016,Z3724,Z787⟩,⟨Z1063,(R u61 Z2286 61),Z3926,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1158,Z2525,(R Z3952 u112 112)⟩,⟨Z344,Z1400,(R u123 Z2952 123),(R Z4040 u109 109)⟩,⟨Z621,(R u34 Z1800 34),Z3467,(R Z4127 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2068,Z3828,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1212,(R u123 Z2622 123),Z3974⟩,⟨(R u1 Z408 1),(R u61 Z1467 61),(R u127 (R u123 Z3057 123) 127),Z4058⟩,⟨Z671,Z1877,Z3577,Z4149⟩,⟨Z948,(R u98 Z2152 98),Z3875,Z948⟩⟩,⟨⟨(R u65 Z233 65),Z1234,Z2732,Z3996⟩,⟨Z512,(R u126 (R u94 Z1541 94) 126),(R u63 (R u61 Z3136 61) 63),Z4076⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1979 u47 47) u55 55),Z3665,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z999 82),Z2230,Z3912,(R u82 Z999 82)⟩⟩,⟨⟨Z319,(R u94 (R u82 Z1319 82) 94),(R (R Z2881 u55 55) u64 64),Z4022⟩,⟨Z546,(R u34 Z1723 34),Z3328,Z4109⟩,⟨Z792,Z2025,Z3760,Z792⟩,⟨Z1070,(R Z2298 u47 47),(R Z3931 u112 112),Z1070⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1180 u95 95) u119 119),(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨Z348,Z1413,(R Z2990 u62 62),Z4044⟩,⟨Z632,(R u34 Z1814 34),Z3517,(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2100,Z3832,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z172,Z1216,Z2652,Z3978⟩,⟨(R u1 Z421 1),(R (R Z1499 u95 95) u125 125),(R u123 Z3068 123),Z4062⟩,⟨Z724,(R (R Z1903 u97 97) u109 109),Z3614,Z4155⟩,⟨Z960,(R u98 Z2161 98),Z3897,Z960⟩⟩,⟨⟨Z249,Z1268,(R (R Z2748 u119 119) u125 125),(R Z4000 u112 112)⟩,⟨Z520,Z1606,(R u63 (R u61 Z3140 61) 63),(R Z4083 u109 109)⟩,⟨Z779,Z1985,Z3684,Z779⟩,⟨(R u82 Z1009 82),Z2240,Z3916,(R u82 Z1009 82)⟩⟩,⟨⟨Z329,(R u82 Z1334 82),(R (R Z2906 u119 119) u128 128),Z4026⟩,⟨Z556,(R u98 Z1739 98),Z3339,(R Z4114 u109 109)⟩,⟨Z796,Z2031,Z3764,Z796⟩,⟨(R u18 Z1083 18),Z2333,Z3937,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1190,(R u98 (R u82 Z2583 82) 98),Z3965⟩,⟨Z378,Z1432,(R u126 Z3003 126),Z4048⟩,⟨Z646,(R u98 Z1836 98),Z3540,(R Z4136 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2128 34),Z3854,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1223,Z2678,Z3983⟩,⟨(R u65 Z443 65),(R u126 (R u94 Z1530 94) 126),(R (R Z3092 u59 59) u64 64),Z4068⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1918 34),Z3618,Z4160⟩,⟨Z967,(R (R Z2191 u47 47) u59 59),Z3902,Z967⟩⟩,⟨⟨Z303,Z1282,(R Z2778 u62 62),Z4011⟩,⟨Z529,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u126 (R u94 Z3223 94) 126),Z4095⟩,⟨Z783,(R (R Z2009 u111 111) u119 119),Z3716,Z783⟩,⟨Z1048,(R Z2270 u112 112),Z3922,Z1048⟩⟩,⟨⟨Z333,(R (R Z1364 u31 31) u59 59),Z2912,Z4030⟩,⟨Z588,Z1746,Z3395,Z4118⟩,⟨Z806,Z2044,Z3784,Z806⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u126 Z2375 126),Z3943,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1153 u31 31) u55 55),(R (R Z2460 u47 47) u64 64),Z3949⟩,⟨Z341,Z1394,(R u123 Z2940 123),Z4036⟩,⟨Z618,Z1790,Z3463,(R (R Z4124 u109 109) u112 112)⟩,⟨Z820,(R Z2063 u112 112),Z3813,Z820⟩⟩,⟨⟨(R u65 Z126 65),Z1202,(R (R Z2616 u55 55) u59 59),(R Z3971 u109 109)⟩,⟨Z402,Z1447,(R u127 (R u123 Z3051 123) 127),(R Z4055 u109 109)⟩,⟨Z658,Z1854,Z3561,Z4145⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2145 98),Z3863,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1228,Z2697,Z3991⟩,⟨Z455,(R u94 Z1538 94),(R u123 Z3100 123),Z4073⟩,⟨(R Z772 u111 111),(R u98 Z1938 98),Z3639,(R Z772 u111 111)⟩,⟨(R u18 Z985 18),Z2223,(R Z3908 u109 109),(R u18 Z985 18)⟩⟩,⟨⟨Z314,(R u18 Z1303 18),(R u126 Z2793 126),Z4018⟩,⟨Z543,(R u34 (R u1 Z1666 1) 34),Z3324,(R Z4105 u112 112)⟩,⟨Z789,Z2019,Z3733,Z789⟩,⟨Z1064,(R u61 Z2293 61),Z3928,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1176 u95 95),(R Z2537 u97 97),Z3956⟩,⟨Z345,Z1401,(R u123 Z2953 123),(R Z4041 u112 112)⟩,⟨Z622,(R u34 Z1803 34),Z3488,(R Z4128 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2076,Z3829,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1213,(R u123 Z2635 123),Z3975⟩,⟨(R u1 Z414 1),(R u94 Z1478 94),(R u127 (R u123 Z3061 123) 127),Z4059⟩,⟨(R Z694 u30 30),Z1881,Z3578,Z4150⟩,⟨Z949,(R u98 Z2154 98),Z3881,Z949⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2733,(R Z3997 u109 109)⟩,⟨Z515,(R u126 (R u94 Z1542 94) 126),(R u63 (R u61 Z3137 61) 63),Z4077⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1982 u47 47) u55 55),Z3670,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1000 82),Z2231,Z3913,(R u82 Z1000 82)⟩⟩,⟨⟨Z320,(R u94 (R u82 Z1325 82) 94),(R (R Z2883 u55 55) u64 64),Z4023⟩,⟨Z550,(R u34 (R Z1729 u2 2) 34),Z3333,Z4110⟩,⟨Z793,Z2027,Z3761,Z793⟩,⟨Z1072,Z2329,Z3934,Z1072⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1181 u95 95) u119 119),(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨Z349,Z1423,(R u126 Z2992 126),Z4045⟩,⟨Z633,(R u98 Z1826 98),Z3524,(R Z4133 u112 112)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2112 u97 97) u109 109),Z3842,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z175,Z1217,Z2653,Z3979⟩,⟨(R u1 Z423 1),(R u94 Z1527 94),Z3071,Z4063⟩,⟨Z726,Z1905,Z3615,Z4156⟩,⟨Z961,(R u98 Z2163 98),Z3899,Z961⟩⟩,⟨⟨Z261,Z1273,(R (R Z2750 u119 119) u125 125),Z4006⟩,⟨Z522,Z1623,(R u126 Z3220 126),(R Z4085 u112 112)⟩,⟨Z780,Z1988,Z3686,Z780⟩,⟨(R u82 Z1011 82),Z2242,Z3918,(R u82 Z1011 82)⟩⟩,⟨⟨Z330,Z1341,(R (R Z2907 u119 119) u128 128),Z4027⟩,⟨Z557,(R u98 Z1740 98),Z3341,(R Z4115 u112 112)⟩,⟨Z797,Z2040,Z3765,Z797⟩,⟨(R u18 Z1089 18),Z2342,Z3938,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1191,(R u98 (R u82 Z2586 82) 98),Z3966⟩,⟨Z379,Z1437,Z3015,Z4050⟩,⟨Z647,(R u98 Z1837 98),Z3542,(R Z4137 u112 112)⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3858,(R u82 Z901 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1224,Z2680,Z3984⟩,⟨(R u65 Z446 65),(R u126 (R u94 Z1533 94) 126),(R (R Z3093 u59 59) u64 64),(R Z4069 u109 109)⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1922 34),Z3619,Z4162⟩,⟨Z969,(R (R Z2193 u47 47) u59 59),Z3903,Z969⟩⟩,⟨⟨Z306,Z1285,(R u126 Z2781 126),Z4012⟩,⟨Z531,(R (R Z1631 u31 31) u64 64),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4097⟩,⟨Z784,(R (R Z2010 u111 111) u119 119),Z3719,Z784⟩,⟨Z1051,(R u61 Z2282 61),Z3923,Z1051⟩⟩,⟨⟨Z334,(R (R Z1366 u31 31) u59 59),(R u61 Z2918 61),Z4031⟩,⟨Z612,Z1763,Z3434,Z4119⟩,⟨Z808,Z2047,Z3787,Z808⟩,⟨(R u82 Z1109 82),(R (R Z2377 u109 109) u112 112),Z3944,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1154 u31 31) u55 55),Z2488,Z3950⟩,⟨Z342,Z1395,(R u123 Z2941 123),Z4038⟩,⟨Z619,Z1791,Z3464,(R Z4125 u109 109)⟩,⟨(R Z827 u112 112),Z2064,Z3817,(R Z827 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z1210,(R (R Z2619 u55 55) u59 59),(R Z3972 u112 112)⟩,⟨Z403,(R u61 Z1465 61),(R u127 (R u123 Z3055 123) 127),(R Z4056 u112 112)⟩,⟨(R Z666 u109 109),Z1866,Z3572,Z4147⟩,⟨Z917,(R u98 Z2148 98),Z3864,Z917⟩⟩,⟨⟨(R u65 Z231 65),Z1229,Z2700,Z3994⟩,⟨Z497,(R u126 (R u94 Z1539 94) 126),(R Z3123 u128 128),Z4074⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1942 98),Z3641,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z997 82),Z2226,(R Z3909 u112 112),(R u82 Z997 82)⟩⟩,⟨⟨Z316,(R u18 Z1308 18),(R u126 Z2794 126),Z4019⟩,⟨Z544,(R u34 (R u1 Z1668 1) 34),Z3325,Z4107⟩,⟨Z790,Z2020,Z3756,Z790⟩,⟨Z1065,(R u61 Z2295 61),Z3929,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1177 u95 95) u119 119),(R Z2538 u97 97),Z3957⟩,⟨Z346,Z1403,(R Z2963 u125 125),Z4042⟩,⟨Z628,(R u34 Z1810 34),Z3493,(R Z4129 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2077,Z3830,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z139,Z1214,(R Z2643 u119 119),Z3976⟩,⟨(R u1 Z417 1),(R u94 Z1479 94),(R u127 (R u123 Z3062 123) 127),Z4060⟩,⟨(R Z695 u30 30),Z1894,Z3579,Z4153⟩,⟨Z950,(R u98 Z2157 98),Z3895,Z950⟩⟩,⟨⟨(R u65 Z238 65),Z1247,Z2745,(R Z3998 u109 109)⟩,⟨Z518,(R u126 (R u94 Z1545 94) 126),(R u63 (R u61 Z3138 61) 63),Z4079⟩,⟨Z777,(R (R Z1983 u47 47) u55 55),Z3680,Z777⟩,⟨(R u82 Z1007 82),Z2233,Z3914,(R u82 Z1007 82)⟩⟩,⟨⟨Z322,(R u94 (R u82 Z1331 82) 94),(R (R Z2884 u55 55) u64 64),(R Z4024 u109 109)⟩,⟨Z551,(R u98 Z1735 98),Z3335,Z4111⟩,⟨Z794,Z2028,Z3762,Z794⟩,⟨Z1074,Z2330,Z3935,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1182,(R u34 (R u18 Z2561 18) 34),Z3963⟩,⟨Z352,Z1426,(R u126 Z2997 126),Z4046⟩,⟨Z634,(R u98 Z1828 98),Z3536,(R Z4134 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2117,Z3848,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z184,Z1218,Z2655,Z3981⟩,⟨(R u65 Z434 65),(R u94 Z1528 94),Z3086,Z4065⟩,⟨Z735,(R u34 Z1911 34),Z3616,Z4158⟩,⟨Z962,Z2170,Z3900,Z962⟩⟩,⟨⟨(R Z298 u66 66),Z1274,(R (R Z2752 u119 119) u125 125),Z4008⟩,⟨Z524,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u126 (R u94 Z3221 94) 126),Z4091⟩,⟨Z781,(R (R Z2005 u111 111) u119 119),Z3688,Z781⟩,⟨Z1021,Z2265,Z3919,Z1021⟩⟩,⟨⟨Z331,Z1349,(R (R Z2909 u119 119) u128 128),Z4028⟩,⟨Z562,(R u98 Z1742 98),Z3359,Z4116⟩,⟨Z804,Z2041,Z3773,Z804⟩,⟨(R u18 Z1095 18),Z2344,Z3940,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1192,(R u98 (R u82 Z2587 82) 98),Z3967⟩,⟨Z384,Z1440,(R u127 (R u123 Z3045 123) 127),Z4051⟩,⟨Z650,(R u98 Z1839 98),Z3543,(R Z4138 u112 112)⟩,⟨(R u82 Z902 82),(R u34 Z2132 34),Z3860,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1225,Z2690,Z3986⟩,⟨(R u65 Z447 65),(R u94 Z1534 94),(R (R Z3094 u59 59) u64 64),(R Z4070 u112 112)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1932 98),Z3620,Z4163⟩,⟨Z970,(R (R Z2195 u47 47) u59 59),Z3904,Z970⟩⟩,⟨⟨Z308,(R u18 Z1290 18),Z2782,Z4013⟩,⟨Z532,(R u94 Z1646 94),Z3317,Z4099⟩,⟨Z785,Z2011,Z3721,Z785⟩,⟨Z1053,Z2283,Z3924,Z1053⟩⟩,⟨⟨Z335,(R (R Z1367 u31 31) u59 59),(R u61 Z2919 61),Z4032⟩,⟨Z615,Z1768,Z3439,Z4120⟩,⟨Z809,Z2053,Z3789,Z809⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2456 u47 47) u64 64),Z3945,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
