import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 63225878437907) (lf 50033349713947) (lf 3449251)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 13355992207901063725098) (lf 133053390143546)) (node (lf 86441664369572614550765582) (lf 14564270279) (lf 3195139) (lf 86441664369572614550765582)) (node (lf 15637881001) (lf 114912656949392) (lf 3227973) (lf 15637881001))) (node (node (lf 1663119) (lf 7852236853) (lf 14832853197) (lf 102264245534736)) (node (lf 100066162573463) (lf 12685107381) (lf 202317387923504) (lf 1982578)) (node (lf 2214846481) (lf 129206509478091) (lf 3277083) (lf 2214846481)) (node (lf 15772016811) (lf 1744981) (lf 3424599) (lf 15772016811))) (node (node (lf 43432789794823) (lf 101167352135830) (lf 194621209395299) (lf 86871887822876)) (node (lf 32437673631771) (lf 4094042145) (lf 7852679221) (lf 32437673631771)) (node (lf 1482925) (lf 14832738507) (lf 3162407) (lf 1482925)) (node (lf 25841409253391) (lf 1761367) (lf 3260771) (lf 25841409253391))) (node (node (lf 114910844690577) (lf 466969) (lf 127008761233574) (lf 133051511095326)) (node (lf 14698373275) (lf 56630687948871) (lf 8255266875) (lf 14698373275)) (node (lf 100067236446375) (lf 113813078204559) (lf 3424567) (lf 100067236446375)) (node (lf 3288719377) (lf 118211661586583) (lf 3375473) (lf 3288719377)))) (node (node (node (lf 4764852231) (lf 133602945179827) (lf 104576584825607806998102042) (lf 3416479)) (node (lf 30238650327059) (lf 846779546229620890) (lf 129758144512170) (lf 126457662455886)) (node (lf 88521357582479) (lf 15638077641) (lf 3293443) (lf 88521357582479)) (node (lf 58827026571307) (lf 63228026200147) (lf 3162439) (lf 58827026571307))) (node (node (lf 909820593553129612) (lf 12685090997) (lf 14832738461) (lf 126453501706256)) (node (lf 1253401) (lf 12685058205) (lf 13651140117479000129586) (lf 1253401)) (node (lf 10625473221738958618640) (lf 15772262603) (lf 3440927) (lf 10625473221738958618640)) (node (lf 4094009387) (lf 7852466261) (lf 3342681) (lf 4094009387))) (node (node (lf 10671497359) (lf 1515577) (lf 16242262243) (lf 119857237147676)) (node (lf 50029859659795) (lf 1441185969646010400) (lf 134706416484532) (lf 50029859659795)) (node (lf 56628003282983) (lf 14027432077) (lf 3309867) (lf 56628003282983)) (node (lf 11142112669538808283150) (lf 52232775720983) (lf 3424615) (lf 11142112669538808283150))) (node (node (lf 7674638256168252833928) (lf 1531963) (lf 7047274537) (lf 102266795671606)) (node (lf 85837127663781805736280084) (lf 12027664488512367419398) (lf 2007229) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 114363102445710) (lf 3359035) (lf 1384489)) (node (lf 401449) (lf 118211594469526) (lf 3359091) (lf 401449)))) (node (node (node (lf 110511187435657) (lf 133053122248883) (lf 990912328639266970) (lf 3441023)) (node (lf 47830836371463) (lf 102816283967642) (lf 7315742797) (lf 1753174)) (node (lf 87971601793166) (lf 15638012041) (lf 3482023) (lf 87971601793166)) (node (lf 1342130966965354539) (lf 120410953392339) (lf 3342667) (lf 1342130966965354539))) (node (node (lf 95118293082253) (lf 31339772796951) (lf 6376087583) (lf 100065759117336)) (node (lf 119307280507017) (lf 516143) (lf 134706483585203) (lf 119307280507017)) (node (lf 88521223381137) (lf 15772377291) (lf 3178785) (lf 88521223381137)) (node (lf 11879686315) (lf 16443416787) (lf 3539291) (lf 11879686315))) (node (node (lf 113810124972175) (lf 3825655833) (lf 1612345848116297766) (lf 100066161770526)) (node (lf 102815008792731) (lf 1679561) (lf 206715971502168) (lf 102815008792731)) (node (lf 56628003266567) (lf 44535523139599) (lf 3457327) (lf 56628003266567)) (node (lf 96768768655502) (lf 103366625961301253300994070) (lf 3359083) (lf 96768768655502))) (node (node (lf 3422740499) (lf 33539064422427) (lf 128108608430249) (lf 1490998)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 16443482301) (lf 8117414157133615939724)) (node (lf 11879653543) (lf 5436465225) (lf 3375425) (lf 11879653543)) (node (lf 97318457409704) (lf 5973401625) (lf 3178869) (lf 97318457409704)))) (node (node (node (lf 1400973) (lf 7852171315) (lf 1810525) (lf 83572547584016)) (node (lf 100615985504407) (lf 4094124061) (lf 15906726061) (lf 128657491050586)) (node (lf 18144022470673) (lf 58829979639883) (lf 3211535) (lf 18144022470673)) (node (lf 12550774955) (lf 119861130461395) (lf 3244369) (lf 12550774955))) (node (node (lf 25839664226311) (lf 11437260579116744491030) (lf 1859683) (lf 119856968712216)) (node (lf 7969822190145161576596) (lf 4228309023) (lf 134156727763122) (lf 7969822190145161576596)) (node (lf 88521156264080) (lf 6241787981) (lf 3227941) (lf 88521156264080)) (node (lf 15906250925) (lf 14564368533) (lf 3342685) (lf 15906250925))) (node (node (lf 13892968591) (lf 3825639449) (lf 127558852821190) (lf 119857371365406)) (node (lf 120409073885339) (lf 1630279) (lf 8255332459) (lf 120409073885339)) (node (lf 100617059377319) (lf 12322848423588720623630) (lf 3277107) (lf 100617059377319)) (node (lf 3288719401) (lf 12617996332616565440534) (lf 3539307) (lf 3288719401))) (node (node (lf 99516339658901) (lf 67623924949035) (lf 67627280851019) (lf 119859250413626)) (node (lf 18144022421519) (lf 126458200129735) (lf 778303) (lf 18144022421519)) (node (lf 12416589993) (lf 114912858284177) (lf 3522881) (lf 12416589993)) (node (lf 63225610018867) (lf 119311374647496) (lf 3342709) (lf 63225610018867))))) (node (node (node (node (lf 17314234374) (lf 11289920813158069854226) (lf 104576584825608357357961290) (lf 3539321)) (node (lf 30238650343447) (lf 94905178124558541550600218) (lf 13355992207350703931434) (lf 117661569302606)) (node (lf 86441664369572064459407374) (lf 15638012103) (lf 3227907) (lf 86441664369572064459407374)) (node (lf 15637749897) (lf 1728595) (lf 3260741) (lf 15637749897))) (node (node (lf 1400987) (lf 12416622771) (lf 121510733389981) (lf 113259361976336)) (node (lf 117658348617879) (lf 103916399599773) (lf 202317119488048) (lf 128658296356966)) (node (lf 2214830105) (lf 13893214411) (lf 3391773) (lf 2214830105)) (node (lf 15772115115) (lf 5973385299) (lf 3490135) (lf 15772115115))) (node (node (lf 43433863667727) (lf 828762948696850582) (lf 133606435250403) (lf 100066027552796)) (node (lf 50029859676187) (lf 3825606689) (lf 1675403390463148084) (lf 50029859676187)) (node (lf 12081004712) (lf 15906480331) (lf 3211559) (lf 12081004712)) (node (lf 11142112670088899674150) (lf 48934106587207) (lf 3309923) (lf 11142112670088899674150))) (node (node (lf 6493974569610265067656) (lf 101717107974297) (lf 1908841) (lf 100067235512366)) (node (lf 981886983952629915) (lf 47834057990151) (lf 8255135803) (lf 981886983952629915)) (node (lf 126455515512999) (lf 114363102478534) (lf 3473719) (lf 126455515512999)) (node (lf 3288702993) (lf 118761685926086) (lf 3457393) (lf 3288702993)))) (node (node (node (lf 2617434119) (lf 133603213615283) (lf 121510733439179) (lf 3359103)) (node (lf 47830836371475) (lf 103366643826858) (lf 129758144315562) (lf 128656685744206)) (node (lf 720663361889681550) (lf 14027399305) (lf 3326211) (lf 720663361889681550)) (node (lf 58827831894059) (lf 63228026216531) (lf 3293511) (lf 58827831894059))) (node (node (lf 10537279629) (lf 12416622741) (lf 995415378645057692) (lf 128652524994576)) (node (lf 84628054252200188107210772) (lf 12684992669) (lf 13651140117478999998514) (lf 84628054252200188107210772)) (node (lf 88521357631641) (lf 129207314800843) (lf 3473695) (lf 88521357631641)) (node (lf 7315234859) (lf 7852499029) (lf 3391835) (lf 7315234859))) (node (node (lf 11745239183) (lf 3825655861) (lf 1892455) (lf 1277980)) (node (lf 50031738740763) (lf 1441185969645944864) (lf 7852597305) (lf 50031738740763)) (node (lf 56628540153895) (lf 15906611405) (lf 3359023) (lf 56628540153895)) (node (lf 792729753094504590) (lf 48934106488855) (lf 3457383) (lf 792729753094504590))) (node (node (lf 3422724115) (lf 33539064487979) (lf 7047274537) (lf 113261912113206)) (node (lf 6936696433977169445004) (lf 12027736546106405347334) (lf 1941725) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 113813011087502) (lf 3391803) (lf 3288670247)) (node (lf 401425) (lf 1777753) (lf 3391859) (lf 401425)))) (node (node (node (lf 109962438246537) (lf 133053390684339) (lf 120960977617050) (lf 3473791)) (node (lf 47832447049751) (lf 1548349) (lf 7315742765) (lf 128657222615126)) (node (lf 87971601760398) (lf 1663051) (lf 3514795) (lf 87971601760398)) (node (lf 102816082665643) (lf 133605092925651) (lf 3408207) (lf 102816082665643))) (node (node (lf 112710479126669) (lf 11437260579666835947558) (lf 6376054863) (lf 102264782405656)) (node (lf 119307280490633) (lf 516127) (lf 133605898215603) (lf 119307280490633)) (node (lf 88521290514584) (lf 1053962173398221003) (lf 3244321) (lf 88521290514584)) (node (lf 12684992683) (lf 14295916693) (lf 3178845) (lf 12684992683))) (node (node (lf 113811198713999) (lf 466999) (lf 1612345848116068390) (lf 102265185058846)) (node (lf 120407194837147) (lf 1745097) (lf 206715971502136) (lf 120407194837147)) (node (lf 56628540137479) (lf 44535523106831) (lf 3506479) (lf 56628540137479)) (node (lf 96218677297294) (lf 12617996333166656897046) (lf 3391851) (lf 96218677297294))) (node (node (lf 5570224147) (lf 67624059232299) (lf 15638003880) (lf 126456051843126)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 134156258083004) (lf 8117414155484147122316)) (node (lf 12416524455) (lf 5436465169) (lf 3440961) (lf 12416524455)) (node (lf 97318323159184) (lf 12691760790363645214744) (lf 3228021) (lf 97318323159184)))) (node (node (node (lf 1663117) (lf 4094107701) (lf 1567303803253391388) (lf 85771570872336)) (node (lf 118208171548823) (lf 4094074909) (lf 7315726385) (lf 133055537627226)) (node (lf 2214846493) (lf 1486237360290627659) (lf 3244303) (lf 2214846493)) (node (lf 129205167038635) (lf 133055269994707) (lf 3162451) (lf 129205167038635))) (node (node (lf 25840603766799) (lf 101717107859607) (lf 63229100089443) (lf 1245208)) (node (lf 7969822190145161576584) (lf 4228243487) (lf 133605831098546) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 7315529805) (lf 3260709) (lf 160532187676712)) (node (lf 1433647) (lf 16443482325) (lf 3318163) (lf 1433647))) (node (node (lf 113811198828687) (lf 466997) (lf 127558852821158) (lf 1294366)) (node (lf 12550660251) (lf 47834058006599) (lf 8255332443) (lf 12550660251)) (node (lf 127005338443943) (lf 12322848423588720590862) (lf 3309875) (lf 127005338443943)) (node (lf 3288719401) (lf 119311441748167) (lf 3244397) (lf 3288719401))) (node (node (lf 117108525703317) (lf 67623924883483) (lf 59930564976683) (lf 1523770)) (node (lf 17044242358287) (lf 5973286983) (lf 210014908956734) (lf 17044242358287)) (node (lf 11879653513) (lf 114912791199944) (lf 3547567) (lf 11879653513)) (node (lf 32439284424723) (lf 119311240331416) (lf 3252619) (lf 32439284424723))))) (node (node (node (node (lf 1543626759) (lf 11289920815357093109778) (lf 104576584825608357357961242) (lf 3187075)) (node (lf 47830836387863) (lf 94905178124557991190806554) (lf 129207851638955) (lf 119860592590926)) (node (lf 88521357615255) (lf 13490512009) (lf 3260675) (lf 88521357615255)) (node (lf 1400875) (lf 50033618231379) (lf 3293509) (lf 1400875))) (node (node (lf 1663131) (lf 12685058227) (lf 14832853149) (lf 119856431841296)) (node (lf 117659959230615) (lf 12685107373) (lf 1990771) (lf 133056611369066)) (node (lf 2214830097) (lf 129207314784459) (lf 3359007) (lf 2214830097)) (node (lf 1053944579064430763) (lf 6241820755) (lf 3539287) (lf 1053944579064430763))) (node (node (lf 9961593097067841052678) (lf 101167352037526) (lf 15705358563) (lf 102265050841116)) (node (lf 50031738724379) (lf 11806195463340117327904) (lf 16443662549) (lf 50031738724379)) (node (lf 1368103) (lf 14832771277) (lf 3309863) (lf 1368103)) (node (lf 11142112670088899674126) (lf 48934106587159) (lf 3342691) (lf 11142112670088899674126))) (node (node (lf 7674566190327676371080) (lf 101717107875993) (lf 860263) (lf 113261375242286)) (node (lf 1286173) (lf 56630151012359) (lf 2007277) (lf 1286173)) (node (lf 126456052383911) (lf 936862535504150670) (lf 3506487) (lf 126456052383911)) (node (lf 401453) (lf 118761685926038) (lf 3482023) (lf 401453)))) (node (node (node (lf 4765048839) (lf 133603213631667) (lf 121510733439131) (lf 3383707)) (node (lf 47832446984211) (lf 103366643826842) (lf 129207784521898) (lf 133054732320846)) (node (lf 720663361889681550) (lf 15638143177) (lf 3350935) (lf 720663361889681550)) (node (lf 1342104577880981547) (lf 50033618214931) (lf 3342663) (lf 1342104577880981547))) (node (node (lf 13758505101) (lf 16443220149) (lf 6376087639) (lf 85772107743256)) (node (lf 84122774184073) (lf 516155) (lf 13651140116928103333938) (lf 84122774184073)) (node (lf 88521357631633) (lf 14698537163) (lf 3490079) (lf 88521357631633)) (node (lf 4094042157) (lf 14564368595) (lf 3440987) (lf 4094042157))) (node (node (lf 13892722831) (lf 3825655861) (lf 57731273252903) (lf 128653330300956)) (node (lf 10404368998033204142098) (lf 1441185969377509408) (lf 7852466233) (lf 10404368998033204142098)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 3408175) (lf 30239724199943)) (node (lf 96768768688294) (lf 47834326425623) (lf 3506535) (lf 96768768688294))) (node (node (lf 5570207763) (lf 33539064487963) (lf 860233) (lf 117659958689846)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 1941693) (lf 8117288054694580748428)) (node (lf 3825541159) (lf 1712209) (lf 3522875) (lf 3825541159)) (node (lf 97318524526737) (lf 5973401685) (lf 3424627) (lf 97318524526737)))) (node (node (node (lf 1171597) (lf 3825639475) (lf 120960977551514) (lf 3506559)) (node (lf 47832446984199) (lf 4094124085) (lf 1639370194860736556) (lf 1785946)) (node (lf 87421510402190) (lf 50033081294923) (lf 3547567) (lf 87421510402190)) (node (lf 11745468587) (lf 133605361361107) (lf 3490127) (lf 11745468587))) (node (node (lf 1171471) (lf 11437260579666835947542) (lf 6376054815) (lf 113259898847256)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 134156727894226) (lf 6789122479188201341064)) (node (lf 88521290514576) (lf 6241755211) (lf 3178789) (lf 88521290514576)) (node (lf 12685025453) (lf 14832836821) (lf 3244381) (lf 12685025453))) (node (node (lf 11745353871) (lf 3825655849) (lf 1612345298024710182) (lf 113260301500446)) (node (lf 12550643867) (lf 1745101) (lf 206715971371064) (lf 12550643867)) (node (lf 10847144907794660253702) (lf 43435743043599) (lf 3522863) (lf 10847144907794660253702)) (node (lf 1450033) (lf 12617969311018801217558) (lf 3441003) (lf 1450033))) (node (node (lf 3422773267) (lf 67624059232283) (lf 1925227) (lf 128655075131446)) (node (lf 8117414157133615890572) (lf 117661570236615) (lf 1007711) (lf 8117414157133615890572)) (node (lf 11342766217) (lf 12396576851988690042896) (lf 3473729) (lf 11342766217)) (node (lf 1466419) (lf 119311441764505) (lf 3277173) (lf 1466419)))) (node (node (node (lf 1269903) (lf 3825639445) (lf 14832853205) (lf 86871082516496)) (node (lf 118209782161559) (lf 4094009373) (lf 202317388120144) (lf 1884262)) (node (lf 18144022437905) (lf 1486246156383649867) (lf 3211543) (lf 18144022437905)) (node (lf 12550791339) (lf 133055538430163) (lf 3342675) (lf 12550791339))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 194620672491619) (lf 126454038577176)) (node (lf 7969822190145161560200) (lf 4094107697) (lf 2007157) (lf 7969822190145161560200)) (node (lf 1417385) (lf 7315628109) (lf 3309861) (lf 1417385)) (node (lf 26941189349391) (lf 14832803989) (lf 3514795) (lf 26941189349391))) (node (node (lf 1187857) (lf 3825541145) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 14698143899) (lf 56630151028807) (lf 8255332411) (lf 14698143899)) (node (lf 127005875314855) (lf 12322848423038629232654) (lf 3359031) (lf 127005875314855)) (node (lf 3288719377) (lf 119311441748119) (lf 3342701) (lf 3288719377))) (node (node (lf 116560313385109) (lf 94902964506261946789871642) (lf 13355992207901063921738) (lf 126456320278586)) (node (lf 86441664369572614550798358) (lf 5973352521) (lf 3162371) (lf 86441664369572614550798358)) (node (lf 15637815465) (lf 114912791199888) (lf 3178821) (lf 15637815465)) (node (lf 63225878470707) (lf 1794139) (lf 3375481) (lf 63225878470707))))) (node (node (node (node (lf 2617368583) (lf 102816619602099) (lf 104576584825608357357895706) (lf 3219847)) (node (lf 47832447000599) (lf 103916399583387) (lf 129758144512202) (lf 1687630)) (node (lf 88521357615247) (lf 14564335817) (lf 3285391) (lf 88521357615247)) (node (lf 32438747504683) (lf 63227757764691) (lf 3342661) (lf 32438747504683))) (node (node (lf 1663147) (lf 16443154611) (lf 14832803997) (lf 1179664)) (node (lf 117659959279767) (lf 12685107357) (lf 13651140117479000129618) (lf 117659959279767)) (node (lf 2214797329) (lf 14698520779) (lf 3408159) (lf 2214797329)) (node (lf 3288703019) (lf 6241853525) (lf 3211609) (lf 3288703019))) (node (node (lf 9961593105863934074886) (lf 100617260679318) (lf 16242229475) (lf 113260167282716)) (node (lf 32437673615379) (lf 1441185969646010416) (lf 16443662517) (lf 32437673615379)) (node (lf 30239724216359) (lf 15906513101) (lf 3244331) (lf 30239724216359)) (node (lf 11142112670088899641358) (lf 52232775721031) (lf 3359079) (lf 11142112670088899641358))) (node (node (lf 7674638256168252850316) (lf 101717040857256) (lf 7047274569) (lf 1425454)) (node (lf 33537051025429) (lf 56630687883271) (lf 2007261) (lf 33537051025429)) (node (lf 126456052433063) (lf 114363102478478) (lf 3522871) (lf 126456052433063)) (node (lf 3288670225) (lf 118761685827734) (lf 3539313) (lf 3288670225)))) (node (node (node (lf 92919001391241) (lf 102266796671155) (lf 120960977617098) (lf 3408255)) (node (lf 30238650327047) (lf 103366643761306) (lf 1941613) (lf 119861129461846)) (node (lf 87971601793174) (lf 14564270217) (lf 3449251) (lf 87971601793174)) (node (lf 1342130966160048171) (lf 12470512453668838203410) (lf 3244363) (lf 1342130966160048171))) (node (node (lf 13758603405) (lf 1499191) (lf 6376087631) (lf 86871619387416)) (node (lf 119307280507029) (lf 516151) (lf 134706483716307) (lf 119307280507029)) (node (lf 88521357598865) (lf 15772278987) (lf 3522847) (lf 88521357598865)) (node (lf 7315365933) (lf 14832804051) (lf 3490139) (lf 7315365933))) (node (node (lf 96217938927759) (lf 3825655849) (lf 1612345848116297798) (lf 95668115193886)) (node (lf 10671595675) (lf 178126521466952) (lf 7047159865) (lf 10671595675)) (node (lf 56628540203047) (lf 1695823) (lf 3440943) (lf 56628540203047)) (node (lf 96768768688270) (lf 12617996333166656897094) (lf 3539303) (lf 96768768688270))) (node (node (lf 1812127763) (lf 67624059232307) (lf 860201) (lf 119858981978166)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 1810621) (lf 8117414157133615939732)) (node (lf 7046832169) (lf 5436465229) (lf 3350935) (lf 7046832169)) (node (lf 97318524493969) (lf 5973401673) (lf 3539315) (lf 97318524493969)))) (node (node (node (lf 1269901) (lf 4094074931) (lf 120410617757850) (lf 3539327)) (node (lf 84023517546404981246148614) (lf 4094124077) (lf 15906726093) (lf 126458467762266)) (node (lf 1318945) (lf 58829979623499) (lf 3383707) (lf 1318945)) (node (lf 129204361732267) (lf 133605361377491) (lf 3539279) (lf 129204361732267))) (node (node (lf 17043571204103) (lf 11437260579666835849238) (lf 6375989279) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 134156727894194) (lf 7969714099905612644488)) (node (lf 88521290481808) (lf 7315497035) (lf 3195173) (lf 88521290481808)) (node (lf 11879686285) (lf 16443449557) (lf 3277149) (lf 11879686285))) (node (node (lf 13892837519) (lf 3825655833) (lf 127008828350631) (lf 117658348077086)) (node (lf 14698127515) (lf 14228750536) (lf 206715166064696) (lf 14698127515)) (node (lf 10847144912192706764806) (lf 12322848423588720623686) (lf 3162419) (lf 10847144912192706764806)) (node (lf 3288719405) (lf 12617996333166656798742) (lf 3457387) (lf 3288719405))) (node (node (lf 5570453523) (lf 32439015923739) (lf 59930565173323) (lf 113262180548666)) (node (lf 1302559) (lf 126457663258823) (lf 1007679) (lf 1302559)) (node (lf 15637749927) (lf 114912858316945) (lf 3506497) (lf 15637749927)) (node (lf 32439284441139) (lf 119311441666201) (lf 3309941) (lf 32439284441139)))) (node (node (node (lf 1400975) (lf 7852204085) (lf 121510733455517) (lf 100065222246416)) (node (lf 118209782210711) (lf 103916399665309) (lf 202317388120112) (lf 1917034)) (node (lf 2214846489) (lf 120410416455883) (lf 3522841) (lf 2214846489)) (node (lf 129205167055019) (lf 133055538446547) (lf 3359063) (lf 129205167055019))) (node (node (lf 25840603750407) (lf 101167352135846) (lf 194621209362531) (lf 128653061865496)) (node (lf 1269787) (lf 4094107681) (lf 7852679253) (lf 1269787)) (node (lf 1482921) (lf 14027432139) (lf 3326245) (lf 1482921)) (node (lf 26941189316623) (lf 9003002018649834406036) (lf 3162467) (lf 26941189316623))) (node (node (lf 114910844559497) (lf 466985) (lf 127558852591782) (lf 128653464518686)) (node (lf 120409073901723) (lf 56630687899719) (lf 8255266907) (lf 120409073901723)) (node (lf 127005875364007) (lf 114912858300615) (lf 3408183) (lf 127005875364007)) (node (lf 401455) (lf 119311441649815) (lf 3285391) (lf 401455))) (node (node (lf 116560313417877) (lf 94905178124558541550665770) (lf 13355992207901063921706) (lf 128655343566906)) (node (lf 86441664369572614550798350) (lf 14027399367) (lf 3187075) (lf 86441664369572614550798350)) (node (lf 12416524425) (lf 114912791167120) (lf 3195205) (lf 12416524425)) (node (lf 63225610002451) (lf 51133398278219) (lf 3424633) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a353c39707c5 0xb5a354c62703c2 0xda419086ab860e 0xbfc1b346ad86d6) (w 0xec0e246af86d6 0x1ace30685c68d63 0x15c4292c60d0a49 0x1ade300854e8d6b)) (q (w 0x15c235cc4650d39 0x113c34e46bb8c1a 0x128c2f085170b8e 0x7c1b3836d0d52) (w 0x1afe00f83668d7b 0x10e435c86bd06ee 0x1af6190848b090e 0x15e2360c37706cd))) (q (q (w 0x144c2bb45798a2a 0x1af22bbc52d059a 0xb5c190848b0342 0x139416c82f305da) (w 0x18042ff46bd898a 0x134c361c5730bff 0x12bc19784868d8b 0xfac35e83e30d8f)) (q (w 0x7ac16646bd89ca 0x1b2e065867a8d93 0x12bc1f1830707f5 0x1314272848706c6) (w 0x1b3e22184588d9b 0x122a366c32f0d99 0x1ab416b8321003e 0xb5a356c3e307ee)))) (q (q (q (w 0x1b1c35646d187ee 0x152a356c4c509ca 0xabc33146c78c1a 0x119426846d38562) (w 0x1ab635686cc8dab 0x145e28b860b09f5 0x17f2366c60d0bf9 0x1b5422786d78d66)) (q (w 0x18342b446d988ca 0x16142dd853c8ad3 0x17f236dc2cf0276 0x1b7e26a86dd8a2e) (w 0x1154370c5110b95 0x10e436c869c8dc7 0xbb416b8321090e 0x1af435682d905e6))) (q (q (w 0x1ab626284e5097a 0x152a35ec6dd0da9 0x13141cc454b8d76 0x1b36366855c8db3) (w 0x1a4236ec32b081d 0x5dc23946ad8d5a 0x1b9e1cb840e8dcb 0xda4374c33f0d55)) (q (w 0x1bb630685e08dd7 0x119427d84a30c16 0x1ab6356869e8ddf 0x1bc61bb837905ad) (w 0x1bce1b586af05f1 0x122c243801f0886 0x14ba37ac3c1065e 0x17ec2ed46f78a2a))))) (q (q (q (q (w 0x176e09d84950a72 0x70a37cc19f03a5 0xa3c33d46fb829e 0x1bfe106828a8dfb) (w 0x1a7c27286f50d59 0x1ab60ef82cc89cb 0x185a37ac61509f5 0x14be29784fb0a2a)) (q (w 0x1c062a885e50a55 0x19e2381c2d906d5 0x1a52382c4df09c2 0x3fa383c691085a) (w 0x1bac1b547098196 0x1c2e00e84148dd7 0x1c3e196870d86d6 0x57422f8181047d))) (q (q (w 0x1a54218865a8e23 0x1c560c581c48e27 0x128a38bc1210c4d 0x18142ab4719899e) (w 0x4ec10185350aaf 0x1c6e04f81148407 0x127a38ec2530465 0xf9a38fc1db08de)) (q (w 0x171a390c2ff060e 0x1bb624e85c78dda 0x83a391c70101fd 0x15a42b847258446) (w 0x1ca61d686e88e4f 0x116a395c5fb0b01 0x1ad4080472d82be 0x442397c2b30596)))) (q (q (q (w 0xab4165473180b6 0x16562de85948e67 0x143c2b047358aa6 0x15ae304856a8e6f) (w 0x1ce606a80d70cf1 0x13ea39dc2f306c5 0xc7c20a46118c22 0xfd4368473d8842)) (q (w 0x1cfe28885508da3 0x1a1a3a0c575038e 0x10cc348474380ae 0xa23a3c7430e8b) (w 0x15723a4c687065a 0x1b0c26a455d8c1a 0x1d362bc87328e97 0x8dc3a7c55d0ae1))) (q (q (w 0x8dc28985648ea3 0x18042d047538a5a 0xf5c3aac5290b43 0x167e306859e8eaf) (w 0x179a3acc7370a51 0x184a3adc4a30a2a 0x154627d85510bca 0x14542aa475d838e)) (q (w 0x1d860af82468ebf 0x14b23b1c42105ad 0x94c33845138a26 0x1d9602b81108a5b) (w 0x16c0e7476781b6 0x81428385588ed3 0x15f416745078a76 0x4ec286853e8ab3)))))) (q (q (q (q (q (w 0x14fe19684148a1b 0x196a3b5c0550221 0x384147476d886a 0xa34011828a8edf) (w 0x1dce00f82908ee3 0x199a3bac0df0229 0x1543324777833a 0x67c0e6477980ae)) (q (w 0x1df602a81148ef7 0x67c245477f81b6 0x1e0e15786708f03 0x12223c2c05b0229) (w 0x1d0416547878886 0x1e2e30485aa8f13 0x143e28785c908a5 0xb1633887510589))) (q (q (w 0xd8a2b0c6b70ac1 0x1a6235bc3690042 0x1c16382867f09c6 0x74a3c6c32d081d) (w 0x1e46013878f82be 0x1641b4836705f2 0xb2c35d860a8f27 0x6740e9460b89f6)) (q (w 0x1e5623284528d77 0x1e5e15985770201 0x1a7a3b6c76d0d21 0x1e6e35087998876) (w 0x1e7602c819d039d 0xaec0e387010201 0x18562de86148f3f 0x178a3d0c52f0201)))) (q (q (q (w 0x122c22447a38a22 0xb541c047a5804a 0x18342e847a785a6 0x7743a082cc8ba3) (w 0x18042f647a989f2 0x6400f80628bdb 0x17a630685e88f57 0x183604d812b021d)) (q (w 0x135a2f7c5150bdd 0x8a414647ad8bfa 0x10bc34a47af8446 0x181427e47b18d0e) (w 0x4ec00185350f67 0x17aa0c4c1890f6b 0x1b3411945eb8c12 0xee61dc807e8f6f))) (q (q (w 0x1ee60e2854b0595 0x13f627f84fd0005 0x13fe11b86cd09ad 0x104a3ddc7270505) (w 0x7f414247bd81be 0x15b23dfc4f909ea 0x53c22a45158a2a 0x1f0628885628adb)) (q (w 0x7d40fe82910cf5 0x8c012848c8f87 0x1f1e195836a8f8b 0x1f2600f80210919) (w 0x1d14383832b0d0d 0x1f3612982cc8f97 0x15d23e7c46509ad 0x10dc32d45118a22))))) (q (q (q (q (w 0x1c4c19587d18d0e 0x144628885e28fa7 0x10743b145e3859a 0x1a1a3eac40f0ec7) (w 0x1d3c11a47d78e8a 0x1e323edc2c90fb3 0xbb43b1478d8ec6 0x17942eb47dd881e)) (q (w 0x6cc0da81ce8baf 0x1f7e0b881ce8bcb 0xa022e5c7c10b95 0x62c24047c183fa) (w 0x174e30485d28fc3 0x9fa3f1c1cf0ccd 0x1d8c20a47e58a2a 0x1fa606f82908fcf))) (q (q (w 0x1ec43a1c34f0e85 0x166e302859a8fd7 0x1782364c4f90d91 0xe5c20b47ed8b3e) (w 0x172630085c88fdf 0xb5a300c2f306d5 0x1c841f287f1876a 0x16c1b34721868a)) (q (w 0x159c2f784ac8fe7 0x7ca2f7c2390876 0x1ca41f341418282 0x15862b081c28e53) (w 0x8da3fac55d0bc1 0x114a2e5c4530b96 0x74a2e3c4a30b8e 0x175c24047f78342)))) (q (q (q (w 0x1fee02d836a8ff3 0x58a2aac75b0aa9 0x1ff6120875b82e6 0x1ecc2be47ff848e) (w 0x1ed22bec2cf0006 0x4423d9c1f703f6 0x10e425b48018092 0x201610682469007)) (q (w 0xdaa403c20d0521 0x13dc3ed4809804a 0x203619583629017 0x203e1f4830107c9) (w 0x204611a874f0599 0x204e331803b0c3d 0xf4a283c5070275 0x205627a80fd0eaa))) (q (q (w 0x205e20b83410825 0x111a40cc20d0975 0x1824293481b88ae 0x20763c5860e8a4f) (w 0x15f240fc4fb0806 0xbfc22f4821862a 0x9420748238612 0x1d6408048258826)) (q (w 0x12c42644827846a 0x1d2c16444b1844e 0x1d2e06f828c8993 0x9de24182770959) (w 0x20a606582b501f9 0x1662293c5270b55 0xdd61ba82cf0e56 0x16661c683850af9))))))) (q (q (q (q (q (q (w 0x137c18c80c3080d 0xad406080fc8b57 0x20ae17983e88e57 0xd9a3efc7df03a5) (w 0x1642416c025003a 0xc18e850b0ade 0x20be13084d6863b 0x44a418c497090d)) (q (w 0x83425b4833825e 0x20de0fa84b8906b 0x42e024812f0215 0x8d241bc4bd106d) (w 0x1d5c07e48398eb2 0x20ee0d188068eaf 0x168a41ec17102c5 0x20a230ac4fb0c2a))) (q (q (w 0x13ea297c4e30a5e 0x161c167460f8c1e 0x198e15c86628b0f 0x113a41fc05706d5) (w 0x43a376c4650dda 0x16f42d14841822e 0x210e28a86168b47 0x442422c4fb050a)) (q (w 0x15ec2b34847822e 0x13ec11a86170acf 0x212e04382571093 0xf8a426c5670471) (w 0x24c07e484f85ee 0x214e232844e90a3 0x116a42ac1790489 0x1604167485782ba)))) (q (q (q (w 0x116437284608b03 0x216606582848dcb 0x101a42dc439089d 0x1614167485d8196) (w 0x16be2de85ae8b0b 0x13ea2dec0e1082d 0x24c11a48439086 0xefe03d83be90bf)) (q (w 0x21862448027090d 0x193a421c8430501 0x2074202464f8cc6 0xbcc1f1466389f6) (w 0x218e12882cc903b 0x1db23f5c7eb0e25 0x10c441447478e8e 0x1fde02a87f69053))) (q (q (w 0x214238ec2af0e39 0xae441348518572 0xb163c182c4904f 0xa284c5090005) (w 0x1404001450b8a16 0x140e28180028a03 0x4ea001c5050005 0x14dc09d45058a6a)) (q (w 0x14de29c813a8a6b 0x4ea29cc53b0275 0x15fc167413b8a7a 0xb3e2c182ce8a77) (w 0x13ea29ec61709f5 0x182429144fb8c26 0x147e2bd851e8a47 0x16222bdc6050b7d))))) (q (q (q (q (w 0x18142a0457f8c0a 0x140630385008a83 0x14ea29ac6070a69 0x17ec2f9453b8c0e) (w 0x140e2fd85028b07 0x160229bc5fb0a6d 0x177c2e045818bf6 0xe2ef80028b13)) (q (w 0xb3a29cc5df0a71 0x16ec2c542cf8bbe 0x14262dd85088b17 0x142a2c2c5bb0b09) (w 0xec4258450b8ade 0x15be21a88508963 0x16122ddc0230f49 0xb222dfc3ef07da))) (q (q (w 0x145c2b845c18532 0x156e284855a8bbf 0x12ea2f9c3270829 0xa321d8c4b70762) (w 0xb6c2be45fb81a2 0x1e2c30742db85c6 0x181e3d184a08c0b 0xb32304c50b0b89)) (q (w 0x1b0c26b45df8bbe 0x97c1014613859a 0x1b0e0fa88028c2f 0x3f223cc4790941) (w 0x10523d2c6f50a26 0xe0c1f2480381be 0xb3428884a290a3 0x207e18c881e8a23)))) (q (q (q (w 0x2196213842905ad 0xefe2628393077d 0xf8a433c4db0de9 0x26c1f34869873a) (w 0x21b6221848690d7 0x87e26b821f0985 0x21be26283930969 0xf9a10fc21f09a1)) (q (w 0x131c25b44d1813a 0xd5a439c20910e3 0xf9a43ac339066a 0xcd423e487785b2) (w 0xbc41f1433d867a 0x21ee06b87ee90f3 0x38443ec3310829 0x21fc275848a90ff))) (q (q (w 0x1184181845a9103 0x12e4278828c8607 0x221606c828c9107 0xfa2443c44310c1) (w 0x842444c2d90102 0x222e148828f044a 0x12da446c1f50469 0xa3a263c4c70416)) (q (w 0x22460d1888f81aa 0xf3a449c5710599 0xbc4434489585c2 0xc4c20a489785a6) (w 0x226e26e85169133 0x50a44ec20d047d 0x107c16b489f854a 0x151c0c7441f8846)))))) (q (q (q (q (q (w 0x58422d418f8a6e 0x91411182128847 0xd143554547848e 0xc9441846ab876a) (w 0x20c62a18154864b 0x228630885ed094d 0x2252451c00f0175 0x185626d86150716)) (q (w 0xa3244ac34505ad 0x37c14748a5841a 0x22a6114889e914f 0x22ae028812d0221) (w 0xdaa456c2f308b1 0x8b414648af809a 0xcbc35f848c845b 0x22ce18686e49163))) (q (q (w 0x143245ac2d30855 0x114245bc1e503d2 0x4020a5c46b0296 0xcbc1b3446b8126) (w 0xc8619086c09173 0xfe616882d507f1 0x1b061b580250221 0x12e245dc0931051)) (q (w 0x16142fb48bd897a 0x17de45984588b0b 0xf4a459c34705ad 0x1b4443548bf8716) (w 0xa0a460c2f310d7 0x26408948c38a2a 0x231e0288112918b 0x134a464c0c50809)))) (q (q (q (w 0x13bc14748cb8a5a 0x233e26f8674919b 0x1232468c2990e65 0x68c14848d38886) (w 0x235e2a581c491ab 0x142242ec4e310b9 0x96416448d98192 0x37c20b48db852a)) (q (w 0x237e112829091bb 0x36414748e1851e 0xedc1d684b491c7 0x1641b543b78886) (w 0x1f7c0b281d291cb 0x206e252881a91cf 0x116a474c26109a9 0x119430948eb82b6))) (q (q (w 0x1b5c229461383be 0x56c0e646d789ae 0x23be17782d691db 0xcdc24e48f18e7a) (w 0x17342ca836f06ae 0x1f9a479c6b30bc2 0xd841768713003a 0x104a1b0c76d0fa2)) (q (w 0x172422848f58ec6 0x1aac00e841091ef 0x1046196836306d6 0xbb416b83471161) (w 0x1f4c3e884870eda 0x203435583e29163 0xdaa36ec7dd0dba 0x111c24688b1003e))))) (q (q (q (q (w 0x1f4c36e83970722 0x1b7638987d10eda 0x8642c7c5370b1d 0x52424884930636) (w 0x11fc24184a7095a 0x1d7c2e885e90386 0x13d427c85e70bc2 0x178424784a0894f)) (q (w 0x17a60e386c70916 0x1c4c3b6841107c5 0x1e3438944118fa2 0x1db43e8841105da) (w 0x15562aa81c68823 0x1c4c1b5801d0e79 0x1d342e7478d8fa2 0x1ae4227829903d6))) (q (q (w 0x35c33d864b0232 0x22c43cd841501c2 0xb64179869d088e 0x1f441bb86270f1a) (w 0x10441c882d7072e 0x1d3632d87130eda 0x1f443a6870b06cd 0xbb4386470b8e26)) (q (w 0x1c4c3b687d10e16 0x1c2e38987d1065a 0x1f441b1836106cd 0x1c4c208870b0816) (w 0x62c27786fc86c3 0x1a7c35c84a3094e 0xff41a7869d0dba 0x10341cb86a10706)))) (q (q (q (w 0x7c354866706da 0x1f4420586af06f2 0xe44385834505ae 0x1db4389841106c2) (w 0x11240a285e8894f 0xc241b684591046 0x1b743cd84a68bd3 0x1abc00f85e90d3a)) (q (w 0xbb4205839709f2 0x189c333803b0d52 0x1c2c1a282d706f2 0x1c4c3b684110722) (w 0x239432d87d106c2 0xd841a282d705da 0x10441c8870b0816 0xd863b687d10e26))) (q (q (w 0xfa41f2830111e9 0x129e02a83608823 0x1ec22f4c7bb0e65 0x1f6a36ec36101ba) (w 0x23d237ec4f904a2 0xa6437e470b8722 0x44408b80810c96 0x26c31d809f0ce2)) (q (w 0x1f5c25386dd022a 0x15c4364470d86c2 0x94411a86c98aba 0x13e4386812d0c4e) (w 0x19c408881170102 0x45404d863b013e 0xd843eb84a70dba 0x12e427384128e1b)))))))) (q (q (q (q (q (q (q (w 0x7d40fe86a1072e 0x1ec404f86710e1a 0x1f5c25386dd022a 0x7d437e470d86c2) (w 0xa3c14882930e27 0x1c3433d87770e9b 0x26c08b86710c76 0x4540888081013e)) (q (w 0xd840dd87d70dba 0xd241c0470d894e 0xcb43a487f30d5e 0xd3c0dd812f0eee) (w 0x1ddc148474981be 0x45c0dd86fd03ea 0x4543a4863b0102 0x129c386867b01be))) (q (q (w 0x8f414846fd86c2 0x19c43bb81d30e93 0x6ec06f81150dfa 0x1bf61b0867b094e) (w 0x1ddc31d87130521 0x41404f809b0ce2 0x45c1b081bb0102 0x1db606d81148e27)) (q (w 0x129c37e87070e26 0xd8237ec3610cf6 0xa3a389c67b0eda 0x1c4c082876d8eee) (w 0xd8433d84a70376 0x1e3612888108e27 0x1c4a3cdc19d051d 0xb3237ec6fd0526)))) (q (q (q (w 0x36c08847138ea2 0x1bf43ddc67b06c2 0xebc44a46fd894e 0xbfc3e8c417082a) (w 0x3743fd87f30fa7 0x1f6e3868361065a 0x12ec25a8227041d 0x1fce01188e68fbb)) (q (w 0xb640ea86b90b8d 0x8c1b687fb039e 0xd8408a882d004a 0x171e34e84a70e1a) (w 0x4542e380250c01 0x1f6c383814506c2 0x74a2e3c4a70e1a 0x4542e388118046))) (q (q (w 0xda22e3c4a706c2 0x12ec35048958e52 0x157411a81f503fa 0x111412882cd0ae2) (w 0x1fec08b82f307c2 0x75401180270222 0x13e40e881d30fee 0x19c404d863b0102)) (q (w 0x1f6c3838361013e 0x129c38686fd0b8e 0x94436482369163 0x44445581170c4e) (w 0x18ec04084f9019e 0xd8404f86710136 0x1c342e387db0e0e 0x1b264588145094e))))) (q (q (q (q (w 0x9443a8c7510591 0x45c455c4f90532 0x19c404d863b0102 0x1c1c1b085c7013e) (w 0x1b2432588b1028a 0x239a364c6fd0fb6 0x9401187fb05e6 0x171c04f86c90222)) (q (w 0x129c38687db0e0e 0x37408844a786c2 0x1b263d883610b8f 0xfa41f2830105ed) (w 0x1c361cb84ba8dfb 0xe5c25a82270975 0x1f6e0d487b4844f 0xe5c113820f0975))) (q (q (w 0x1fee0ce888a844f 0x9123c6c4f90f19 0x94c3a848b182be 0x944389475189f2) (w 0x1b0602b86c08e27 0x1c1c3d882f306c2 0x11840bb816091f3 0x1824220445988b2)) (q (w 0x1403881fd0c13 0x8dc11984550316 0x157435981c3038e 0x13e416685710d8e) (w 0x48c4554455829e 0x19c4067814f0c96 0x20404d809f0c76 0x1fac08981110f76)))) (q (q (q (w 0x129c333870706c2 0xd823ddc8f90d3a 0x3741b047438e86 0x1d0c08847eb8f76) (w 0x192a3a1c7eb06c2 0x1f0c3c647eb884a 0x1fbc0ee81270d42 0x124010801f0c4e)) (q (w 0x27c04d86710c76 0x1b2436e810f0102 0x1eec1b087430fae 0x1182364c4a70cce) (w 0x1f4c1b3474385e6 0xbcc22c47bb86d6 0x1f4e1c184ac8f87 0x4fc0b982130481))) (q (q (w 0x2342455c54702c6 0xa142b4857103be 0x13d427c87ff03ea 0x33c32580bf022e) (w 0x19ec333818b0896 0x129c364810501b6 0x77c33348d186c2 0x134a47dc4a711f3)) (q (w 0x12dc25e82530d72 0xa140fa87bf0d42 0x15342a7856b0bfe 0x2344338814f0386) (w 0x13e423a818b088a 0x19ec33380bf09ea 0x23ec1b084a701b6 0x123c37642858896)))))) (q (q (q (q (q (w 0xb64246848b0872 0x1a7c416836b06da 0xa160128023050a 0x5260a881490f69) (w 0x9430082850d39 0xa160f0862082a3 0x1c4a2a6c1fd0955 0xd141c0454f83be)) (q (w 0x54438d86708ad7 0x17ac25546ed86c2 0x1c4e3af81c28957 0x20408b84f90a9d) (w 0x199c376814f0d92 0xd8404d84a70c76 0x1bb60fe82328a9f 0x5441b0854f0229))) (q (q (w 0x1efe08b874c8a9f 0x15e4431c1df10c5 0x19ec0c584830bb2 0x45c27a84f90f7e) (w 0xcfc460863b0626 0x9c364808106d2 0x1164197869f0872 0xbcc1b081510e36)) (q (w 0x153c34e8601094e 0x230625386668f7f 0x23043df87291055 0xbcc30083690ce2) (w 0x54438d854f0d3a 0x2254415415186c2 0x1baa2a7c2f30c02 0x70a394c3ad07b6)))) (q (q (q (w 0x1574119454b8a96 0x7dc3da47bf8ae2 0xd8436e81149057 0x1edc3e746dd82a2) (w 0x1a9a3dbc4f904a6 0x135416b83eb05e2 0x7d425c84bd0776 0x20427c8253046a)) (q (w 0x205c209809f0ce2 0x1b7408281510f62 0x159c2ff86c906c2 0x111424185d90baa) (w 0x27c27a82270872 0x199c0c582690626 0x105c198869f094e 0xd8436e86c9020a))) (q (q (w 0x1ec22eac1510f62 0xbc422c45d991ea 0x120c21d869d0bb2 0x94c11a85630bae) (w 0x1754350844903fa 0x199c27a84f90316 0x27c3388081094e 0x105c198869f0626)) (q (w 0xd8436e86c9020a 0x19ea2eac1510f62 0x105c01385d50e9a 0x41404087b1022e) (w 0x18ec04f86710d92 0x5441b086dd0136 0x13e40a785ee8bab 0x116434e45d989ea))))) (q (q (q (q (w 0x176634f84490bb2 0x844112828f0346 0x204253866703ea 0x27c33886c9020a) (w 0x1b741f0838306c2 0x1ec42ea83970d42 0x13bc20a45ef82a2 0xa44146874d804e)) (q (w 0xd8436481050bde 0x17be0a887b10dba 0x199c20a83310bb1 0x1b240828081094e) (w 0x19ec0fe83e10706 0x17541cb86a10bde 0x1b7404f86710f62 0x1a72082c15106c2))) (q (q (w 0x116424385d98f32 0x17ac256843909d6 0x13e412982350abe 0xe0c04084a709ea) (w 0x17bc33d81fd07c2 0x27c33883970d42 0x41420583610dba 0x4160a887b10baa)) (q (w 0x1edc22983eb10ed 0x8cc2b186e108ca 0x1a740a784f904a6 0x22ac33881fd0cce) (w 0x1bf41cb86a1094e 0x41436483610212 0x1052084c67b0f62 0x41c010801f119a)))) (q (q (q (w 0x1ec408286c906c2 0xbc41f341098212 0xbc4435813882a3 0x4243b18421084a) (w 0x1b2408384150092 0x41401087b106c2 0x4161b0810500ae 0x34c083c4250829)) (q (w 0x108619687ba8213 0x16f41cd83af0829 0x1740728138894f 0x14642908045019a) (w 0xe28080030132 0x45c27c82610599 0x23a2022c8fb0d92 0x123c27984bd07e2))) (q (q (w 0x15cc2e885ff0902 0x1a7c0c580450ae2 0x42431d83130656 0xa64325812b084a) (w 0x1f5c364836109ea 0x41434888c10e0e 0xe0c1ea40458526 0x1a8422f82d90972)) (q (w 0x7f434e84bd08c6 0x132426b814503ea 0xfc43a8878d0c26 0x1a4446084f9010e) (w 0x17fc2b8859f020a 0x45c47d87330ae6 0x3363648253008a 0x3740c588990905))))))) (q (q (q (q (q (q (w 0x110c177869f0ec6 0x13d422d845f0872 0x1c1c3eb88c106c2 0x23441543d5820a) (w 0x8dc11981870072 0xe627c81c30f52 0x62c34f87cb0fcd 0x120646081050e0e)) (q (w 0x12040e280350841 0x51422f82ef01ba 0x1a74231846f0072 0x1f5c27c861309ae) (w 0x41434888c10e0e 0x17fc2b8855d0d8e 0x45c47d87330ae6 0x4bc3138253008a))) (q (q (w 0x1b241b080cd0c76 0x130c19d85848073 0x118c465849f0946 0x7f40fb86a107aa) (w 0xb1411a869d028a 0xfbc1e383c908aa 0x13e4129803907da 0x157408286911182)) (q (w 0x15cc2ff85710ba2 0x19c439985750f46 0x114364811711f6 0x1d400181148073) (w 0xa0c01a8007017e 0x13e40e2827f0386 0xff43a280f709ea 0xe446081050e0e)))) (q (q (q (w 0x15c42b486c706c2 0x1b2408b88fb0e66 0x1d1c1b34003808a 0x122c24784a106da) (w 0x6140c5869f0f96 0x1ccc2ba87a30006 0x4143eb86c9022e 0xe02288fb1182)) (q (w 0x1d1a01cc3af0735 0x37c2104045820a 0xc33d80450fae 0xe082870706c2) (w 0x23d2022c14f0d39 0xbe2066c2d7072a 0xd0c24641058602 0xdcc25142c58912))) (q (q (w 0xaec15b865085df 0xd8602187a08687 0xf4a022c0450ce1 0x20c3cb43c78126) (w 0xf563f2853c8793 0x63422ac5090a91 0x117e00e81ce831b 0xa3a1a1c3430c9d)) (q (w 0x117c147448181b6 0x10341d7839c89eb 0xbd618182f489f3 0xa2a28cc44308b5) (w 0x5cc0e645218452 0x5cc133454982f2 0x15d61d783988abf 0x65c2c2c4990911))))) (q (q (q (q (w 0x64c2f2828e8ba3 0x148611185208bab 0x17be0bc81730395 0xd5a327c0db0cf5) (w 0x7c08a46c98632 0x66414746dd813e 0x44400f828e8e0f 0x10ec339474581b6)) (q (w 0x2ec1dc80b48e8f 0x1d4605083e48773 0x10523c6c7bf058d 0xdfa3ccc33101ae) (w 0x127a1bec37d05a2 0x1ea60ef837f88ca 0x23223d8c2a711c5 0xc6420347b789c6))) (q (q (w 0x1f5e0c5847e8f97 0xc3618683010d9d 0x11623f2c735038d 0xcac1b347e78376) (w 0x10ec37184fa9057 0xc2423946e389b2 0x21de1f8863a90d7 0x7c0e648958d22)) (q (w 0x84e109823e9183 0x742460c8c103a1 0x1c6a464c17d02ee 0x1c5c32d48cd81b6) (w 0x2346021866a8e2f 0xf1a42ec43110b9 0x10b445f43c7886a 0x16ae21785aa917f)))) (q (q (q (w 0x1c221dfc3f5077d 0xab446d44318862 0x10d621a846a8e13 0x2052235c4e10fad) (w 0x10bc30a47d789ee 0x205615788628c2b 0x1ee240fc4df103d 0xac430947b98562)) (q (w 0x9de26e82768c27 0x10c21dfc427077d 0xae421a42b5856a 0x10d6217881e8863) (w 0x207e27082990c15 0x11e281851b008d 0x1eea281c43b08a1 0xb84229451b8656))) (q (q (w 0x218e17b83e688a7 0x117a46dc0270de5 0xc0c23948e38046 0x1d8c2f948e988b6) (w 0x12cc22340cd819a 0x23d604c810e8be7 0x23ee31383730d0d 0x1bca17ac2f508c1)) (q (w 0x12cc20b4461865e 0x22fc34848fd8892 0xc6424148ff8d2a 0x240e0cf84f49203) (w 0x50a482c09d0481 0x941474907840e 0x242e23284d29213 0x1052486c3970969)))))) (q (q (q (q (q (w 0xc043f8490f81b2 0x1792488c3e507d2 0x244e1458291003a 0x23a244fc2a1113d) (w 0x57c11f491582fa 0xfc404384fe922f 0x7f411a425784ae 0x14842a4814289ff)) (q (w 0x1526150828c8a43 0xd72116c22d1069 0x1fba48cc8670b2a 0x19aa48dc023004e) (w 0x192248ec689029e 0xc6434a491f8182 0x32c48f49218d0e 0x137426c867e923f))) (q (q (w 0x24c04186369247 0x172e0a785ca8c6f 0x2496334818b0ce9 0x1902376c2ad0dd9) (w 0x1912493c0c50196 0x21433649298186 0x18f231bc6370c62 0x19b60a7863d8106)) (q (w 0xd6208ec11d0c4d 0x14f239ac1c50e6a 0xe5c20847138e26 0xbfc18386a68823) (w 0x24b604982369257 0x103a421c2ad1085 0x246c198848b09d6 0x1a5426e86a1072e)))) (q (q (q (w 0x24be270869f09c6 0x105c27580230915 0x138c34a8331081e 0x1052498c4e10d3e) (w 0x7c00e848b09d6 0x43c32d49338662 0xf6408b811b0102 0x17342bc85a30e66)) (q (w 0x199c22781df0b9e 0x192c0d084390532 0x1034212848b090e 0xe0c35c800309d6) (w 0x1a1c17083311262 0x138c34a893308c2 0x1a4422584e10d3e 0x7543f14487925e))) (q (q (w 0x15e42f087330f52 0xa6422785cf0d66 0x192c21c848f0236 0x35c246848b0cb6) (w 0x121c20a802301ba 0x24cc230868705c2 0x1ae449786910662 0x138c27086950d3e)) (q (w 0x17cc148444f8896 0x16f407081a3091a 0x77c2b08232890f 0x7d40c28777029e) (w 0x12dc14786710a5a 0x1a8427384ef106a 0x121c34f844509b2 0x13dc22580e1082a))))) (q (q (q (q (w 0x1ea2243c44f0cf6 0x199a2b0c1df0bc6 0x46c2b085cd8fbe 0x192c29681430cb6) (w 0x1bfc10580db003a 0x1264145828f1122 0x68c245848f09da 0x137c26d869f0d42)) (q (w 0x19ec27b84870d2a 0x5c40a14487889e 0x15860e781d30baa 0x178e148828f044a) (w 0x19c4296814f0f19 0x218434f45f389ee 0x1e36350844709b2 0x1e3410681df0be5))) (q (q (w 0x7d42f1866709da 0x9c14782910526 0x112c24380250042 0x1b0a227c44f0cf6) (w 0x134c38e8451097a 0x121e2ff87370b92 0xb2a0cdc19b0b09 0x10c343458583be)) (q (w 0x77401d87968bc7 0x15361c5854c8be7 0x196a361c2b30cb5 0xc64351478d8576) (w 0x24be1ad835905c2 0x19c032817b03e1 0x7c612985de82f7 0x20522efc20d0971)))) (q (q (q (w 0xd6a3ecc2510fb2 0x1064078481585c2 0x24d600185169263 0x22dc2fc49378ae2) (w 0x24ee198848c9273 0x245249ec15f1181 0x1cb649e872d02be 0x70c0e2800702ad)) (q (w 0x24fe0058154922b 0x116e22d88c911d1 0x93612a824d0a19 0x2062489c19d1225) (w 0x20aa36cc8350db2 0xc0c16b482b806a 0x14142a089149283 0x1dbe0d1876e922b))) (q (q (w 0x22e24a1c03506d1 0x6840e74945809a 0x11fa4a4c7c9128f 0x1640e7447f8bae) (w 0x253606788009297 0xbba461c8c30a79 0xec41cc42ef83d6 0x23c27e494f8976)) (q (w 0x254e2a0850492a3 0x183a4aac5c50879 0xc29e49578006 0xab426e87c092b3) (w 0x256e00188428f83 0xd9a4aec9370591 0x8ca2b5c6af0ad6 0x13f212ac255028e))))))))) (q (q (q (q (q (q (q (q (w 0x257e28280c7818e 0xf524a8c08912a1 0x11aa1eac2ad0316 0x13144a049618926) (w 0x18dc32b49418886 0x258e22182f48caf 0x12343e480230f75 0x259e21d84ac92cb)) (q (w 0x90a42bc18110ad 0x110c4394243828a 0x250624b894090e7 0x134c26b83a90985) (w 0x25ae189836492d3 0xab438a80350225 0x8a411f496d8ebe 0xab444d4225844a))) (q (q (w 0x138c18c87e09137 0x25be12986428fc3 0x223a2adc55b0409 0x1c040e4488f833a) (w 0x74433347018202 0xd40a281bf12e3 0x1d42ad497383aa 0x156e0f382cc80eb)) (q (w 0x20e604988390add 0x14124bac03b0e5d 0x7744ba49778496 0x25e601d861a92eb) (w 0x64c4bdc1ed039d 0x234646886508327 0x18c612982610c61 0xf0431b80870c5d)))) (q (q (q (w 0x25fe021810092fb 0x26060f7815903a1 0x1a924c1c1df0c15 0xc724c2c4db09be) (w 0x53c3ae4987866a 0x262610c80748ebb 0x1a2a4c5c4df0d3d 0x187a4c6c68509be)) (q (w 0xac4333498f84a6 0x53c3f288149323 0x84e0ae82128fcb 0xb340a282490489) (w 0x136434d4993838e 0x3c234cc9850d32 0x241c2a440318062 0xa8c38345498286))) (q (q (w 0xc615580308e0f 0x228a483c0250699 0x147404b48a384ca 0x14762a881c8812f) (w 0x1d22a8c1df03e1 0xac0324985842e 0x241e48380f0932b 0x21224cbc1fd1085)) (q (w 0x114a4ccc1f50102 0x94c3354453829e 0x1e2615887889337 0x21620b1c17502c5) (w 0x6c40a148598316 0x26760a785028363 0x248c34084e10d49 0x100620084ac8d4b))))) (q (q (q (q (w 0x267e32f84e10ca5 0x19d24d0c4df0d2d 0x265a4d1c66909c2 0x1374330499789ba) (w 0x46608c864a8cc3 0x1a0626d84e30d01 0x1a0433c84dd0d35 0x1a6e26f87ca8d03)) (q (w 0xa23e5c03b0c41 0x32c31049a58682 0x40407e803b0c4a 0x26a619788ae934f) (w 0x21ac44b832d0e75 0xbcc45685f70dca 0x84e09f82128dcb 0x1232435c2f307cd))) (q (q (w 0x145c3d649ab8346 0xfa418083fa8f5b 0x11943d6430187ca 0x1cac414864887f7) (w 0x1c8e39181c48e57 0x43a3b2c0cf0ec9 0x1242e349ad819e 0x12404f8112935f)) (q (w 0x26ce06e84109363 0x27c087801d0225 0x26de02b8114936b 0x1c1a4bec22f12f9) (w 0xab4140470781aa 0xa0e15682828503 0x9fa13ec2ad04f9 0xab438a427f855a)))) (q (q (q (w 0x10ce21988148e2b 0x2532364c42f0d91 0x81c1164815825a 0x8b626d854c840f) (w 0x20e21eac4e107a9 0xadc3ae454d8572 0x20e609089748ebb 0x15422f9c1210be5)) (q (w 0x137c42c4551856e 0x2116156884490b3 0x1f622e5c2b70b95 0x10b449747d9856e) (w 0x7c615781f0885b 0x230a1b0c43706c1 0xab440f4437855a 0x230e2178918903f))) (q (q (w 0x24b248cc4430969 0xab427f492d8572 0x1ab615886ac89ff 0x217a12ac2b704a9) (w 0x10bc34d485f8572 0x1a6e1568858885f 0x1f921b0c2bb06c1 0x138431947e5856e)) (q (w 0x78431548598c7e 0xb8434b492f8316 0x1dee0ac877a929b 0x196a4bac15f11d1) (w 0x118208cc6270232 0x163417449b980b2 0x1d0c0bb86e485d3 0x1d7c38a4177915a)))))) (q (q (q (q (q (w 0x21e643c82d68dcb 0x80c2a1800102ad 0xdfc34b42038a6a 0x198633086528d2f) (w 0x26ee33d84dd0d41 0x26f633d84e10d3d 0x251a4dfc0c5085d 0x98430949c18096)) (q (w 0x270e0ef81c28c27 0x1ff610687fd1009 0x1182419c04f1065 0x13c420a49c5809a) (w 0xa942a449c7929e 0x17bc44e49c9851e 0xa9400e814302b2 0x67437f82910542))) (q (q (w 0x6642a449cb841a 0x1cf416b45499392 0xa9c3a2473d85da 0x152e2a582ca9393) (w 0xc0249cc93912d1 0x68449d49cd8152 0x273e21284129277 0x15224e8c01100c9)) (q (w 0x75422f49d382b2 0x275609588f488bf 0xe7416983ad10c5 0x1afe01386be90c7) (w 0x1bf24b3c38b12cd 0x97c2ad486390c6 0x229c01384a68ab7 0xa0e14c828293af)))) (q (q (q (w 0x2766012801d0de5 0x1b764eb86dd114d 0xa424ebc0dd136d 0x38425349db833a) (w 0x1ab40ef8740894f 0x83406d87728e83 0x215c1094773919a 0x215e19684a68427)) (q (w 0x20ca32bc97d0cad 0x29408a48cd8136 0x21f606e887c92fb 0x4424eec19d11cd) (w 0x8ac03f49df8f92 0x191203fc0b70176 0x10124f0c6330246 0x196a4f1c0030196))) (q (q (w 0x189a08ec63b023a 0x46c32449e5825a 0x47c31649e78cb2 0x18ec09386268c5b) (w 0xc0a7851c824f 0x18b608d862c8a3b 0x27a61f2809f0fb9 0x188e32a81210c45)) (q (w 0x27ae20c84350d3d 0x12408649ed8d2a 0x26fe4df864a93df 0xab4307878b0d3e) (w 0x1a1c13487050006 0x31432549f18d2a 0x27c620c89f093e7 0x109c43c838313d5))))) (q (q (q (q (w 0x1a5415686870852 0x27b434349eb93e2 0x11144f48383055a 0x196a4f4c26913d6) (w 0x196a4f5c64b0236 0x1e2c34f892110ba 0x9a438282ad0c1e 0x27a420c89ed8006)) (q (w 0x1d4c07e49e98d2a 0x13ac44347538006 0x1b4129861693e3 0x3a43db82c9043a) (w 0x148c3c58579034e 0x14f442184370c16 0x192c06282990c1e 0x138c15684a50832))) (q (q (w 0x1ae449c406d8006 0xab416482cd052a 0x18ec09589ac81d3 0x3a42968261013e) (w 0x14f428b85790bfa 0x27a415684a513e2 0x21444f140e98006 0x183c3d2878b0102)) (q (w 0x1b4074865b0196 0xc27182ad0832 0xd2c437842a80db 0x1a52074c8870886) (w 0xb4445a406d80da 0xb4612d8504843b 0x1eda1a5c4e313c5 0x138c156864b0c0a)))) (q (q (q (w 0x213c1c185238006 0x27a4074821d0832 0xb6442d87dc8f6f 0x18ec1f283e3013a) (w 0x196c1a5811f0706 0x1ae41778627102a 0x18442f085af0b92 0x27c434e85170dea)) (q (w 0xab420c87b70d0e 0x138c03689e904d2 0xb1a036c6950006 0x26fc343434b83be) (w 0x1064307878b0d3e 0x145e00184e3055a 0xe0c35e88371085 0x148c34e80c50532))) (q (q (w 0xc27182ad0c96 0xfac20c851701d2 0x19c228bc69500da 0x20404f81f51092) (w 0xe0c25e89110972 0x10644f684350dbe 0x1a7c34384e3055a 0x148e31d82610006)) (q (w 0x148c18683fb0d39 0x2194368863b04c2 0x10a403683eb055a 0x1a5400184e30a2e) (w 0x145e31882cc80db 0x18b431781230c81 0x161615885848a47 0x18b6314814f0c3d))))))) (q (q (q (q (q (q (w 0x1af637f80231149 0xf22306c0d10c19 0x196c31d81df0086 0x47c00186710a5a) (w 0x13d21e4c65b0c76 0x13d616481d50526 0x1ede001825303e2 0x213a243c253090d)) (q (w 0x19ea1dac3af076a 0x204446406d80da 0x14f448884bb0ace 0x106421a84df0706) (w 0x137c2a844bb8006 0x210e34f8003106f 0x10e43db81851201 0x13ec25a85790bae))) (q (q (w 0x10d426f83830a7a 0x199c273869f0006 0x43a29ec4191086 0x10bc05f88831332) (w 0x137c1c1860f0f16 0x183e0018419086a 0x94c29e81170d3e 0x14f603686870d2a)) (q (w 0x196c2d584df0c09 0x1a54001864b0d3e 0x19c420c853d0d0e 0x121c2b9453d8f06) (w 0x1194335891d0d5a 0xb322d5c99b0d12 0x68c24544f589ea 0x8741da842b0682)))) (q (q (q (w 0x1b429e84eb01d2 0x1a5441b869e81d3 0x12ec34f421d8006 0x223c33243418d2a) (w 0x94c1a043b58b56 0xfdc1e4442b888a 0x10d4307838310f2 0x94c20c86950d3e)) (q (w 0x199c343811700da 0x223c10e86668793 0x19c42758887054e 0xed210ec0e900da) (w 0x10a4153821d0856 0x19d2215c06d01d2 0xed4215866f086a 0x106422284b50706))) (q (q (w 0x139c074806d054e 0x1b41538891043a 0x223c1e4421d81d2 0x109c214888710ca) (w 0x1b4153867109d6 0xd0210ec0e9043a 0x22441298687088a 0xa9c2148671043a)) (q (w 0x1b4a10ec0e900da 0x3a4153821d111e 0x137c31c40e980da 0x233c337421d8c7e) (w 0xed600186628683 0x1b410684ef0ee1 0x1ad42c2406d81d2 0x3f600180fc81d3))))) (q (q (q (q (w 0xf3a080c0030201 0xc07f43c98006 0x40e001810281ff 0x10121e7c003080d) (w 0xc20144058006 0xf5e00183d68807 0xf4a1ecc00307b1 0xc20443d38006)) (q (w 0xf4600183d0880f 0xd6a1acc00306b1 0xc1ab435b8006 0xd76001835c86af) (w 0x1e82204c0030e5d 0xc3cf44298006 0x10d600187968857 0x212225dc003104d))) (q (q (w 0xc42544e78006 0x16ae00186de8a7b 0x1bd2302c0030c21 0xc27d460f8006) (w 0x1846001884489f7 0x219a31fc0030f49 0xc43a46638006 0x1b4e001889a8ccb)) (q (w 0x1b8a36fc00311e5 0xc45046e38006 0x1cbe001881e8deb 0x7c239ac0030e69) (w 0xc1ea41f18006 0x182e001860a87ab 0x1d72389c0030e25 0xc3f2475d8006)))) (q (q (q (w 0x10de00184368f2f 0x17ca3cfc0031071 0xc2a845f38006 0x1e8600189828aa3) (w 0x1c8a3d2c003132d 0xc1fd47238006 0x1c06001870087f7 0x269a395c0030e55)) (q (w 0xc3d647b78006 0x1bbe00186ee8f5b 0x14ba3abc0030ead 0xc4bf452f8006) (w 0x1f962d7860e8007 0x194240fc5a307ad 0xf6232bc6370cae 0x10b434948278eaa))) (q (q (w 0x20a4494442d8632 0xac076469381fa 0x75449e8666906f 0x3fa41cc2cb0b0a) (w 0x1341b448438d6a 0x212606080fe908b 0x1f6a425c16d0385 0x714037800b02da)) (q (w 0x1d7c08080ff038e 0x1252005c21b0dee 0x212c48a416d8316 0xb3400582ca892b) (w 0x1d7c4c9400b8af2 0xa5416347db8af2 0x61c284813b0496 0x71c0e28147029a)))))) (q (q (q (q (q (w 0xabe15785790ebe 0x212e07686ab0179 0x40c427c6f712b1 0x216e06d88d490a3) (w 0x1e82433c3470915 0x125c1a647a18562 0x21e60c5861090eb 0x3dc3c681e10d61)) (q (w 0x1e363c584068d63 0xe022b0c19d0ac1 0xe2c1da438180c2 0x98c120488789b6) (w 0x22361c5840684c7 0x236a293c527080d 0xf4a44dc1a500b2 0x9c25347558eaa))) (q (q (w 0x228601e8734894f 0x224a0d2c4a70349 0x36c2a444a7926a 0x10161c584049127) (w 0x192a45ac38b07b1 0x19e2467c67b0b82 0x13ea349c72b0d26 0x7ac250472b8f46)) (q (w 0x129c3d1871891ab 0x65c4bd471989f6 0x236e2d183d8832f 0x165408183cd06b9) (w 0x10b6216835891e7 0x40a255c4ab12ad 0xd541ec49118086 0x13ea494c4070206)))) (q (q (q (w 0x1ad407e47f98ff2 0x15de2bb80fe8d6b 0x235a49cc5d709f5 0x235e0ef86ad0086) (w 0xd9c1b4831f11dd 0x67c27a431f8de2 0x25ee3d38364927b 0x1fe24bfc5950c1d)) (q (w 0x101a3fcc4df0632 0x133411649838632 0x159c04983c709fe 0x16b42f685a10b62) (w 0x10c44cf422d8716 0x154c39f851309f6 0x7244978284899b 0x2ec08e41c9838e))) (q (q (w 0xa440e484cd022e 0x208c0a2816102e6 0x199c34880a70616 0xd0c3f787d111fa) (w 0x19c422c86ab11a6 0x7c02b804d003a 0x4761b5803506c6 0x161a0e4c7cf0ce5)) (q (w 0x183a142c37106de 0xd0e170830b903e 0xb240f181e705a1 0x16641e441e38596) (w 0x17bc00e829083cf 0x1ad416442d1833a 0x154e3618956899b 0x129a2d6c9390905))))) (q (q (q (q (w 0x21344ac45b18d86 0x1ad60fe86108bdf 0xf5c1ec83a3071d 0xe8e14a813a871f) (w 0x93c14b895f01fd 0x182c37b808f0496 0x1f3e4ac8429094e 0x254414082950a09)) (q (w 0x31c4bb428181f6 0x1ecc140863f09ce 0x104063c9590a2a 0xb343e78297049e) (w 0xa0649a85710596 0x1c8e39182750f71 0x9cc13d88430e65 0x196a399c0430e46))) (q (q (w 0x77c39947cf8572 0x207e19589648e67 0x1c8c07f827301d1 0x1cca074c1df055a) (w 0x10944874273855a 0x1a64421c0270e67 0x3541538891051e 0x1a9421287988d33)) (q (w 0x1aba340c6990d02 0x5c437c46998656 0x1a52352c19f039e 0x2246350884d89b6) (w 0x2d405c830f0fe1 0x2e600e828e816b 0x17ea187c0870fb1 0x68c24045fb854e)))) (q (q (q (w 0x1fc601d842a8903 0x1a0a47bc8f70c09 0x1a34345868912ce 0x196a345c8910d0a) (w 0x22d208fc63b023e 0xcfc433468d85c2 0x22d602b86ba90cf 0x20da487c2b10c1d)) (q (w 0x45c4f5871701aa 0x45c0318716925f 0x180419784489273 0x38429f47438e86) (w 0xad642782b48a7f 0x1a52297c2ad0a5d 0x15e4356496589c6 0x5cc3d7814292ef))) (q (q (w 0x3dc3e788508f5f 0x26e40d0878e8f9f 0x22d2428c05b013e 0x1e0c06d819d0e92) (w 0xab433d89910cb6 0x22d6156867a8e93 0x264432d87490efe 0x8c3c789d88e93)) (q (w 0x238c030882c8eff 0xab435d86769327 0x196c4c881bb0ef2 0x19dc06d89d30e92) (w 0x196c4c887830e92 0x3dc3614677855a 0xcfc1b446778cee 0x1684302474986d6)))))))) (q (q (q (q (q (q (q (w 0x1aa4215865a8ef3 0x1e0e05f80ec8857 0x265e35f882d0521 0x83425b84e90ee1) (w 0x5cc45486bc9333 0x57444f86bc9153 0xb2c22f8666934f 0x3f429285710b0a)) (q (w 0x36c32386550236 0x19dc14880bf01aa 0x188a22fc081041a 0x45c00f87ab0222) (w 0x20f40ef854b0c47 0xa1c0ce866702c6 0x19dc149845f030a 0x8344548241028a))) (q (q (w 0x58e1068771134e 0x1a12323c3f10991 0x28c07e891b11b2 0x195604086770caa) (w 0x27c34183f107ad 0x55c16c85450caa 0x112c38885250b3e 0x11142b887b9000e)) (q (w 0x26642c281df0a96 0xb440d186230cce 0x9940bc817f0c6a 0xa1c0d9814302d2) (w 0xa4c114845f030a 0x201444e80810ee2 0x834117867702c6 0x16942bc883882af)))) (q (q (q (w 0x13a42ef838307a2 0x1804348829310ee 0x1af40408999088a 0x5a6132814282c7) (w 0x18040b188470145 0xb640b48999088a 0x68c00f802706d6 0x89444e82870366)) (q (w 0x5a40b142d18d7a 0x1284247848b054a 0xb64012822503be 0x199c35e89770bce) (w 0x834148801d03a6 0xdac4f5889d0492 0x35406d8025003a 0x265c1b682d10522))) (q (q (w 0x238c47c4163841a 0x5a62b882cb03aa 0x196a168c8e30ccd 0x27ac0b4852501fa) (w 0x35405f86bd0526 0x20620b4c08101b6 0xdac379844507c2 0x115c103814287e3)) (q (w 0x9c1b583f102ba 0x201c41d81b3003e 0x58e35e816302d2 0x5a640381b30f5d) (w 0x81e10684e9096d 0x115c0a189130eb5 0x9400e836b040e 0x9040b9822902d2))))) (q (q (q (q (w 0x83435e8163048e 0x22920abc67702ae 0x834120824702d2 0x5a636286ac82c7) (w 0x5ce27b87bf0d59 0x1a84103c4d90d3d 0xfc6169870a848f 0x13dc08d80430e01)) (q (w 0x1af4143854888bf 0x91c44e815d048e 0x1af438d89c689b3 0x117c0ab44e9896e) (w 0x13c420a86490cb2 0x111425b84e9054e 0x7c013866709b2 0x137c0c28287033a))) (q (q (w 0x1af404081450d3e 0x117e123889d0482 0x253c031809d0265 0x5743cf84450c4a) (w 0x50c333817102ea 0x196415082a51396 0x1ce4070801d002e 0xa4c22f880701b6)) (q (w 0x227412080810d7a 0x1a7c26f8269048e 0x19644f384cc8483 0x1ce4070829309ee) (w 0x201c05f826901b6 0x1a7c26f82470dfe 0x117e04082410492 0x1eac31244cd833a)))) (q (q (q (w 0x50c2f9817902fe 0x199c051891b0cb2 0x1a7c26f8133099a 0x90411480810492) (w 0x1af4153845f0366 0x271c25b4133848e 0x874091864682ff 0x13c43de86490d1e)) (q (w 0x91c27b84bd095e 0x1a42266c2a70526 0xb242b8859f07a6 0xe0c0888117112a) (w 0x9c0bf84cd0bbe 0x13dc099809f003e 0x204124869f09be 0x50c13282870526))) (q (q (w 0x117c35e82290366 0x58a099c241048e 0x1a54123813301c2 0x4ce4de869f09be) (w 0x111417887631049 0x5fe38683970d4e 0x27aa0d9c42513d5 0x13843264229939e)) (q (w 0xa9c44242418c8a 0xa4400f811084cb 0x45c13289eb01be 0x262c34a4287937a) (w 0xa143c28707a7 0xadc37d40038576 0x1336156884888bf 0x170226cc4df1201)))))) (q (q (q (q (q (w 0xac44e144e9855a 0xaee15d87b68a8b 0x1d0215cc2b90ea5 0x743bf45c18562) (w 0x17ce26f89668bbf 0x1b722a5c2b10a95 0x36c2b0462381b6 0xab615687228ac3)) (q (w 0x2a0b6c1ab02d9 0xac43ed400b8566 0x147615b851c8c8f 0x235a2b0c0550ac1) (w 0x1c4c442b38566 0x1956496885f09aa 0x37c148874d0e95 0x1da4333465987a6))) (q (q (w 0x1a0e16686ad03aa 0x43608480210219 0x276a32cc6591379 0x4cc296468581c2) (w 0x1b1612986508d4f 0x1b7602181df0869 0x1a1433346fb8126 0x196c33886fb0d0b)) (q (w 0x26f414381330d4e 0x195421846fb8cb2 0x113622682ea8cab 0x1de226807707b1) (w 0x1bec343853f1379 0x1c0609986708a7f 0x169437b85670ca9 0x12e41c183c70fae)))) (q (q (q (w 0x91c25284d5097a 0x24c4de8269050e 0x261232ac70104a6 0x15bc42f83d70012) (w 0x159c2cf82c90862 0x180c2fe85790dee 0x91c25284f70caa 0x24c4de8269050e)) (q (w 0x1d22cfc70104a6 0x24b442f829b000e 0x159c16484310ade 0x220a32ac5790dee) (w 0xd405f86af0816 0xa1c12384310ade 0x14fc3b18701137a 0x81400080768817))) (q (q (w 0x162c2fc855712d2 0xa7409d850d0a0a 0xb24166816b042e 0x1cdc2b8892d10be) (w 0x94c04985290a4a 0x19542d286030816 0x13dc2cf83ef0c96 0x9a41438247094a)) (q (w 0x14fc21286fb137a 0x1bec343870104a6 0x24b203bc6590cb6 0x1dc1e9440b92e6) (w 0x12e41cb83d280ef 0x17f429fc4d5097a 0x162e12380770d22 0x111438687710e09))))) (q (q (q (q (w 0x8cc0df81550896 0x13dc29a85070a86 0x91c03b8691094a 0x1a8c38689a08b3f) (w 0x1dc3488247088a 0x23c0f4859e8cb3 0x157407e80ff0112 0xa6c14e858b0a4a)) (q (w 0x13dc16482cd0526 0x17fc29f458b850e 0x1dc348858b0ae6 0x384208453f848e) (w 0x167e07e858b8102 0x1c1426483971179 0xa1c27b82690532 0x1bee12380770d22))) (q (q (w 0x135430186f70b3d 0xd041cb84b9097a 0x13dc37d853f0cd2 0x4cc03b8691050e) (w 0x5fc348453f848e 0x5520bfc24700ee 0x141c2a186ad0002 0x5bc14d829d0a6a)) (q (w 0x134c11a82c9059a 0x14942ff87370ae2 0x1c0607e82b90a52 0x1aee1f384570d75) (w 0x244c0a188c911d5 0x10c33386bb10e2 0x20401a854f131a 0xa1c27b80fd01fe)))) (q (q (q (w 0x1a44123817f0e0a 0x20c411946bb80ee 0x5bc28385350d5a 0x1c042698089011e) (w 0xb2414e829b059a 0x1c74044820482df 0x155c29c816b0572 0xea426185f10bea)) (q (w 0xb3414d829d02de 0x17fc39b85710592 0x112c35d85290a4a 0xa1c12384a509ee) (w 0x1c1413481330682 0x5be29f83eb02fe 0x81638282930ee1 0xb242b985ff1215))) (q (q (w 0x196414384f7040a 0x91c22284b7097a 0x5bc29f83eb02fe 0x150c4bb815482df) (w 0x5ac28385350002 0x162c2b38237046a 0x112c252874b0ca2 0x2ac0358506840b)) (q (w 0x8dc11a885902d6 0x267c4d980810136 0x159c16682051346 0xa6c14e85790a3e) (w 0x135426486030526 0x11141f584bd0df6 0xe5c386817f0972 0x1a4414384a509ee))))))) (q (q (q (q (q (q (w 0x5bc123813300ee 0x1922035c3d30d4e 0x17ec0b7c64d09be 0x273c12042058e0a) (w 0x1324149874b01ba 0x5fc25c83eb097a 0xa1c27b8205072e 0x1a9c12380770d22)) (q (w 0x9042128824840b 0x91c03b8691072e 0x9942cf86408483 0x135430186f70482) (w 0x5fc25c83eb097a 0x1a4414384f7072e 0x814353824700ee 0x354146420580d6))) (q (q (w 0x8140b78705054e 0x22cc1b3406b80d6 0x39c164416f8d5e 0x18ec2bc851f0156) (w 0x13dc26a86030c96 0x2041f589cf050e 0x2fc40b86d10822 0x12e425e817f00d6)) (q (w 0x1dc34883d3072e 0x205c3688631048e 0x2fc1e9839702fe 0x4cc03b869100d6) (w 0x2534347406b848e 0x1c12055c42d06b6 0x24c2073c133041a 0x4ce2038403017e)))) (q (q (q (w 0x23da0bfc33f0665 0x91c34e86a10bb2 0x7401087d0840b 0x38c00b80f48483) (w 0x38e1308632802f 0x23b2143c2a7111d 0x260a0bec8eb02fa 0x5c442a429b8196)) (q (w 0x1d610a807482e3 0x182a10ac239046e 0x3c44f5429d8d86 0x7ac38c4333822e) (w 0x10b635c88ca867f 0xad2261c2530cd1 0x144c07f42b589c6 0x135647d83588993))) (q (q (w 0x227227bc1eb0c39 0x5660ac877b02f2 0xee2283c5e30cb5 0x5c07743b9826a) (w 0x147e17083c8802f 0x105a29ac2531015 0x1d8201cc4150072 0x10e422384ad03ea)) (q (w 0x24c32e4539894a 0x494313453f8ce6 0xcc443d41258c96 0x155e4b2867a8a87) (w 0x18ba227c44f0d39 0x24c2e5458b84c2 0x1f3433a459f85c2 0x17c63f2842e8bc7))))) (q (q (q (q (w 0x214a2fdc31906b1 0x2da301c2e10876 0x1912115c0bb0456 0x247c33c80c3124e) (w 0x18ce0fa806a8187 0x10da324c51311e5 0xb8c1c746598316 0x243c324878c85c7)) (q (w 0x1b0c26f83190aa6 0xdcc46a468f8086 0x12860ef84a08d4f 0x1aee39d802106d1) (w 0x3160628299086d 0x1bee123820b00d5 0x19f2380c1230c95 0x19d2385c67f0876))) (q (q (w 0x153432d470d8e8e 0x16c47347198ce2 0x1ce60c5845e8e47 0x222a1aec59506b9) (w 0xf2c11b4741894a 0x11042e2824d0f5a 0x159c27d86e108a2 0xcbc472424d92b2)) (q (w 0xb5a3a3c2f30797 0x101a186c3b7061a 0x128a1dbc38b0196 0x1c0c1ec472b8e56) (w 0x1d361a781568e07 0xcdc0d7858f0635 0x77401d800a866f 0x2de1d680b68b1f)))) (q (q (q (w 0x18ea073c0e71121 0x1ae439543ad8c26 0x6bc250461383be 0x163e2c789588ea7) (w 0x3a205bc3b3016d 0x196c33d82ad04f6 0x2244277887e81d3 0x91c3b7874d048e)) (q (w 0x155c123c74d1122 0xab612389ba84f7 0x744de88d308c1 0x91c37384150046) (w 0x91c4de44ef865a 0x77c08c80e88e9b 0x15c0268035084a 0x1c82074c0590cce))) (q (q (w 0x146c1b38461081a 0x1d3440f844301d2 0xab4196824709de 0xf62156c2470aae) (w 0x3a434c440d8fda 0x9ec12384ef0ec6 0xcac499860081d3 0xe0c20684a0848f)) (q (w 0x123c33382d90faa 0x177c3e3869906da 0xe400e882d0b76 0x3a422382470d22) (w 0xab4040832b103e 0x2772074c74d04f6 0x1afc014424780b2 0x1344168323005a)))))) (q (q (q (q (q (w 0x7540ef87e2805b 0xab60ef84a684f7 0x24220a0c13f0281 0x10363c388d309da) (w 0x60e188818308e5 0x159c166840b0861 0x27ba188c5790dee 0x67446f440b819e)) (q (w 0xb5a277c79b0ac2 0x4b4205451b8e92 0xe4c179851a8817 0x95c31d451b903a) (w 0x17c434342578ce2 0xa9c37f45618d3e 0x17c6384895e8b77 0x7660ec825d094d))) (q (q (w 0x32431f8073080d 0x176a34cc60f0b5e 0x22c49445db8676 0x88c3b0438d871a) (w 0x1c26013836a8447 0x1482390c1850395 0x73448b828b036a 0x32c08141b582be)) (q (w 0x1d26289890e8a43 0x9da3a6c1df0e29 0x10941c184150626 0x126c3894277939e) (w 0x126e27d86e10a06 0x128a3adc97f0d91 0x1c4a3b0c4d30586 0x102a3b7c4370582)))) (q (q (q (w 0x165c1ad440b814a 0x1aa449088a086b7 0x23ec34f86270d0e 0x119412b46a98cce) (w 0x10aa12bc0450d3a 0x11431380930076 0x3043e5477b8ce2 0x10a44bc863f0852)) (q (w 0x148602185208eff 0x183a3c6c0dd0ed5 0x13dc2d844c98992 0x60405e44f78d8a) (w 0x1eb205ec18308e6 0x11b41b884a30586 0xb8a0c0c9350bc2 0x10c26440018002))) (q (q (w 0x326064838c85c7 0x1ad40fe81c10bdd 0x1e1c35042b7856e 0xe5e1cb86a0871b) (w 0x1a82104c2090d41 0x12dc350420b8416 0x12d625a86a088e7 0x1a8225bc4b90d41)) (q (w 0x129422444438886 0x12ce25986a08893 0x842257c4af0d41 0x12941ce4211894a) (w 0x12e626286a0873b 0x1a82262c4e50d41 0xe5435043938726 0xe6e252839a872b))))) (q (q (q (q (w 0x1a821cfc4a5073d 0x1fbc350420d841a 0x111e25284468993 0x21a2272c83b0d41) (w 0x21bc35045b1894a 0x1b3e36786a08f0f 0x1a821dfc3bf0d41 0x21b435043b18762)) (q (w 0x1e7e25288968f37 0x22aa113c2270d41 0x12942a347af894a 0x1ede25287fa8a8f) (w 0x1a8227cc4a509f1 0x33435047b9921a 0x1ef641a86a0819b 0x1a8237fc6ff0d41))) (q (q (w 0x1f7435047bf913a 0x1f3648d86a08f97 0x1a823ebc92b0d41 0x131c35044118822) (w 0x1f6e43986a0898f 0x1a823eec8d30d41 0x12940bb47e39282 0x1f9648c86a082ef)) (q (w 0x26ea3f6c9b30d41 0x129443147ef894a 0x198625286608ff7 0x188a402c9cb0d41) (w 0x12941094623894a 0x1dce3b986a08427 0x1a8240bc4a510ad 0x1b9c350406d80da)))) (q (q (q (w 0x1af635e86a08dcf 0x1a82243c4870d41 0x12940d24807900e 0x146628c86a0834b) (w 0x1a8208ec11d0d41 0x1294345415782ae 0x58e0b186a08d17 0x1d0a102c4a50409)) (q (w 0x129401c4743894a 0x129625286808073 0x1a822a1c5430d41 0x56435046818ffa) (w 0x103620686a082b3 0x1a822ddc5bb0d41 0x146c350430d861a 0x1b6636c86a08a37))) (q (q (w 0xb2a350c9630d41 0x141414b827d034e 0x15e4127824b0462 0x1ae417741a78a2a) (w 0x92e21d84d88463 0x50a13ec0db09dd 0x239a177c1ef03da 0x1df2277c0550342)) (q (w 0x10ec23f47fd819e 0x1b8c33e447f89f6 0x119428148198cfe 0x19f44ce86688a07) (w 0x7f427348318cfe 0x20ee0fe8878906b 0x22fa41ec0410205 0x2cc03247798ef2)))))))))) (q (q (q (q (q (w 0xb541de80b48167 0xef61c184b4816b 0x134a423c0350851 0xec3ae4849897a) (w 0x6560ca894a90ab 0x1a5242bc52d119d 0x24fc119485993e6 0xaa41994863846a)) (q (w 0xc0c32e486993d6 0x1f3a436c145029e 0x1c0431d486f856e 0x58402a89468e03) (w 0x1d540804871827e 0xe1c1d586f48eab 0x116c02d82f4870f 0xb2612982c885eb))) (q (q (w 0x12aa185c2070615 0x15e4163445b8716 0x21343bc44ab92b2 0x21560f088548ef3) (w 0xe7a439c04d0e2d 0x21ee1a78157102e 0xd92422c6f11089 0x211a441c04d0de2)) (q (w 0x20408f834f0cee 0x211e32d809d01d2 0xd3c33b803b0851 0x211c1b5488581d2) (w 0x149e0658526908f 0x222e31286210576 0x6240de82590599 0x1a642d6803f0ae2)))) (q (q (q (w 0x10ec214893503b2 0x1894445862b02ae 0x1864314832d065e 0xc4c074834f0cee) (w 0x146a0dec383110a 0x1fc20ecc7431046 0xa44445425983ba 0x7640a2823d04b2)) (q (w 0x6f41968027004a 0x1c5c18980e90706 0xf7404e884706d2 0x182a0dec0810cb6) (w 0x149c41442598cee 0xa4c14486210a4f 0x154a12cc62504b2 0x4dc09946198f16))) (q (q (w 0x18641c184070186 0xdc2f8413781d2 0xb3408080fd04ba 0xa5c4ac85790dee) (w 0xa2409b86390cf2 0x3a41a786770526 0x1c5c14e40378e2e 0x96400d803701d2)) (q (w 0x73c0ea81d3047a 0x199c1968027004a 0xc4c04e8717037a 0xe0c074865b108e) (w 0x211c010834f0102 0x199c08f82ac806f 0x3a41a7867703a6 0x13411d8249013a))))) (q (q (q (w 0x4de4238027006e 0x18142f685d90959 0x19dc0ec823f03ea 0xf740748383069e) (w 0x119410241bd8726 0x6f40bb81450d3a 0xe4c224834f0cee 0x13409b83690de2)) (q (w 0xde423832f006e 0x1c5c1b283790fa1 0xcb44f580d710e6 0xac40480ec826f) (w 0x27ac08b88730e2e 0x6c01280ec837b 0xe641d981bc839f 0x19ea09bc1370aea))) (q (q (w 0xe0c04086950a4e 0x21ec32d813701d2 0xaea0dec313006e 0x199c0748205909e) (w 0x22bc1a7867711ca 0x8f6061863e8477 0x20443d81bd0475 0x6f632d8037026e)) (q (w 0x19dc472877f0ccd 0x8ee1968883069e 0x8ec11fc0d7020d 0x4dc0748081072a) (w 0xcb401b887b0cb6 0x137837a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,10551893420373096783894),(5,15975096566455256473614),(11,544759510679549847462653173908),(22,114363102503057),(24,8117346603139205382289),(27,64987548262639410370298007),(28,986405979695562867),(34,126456051392551),(35,2877899250978227609606),(53,15704932475),(54,995415378846400626),(58,4206118888923669422086),(59,128654806835287),(63,65289816399338940839149704),(75,118477903405421912725274630),(85,827014676889565655717609332750),(89,537328847096122236276697055372),(90,8154420248466060157078),(91,7859263322892843270280),(92,103366643761295),(94,8597155625830064529556),(97,8043618172539943247899),(98,549489186278031389),(99,20271984591208942454537556053905760262),(100,57496048109920638440809686766782242835),(102,120409946275954),(113,102264782405689),(115,128657491681403),(116,13893034107),(126,10551816850933027127318),(127,10551816850933027127310),(128,10551816850933027094542),(129,10551816850382935736334),(130,126458401571015),(131,120410080518298),(132,120410080534685),(133,716157013416132753),(134,8080394567646874648726),(140,86871888756769),(142,4685783854137226491796772124737650),(143,10604445729),(146,10470162465),(147,10201727009),(153,7018179236681074962464446951866442),(155,63778474828531546857857138),(157,222104838832168),(160,12148154512),(164,3800263492206267260946),(165,1612345298024587305),(168,1040450275608436886),(171,102816619053134),(172,8670811988390866919538),(177,842273745968218226),(180,522474735138103328),(182,13429720619805338624043),(183,1067469673812541582),(184,100617193595030),(185,37176535236211573042495520),(187,1040455773166624883),(189,62870562861605474578579596),(190,1040455770481967273),(191,1053962173599563979),(192,4501401914187947950113),(193,1908873),(196,32340684347767820887670790),(198,2140029502325308669958),(199,3910943956098768789544),(201,842269349196734606),(202,113811266068653),(203,1058442131310518414),(205,129207784399021),(210,70730241085226080816947315),(211,8783244018592185925225348939857943),(216,98967926169768),(217,121510733004833),(218,8523238035801391882410),(222,65894242627350382251327639),(228,13872987471405342195766),(231,990903529190432916),(236,69823436044573510108233870),(241,14316114587168257867793),(243,846778493180615152771462119430),(248,67073900675104),(257,282281158557949450902709796903),(258,4422025850816509104812416242540566),(259,15704481907),(260,100617462112370),(261,102816485367922),(262,102816619585650),(264,100067639189619),(265,8523413677836462268531),(266,6287829246201465172184499453345798),(270,1053962169773678616),(271,13873626945170107465812),(273,8523229028602338467990),(274,103916131229862),(275,8338914727845095194738),(276,986403777719517217),(277,7969808679346279465096),(278,104878558012581432909029407),(280,202325575196689),(286,4422025855049004122284854582960150),(287,14698496157),(288,120410550632591),(289,828762948696719399),(291,1035941726299537583),(293,109412029908202684592807978),(294,166076738706550845869614020048088342036518),(298,1396146124410445865),(299,8486322012607297863727),(305,824258249557745814),(306,120409074057373),(313,4538254858941859364895),(315,61484137579594074254026127533993844763),(317,11409670193),(318,12550791327),(319,11585104750433446281258),(320,302081248158232183759377268767),(321,11585104749882549444634),(322,224306009874511),(323,12550791325),(333,856691383370994500845236084767),(342,549473243158143008),(343,130868396936808676827742222),(345,2914837791066583990303),(346,3357586677029776121870),(347,302092128379910232181659844623),(348,16926990787607296603275286),(349,708167595791243854139286085654),(354,129207784546474),(356,1441185969646002208),(359,220457719136328),(360,11812429870),(365,3210111814629971255314),(369,36875152363058853505654810),(372,15052930516600733884422),(375,98967926202513),(378,8523413693229088161951),(384,968390482211307670),(385,127008761258150),(389,70726403594957360579723286),(390,1058472920589369458),(391,3209981194295912431641),(392,130869429986006400537722911),(398,3911061066183835009030),(399,8523382166934332252302),(400,1058459725644046478),(402,129207784661197),(409,8117414156033902870561),(411,32946549349753919445041192),(414,13355992207350704087117),(415,4501406418336592691217),(416,1053962171786944566),(417,36876037923889975262691350),(421,1441185969646010415),(427,1504246261309063238),(428,1504246261309063182),(429,1945599024791339022),(430,1932087675817869326),(432,4501361364196363853846),(442,3099417838839076028432),(446,14027440272),(447,202317388111920),(448,941364485729689761),(451,36876480690787039637577790),(454,1062978720179241074),(455,846853145309220564801958363154),(457,118211795902578),(458,120410819158130),(459,120410953375858),(461,117661972979827),(462,119860996235379),(463,119861130453107),(465,1819487788522111016),(470,684603774115110944),(472,124259109585010),(474,4501419935184131178522),(475,856691383666142408773032435743),(476,455616341948776372432534634632),(478,134155586125907),(479,968391028410359922),(483,12617969311018801094687),(484,1540279456911474758),(485,129206509420719),(487,12765696388745191309338),(488,12617969311018801217558),(489,15705260155),(490,481918149437308975),(491,1540279456911376406),(492,1540278906820018198),(504,120410953392282),(508,14564376781),(509,549495785294118968),(512,916112505551872189364672282651),(513,12765696388745191374922),(514,104576584920183949532782618),(515,12765696388194831515674),(516,2213825479221526577166),(517,7896026206101581267089),(518,1058472918575825010),(520,986406526230118514),(527,121510733349021),(528,120410416038030),(529,8560329705972183711912),(532,4501284794756294164494),(533,430850891554061096821001994254),(534,206723622551668),(535,12765628834750780792858),(536,10551929453568162258958),(537,12322888959833724805134),(538,2066251526631850164238),(539,549472143847800858),(545,129208120270962),(547,15436898419),(548,15705333875),(550,98531328466168114862940166),(551,1884283),(553,108202698242195238399959087),(554,20065697798),(556,1040455772025569454),(557,36876517660835281210163250),(559,11142297321521979711530),(560,1058472370632253582),(565,13355929156955920621615),(569,134155586650226),(572,13577357639833637969968),(575,36876480735830733566230570),(576,129205234262175),(579,15532671977602480005158),(586,50180425800181940729301195231133532202),(589,2474738730801716080820059944337446),(592,202317387923503),(594,10537099379),(595,549473243158151200),(597,549473243426652208),(599,134705409843314),(600,16443400371),(601,124808731189362),(602,134155586912370),(603,134154512908402),(604,16443416690),(605,16926990841650492131688462),(609,102266795671609),(610,134704066871402),(611,124257364779122),(612,986406529451376754),(614,10551803340134145040398),(616,972895730301067417),(618,12323352861931358208014),(620,13355924648408021327914),(626,1058448729051447410),(627,4501284807952044539926),(628,1441184320109936669),(631,1058472368484507807),(634,96720965439677298788204576),(635,6715326490744426070046),(636,121510196109427),(637,28455157822),(638,26105495558),(639,11437499272096421175318),(640,26373931014),(641,1612351895698726950),(642,213308745809960),(643,113260301246479),(644,27179237382),(645,27447672838),(646,224853617901608),(647,1896072624640409638),(648,3837283089390395326496),(649,3514655),(650,3547451),(651,11806735945873339318304),(652,1058473471284396146),(653,69823436044572410126647410),(654,4501469454986473979918),(655,12618036865563303231567),(656,708129208448498569317777137686),(657,86871888822305),(658,3383583),(659,302084875673628346787643514902),(662,1491001),(663,409860003831472150),(666,4538169288350117396502),(667,218256548134952),(668,916144242363741077015062536274),(669,216059672625224),(670,4501397401241263685657),(671,8486322015906839584791),(672,3186983),(673,1058466323385000050),(674,166029410254886),(675,837770147146154099),(676,102816619495578),(677,2213825487468602114080),(678,26296202859679909463449626),(679,1040449725315334286),(680,67073900666912),(681,27918581882),(682,31435023068281720401084430),(683,14631256187),(684,213310893555784),(685,1441185968370745361),(686,3383607),(687,101717040857255),(688,70729761055503913237069850),(691,3547447),(692,3383611),(693,995409330659524750),(694,13208332681418425950255),(695,10551929453568162258970),(698,121510666354899),(699,18740416455553384058142734),(700,3547457),(701,3187043),(702,378344154972962822),(703,3187015),(704,218258695880776),(705,3252597),(706,175925887361056),(707,224306009833544),(708,3285347),(709,86871619608606),(711,4501284803002698555409),(714,3514703),(716,3357699280217553043462),(717,3187027),(719,257522661221303457866307723295),(720,3449175),(721,3514711),(725,549502932119699512),(726,4501487493026295562282),(727,3514715),(728,8043753311868605218931),(733,842273747042017394),(734,120410617757883),(735,222657078026316),(736,252227420206399502),(739,120407261962382),(740,3449191),(741,31435871654542306642878486),(742,93469830922286),(744,129207784300717),(745,3416427),(746,842269349196808334),(747,3481963),(748,128658296430691),(749,4021867634162894471208),(751,963884131993116827),(753,96722699465110240505495584),(754,103915594293390),(756,302076110149711841441853210650),(757,3416435),(758,3449203),(759,4501284807401953083414),(761,111829881547431942942285874),(763,127008761389254),(765,12322906976431257542670),(767,3449209),(768,1040449725315760270),(769,13208386729563971575887),(770,28186722366),(771,233653469315120),(772,513468638280433670),(773,549473243426586656),(774,968376734893449369),(775,28723593278),(776,549471593488007194),(777,1035894989873725487),(778,34760417753075723381891134),(779,34456489031064304971251730),(785,8080520683831348682867),(790,8486322008206566809616),(792,12215058489),(793,15704481843),(795,963870386016215063),(798,8486186877128538316823),(799,4501284794756294197270),(803,130872972157180921396854798),(804,8701369146621527943908864100089870),(807,10671579194),(810,71946777681973695237281626077134053405),(811,963870386419859479),(812,4501487472134567878682),(816,837756400364838942),(817,235303206608958),(818,1504253408134668358),(822,69518842685763405895426071),(827,639039),(832,8486344547653704138866),(833,96721703286916201719463968),(834,120409074057262),(837,7505070978810781986970028349177906),(838,103367400792108542871592982),(839,391221394537554136215129939994),(841,708167595791297905581151739926),(843,13577839586018541125680),(844,36875595138968064400547859),(845,94904624852840169098043423),(848,8671010163818981802098),(850,1058448728514699406),(851,202317387915281),(852,70730204155709134498938922),(853,14832836817),(854,175925618925600),(855,113813011112078),(856,1360112928807968785),(857,3383655),(858,4501523500381562552346),(859,13960339654),(860,1884265),(861,1040449725382910150),(862,103366643867762),(863,13960339627),(864,113812742340767),(865,1294399),(866,100066161795102),(867,3383599),(868,12322906976431257542726),(869,102260688543771),(870,3088695),(871,1058473471284658290),(872,119311441690777),(873,27716902971),(874,206715971493976),(875,3837386686476415598630),(876,8338910223695779127410),(877,3099395317540793450536),(878,2914837791065912893462),(879,1616849446132883526),(880,3481959),(881,4243233078742872473638),(882,15975362285431414972430),(883,990912328974811250),(884,119311240405195),(885,977397681265098894),(886,11437499272096421175334),(887,549495784757248048),(888,116562259992721),(889,1035945575932575886),(890,4501528034770401509438),(891,3547423),(892,1058448728514674830),(893,128655411290235),(894,1035946125889749142),(895,846779546565165170),(896,10470228001),(897,103370795438902506085302294),(898,128657491705979),(899,12550774941),(900,113812742430862),(901,8634112156672665083962),(902,8634112154473641828406),(903,120960977592518),(904,1040440377856114857),(905,4501284803553461092390),(906,11142315338119512449038),(907,10604380193),(908,55011954355436876929957914),(909,968374535870169230),(910,170427993702438),(911,202317387653161),(912,792729752825872427),(913,8486434619096563007647),(914,102266998014131),(915,2629947),(916,977399330801049742),(917,549496334513061936),(918,127008761110703),(919,481917598943150109),(920,932341340871843994),(921,120410080764061),(922,198094285300995605387404460046),(923,3449143),(924,91277847448039477437923375),(925,1040449725382910154),(926,8080642294766793973914),(927,3481903),(928,842273197286178931),(930,103366643679391),(931,1058472920455176367),(932,19261243439),(933,986391685037965471),(934,1360145915297783822),(935,2629943),(936,7969961829223346978968),(937,1657368647431479341),(938,217903744076348815426325757966),(939,217903743633626957657296551958),(940,2547999),(941,36876185511349515530584126),(942,4501469454986541129742),(943,3547439),(944,13873608931871109546017),(945,14832853192),(946,113810192195741),(947,113812004143263),(948,932341891634380959),(949,96218006151322),(950,103366643630126),(951,302076110112764306800102350874),(952,12617998514),(953,968376736504078450),(954,986391133402873998),(955,12550758446),(956,65890700330010193659674646),(957,4665404871608287048857770646568991),(958,96217939001494),(960,1062978718233223343),(961,8117288054694178029595),(962,932341340804694166),(963,124259244089458),(964,2213825487468333629454),(965,3416411),(966,120408268603551),(967,1040432130981970062),(968,1040443126635159694),(969,7896143326083057901743),(970,196819494158374),(971,255041945181199821217651351566),(972,129207382007965),(973,1062978720179503218),(974,113812004274351),(975,8523377665534265466995),(976,67074236211232),(977,3481969),(978,517946946456313882),(979,14295900304),(980,202317388111919),(981,792727553399988360),(982,549496335049932856),(983,8486340044054076768371),(984,120409073991837),(985,2176963526717732093958),(986,234211372563578886),(987,842273197621723251),(988,1099002568590942322),(989,986402131404865678),(990,1099002566443196530),(991,842274297670320242),(992,11585073225236054728730),(993,8523413693780991590574),(994,15772434587),(995,1058466322848465038),(996,15772434575),(997,1017928976990388338),(998,120410953048178),(999,4501253269008811212814),(1001,13651540941144370987058),(1002,120410617757896),(1003,986406529921523826),(1004,2029367053930090143766),(1005,1058472918307479666),(1006,1058472919582457970),(1007,96218677321870),(1008,109411771653779054783848495),(1009,9039972078437486870642),(1010,1099007517198532722),(1011,1040455772025569327),(1012,986391134678106271),(1013,14832853020),(1014,986406526565662834),(1015,12483256435),(1017,1035927981598662798),(1018,3023159),(1019,129204361674911),(1020,3984978655114472964138),(1021,8486484176836486152307),(1022,96217939026070),(1023,1035928531555958934),(1024,87971601793169),(1025,990912328102273183),(1026,102816619552882),(1027,842273747041992818),(1028,113812742299790),(1029,37176682814670511326625814),(1030,1058466322915647686),(1031,118211594494102),(1032,96218408771726),(1033,6715398548333900587023),(1034,10671595665),(1035,986405980031377523),(1036,579425458482892557694504747046),(1037,124807925784691),(1038,1040450275608510671),(1039,129207784661199),(1040,27506161805062804009533446),(1041,127007620407462),(1042,14765744338),(1043,1292580927314640918),(1045,1058466322915647503),(1046,13960339611),(1047,206715166064665),(1048,7261682063565781206096727329161263),(1049,788217356233130129),(1050,36876480528638759273947158),(1051,8117288054694580748433),(1052,11806956639297510801440),(1053,36876480731300742438445082),(1054,86441110967249853172858887),(1055,113813011087519),(1056,87421510402081),(1057,120409074000029),(1058,116562125701265),(1060,206724628545592),(1061,4239479217460481894408915371786376),(1062,14630740083),(1064,8670902060383414247575),(1065,196819494387782),(1066,4501469454986473889809),(1067,11806753976770831564832),(1068,119857236893723),(1069,129205167079583),(1070,12765561280205473407007),(1071,11437373169657520209951),(1072,15839617250),(1073,6288274916705013683695291581448232),(1074,14832697501),(1075,129206643695786),(1076,8117382630836511277089),(1077,1040450275608486038),(1078,68311725110943160459386910),(1079,302092128379910232181995421718),(1080,8670789469293285531807),(1081,113810057846817),(1082,8670960620924479029388),(1083,10201276503),(1084,4501487471584208085018),(1085,963886332627083447),(1086,129207382007967),(1087,129207382007995),(1088,1058466322512830634),(1089,954876934013632657),(1091,4243165518152533000218),(1092,118211593429015),(1094,104576584920183399508426778),(1097,102816619495583),(1098,14362542169),(1100,120960977158219),(1101,70730646913613845308473515),(1103,12685107368),(1105,65288746528717261354746001),(1107,986391685037899935),(1110,1044962122311327951),(1112,1040432681274695830),(1114,1523775),(1115,27447951409),(1116,129206576603278),(1117,86441553801713007995387935),(1120,11812593830),(1121,34759974977167061101821966),(1122,824246703410585742),(1123,932333094467453073),(1126,968370137823649937),(1128,7600878300365559554063),(1133,1932092074401251350),(1134,986403780672577695),(1136,102816485294234),(1137,11812593819),(1138,113813011087535),(1139,1035927981598785678),(1140,127008760987814),(1143,1040448076048335047),(1144,8523382166934332694682),(1146,824246703410593945),(1149,13825605713),(1150,8634098664021563957402),(1151,12618554848791562485782),(1153,1058449279075877039),(1154,968375087236792473),(1155,584374197137547170308611612812),(1156,111613048217770),(1159,28723593263),(1160,86441110967258649601458198),(1162,50180425800181033961131493015947657256),(1163,1040432681274720431),(1166,8486430115490425069607),(1168,119860592730187),(1169,128655343706227),(1170,8633913996085943459883),(1174,11437373169657520111647),(1175,990894732963119137),(1178,27716960318),(1179,21542944830),(1180,6493965560761608634401),(1181,129207784661167),(1182,96722736381154319212675104),(1185,114363102445583),(1186,129206576603281),(1188,129207784308911),(1192,213858702843927),(1193,162181455118376),(1194,224307486441571),(1195,27918286910),(1196,28992028734),(1197,549472143847866394),(1198,549473243426652192),(1200,13355924648405873582125),(1204,13873626945170107203636),(1205,936862535235256395),(1206,1072104436920664117441204715567),(1207,100066027577372),(1208,96768164479022),(1209,3288653839),(1210,1040455771018879144),(1213,7859245331587097821326),(1214,7896026206101379940494),(1216,824254950418817166),(1219,3911128621277757194246),(1223,100065222270992),(1224,1425471),(1225,932341340938920081),(1226,7674566196924947480712),(1229,113261912113209),(1231,1053944577990287390),(1234,8154384211972057055372),(1236,129206509420689),(1237,129207784521915),(1238,87971601817750),(1239,120407261962385),(1240,968374535937319057),(1242,118209782218911),(1243,113810125045910),(1246,15704998011),(1248,129204428857489),(1250,1058472370632253585),(1252,102815075917981),(1254,968390482211291161),(1255,120410617389210),(1256,62871558931738411075223692),(1258,824246153520562329),(1259,120410416078998),(1260,126458200187035),(1263,1058470167984726170),(1264,837755302798901281),(1266,88521357631504),(1269,10604478497),(1271,720663361889681553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc1cd83af0e1d 0x183a01bc037037a 0x4c441b413791b6 0xd3c33b81368263) (w 0xe0c34880e9037b 0x814333423b85b2 0xf84040823a840b 0xcfc3134037806e)) (q (w 0x96601b80a68477 0x21cc08086070a55 0x97601a834f0cee 0x19740a784650aa9) (w 0xd3c33b825d0ca2 0xdb424781df006a 0x7c1b1848b0cce 0x116212ec32f00b2))) (q (q (w 0x972144c7470886 0x9641f082890102 0xcbc1b5425d806e 0x97612c83e104ba) (w 0x16c4144c7a70d6d 0x9641ee83e104ba 0x97612c83e11352 0x51421281190855)) (q (w 0x111c33384151046 0x207c1e5801d0482 0x20343e380350656 0xe5c1c8880d0de2) (w 0x9641f0808104ba 0x2154281862a8483 0x53c10386050b92 0x1f0c32d869d0ce2)))) (q (q (q (w 0x19dc44188e50cce 0xe441f08037069e 0x90412c83970892 0x1c240e9425d865a) (w 0x19a219fc667053b 0x239a1b1c66f0a4e 0x1f0c0b343658e12 0x27ac11e41678f6e)) (q (w 0xdac012813102ce 0x28435b87a7009a 0xdc040834f0cee 0x904224865b07a6) (w 0xf842d883af0766 0x59e12e825907ba 0x8f608b81cf13d5 0x1a4a14ec0590539))) (q (q (w 0x25ea1bcc2bb0262 0x3b409881cf002a 0x73e15b867a802b 0x19c400a80c30206) (w 0xd3c33b8379022e 0x30e00e8808802b 0x199c3078513002a 0xd3c33b80a1053a)) (q (w 0xecc32d83d30102 0xf741f085b1075e 0x90412c816704ba 0x9c3a04015806e) (w 0xd3c33b863f017e 0x19dc214803506d6 0xebc00a892f069e 0xdc04085b10766))))) (q (q (q (q (w 0x9741e983e107ba 0x5632d824104b2 0xec01f862d0429 0x19dc12386671026) (w 0x10a42b38269069e 0xd3c33b89590c7e 0x59e25982908077 0x146c0138309115a)) (q (w 0x1f0a10ac6bb06d6 0x85402c801f02ce 0x204422803b0186 0x90412e83d307ba) (w 0xf8400a83930cb6 0x10a201dc03704b2 0x2041a786771286 0xd9433340c387a6))) (q (q (w 0x10a428980350576 0x59e1a786770c1e 0x25642b38253046d 0x764189814506c6) (w 0xd3c33b805911ca 0xe4c37881670706 0x30c378820507a6 0x2041a786770076)) (q (w 0x90412e83d307ba 0xf8400a83930cb6 0x1c5a01dc03704b2 0x96400a83930de2) (w 0x274416b40c38076 0x13444183230036 0xe4c06187170037 0x28412c83e1002a)))) (q (q (q (w 0x5601b803b022e 0xab200dc6f10035 0x27c34840378d8a 0x57c44d403b802a) (w 0x16c3b481d1032a 0x59e21083988187 0xb4c16a83810f25 0x177c08880c302ce)) (q (w 0x27c02d885110f6 0x77c397405b802a 0x199c325869f0cf6 0x2054380809f10f6) (w 0x30e02d80150132 0x15e42c282990cf5 0xb6443b83d10b4a 0x30c197864b06d6))) (q (q (w 0x199c01d83830102 0x1c0404f887b00b6 0x16e00a8099102a 0x1e9c1cc80dd02cd) (w 0x15c00a809f00b6 0xb6409b405b802a 0x3a41c1808106d2 0x15c1a786770076)) (q (w 0x1a0a01dc01500b6 0xf4c1a78677126e 0x944196832f004e 0xec00a86710c76) (w 0xa3c149853480b7 0x1ac1a0870503ea 0x4dc16c82888187 0x30c1c1834f0cee)))))) (q (q (q (q (q (w 0x1a440408111025e 0x9402b83990076 0x5402d809b004e 0x1ce202dc32d065e) (w 0x189c34e867b03c2 0x25643af86710d3e 0x15c02d87ba8187 0xf643484167802a)) (q (w 0xe0c04082d907c2 0x5406e8166832b 0xe0c04081bc82cf 0x6f61f0869105b2) (w 0xd040fa82530469 0xd3c33b81bd00d6 0x16942b381670102 0x23a20dec03b032a))) (q (q (w 0x26ac107813f02c2 0x1f7422181a10762 0xb4c17c81bd02c3 0xec1f0839f0732) (w 0x16c41f816700b6 0x168c0ca405b802a 0x2941f086c082cf 0x5402d81170076)) (q (w 0x76608b86c0837b 0x19dc3b38705026d 0xd7c0b082d9069e 0xe6416981d905f2) (w 0x45c1c18081073e 0x540de809b0d22 0x171a01dc03b00b6 0x5402b805b022e)))) (q (q (q (w 0xec416811082c3 0x45c00a805702c2 0xfd4375401580b6 0xe74036403b87be) (w 0x5861cb89ce80b7 0xbe01789a501e1 0x3aa0dec4a51069 0x14b442f41d980f2)) (q (w 0x207400a886a83c3 0x8562318848840b 0x50a120c4430f85 0x67c263819b02fa) (w 0x1aac39d419b8886 0x4842534259840a 0x1a940b2425d83d6 0x68c44041658df2))) (q (q (w 0x81c42683310fde 0x175447081428513 0x26c214ec19f0d4a 0x1d4496412d825a) (w 0x1bdc2b3856f0472 0x48e09184e8856f 0x146410ac21508e5 0x7d40a2806b0886)) (q (w 0x1cdc2ff8235046e 0x203c01287d48577 0xf4c012c3970822 0xb5c186815085a7) (w 0xb14013879a82a3 0x110c3c38151092e 0xab2162c2d302a3 0x154433842d39336))))) (q (q (q (q (w 0xc26040854e85f3 0xada191c4db08b5 0x2564253803f037e 0x6fe04982b10852) (w 0x22d4361827d1321 0xd06152828e8563 0x208420186650af9 0xd7e1c583ef07da)) (q (w 0x25621b1c2b10c1d 0x2fc14e43658562 0xde6218856f006a 0xac411a875901f9) (w 0xe4637889448703 0x1ffa179c2f30bed 0xac444343998376 0xac42c78666873f))) (q (q (w 0x71e15881c68763 0x70a0e2c2b10389 0xac416641c38562 0xb2e15882ca859b) (w 0x3f2163c2b1058d 0xac408040fd8562 0x3fe15880fe8203 0x8d2081c2b10205)) (q (w 0xac411b42358562 0x8ce1588232846f 0x10a211cc2b10471 0xac427343cb8562) (w 0xf76158853c87a3 0x16aa1efc2b11269 0xac430244038562 0x10ae15889568853)))) (q (q (q (w 0x18fa218c2b109f5 0xac433144598562 0x131e158861488b7 0x1bd226dc2b10dc5) (w 0xac439a44e78562 0x146e15888c289f7 0x1c4a293c2b10c15 0xac41fd453d8562)) (q (w 0x1556158891487f7 0x14422d5c2b10f59 0xac437745118562 0x177e15887568b8f) (w 0x13d228bc2b10a2d 0xac41da44f58562 0x12561588494876b 0x129a2f8c2b11071))) (q (q (w 0xac406344a78562 0x156e158855a818f 0xd0a0f1c2b103c5 0xac414043438562) (w 0x16b615885ac8503 0x24f2302c2b10ff1 0xac432a46078562 0x183e158895c8c17)) (q (w 0x192215ac2b10569 0xac42f146158562 0x163e158858e8bc7 0x1582309c2b10c25) (w 0xac415645618562 0x1866158872a855b 0x1a62188c2b10621 0xac412646258562))))))) (q (q (q (q (q (q (w 0x14861588520849b 0x17a2315c2b10edd 0xac435445e98562 0x126e158849a8c73) (w 0x69a171c2b105c5 0xac412b41a78562 0x18fe158875a84af 0xd2a064c2b10191)) (q (w 0xac40c0434b8562 0xc2e158830a8303 0x8ea01bc2b1006d 0xac4164423b8562) (w 0x4de15881368593 0x30a0dec2b10379 0xac448840c38562 0x1956158883c8c93))) (q (q (w 0x206223fc2b108fd 0xac42f746638562 0x12ae15884aa8bdf 0x1d52337c2b110c5) (w 0xac41c346778562 0x976158825c870f 0x215a2bbc2b10aed 0xac415b46798562)) (q (w 0x1a0e1588778856f 0xb4a15dc2b10575 0xac419142d38562 0x16e02d85748563) (w 0x1032191c3fd0d05 0x188c35e440d8346 0x13561a784d48aeb 0x3744eb8015082d)))) (q (q (q (w 0x8ec1e44623865a 0xd9c18f82d906da 0x1a441c1832d06d6 0x27ac21485a1003a) (w 0xe5c311839501ae 0x8ee1cb89d901d2 0x13342d0c6f706c9 0x186e2c7861a899b)) (q (w 0x186c266858f0c41 0x163e14c8526899b 0x1874329864103ba 0x133633389eb099a) (w 0x3fc16582710389 0xd9428985790ebe 0xcb4083461b921e 0xd402c84cc820f))) (q (q (w 0x1341a7815701d2 0x41e31181070842 0x41c00e832d0d5d 0xcb4083823b0faa) (w 0x8ee00a87ae820f 0x1336083832d082e 0x220c31383b10cb5 0x27ac0b8873d0f3a)) (q (w 0x1ccc2a483f1002a 0xcb440b80e10b7a 0x5c6311810701d2 0xe420a82590999) (w 0xec60b88107065a 0xbb41b4830707c5 0x103a1f8c4f90ec6 0xcb430083f10476))))) (q (q (q (q (w 0xec400e8171020e 0x186426783c88477 0xd8c13d85a3055a 0x188c074836d13d6) (w 0x1a4406b80230cce 0x103c1b582d90706 0xec400e832d0476 0x1d8a11dc3b1105a)) (q (w 0xec400e823b0d5e 0x163c325423b865a 0x111c0a2881f0cc6 0x27ac3c781d303aa) (w 0xb6401180d711c6 0x8ec02c88e50f76 0x3a4083862302e2 0x18043f98107865a))) (q (q (w 0xcb43dd8059065a 0x21dc2ef417180b2 0x1dc27b83b90c6e 0x4c0a0820f04ce) (w 0xb6435786f10232 0x35c05f869106ce 0x41c06e80a701c2 0x115c40f88e30fbe)) (q (w 0x1bcc472802303a6 0x4e196805902e2 0x2dc32b88770615 0x17c34887d5072a) (w 0x1abc00987a71326 0x374053836705b2 0x115c40f88e3020e 0x1bcc472802303a6)))) (q (q (q (w 0x4e196805902e2 0x17e04988270add 0xcb402c80130f75 0x199c3bd865a8027) (w 0x108402b8872816f 0x1343a080c282e3 0x111c40f8207003e 0xcb4264841504b2)) (q (w 0x41c00986670842 0x8ee3af83648187 0x195c43b86770cb5 0x23c4082830500fe) (w 0x29c3488171006a 0x30c2108057020e 0x1d8c20b83af0706 0x1fe1968415084a))) (q (q (w 0x4d403f811d016d 0x15c0268013084a 0x41c34881710842 0xcb420a80c30072) (w 0x5bc20e86e680ff 0x207c2458461088e 0x1fc00e8023065a 0x111411389d8816f)) (q (w 0x41c03f80e1016e 0x1644248831a8187 0x19a4285846b0b5a 0x22c3868675124a) (w 0x248c21585d30126 0x190c1418668820b 0x145406b80bf124a 0x1fc070892306ca)))))) (q (q (q (q (q (w 0x4c33380b7020e 0x119c17484da823b 0x19f4418814f0a16 0x1e9209ac9231076) (w 0x4d433f864d0532 0x14082811d0112 0x116428985c901fe 0x30c49183630852)) (q (w 0x35c05f83fd069e 0x38405b80130cce 0xe3a061c10700fe 0x1ecc2cd82e7000a) (w 0x168c0ed86910a0a 0x89c10b81fb035a 0x19641b1851d0a7a 0x62c0a7883b0c22))) (q (q (w 0x197c32e8653133e 0x41622283fd0ca2 0x30c08ec0d713d5 0x38406e80b7020a) (w 0x4c333807f017e 0x73c3e740b7820e 0x199c07080bf0fde 0x1a4433880930026)) (q (w 0x7419680b70c02 0x12da061c10700fe 0x20941dd80b50e4a 0x464291831f072a) (w 0x180405380e101ae 0x45c06e8107003a 0x2d605b807f065a 0x207c21c87d30fa9)))) (q (q (q (w 0x7f4214865f0bda 0x30c32986611076 0x4c3338671016a 0x1abc06e80e1017e) (w 0x41c03f801d065a 0x2d61c187d48027 0x30e03f80dd0cb5 0x1abc05f80b500bd)) (q (w 0x30c009836b05b2 0x7419686010d22 0x41c33880b700fe 0x17e1cb84128027) (w 0x63203fc84d07bd 0x137c26c847d0356 0xf40e240b58632 0x12f41de40b783ba))) (q (q (w 0x1f2a061c6d50a3e 0xafc13f41058886 0xd9439b851509fe 0x11fa083c1fd0852) (w 0xd741b141358936 0x924253416f85c2 0x63611188b082e3 0x6ae3e087270591)) (q (w 0x6b604082930811 0x199a04bc501012d 0x2c1b241cf85c6 0x76e03d82d68017) (w 0x776134864f1001 0x81210bc0450a79 0xd9201dc54f0076 0x1a7c4de867b0dca))))) (q (q (q (q (w 0x74c0bc81b08447 0x8fc4f541b183a2 0x7f443685ee847f 0x27427d86710086) (w 0x199c05d818b0102 0xdb40ea82ef02f2 0x50c008806500c6 0x1a7c22486d105ae)) (q (w 0x1e403d86870062 0xcc4010832700be 0xac11e801301ae 0x27ac08f8117084a) (w 0x8fc189867b0e2e 0x45c04d810c847b 0x45c4d78126821b 0x27ba086c23d021a))) (q (q (w 0x43438081250136 0x8f406e823d022e 0x26c0248112821b 0x8f608b8701024a) (w 0x8f211fc80f05ad 0x45c4d64259902a 0x8f412c81270136 0x191408d8652847b)) (q (w 0x1e9415f81bc84b3 0xa0e16a839c84cf 0x5441ce82d506f5 0xaac154814285ab) (w 0x164c3c581330557 0xb5434f86c90632 0xe0c1ed88a30056 0x1c5c4f5836d022e)))) (q (q (q (w 0xb64343810d0d2a 0x47c04e82ff05ee 0xdb431f4133847a 0xb64343810d0d2a) (w 0x218422b854685ab 0xd1c16a869f02a2 0x27409983e50da2 0xbfc17b823d023e)) (q (w 0xb5603d81308267 0x6f4040828307c9 0x19ec430844306f6 0xb64338863f0d3e) (w 0xbdc34a868706da 0x43411e89eb05fe 0xc2e1a3837a85d3 0x19c4185825305d1))) (q (q (w 0xd5a174c2ff0266 0x1ad42ca85ed0802 0x219c0c283630852 0x110c0fe82e90da2) (w 0x1a7c18588610872 0xbdc09986710c7e 0x47c1b682d905fe 0x1a1c08686950cf6)) (q (w 0x17ec34f4133847a 0x18c3d580350916 0xaac255800f03aa 0x12f42ca84f30526) (w 0x45c129840306c6 0xba638b89eb023e 0x12bc38882ab09e5 0x186217fc5f70966)))))))) (q (q (q (q (q (q (q (w 0x1a741fd86b90586 0xba433882ff07d6 0x27ac1b683e90506 0x1aac37483eb0d2a) (w 0x1b441a3834907ea 0x75449c4283823e 0x94c149801d0956 0x2bc338801701da)) (q (w 0x45c14180b1013a 0x4cc34389eb021a 0x47c36883490d56 0xe4c1f140af847a) (w 0xebc3c182668163 0x45c1f383e30102 0x13b43cd40b18162 0x199c199869f0c26))) (q (q (w 0x84025801d0bf6 0xac34a836d006a 0x196a141c71713d6 0x1a1c34a867b0a42) (w 0xbbc011886885d3 0xba433388c103a6 0x94c11b81450506 0x27ac01586710d0e)) (q (w 0x165428980810e2e 0x13441b2856706c6 0x16c2d883e7023e 0x4cc11e80af07c6) (w 0x7a4282405b821a 0x16c03d80b08507 0x19ec38b89eb0056 0x4cc05784d10ce2)))) (q (q (q (w 0x1e5202dc23d023e 0x16a40a283f305f6 0x8640c288b70396 0xb0c4ad84370b56) (w 0x1d8402981d50582 0x184c35c86670946 0x10a42f085fd0b92 0x1a7432d80cb07be)) (q (w 0x1bc436883a1040a 0x19ec34a80a906ee 0x4341e0811f0e2e 0x16e02d836d047a) (w 0x2174189887306cd 0x27aa057c3630b5e 0x241429640b190ca 0x13413d41338492))) (q (q (w 0x7d40c281330956 0xdd2099c95b086e 0xfec19d82fd074e 0xb0415f84a3093e) (w 0x1741a786b90266 0x32c05783df0bc2 0x16c32d869d0e2e 0x8f408686950cf6)) (q (w 0x47a057c23d023e 0x12fc36d4133847a 0x7f40a584a90982 0xb6416e84d10ce2) (w 0x10ec248849310a6 0xc6423e84290b92 0x14ec2d3414b8876 0xfec26983a907e6))))) (q (q (q (q (w 0x1274161836f06e2 0x1a7c430848f06fe 0x2a41e084650296 0x17f42f08695088e) (w 0x154c2f585d300fe 0x4cc33d86870d3a 0x1fe086823d015e 0xaa401082ef00cd)) (q (w 0x123c3338907069a 0xc64125847d0316 0x19ec08b869f0876 0x1c5c01986870d2a) (w 0x125c430403393d6 0x1b4443280330153 0x154c2e9807f07ee 0x43422389eb0d3a))) (q (q (w 0x4cc057805b047a 0x1fe19488748067 0x1fc34f829b0cb5 0xac1b185af0da2) (w 0xc40a1407f8e2e 0x1941158179003a 0xbdc18280bb00d2 0x1bf41c1807f07ce)) (q (w 0x19ec036805b022e 0xac343810d0d2a 0xcc4f580af0266 0x199a03fc23d0e2e) (w 0x75417780350eba 0x1e4056806900ca 0x3c155414b8056 0x3d400e81cb80ca)))) (q (q (q (w 0x19c40a5824b81da 0x1a74015807f013a 0x27ac02d81170e2e 0xcc086806d047a) (w 0x5a019c0af0266 0x1e7c432407f8556 0x81408689eb00da 0x1fa057c23d0066)) (q (w 0x228c1f2839d00f6 0x27ac0868117013a 0x1fe057823d0e2e 0x741a684ed01e1) (w 0xf9405680650042 0x45c03d839d05ae 0x1c5c4f5802b00b6 0x4343cf80af047a))) (q (q (w 0xa4c3d241338066 0x4cc0768017017e 0x43408b807f0ce2 0x1c5c4f5802b0cf6) (w 0x92a00bc0af047a 0x27ac015805b022e 0x1fe057823d0e2e 0x7c33387dd0445)) (q (w 0x75417780350042 0x45c056806900ca 0x1c5c015803300b6 0x27ac03f8079002e) (w 0x5e405d4017847a 0x5c155800f00d2 0x1c5c015805b022e 0x241a00bc23d13d6)))))) (q (q (q (q (q (w 0x440a182d70372 0x740328067001e 0x1e403d80170666 0x1c5c01580af00fe) (w 0x16c11e811713d6 0x3d400e80b2802f 0x1c5c4f581170666 0xac1fb805b10ca)) (q (w 0x8f400b871713d6 0x125c3f0869e8067 0x174c058834d091e 0x27ac015867b0aa6) (w 0x12c34386670e2e 0x1a5402d88730042 0xfd41fb82d7021a 0x72c11e80170e2e))) (q (q (w 0x27ac38b802b0066 0x47c02d823d022e 0x12940b04017847a 0x47c2ab870101a6) (w 0x1fb42ab4033802e 0x1fbc019809b002e 0x137412c4033802e 0x150c34f405b894a)) (q (w 0x27ac33d855709c2 0x5e00b803300b6 0x443eb80211329 0x36402f84c9083e) (w 0x1c5c4f5811f022e 0x1b40784011802e 0x45c06a83910056 0x1c5c00882a7002e)))) (q (q (q (w 0x47c1df801713d6 0xa9c199403393d6 0x21cc033c06d00bf 0xac06a80110052) (w 0xa64f580170e2e 0x1a603c829f01d5 0x212c03d86f100cd 0x3c3d5806502f2)) (q (w 0x440cc801f0286 0x35438b802b00d2 0x45c00b811f13d6 0x1bc403d884a80cf) (w 0x194031817f02f2 0xbb416b4063801e 0xbc036807b0036 0x50c15180f101d6))) (q (q (w 0x19c014802100c6 0x354015803300d2 0x47c00b81170022 0x5a008c71713d6) (w 0x5a00dc9eb0e0e 0x2744514029851e 0x3541538028805f 0x1e7a014c01713d6)) (q (w 0x14f40a7869d0e66 0x45c183802f0ce2 0x1c5c4f5811f002e 0xd1402f402f8022) (w 0x212c03d802f05ae 0x81c03281d502f2 0x9c00f87ab0cce 0xa40c2819d0346))))) (q (q (q (q (w 0x3540348143001e 0x27ac08f8017022e 0xac00d80110e2e 0x492007c9eb0e2e) (w 0x5c007811703ba 0x6e40a81268023 0x5c00780110c1a 0x461288236801f)) (q (w 0xfa2005c1df0015 0x10a200bc3e70e52 0xbaa00fc24d0a1e 0xb12014c5590afe) (w 0x2426d402f8102 0x9243074033800e 0x18e2ea866680bf 0x1252032c6a50ccd))) (q (q (w 0xde43334067852e 0x1ee27a866680d3 0x199a03fc29d0ccd 0x181c333409d8336) (w 0x2be3658694815b 0x15ba058c21312e9 0xd8c2898671015e 0x22c2059c691109a)) (q (w 0x254c33740d38362 0x57c0c680d281d7 0x3b6130812281a7 0x3fc040803501a5) (w 0x3c61b1851308b2 0x20404981510d21 0x43601a830881eb 0xe7c04589871119)))) (q (q (q (w 0xd401f854f0d22 0x14bc15a85af0102 0xad2091c0cb08b6 0xe8a086c52f021a) (w 0x14240f1855b052e 0x32c078413389fa 0x199a0a5c0cb039e 0x1a1c0b0c2e301e2)) (q (w 0x213433d86950196 0x7c40f480c682f3 0xe0414b808f056a 0x19c429681fd0356) (w 0x5e4426867b0196 0x12143c741798d2a 0xa5c0c5849482ff 0x16140ef812304b6))) (q (q (w 0x15e43af86670d5a 0x2134225836501e2 0x5e4065822f069e 0x19ea091c6950cf6) (w 0x48c0bc80b3021a 0x20412140b38d2a 0x199c2838649038e 0xb0c4ad81f5122e)) (q (w 0x1d7c07b8249057e 0x4da086c3650dee 0x14e41c3808105b6 0x3c34880b10872) (w 0x142c4aa84ac8247 0xd2c0e2809104d6 0x199c28381df0c92 0x112c07b810d0246))))))) (q (q (q (q (q (q (w 0x1bdc3af85790d22 0x99a086c00f06ca 0xc5408686710126 0x17ac06484070536) (w 0xe7c37b85a30b5e 0xe2c1b283630aa6 0x19ec34a89eb015e 0x1a4442680f70d0e)) (q (w 0x13f2086c0b3001e 0x4dc08185b30012 0x12b4040841b0402 0x2c421c8539070e) (w 0x101c19a83650dee 0xe7c1c583630b5e 0xfb401441238196 0xc8c08182fb0012))) (q (q (w 0xd9437b8649026e 0xd8c2d78407066a 0xf42014c39f0716 0x5e60fe87a5057e) (w 0x24404587150639 0x199c0ef802901f2 0x17ac2038123066a 0x154c1cf875f0b5e)) (q (w 0x112c07b836506c6 0x3c348838b0236 0x1c0a014c67b069e 0x199c18985a300a6) (w 0x13fc43784070aca 0x19c42968093045a 0x1c5c057838b0052 0x213407b867b0d2a)))) (q (q (q (w 0x434059800f0d22 0xad401a803a8053 0x43606986668167 0x52a091c4430e59) (w 0x1a54343867b09c6 0xa5c14a82828297 0x183c253818d92a2 0x138c297852d0ce2)) (q (w 0x52e34a814b0cf6 0x3c20ccc2f30409 0x22c3da419b81d2 0xd4040854f0d22) (w 0x14bc12d825f052e 0x1e840ef861b007e 0x32c0cd8667055a 0x1a540a580e90cf6))) (q (q (w 0x153c01d80a08337 0x17fc10a403b80a6 0x51429481f50a32 0x3d415c88bb0a9a) (w 0x1a4406584430ce2 0x110c33d81990a5a 0x6660cd814b0052 0x189a059c0b30c61)) (q (w 0xab4333803b04ba 0x14ba01dc0f70166 0xec34886710126 0x664382819b0296) (w 0x1a8201dc6950cf6 0x1d7c0e380b3828a 0x199c0ef804306ca 0x52e00781230d0e))))) (q (q (q (q (w 0xbbc01180790261 0x57c01a81d10f1e 0xa6c20c86670c2a 0x1a7c2b083190d1e) (w 0x3dc343811f0e2e 0x16bc065800f0d22 0x76203cc4e306c6 0x8c01580a3044a)) (q (w 0x7443c780d305de 0x52c03c40a382be 0x3dc4f5867b09c6 0x1e634a803b0052) (w 0xd942b380b31259 0x19c401485570a5a 0x2ce01d800f0d22 0x16e420d843f0679))) (q (q (w 0x142428583a50b86 0x158406486550536 0x1a1c33d80af0d3e 0x19c404989eb01ca) (w 0x168c1b286f70d22 0x154c2e983630b5e 0x112c00780f70e0a 0xec03c80b30052)) (q (w 0x76c05e40798d2a 0xc3422185190606 0x61424c838c8167 0x5140ae85450286) (w 0xddc01640bd8fb6 0x32c05e80b28197 0x1c5c33383650ebe 0x27ac08b8123023e)))) (q (q (q (w 0x3a401d802901ee 0x14c05140cb80f2 0xfbc1f6837480a7 0x1c7c2d586190922) (w 0xa5c14a820308de 0x21e432c862b057e 0x14c33381df0316 0x2bc34f83df0bc2)) (q (w 0x45c225867b0e2e 0x3dc4f5800f0d22 0xd3c01d81210052 0x32c03c80e9045e) (w 0x24b40a280b28197 0xd9401a85670642 0x2bc29680930f9e 0x45c08f85570e2e))) (q (q (w 0x1e401480f713d6 0x3c34880cb0ce2 0x6ec02340298076 0x51c14b87b28167) (w 0x1c05986670696 0x15e42b381fb125a 0x14b43e7836507a2 0x24c090867b015e)) (q (w 0x1c1400786910ce2 0x1e41a780cb0052 0x5fc05840298076 0xee01a80430cce) (w 0x2c03cc0b10ccd 0x1054256803b0872 0x192c4e784250706 0x58414c80bf04da)))))) (q (q (q (q (q (w 0x1b4c2b884dd0be2 0xa540f480ea8077 0xb2414080cb852e 0x19c429681fd0aa2) (w 0x15c42b385eb0076 0x1a1c36983650aa6 0x112c07b867b09ba 0x9d42b7403b8052)) (q (w 0x34e2b985290592 0x7940f48041018d 0x2a090c2810796 0x48c333804304e6) (w 0xaec06986908247 0x14b411380f50242 0xa433d81230ce2 0x1a8201dc03b0886))) (q (q (w 0xec34340bd817a 0x34e1b6882a8077 0xee01480130075 0x15ca07ac3950209) (w 0x24c0de41238576 0x1e62098c6710a5a 0x3dc4f580290366 0x141c005403b8076)) (q (w 0x3dc05886670297 0x58601d82070892 0x7f4065c0cb0591 0x19c4296855103e2) (w 0x10a42b887370cf6 0x81c225816107be 0x4c434841618076 0x3c07b89eb0cf6)))) (q (q (q (w 0x5fe0ef82228263 0x4c405886670086 0xec22481610d0e 0x16b2058c0290026) (w 0x192c13884251132 0x15c405f80c10be2 0x1cb421c83df01e2 0x3dc0a540f18d3e)) (q (w 0x4c407886668263 0xec014867b137a 0x28e02580a281e3 0x28c333850702fd) (w 0x45c00789eb0e2e 0x28e01d80f701e2 0x1ed2078c08f0201 0x6343074161852a))) (q (q (w 0x19c429682810242 0xec4de867b0d0e 0x11bc4b441218146 0x195428587b30bf2) (w 0xf7c2fe829704da 0x7dc0fd83630a26 0xd2c0aa417f87a2 0x14142ce85410002)) (q (w 0x12ac0f281e9116e 0xd8c2d183df0ae2 0x1cdc0fb892d02fe 0x1384296842907a2) (w 0x1a7c34386710126 0x48400786910cf6 0xa41fe844b0146 0xa400980b10076))))) (q (q (q (q (w 0xa62b086948003 0x2fc06082770c95 0x147c170835e8147 0x1a42058c08b0716) (w 0x10404080b10ff6 0x1a7434382b50a5e 0x16bc2d185950d2a 0x2c6000884d06c6)) (q (w 0x5144b981710489 0x172400b82d90f2a 0x261a00bc0350852 0x141cf83b70116) (w 0x7940f4818e8243 0x7c435a85510982 0x1a4400b8671085a 0xad429780810242))) (q (q (w 0xd3c34a80af0d3a 0xd8c2fe85af0162 0x213423a800107be 0x3ec0b740b18cf6) (w 0x10541c18313026e 0x3043258425139e 0x24ea07dc2e1017e 0x4c4090c667088e)) (q (w 0x4c00080b10fde 0xe242ac40b18162 0xb7419e862509fa 0x1a1c01489210536) (w 0x1a5410383630b5e 0x8040a440298d3e 0x1e8434d8493052a 0x514014833f0f52)))) (q (q (q (w 0x140c16c800d006a 0x19ec34e8853056a 0x176434a80af0d3e 0x10a42e483df0bc2) (w 0x154c2e983650a2a 0x405880f7040e 0x94c2a880ca8053 0x15c433981fd03e2)) (q (w 0x32e214873707be 0x128c24181d50e41 0x4c41a983550cce 0xd41ef85e10d0e) (w 0x3fc0a280130293 0x28c42985030d72 0x176434f867b0d3a 0x17242f685d30052))) (q (q (w 0xd8c21485530a26 0x407b80b1040e 0x128c0d785da8053 0x96c12f82bd06fe) (w 0x124424e40a388ca 0x1e8405182ac8163 0x192a0b8c66702ab 0x4c343417f939e)) (q (w 0x434e80fb031b 0x5fc01483970d22 0x2bc33d80bf0182 0x3ee000844e8183) (w 0x7ac28840c18182 0x1ab4243857282ff 0x14342fc8968831f 0x7a40f280c68333))))))))) (q (q (q (q (q (q (q (q (w 0x25440d340c78502 0x66e22c836504ba 0x101c13d83510c31 0x1a1c35c83830342) (w 0x67601a86fd0d2a 0x161435680a30d11 0xf7c2f0857105c6 0x6840ce86668343)) (q (w 0x3fc04083630b5e 0x67623a85a101fa 0x18941c189cd012d 0x1a7c34a83190536) (w 0x2041b185af0782 0x3fc2228787000a 0x8bc22c83630a26 0x67434380010052))) (q (q (w 0x676060867b0002 0x1a1c170860910a5 0x10a42e484750d3a 0x68622c808b0122) (w 0x1a5414d83c50185 0x111434f869d0d0e 0x17f42d185af0342 0x1a441ef836308b2)) (q (w 0x19ec0148001033a 0x14063419d8182 0x11641b1851301fe 0x19ec0ce86710d0e) (w 0x5c34e40c78182 0x82413140178102 0x65c4c08142833b 0x4cc313819d02e2)))) (q (q (q (w 0x17842b8869d0c76 0x20423a803507be 0x1a440458085000a 0xd8c28980ff002e) (w 0xd3c059408588b2 0xa5414b86168167 0x199c3d082ad10f2 0x8bc34f81330166)) (q (w 0x3fc00283df0ae2 0x1a4404583630a26 0x3fc00b808508b2 0x41b184590a26) (w 0x31c060867b0052 0x2240cd8046802f 0x141a781bb0ce2 0x11641b1851301fe))) (q (q (w 0x11c17c8666808f 0x19ec06080c7002e 0x11e0c2827a802f 0x1bf200bc557002d) (w 0x2040124085872e 0x2c42c3402588b2 0x142c1f783ed050a 0x1a7435c869f0186)) (q (w 0x17840d084450d0e 0x142d183df0bfa 0x22c1b1851301fe 0x4c22c80250d22) (w 0x5c06080290002 0x961f583fa802f 0xd7a00bc0fb002d 0xb84064868d0122))))) (q (q (q (q (w 0x168c2ca8513098e 0x2712014c3630b5e 0x2c638b8089801e 0x13f401980910205) (w 0xe1c100841b0b66 0x2c434f85d90be6 0x223419a80290d0e 0xe7c28985af0bda)) (q (w 0x16c08d83630852 0x3dc33d80010d3a 0x2bc00b800f0d22 0xfbc2cc40338d2a) (w 0x5bc07c80410686 0x16e0078691080e 0xe1418a85bf043d 0xf7c2fe83b5079e))) (q (q (w 0x17d42e183630b5e 0xffc28f40b18b12 0x2c4332805b0b7e 0x16bc2d185950b86) (w 0x3c34882e106c6 0xc64332805a8163 0x3c34882e1085e 0x16c058844080b7)) (q (w 0x1a1c170846510a6 0x165434a800f0d22 0x10a42e483630b5e 0x16041f7821e80b7) (w 0x2c620d85b50b06 0x2ce20d82cf0b6d 0x2c424883390939 0x178420383cf074a)))) (q (q (q (w 0xd8c2d783df0bfa 0x166400387948163 0xf141f783c30206 0x1b5425e84b4800f) (w 0x2ca003c383000e 0x2ca060c3ef07da 0x1b541e483ab05be 0xc5c00383b50182)) (q (w 0x224222869f0162 0x17f438b811b0d22 0xd8c2d1851307be 0x119400784290b92) (w 0x3dc00b80010d3a 0x1a7434a803300b6 0x5c05785570002 0x1a441f78180800f))) (q (q (w 0x1e642ec4033801e 0x214c08d87eb13d6 0x1a7417084290b92 0x16e007869101ee) (w 0xf641c180d70451 0x1a4417083630b46 0x22607b89eb001e 0x30c1f6850b0509)) (q (w 0x3e4048808b0866 0x214c21c805b0112 0x17f4348868705c2 0xd8c2d1859507be) (w 0x1a7400784290b92 0x4c00380170002 0x1e000844f000e 0x5e12781e90599)))))) (q (q (q (q (q (w 0xc3202dc04101e1 0x243ca408987f2 0x172404781530796 0xb9c0c440098852) (w 0x11a40ff81f9026a 0x53c41882390cc6 0x1cdc33f86690cfa 0x8da045c4290b92)) (q (w 0x53c01f823900ea 0x1bdc2b380fd0202 0x1cc40118722807f 0x1d63e289de8047) (w 0xe606e83310071 0x442047c20f08e5 0x67c3334091806a 0x2c60e68666815f))) (q (q (w 0x199a060c1d30ccd 0x15433340c382be 0x13e027866680ab 0x199a02cc0590ccd) (w 0x56c333404b8096 0x3260f78666818f 0x199a06bc1ed0ccd 0x1fdc33340f18bca)) (q (w 0x3e60dd842281ef 0x199a07dc7810ccd 0x1be433340fd8f6e 0x4ce46086668207) (w 0x199a09ac7850ccd 0x6ec0bd415b8f1e 0x5be396866682bf 0x199a0b8c9490ccd)))) (q (q (q (w 0x1dac333417b8326 0x64e3be86668303 0x6920cbc9c10ccd 0x1744333419b8376) (w 0x67e3988666833b 0x199a0d0c9030ccd 0x245c33341a5919a 0x6ae4198666834f)) (q (w 0x1a020d7c8510ccd 0x5f433341bd8376 0x5660ac866682fb 0x18e20e5c2470ccd) (w 0x6d433341cd8376 0x73e4028666836b 0x199a0e8c2870ccd 0x13bc33341d385ea))) (q (q (w 0x76e13e866683b3 0x199a0eec7fd0ccd 0x6ec12041e39022 0x5960b286668377) (w 0x199a0d8c1b10ccd 0x8c33341ed8f22 0x7be3c686668047 0x1a42029c0530ccd)) (q (w 0x15c23041f7801e 0x7ee003865a83f3 0x123c189888d0d2d 0x6141608489091a) (w 0x210405f86b50f82 0x17842d785150102 0x1b4c1b1836507a2 0x7dc129884d088e))))) (q (q (q (q (w 0x4ac3b241ff83fa 0x8bc17c81d88403 0x3c01c420389ba 0x7fc10140398406) (w 0xe60fd867b0072 0x7660fd822f03b1 0x119411784c3031d 0x75c0e1418f829e)) (q (w 0xd9400f875f030e 0x66200fc14f08ca 0x17f40f481e5052a 0x94c1ef81f10c1e) (w 0x14440698556830f 0x1ae42a881df0b82 0x764129822f008a 0x173c2bc82c681a7))) (q (q (w 0x10e432584510532 0x155c195881f0212 0x11435c81df003e 0x76406981f70d3a) (w 0x7ec23a822f04a6 0x189a00fc67b0072 0x5ca069c8fb02fe 0x53c0c7845f04f2)) (q (w 0x1ab42b886c703be 0x8bc12982f90d3a 0x15f201cc1d90072 0x25436f83ed07de) (w 0x172c22986d7011a 0x11434386b905c2 0xe40fb82530d3a 0x7e0ec801f045e)))) (q (q (q (w 0x1acc11b88890ad9 0x115201cc14f0aba 0x140d4819100e2 0x117c3768233046e) (w 0x77c1a5814f0eba 0x1c60408840800b 0x42600f803b0cb5 0x189c0bfc1eb094d)) (q (w 0x137411788150a5a 0x42436985710cf2 0x3aa0c7c22f0cf6 0x1bb414b829502d6) (w 0xd942b3860f094e 0x3da075c4dd03fa 0xd942b3871d028a 0x42433d84dd03fa))) (q (q (w 0xa5412a87b48213 0x159c04a808d052e 0xd941e881f70956 0x198415681df03fa) (w 0x5ae11786c50ca6 0x1ad416081c1055d 0x1bb442080bf12b6 0xf442b38081011a)) (q (w 0x13740fe81f706ca 0xec084816b0cf6 0x426129818f003e 0x5ae04a814d0471) (w 0x118c11b87f5093d 0x1b3c0a281d5091e 0xf8407b817110c2 0x20404d81050c62))))))) (q (q (q (q (q (q (w 0x196c221822f02a2 0x26e00f803b0212 0x7cc0c9812f0149 0x50c43887c500ea) (w 0x110c0ce81d3018e 0x7c01d865b0136 0x152a03ac109045e 0x77c0b9826f04f2)) (q (w 0xb5c18181450aa2 0x1d422180f5064a 0x19ec117801f0212 0x155c2a8409b84a6) (w 0x3e204dc0750136 0x110c0c1851902ea 0x2ec115855e814b 0x1f9c0b385648177))) (q (q (w 0x2ec0408237020a 0x29404d8117028a 0x7c08480750886 0x1f8c0474075845e) (w 0x1d4474813f10c2 0x8bc00f81090886 0x49c205870080eb 0x196c1298075011f)) (q (w 0x26c00780890076 0x7e084822f003e 0x58201dc1df093d 0x183c0a9807303ca) (w 0x159c37684ff094e 0xf7c2b8801706ca 0x32c21d84ad0a5a 0x10a42f6822f0d3e)))) (q (q (q (w 0x19ec00f892303fa 0x1d608b81ee80e7 0x44404080bf02f1 0x2aa04dc1170226) (w 0x26c01a804f11f6 0x17b41b185950d16 0x1d40fe800f0852 0x1cc08b867b0046)) (q (w 0x7c491822f03f6 0x1ce415e86ec8047 0x13e0fe83d5029e 0x624256821909cd) (w 0x2540468545079a 0x22c0a7856d08d2 0x19f438588310cfe 0x17241b2875f045e))) (q (q (w 0x7c49184290bda 0x94c00240758046 0x1d7c1ef85710d46 0x7c49183650ace) (w 0x1c429f408b8046 0x20ec0278107017e 0x7dc03a808b0316 0x159c3af822f00e6)) (q (w 0x8c00f892306ca 0x112c12980ea8047 0x196a027c0230cf6 0x26a038c0230002) (w 0x248c33d807100aa 0xda027c04f003e 0x248c011804f0002 0x1ab2000c22f003e))))) (q (q (q (q (w 0x8bc1ef85710986 0x8e00f8923009e 0x442038c1df0bc5 0x145c4b780350256) (w 0x15c40ef86ad0e2a 0xa641b2875f07be 0x20ec05f822f0f42 0xf7c2b8822f00e2)) (q (w 0x400f8923009e 0xecc1cd40018046 0x8e21289cf01de 0xa5c04681470f69) (w 0xf540838545052a 0x5ac3af869f0316 0x248c1b2856703fa 0x13c33d81f7003e))) (q (q (w 0x11ec1ac40018002 0x2dc353803d06e6 0x1c62328186809f 0x1c431440738cba) (w 0x192a038c1f103d6 0x13a40388075902a 0x1cc1ef857104a6 0x1c6000867b000e)) (q (w 0x7d423984bd0859 0x1114000825307a2 0x20400f83df0bfa 0x196c08b80550226) (w 0x1c6038822f000e 0x62c11781df042d 0x7c34f867b00e2 0x189a038c01f137a)))) (q (q (q (w 0x13a40f5864b102a 0xf7c2b8825303e2 0x8da039c1fb0cf6 0x2040f181450a5a) (w 0x196c02a81130222 0xd942b38117045e 0x2582045c00700e6 0x14cc2bd8537087e)) (q (w 0x79c19b408d8a62 0x11b422684910b7e 0x10fc4b4846b0906 0x4ec2e2858d0bf2) (w 0xd8c2d185fd0a1a 0x5340a3842b0ba6 0xd943af818b0a8a 0x94c1a58297052a))) (q (q (w 0x4a204ac3df0ae2 0x13c04687b307ba 0xa6414a8297012a 0x15141a58147029a) (w 0x15c40fb844b04a6 0xd943af83df0bc2 0x10ac2e983630b2a 0x19ec045869f0316)) (q (w 0x1cc0008071000e 0x600f89bd003e 0xa6406280470a4d 0x37434a81dd0c96) (w 0x3a40d781350cf6 0x40fd80570ce2 0x1c60008670803f 0x27c13088950b55)))))) (q (q (q (q (q (w 0x3a410081dd0c76 0x1cbc02380c480e7 0x1cc00986950c96 0x3a433d869f0d72) (w 0x7c0fd805700e2 0x15a413f867a803f 0x7d414982cb0ae2 0x6c403e81a701e6)) (q (w 0x4e42b581410f4e 0x1afc0cf81d500c2 0x25c404c81850032 0x4340ad81e303da) (w 0x15c03880e90186 0x60200cc01f03f6 0x3c08b81fb13b2 0x14c4f5401f8032))) (q (q (w 0x19c400781170e2e 0x78c0cf40478002 0x7c061804700aa 0x400c81170ce2) (w 0x1884071817e8033 0x11e2248078803f 0xf7c2f081550d39 0x1c423a80e900a7)) (q (w 0x7e40fd40618032 0x1a8a030c061001e 0x1ce1ef85e102aa 0xe6405f81f510f1) (w 0x1f604f871b00f3 0x1d3203cc0790229 0x22541d6408b806a 0x26403e808d8d3a)))) (q (q (q (w 0x184039867b00f2 0x1c40fd801901d2 0x7c04c864680f3 0xd4028808b03be) (w 0x7ec1b2875f00f2 0x18403880e900e6 0x33c4f0401f8032 0xa6403a812680a3)) (q (w 0x44405f80510cb2 0x1a7c08b80e9118a 0x7c00c80070cb6 0x196c02b806100e2) (w 0xcec0b64007800e 0x12a4265803b0c32 0x9ac2e285dd087a 0x1d7c2f685550a1a))) (q (q (w 0xa5414b825f0bc2 0xab41ef83650852 0x19a00fc1df0f42 0x1e84156875f052a) (w 0x7a01dc1df06ca 0x1c22580190002 0x1c433d80e908ea 0x543e289b680a3)) (q (w 0x11d422184c50fca 0x5602881fb000e 0x434f818b0075 0x112c00c867b0077) (w 0x1c40748015000e 0x5614c85e8800f 0x231a00cc8c50e01 0x45c09287010132))))) (q (q (q (q (w 0x1c33881170eca 0x23ba003c00103f6 0xb63788369005a 0x14604f80dd0325) (w 0x1fea02bc0990355 0x27c2a380c300a2 0x1460008671000e 0x15c43b882f0c75)) (q (w 0x15e11886b90c4e 0x15c06180f7008d 0x178434380010ce2 0x14434883df0bfa) (w 0x11e3f7800703f6 0x191a028c64706b5 0x18604f803503be 0xf44da89e50c95))) (q (q (w 0xd943d086470532 0x142033c09f03be 0x1a1c47d8627007a 0x28c00f405183be) (w 0x18ec04c812b12da 0xd940ef867104c2 0x192c36985e1055a 0x19ec3f787a10532)) (q (w 0x7e0fd8001008e 0x1fb2023c0550219 0x13ac4304055813e 0x2f2038c44310fa) (w 0x3b431d4073800e 0x1a4409681a50c96 0x17f411880570c4e 0xd941ef87a30af2)))) (q (q (q (w 0x19ec00086710862 0x7ec22780070d0e 0x4bc06e88f480af 0x1a4404682e100a2) (w 0x7ec0038687010a 0x1a7400f80010ce2 0x4bc4b6405180ae 0x171c1b2808d11f6)) (q (w 0x1442ab806700a6 0x19ec000867103f6 0x15c0ef80070d0e 0x26404640518d3a) (w 0x19c40fd8051013e 0x129a028c0570002 0x26f40ea863b04c2 0x27c04c86a10266))) (q (q (w 0x7ec00380c3008e 0x14400f80010ce2 0x192c42c8014808f 0x1a7c0c581cd025a) (w 0x27c02a82c502a2 0x26f401d401583be 0x11c028844b0cf6 0x1cc2ab823a8077)) (q (w 0xec000867100e2 0x19ec0288047002a 0x7ec00f80010ce2 0x205400c4007800e) (w 0x19c40fd81170092 0x128200ac001000e 0x275200cc48f06da 0x19c40928127019e)))))))) (q (q (q (q (q (q (w 0x540fd8001000e 0x2b2003c2690003 0x2bc3d889eb0a5a 0x5600083df0ae2) (w 0x5200fc1cb0001 0x56444f4015889e 0x2bc00a81210dfe 0x1ddc00040158002)) (q (w 0x11e42180008077 0x1ec44f5852d00f5 0x81c1ef85710076 0x2028c001002a) (w 0xa8400040538416 0x15e0d1800080ab 0x2033c0af0001 0x364000407181c2))) (q (q (w 0x1d606f800080e7 0x203cc0db0001 0x344000407d81aa 0x22e1458000810b) (w 0x2046c28f0001 0xa9c0004095851a 0x27e14880008137 0x2051c20d0001)) (q (w 0x1dc400040ab854a 0x2de2728000815f 0x205ec87f0001 0x3f400040c581f6) (w 0x33e45380008197 0x2068c1030001 0x1ec4000406380c6 0x3663b6800081ab)))) (q (q (q (w 0x206dc7bd0001 0x1bfc00040dd9212 0x3863df800081bf 0x2071c17b0001) (w 0x1af400040eb8a92 0x1ee03d800081db 0x2077c9ab0001 0x216c00040f3900e)) (q (w 0x3de401800081eb 0x207cc8930001 0x68400040fb8e8a 0x196032800081fb) (w 0x2056c0ad0001 0x237400041038902 0x41e0ab8000820b 0x2084c6850001))) (q (q (w 0x227c000410d84ca 0x456003860a8227 0x2090c1630001 0x1bec00041278e96) (w 0x2e605c80008253 0x2095c1bd0001 0x1034000412d82b2 0x4d636c80008267)) (q (w 0x209cc7730001 0x2384000413b836a 0x51e0e78000827f 0x20a6c9c90001) (w 0x15d400041538fd2 0x55e0e8800082ab 0x20acc1db0001 0x274000415b8ece))))) (q (q (q (q (w 0x5862dd8000813b 0x20b1c7750001 0x1fc000416582ca 0x59e00382b680ff) (w 0x20b5c007037d 0x1a4000416d8682 0x1a600380b48003 0x50a003c007007d)) (q (w 0x4fc031803f8b9a 0x4543dc869080c7 0x14b4216864b097a 0xd9432d85fd0ce2) (w 0x14400a844507be 0x36205ac03b01aa 0x1ee4038882509e2 0x540288445072e))) (q (q (w 0xa4c05f808c80a3 0x14b404985350e32 0x1ac0fa86710cb6 0x5405a80510d22) (w 0x11c4f540518076 0x3544f5404780a2 0x1aa023c051008e 0x92028c2070146)) (q (w 0x20404b83e704c2 0x52407f83cb00de 0x514006869105b2 0x1764281860310a6) (w 0x1a74343869f0d72 0x1bdc37085d70cb6 0x14411783650862 0x340518108801b)))) (q (q (q (w 0x3600a80470026 0x632012c10d13d5 0x1a7c01280a30c06 0x1a740fb84310dc2) (w 0x540238051001a 0x56296860e801b 0x1ed2012c15713d5 0x2431280170442)) (q (w 0x15e434e8671002a 0x10b4012800986ca 0x18141ef84930bfa 0x1a7c34a892107a6) (w 0x614033865b0d0e 0x31200ac01f001a 0xf4a00bc4ed0042 0x34c30780c9032e))) (q (q (w 0x27ac0a1852d0d72 0x234149809b0156 0x3400f8015027e 0x3fc01a8164802b) (w 0x11e0f88650804b 0x2b2037c07d13d5 0x9429685250ae2 0x7940044025817e)) (q (w 0x15e42fe82cd085a 0x24841b283df0a5a 0x9434a869f07a6 0x5432d801f00de) (w 0x1f2403f4009801a 0x37a00ac4470f8a 0x19c00a812d0226 0x16419f40158012)))))) (q (q (q (q (w 0x214c28182d9028a 0x1a7c07384310dc2 0x3400a869d0bb2 0xb9428d401f8012) (w 0x7dc31280690082 0x176449086870052 0x196c34e86950d3e 0x39c00f84310bae)) (q (w 0x51c004800d002a 0x13407140098012 0x260ac8008801b 0x266a00ac01b0e01) (w 0x159c496816700b6 0x464293401b8126 0x18c058804b03aa 0x9601d809e803f))) (q (q (w 0xc42014c1e10ce1 0x13dc1b286710a5a 0x14b412e40418d22 0xec0b6404b8c4e) (w 0x55c1e9801e80b3 0x23f4063808d0526 0x5f404e80630042 0x9402980590286)) (q (w 0x7e01d80090196 0x74032402580e2 0x17ac3e983e880b3 0x16e22c85530102) (w 0x16c34880010ce1 0x206c1b18513008e 0x2e40ea81f501a2 0x2fc08980fd0116)))) (q (w 0x943e28439109a 0x600f803b00b2 0xd942bc852d00f5 0x1bc000803b040e) (w 0x1803e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,100066162270254),(1,10551893420373096783894),(2,53175408126126427143080213430317539375),(3,1072090532207275337998464704534),(4,1884206),(5,549464995210190862),(6,113811064496174),(7,1761313),(8,1396146123604959254),(9,1794255),(10,10671554593),(11,129205301010478),(12,202326046023727),(13,71950266551091522515278437149908926495),(15,100066162589742),(17,66196584677129196416483443),(20,1396215945881862175),(22,1040448076047851662),(23,1040449719677894679),(24,8117346603139205382289),(25,67075511492641),(27,6715326478644764999710),(28,1022603459960624828984276213807),(29,1400878),(31,810742502336348206),(32,7896026205550952792096),(34,126456051392551),(37,100065222803487),(39,111233499189733038693408785),(40,15704973435),(41,12148170866),(42,1548469),(43,1925291),(47,101713013342240),(48,130874152897481455849300000),(51,15771983918),(53,15704932475),(54,995415378846400626),(55,10604470305),(56,1794203),(57,14698127515),(58,14698143899),(59,128654806835287),(60,1302683),(62,1286299),(66,10671595675),(68,1058472920589451378),(69,12617924778),(70,12617859226),(71,963870386486968353),(72,87971601793039),(74,12617924762),(77,1548445),(78,129208119345198),(79,11946770586),(81,12282388594),(82,8671010146222164820015),(84,15772434637),(85,1548461),(87,1540274),(89,418880949934686236),(91,129204898447474),(93,65288709626221914680901768),(94,15772385499),(96,93469629595694),(97,127005875298350),(99,127004935774254),(100,97318121644078),(102,120409946275954),(103,120409141100703),(104,129203757498414),(107,97318390079534),(109,134155586691186),(110,13624639658),(112,101167352037490),(116,13893034107),(117,12282298522),(118,12617965682),(119,15772434634),(120,103915459821614),(121,100616723710066),(122,15772041375),(123,120960977551519),(124,12282298527),(125,12617777311),(127,1288047087694594062),(128,1288047087694561294),(129,15772123295),(130,120410617757855),(131,12281856078),(133,716157013416132753),(137,1548456),(142,120407127711777),(143,10604445729),(144,100615649935474),(145,97024819973841475170918422),(146,10470162465),(147,120409141166239),(148,15704957051),(149,1035928529676419119),(152,927808596601995295),(153,15772475506),(154,1017933376915955826),(155,549486988798509078),(156,118209782210674),(157,1040432131183296558),(159,12148097178),(160,12148154512),(165,7600770194182823477279),(166,10738720925),(168,1058472920454709362),(169,120408470012063),(170,120409141207199),(172,1302574),(173,13892845727),(175,62870489020577737673375791),(176,100616723734642),(177,120407194779790),(180,522474735138103328),(181,302091827181477504651184308255),(183,127008761110574),(185,37176535236211573042495520),(187,1040455773166624883),(202,188030649950359),(205,70730241085224981237751855),(214,6973549329796370259982),(217,121510733004833),(221,71032915266509249379713071),(226,1360113478899417102),(227,1360113478899384334),(228,13872987471405342195766),(251,704545),(259,15704481907),(264,100067639189619),(270,1053962169773678616),(282,1396146674501828630),(283,1396146674501730326),(287,968390482211733654),(299,1035927980054601775),(324,1007731),(342,67073967775776),(344,522480784801194034),(345,2914837791066583990303),(348,16926990787607296603275286),(354,1040449721489907826),(358,175925618933792),(360,11812429870),(361,7600878280575960866848),(362,8117526745474831425681),(380,100063745794080),(384,968390482211307670),(391,3209981194295912431641),(409,8117414156033902870561),(432,4501361364196363853846),(433,3506298),(434,3539066),(442,3099417838839076028432),(446,14027440272),(459,120410953375858),(474,549489738181656602),(483,12617969311018801094687),(489,15705260155),(491,1540279456911376406),(495,3383418),(514,104576584920183949532782618),(515,12765696388194831515674),(520,986406526230118514),(532,3440762),(536,3473530),(538,2066251526631850164238),(545,129208120270962),(547,15436898419),(548,15705333875),(551,1884283),(572,13577357639833637969968),(579,15532671977602480005158),(586,6125540257300004097690147737665578),(592,202317387923503),(595,67073967783968),(600,16443400371),(601,124808731189362),(604,16443416690),(605,16926990841650492131688462),(618,1504281445681152014),(635,6715326490744426070046),(641,1612351895698726950),(643,113260301246479),(649,3514655),(651,1441251946517626912),(658,3383583),(662,1491001),(670,549465545972727846),(680,67073900666912),(686,3383607),(699,2066251526631850197006),(700,3547457),(706,175925887361056),(709,86871619608606),(714,3514703),(719,257522661221303457866307723295),(721,3514711),(726,549497984988561450),(727,3514715),(736,252227420206399502),(739,67077122162736),(741,31435871654542306642878486),(748,128658296430691),(758,3449203),(767,3449209),(777,126452025131055),(790,8486322008206566809616),(792,12215058489),(793,15704481843),(798,8486186877128538316823),(811,963870386419859479),(822,69518842685763405895426071),(848,8671010163818981802098),(854,175925618925600),(856,1360112928807968785),(860,1884265),(863,13960339627),(870,3088695),(878,2914837791065912893462),(880,3481959),(891,3547423),(896,10470228001),(907,10604380193),(909,968374535870169230),(923,3449143),(927,3481903),(932,19261243439),(935,2629943),(936,7969961829223346978968),(937,1657368647431479341),(943,3547439),(963,124259244089458),(964,2213825487468333629454),(971,255041945181199821217651351566),(976,67074236211232),(977,3481969),(980,202317388111919),(988,1099002568590942322),(998,120410953048178),(1004,2029367053930090143766),(1011,1040455772025569327),(1024,87971601793169),(1029,37176682814670511326625814),(1046,13960339611),(1062,14630740083),(1065,196819494387782),(1081,113810057846817),(1094,104576584920183399508426778),(1098,14362542169),(1116,129206576603278),(1128,7600878300365559554063),(1146,824246703410593945),(1149,13825605713),(1150,8634098664021563957402),(1151,12618554848791562485782),(1166,8486430115490425069607),(1205,936862535235256395),(1214,7896026206101379940494),(1223,100065222270992),(1243,113810125045910),(1269,10604478497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x9602980550115 0x36006804d007e 0xf4c006804b09ed 0x404e803b00e2) (w 0x7a006c01f0012 0x940a1403f85a2 0xec01f80c901ae 0xfdc1f140258002)) (q (w 0x8fc16b80a105e2 0xd3427984b10972 0xf4c020837d00da 0x22c0dc81b7013a) (w 0x31c0a180f101ba 0x7401f81410182 0x24038800d004a 0x1bc01d8001003e))) (q (q (w 0x5c0464001803e 0x5bc22480d100ce 0x7400480010186 0x5bc061844901a2) (w 0x4ea006c0090002 0x400680a30076 0x252000c1590012 0x27ac3d040098422)) (q (w 0x442682930136 0xa4c3d0400d8012 0x27aa004c2070012 0x3c0d9819b0062) (w 0x15c0068009022e 0x1c5c01b40098002 0x14f439f862d0d62 0x3600081df0862)))) (q (q (q (w 0x240068057040d 0x84404f4009830a 0x14b400240098012 0x1cdc33880010d3a) (w 0x10c421485710e7e 0x26c011400587be 0x36007811713d6 0x260048057027d)) (q (w 0xb641b6896b0b59 0x140c42985c70382 0x5e01a84310dc2 0x76218873f0389) (w 0x1a740a785030009 0x2410384310dc2 0x2002c0010ce2 0x77c00b40098aa2))) (q (q (w 0x7e02b848a802f 0xa242a840238662 0x4c42640258002 0x9601286708063) (w 0xc600080310015 0x8e05e84eb0045 0x8c426814b0001 0x4c400040378cb6)) (q (w 0xde32d8037040e 0x6424540318062 0x419780571172 0xd407483df0bc2) (w 0x6601b80250062 0x1afc24a836d0ea5 0xc610d81df030a 0xdb434f84770941))))) (q (q (q (q (w 0x23405f882d111a 0x2bc0fa84ad0062 0x1e8414986950716 0x16bc1178691055a) (w 0x1d7c1ef85e106c6 0x4c21485ed06ca 0x112c22481770002 0x9401b801901d2)) (q (w 0xc619780ee8033 0x5c005403b888e 0x3a434e869f0bb2 0xdc00c803b0002) (w 0x32005c65b004a 0x2ca006c00b023a 0xed415883150756 0x22c05f81f5080e))) (q (q (w 0xd8c2d7809b011a 0x740c280330716 0x1a1c34a850703be 0x46c0fb884d13d6) (w 0x5e000800b001a 0xb403e842705a9 0x47c4f5871710e6 0x2ca00cc0170016)) (q (w 0x223417d83a7066a 0xf1c05f8137080a 0x168c33880050126 0x213400c83630b5e) (w 0x2c0fb838b001a 0x3ac09e815e800b 0x21cc03e836d0056 0x45c00080050c26)))) (q (q (q (w 0x1c5c00c884d002e 0x27ac072800d0d2a 0x25f2002c65b0016 0x2e400812f0092) (w 0x492006c0610e35 0x45c007814d0016 0x8c1034017800a 0x1e8414981548033)) (q (w 0x9400c80050002 0x189c04c810a8033 0x1a7c130804f0c76 0x178414981030d0e) (w 0xab43d085950ebe 0x41b1836507be 0x644268025000a 0x26444a88fe8033))) (q (q (w 0x168c00689b70102 0x3a4000836306ca 0x1401280190026 0xa4c0c280ce801b) (w 0x15e43af8585038a 0x1403c800c8033 0x3403c8016801b 0x23d400a4017800a)) (q (w 0x1e400b8015822e 0x18d2002c00d000a 0x56a006c91d0022 0x12ec3384011822e) (w 0x760508410802f 0x422182f10fcd 0x2840a84023800a 0xb622782f8804b)))))) (q (q (q (q (q (w 0x1408f8001004a 0x6c4688100804b 0xb641eb85a50dee 0x196c35087e7028a) (w 0x1a4400280010886 0x1a4432b889504ae 0x6e08f8001004a 0x157446880430019)) (q (w 0x1ab40ef8571086a 0x960028132801b 0x15dc0c280bf01e5 0x41c32d80430566) (w 0xce00081df000a 0x4ac07680430359 0x40ef80330b16 0xce08f8005020e))) (q (q (w 0x3fc04080bf0241 0x1408380010006 0x1408380010086 0x6c01280328007) (w 0x18d4128866a8037 0xde36e80008067 0x19ac16981230d59 0x1432d8001006e)) (q (w 0xdc01782f88077 0xfe31880050002 0x10615686330fb1 0x18d433580330106) (w 0xda01fc001007e 0xcc02040378c62 0x195c01b86350cd6 0x47c000801b007e)))) (q (q (q (w 0x3433685c0806f 0x18c40008043006e 0xf4a006c671023e 0x1c05f8365003a) (w 0x1a2401980830572 0x3431a866b123a 0x47c000801b000a 0x7d400b400d806e)) (q (w 0x10c1b0863100ee 0x1a1c32b86910002 0x196c08f801b001a 0x144c001865a801b) (w 0x47c00d805106c6 0x514070400d801a 0x77c35681c70492 0x1cfc2b880050002))) (q (q (w 0xc021852b0a4a 0x5e00281070002 0x121a00dc14d0e01 0x19c4022869d0d72) (w 0x9400ec0050002 0x400786ad0ae6 0x9412b40338c62 0xce01986910002)) (q (w 0x19c401bc0870081 0xbc020403f8c76 0x1431d8671094e 0xbe00081df001e) (w 0x15cc00e86310066 0x18c4000800f0d5a 0x1a44047803e8087 0x401986310086))))) (q (q (q (q (w 0xa4c0674033801a 0x7d4040880b0f9a 0x1403583d3058a 0x7d4187403f801e) (w 0x382021c077043a 0x1407c815d00be 0x13c406d844500a2 0x2dc013829301ee)) (q (w 0x1d40a98127002a 0x1401980a3001a 0x1405180f4804f 0x32023c033001a) (w 0x12600280330272 0x384076815d0225 0x4d422282ad0492 0x402380510092))) (q (q (w 0x9e01380050066 0x9c38080850029 0x7a006c033001a 0x5605784ed065e) (w 0xe411a863d0cb9 0x12cc3a883eb0392 0x7d42ae80010872 0x17fc00a8031000a)) (q (w 0x77c28b85710ae6 0x41c31880010376 0x56002800d069e 0xc200fc2570d21) (w 0x2013c0050886 0x141a78107003e 0x5600a800d004e 0xd3c0838631005d)))) (q (q (q (w 0x7e00a8005001a 0x8d2003c00706c9 0xe5c2ae83010102 0xf4c2b881f50ce2) (w 0x415686ad00d6 0x341a781070c62 0x7c2228787000a 0x18ba00fc005002a)) (q (w 0x4c021402f8082 0x1a44338802f02d6 0x18c400a80010cae 0x341a78107003e) (w 0xab200ac11f000a 0x200fc001007e 0x9c00f8691006e 0x41c00a86710c62))) (q (q (w 0x18ec002800d069e 0x18c400082ad089e 0x14006834f020e 0x45c00d8014801b) (w 0x1c000400d801a 0x2a416b4007800a 0x1422187870046 0x24c129803a802b)) (q (w 0x5434880270cb6 0x742b940158ce2 0x5400082530d5a 0x5c32d40158ce2) (w 0x1b3411b4015802a 0x14350401789ae 0x6c05380ba8037 0x40138089014a))))))) (q (q (q (q (w 0x540078117001a 0xcec1ba401b800a 0xfb43d187a90946 0x5c2cf82df0ac6) (w 0x11435c85cb046e 0x94c0ef801b0d3a 0x19c438b805d0126 0x196c000801503ee)) (q (w 0x1402b8160802f 0x5600a89eb002e 0x5e166874f0469 0x20404982c50d21) (w 0x7d429681df002e 0x1544002800100d6 0xf4c004401b8002 0x19c400a801a8013))) (q (q (w 0x1ae429681688037 0x111400287b9097a 0x7600d80150002 0x1c03581f502e5) (w 0x24c34e80450a5a 0x54000801d0d22 0x22003c6710036 0x196c3388007002a)) (q (w 0x43a48002800f 0x196c00a800700a2 0x109401583328007 0x137c04d869500e6) (w 0x1c5c00a869f13d6 0x7d405740078006 0x1cdc4f5809b0052 0xc0fb80070852)))) (q (q (q (w 0x26c07640078cb6 0x1400189eb000e 0x11c40ca845c8007 0x3342d2810511fa) (w 0x50c00c81450042 0xa4c05580350f12 0x1407d810f0222 0x1e00081df00ea)) (q (w 0x179c34f847909a9 0x260ef80190b2e 0x187c4c78081002d 0x2401a803d02c6) (w 0x1a1c0ef806b03ea 0x4003812f11f6 0x94094806b001a 0x941e980130006))) (q (q (w 0x1c17c8000800f 0x2603c800a800f 0x45c007814d024a 0x2003c003000e) (w 0x22005c007005a 0x26001800b001e 0x23ec3cb80850121 0x1a740ef81250d0e)) (q (w 0x7dc33880110012 0xc000800b022e 0x1e40904001800e 0x1400180010132) (w 0x1a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h48 h55 h59 h67 h73 h95 h97 h112 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u56 := (R (R (R Z4137 u48 48) u112 112) u120 120)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u5 := (R u69 Z194 69)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1254,Z2294,Z3861⟩,⟨Z512,Z1470,(R Z2724 u55 55),Z4062⟩,⟨Z749,(R u98 Z1827 98),Z3319,Z749⟩,⟨(R u82 Z1011 82),(R (R Z2063 u112 112) u120 120),Z3635,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u18 Z1306 18),(R u126 Z2363 126),Z3902⟩,⟨(R (R Z559 u67 67) u73 73),(R u126 Z1533 126),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z4138 u48 48) u112 112)⟩,⟨(R u32 Z785 32),Z1881,Z3446,(R u32 Z785 32)⟩,⟨(R u69 Z1065 69),Z2117,Z3719,(R u69 Z1065 69)⟩⟩,⟨⟨Z318,(R (R Z1390 u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3940⟩,⟨Z621,(R u32 Z1620 32),(R u60 Z2969 60),Z621⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z3498,(R u82 Z910 82)⟩,⟨Z1141,Z2170,Z3771,Z1141⟩⟩,⟨⟨Z399,(R u60 (R u32 Z1413 32) 60),(R (R Z2646 u119 119) u123 123),Z3978⟩,⟨(R u69 Z664 69),Z1763,(R u63 Z3139 63),(R u69 Z664 69)⟩,⟨(R (R Z964 u67 67) u81 81),Z1997,Z3575,(R (R Z964 u67 67) u81 81)⟩,⟨(R u56 Z1192 56),Z2211,Z3826,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1265,Z2302,Z3875⟩,⟨Z524,(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),Z4108⟩,⟨Z755,(R u98 Z1837 98),Z3325,Z755⟩,⟨Z1027,Z2070,Z3642,Z1027⟩⟩,⟨⟨(R u69 Z244 69),(R u82 Z1325 82),(R u126 Z2375 126),Z3912⟩,⟨Z565,(R u126 Z1545 126),(R Z2934 u59 59),Z565⟩,⟨(R Z799 u48 48),(R u69 Z1888 69),Z3463,(R Z799 u48 48)⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3732,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z328 69),Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3951⟩,⟨Z631,(R (R u32 Z1629 32) u64 64),(R (R Z3015 u114 114) u124 124),Z631⟩,⟨Z924,(R u98 Z1944 98),Z3524,Z924⟩,⟨(R Z1155 u55 55),Z2177,Z3787,(R Z1155 u55 55)⟩⟩,⟨⟨Z405,Z1447,(R u56 Z2654 56),Z4034⟩,⟨Z694,(R Z1768 u33 33),(R u128 (R u126 Z3216 126) 128),Z694⟩,⟨Z970,(R (R Z2009 u111 111) u119 119),Z3589,Z970⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2222 u111 111) u123 123),Z3833,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1285 u73 73) u81 81),(R Z2324 u111 111),Z3883⟩,⟨Z530,(R (R Z1499 u95 95) u125 125),(R u56 Z2756 56),(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1841 98),Z3335,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1048 u5 5) u17 17),Z2091,Z3670,(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨Z287,Z1344,(R u63 Z2398 63),Z3923⟩,⟨Z600,(R u63 (R u32 Z1562 32) 63),Z2948,Z600⟩,⟨Z814,(R u69 Z1898 69),Z3469,Z814⟩,⟨(R u82 Z1103 82),(R u98 Z2151 98),Z3741,(R u82 Z1103 82)⟩⟩,⟨⟨Z335,(R u32 Z1400 32),(R (R Z2616 u55 55) u59 59),Z3964⟩,⟨Z647,(R u98 Z1735 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z647⟩,⟨Z936,Z1962,Z3540,Z936⟩,⟨(R (R Z1180 u95 95) u119 119),Z2192,Z3801,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1455,Z2683,(R (R Z4041 u48 48) u112 112)⟩,⟨Z721,Z1780,(R u126 Z3222 126),Z721⟩,⟨(R u82 Z997 82),(R u56 Z2017 56),Z3614,(R u82 Z997 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u60 Z2233 60),Z3842,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u18 Z1297 18),Z2329,Z3895⟩,⟨Z544,(R u32 Z1503 32),(R u126 Z2788 126),Z4128⟩,⟨Z779,Z1866,Z3384,Z779⟩,⟨(R u69 Z1057 69),(R (R Z2112 u73 73) u97 97),Z3691,(R u69 Z1057 69)⟩⟩,⟨⟨Z306,(R Z1367 u59 59),Z2488,Z3930⟩,⟨Z614,(R u63 Z1572 63),(R (R Z2961 u123 123) u125 125),Z614⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1916 34),Z3491,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2158 98),Z3749,(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1406 32),(R (R Z2641 u119 119) u123 123),Z3971⟩,⟨Z654,Z1746,(R u63 Z3135 63),Z654⟩,⟨Z948,(R Z1982 u55 55),Z3559,Z948⟩,⟨(R u32 Z1187 32),(R Z2196 u59 59),Z3809,(R u32 Z1187 32)⟩⟩,⟨⟨Z497,Z1465,Z2708,Z4055⟩,⟨Z729,(R (R Z1796 u67 67) u97 97),(R u63 Z3246 63),Z729⟩,⟨(R u82 Z1007 82),Z2044,Z3619,(R u82 Z1007 82)⟩,⟨Z1239,(R (R Z2270 u112 112) u124 124),Z3849,Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z1259 u17 17),Z2297,Z3864⟩,⟨Z518,Z1471,(R Z2726 u55 55),Z4103⟩,⟨Z750,(R u98 Z1828 98),Z3321,Z750⟩,⟨(R u82 Z1012 82),Z2064,Z3637,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u82 Z1316 82),Z2364,Z3906⟩,⟨(R (R Z560 u67 67) u73 73),Z1534,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4153⟩,⟨(R u32 Z789 32),(R u69 Z1882 69),Z3452,(R u32 Z789 32)⟩,⟨(R u69 Z1069 69),(R u34 Z2119 34),Z3722,(R u69 Z1069 69)⟩⟩,⟨⟨Z320,(R Z1391 u123 123),Z2525,Z3944⟩,⟨Z622,(R u32 Z1623 32),(R (R Z2990 u50 50) u62 62),Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1937 98),Z3500,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1151 u55 55),Z2172,Z3773,(R Z1151 u55 55)⟩⟩,⟨⟨Z400,Z1423,Z2647,Z4017⟩,⟨(R Z667 u73 73),Z1764,(R u63 Z3140 63),(R Z667 u73 73)⟩,⟨(R (R Z966 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3577,(R (R Z966 u67 67) u81 81)⟩,⟨(R u32 Z1196 32),(R (R Z2217 u111 111) u123 123),Z3829,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1268,Z2307,Z3880⟩,⟨Z525,(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z4109⟩,⟨(R Z771 u95 95),(R u98 Z1838 98),Z3327,(R Z771 u95 95)⟩,⟨Z1038,Z2076,Z3649,Z1038⟩⟩,⟨⟨(R u69 Z275 69),(R u82 Z1328 82),(R Z2377 u112 112),Z3913⟩,⟨Z588,(R u126 Z1546 126),(R Z2935 u59 59),Z588⟩,⟨Z804,Z1892,Z3464,Z804⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3735,(R u18 Z1083 18)⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1395 32),Z2594,(R (R Z3952 u48 48) u112 112)⟩,⟨Z634,(R (R u32 Z1630 32) u64 64),(R u60 Z3086 60),Z634⟩,⟨Z926,(R u98 Z1948 98),Z3536,Z926⟩,⟨(R Z1176 u95 95),Z2179,Z3789,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z414 1),Z1452,(R u60 Z2656 60),Z4038⟩,⟨Z718,(R Z1769 u33 33),(R u128 (R u126 Z3217 126) 128),Z718⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3591,(R u18 Z971 18)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2223,Z3835,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1286 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3884⟩,⟨Z531,Z1500,(R u56 Z2757 56),Z4119⟩,⟨(R (R Z775 u95 95) u111 111),Z1852,Z3337,(R (R Z775 u95 95) u111 111)⟩,⟨Z1051,Z2093,Z3682,Z1051⟩⟩,⟨⟨Z288,(R Z1363 u59 59),(R u63 Z2399 63),Z3924⟩,⟨Z606,(R u63 (R u32 Z1563 32) 63),Z2958,Z606⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1899 u97 97),Z3471,(R (R Z826 u96 96) u112 112)⟩,⟨(R u82 Z1107 82),(R u98 Z2152 98),Z3742,(R u82 Z1107 82)⟩⟩,⟨⟨Z336,(R u60 (R u32 Z1401 32) 60),(R (R Z2619 u55 55) u59 59),Z3965⟩,⟨Z648,(R u98 Z1736 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z648⟩,⟨Z937,Z1965,Z3542,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2193 u59 59),Z3803,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),Z1456,(R (R (R Z2699 u114 114) u120 120) u124 124),Z4044⟩,⟨Z722,Z1789,(R u126 (R Z3228 u125 125) 126),Z722⟩,⟨(R u82 Z998 82),(R u56 Z2021 56),Z3616,(R u82 Z998 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2245 u48 48),Z3845,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u18 Z1299 18),(R (R Z2355 u48 48) u62 62),Z3896⟩,⟨Z545,(R u32 Z1512 32),(R u56 Z2872 56),Z4130⟩,⟨(R u32 Z780 32),(R (R Z1874 u5 5) u33 33),Z3385,(R u32 Z780 32)⟩,⟨Z1058,(R (R Z2114 u73 73) u97 97),Z3697,Z1058⟩⟩,⟨⟨Z308,Z1375,Z2499,(R (R Z3931 u48 48) u112 112)⟩,⟨Z616,(R u63 Z1573 63),(R (R Z2964 u123 123) u125 125),Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1917 34),Z3493,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,(R u98 Z2160 98),Z3756,Z1129⟩⟩,⟨⟨Z346,(R u60 (R u32 Z1407 32) 60),(R (R Z2642 u119 119) u123 123),(R (R Z3972 u48 48) u112 112)⟩,⟨(R u69 Z658 69),Z1751,(R u63 Z3136 63),(R u69 Z658 69)⟩,⟨Z950,(R Z1983 u55 55),Z3560,Z950⟩,⟨(R u56 Z1189 56),Z2198,Z3813,(R u56 Z1189 56)⟩⟩,⟨⟨Z498,Z1467,Z2710,(R (R Z4056 u48 48) u112 112)⟩,⟨Z735,(R u34 Z1801 34),(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64),Z735⟩,⟨(R u82 Z1008 82),(R (R Z2058 u112 112) u120 120),Z3620,(R u82 Z1008 82)⟩,⟨Z1247,(R (R Z2275 u112 112) u124 124),Z3854,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1260 u17 17),Z2299,Z3866⟩,⟨Z519,Z1473,Z2745,Z4104⟩,⟨Z751,(R u98 Z1829 98),Z3323,Z751⟩,⟨Z1023,Z2065,Z3639,Z1023⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u82 Z1319 82),(R u126 Z2365 126),Z3908⟩,⟨(R (R Z562 u67 67) u73 73),(R u126 Z1535 126),Z2912,Z4159⟩,⟨(R u32 Z791 32),Z1886,Z3460,(R u32 Z791 32)⟩,⟨(R Z1071 u81 81),(R u34 Z2122 34),Z3724,(R Z1071 u81 81)⟩⟩,⟨⟨(R Z322 u5 5),(R (R Z1392 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3945⟩,⟨Z628,(R u32 Z1627 32),(R u126 Z2997 126),Z628⟩,⟨Z917,(R u98 Z1942 98),Z3505,Z917⟩,⟨(R Z1153 u55 55),Z2174,Z3774,(R Z1153 u55 55)⟩⟩,⟨⟨Z401,Z1428,(R u60 (R u56 Z2652 56) 60),Z4022⟩,⟨Z671,Z1765,(R u128 (R u126 Z3214 126) 128),Z671⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2006 u111 111),Z3578,(R (R Z967 u67 67) u81 81)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2219 u111 111) u123 123),Z3830,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1274,Z2309,Z3881⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4111⟩,⟨(R Z772 u111 111),(R u98 Z1839 98),Z3328,(R Z772 u111 111)⟩,⟨(R (R Z1044 u5 5) u17 17),Z2077,Z3651,(R (R Z1044 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z277 69),(R u82 Z1332 82),(R u63 Z2394 63),Z3918⟩,⟨Z593,(R u63 (R u32 Z1557 32) 63),(R Z2938 u59 59),Z593⟩,⟨Z805,(R u69 Z1893 69),Z3465,Z805⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3737,(R u18 Z1087 18)⟩⟩,⟨⟨(R u69 Z330 69),(R u60 Z1398 60),Z2604,Z3956⟩,⟨(R Z640 u5 5),(R (R u32 Z1631 32) u64 64),(R u60 Z3087 60),(R Z640 u5 5)⟩,⟨Z934,Z1955,Z3538,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),Z2185,Z3791,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z415 1),Z1453,(R u60 (R u56 Z2664 56) 60),Z4039⟩,⟨Z719,Z1777,(R u128 (R u126 Z3218 126) 128),Z719⟩,⟨(R u18 Z972 18),Z2011,Z3596,(R u18 Z972 18)⟩,⟨Z1211,(R u60 Z2226 60),Z3837,Z1211⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3885⟩,⟨Z532,(R u32 Z1501 32),(R (R Z2778 u50 50) u62 62),(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),Z1854,Z3339,(R (R Z776 u95 95) u111 111)⟩,⟨(R u69 Z1052 69),Z2096,Z3686,(R u69 Z1052 69)⟩⟩,⟨⟨Z300,(R Z1364 u59 59),(R u63 Z2401 63),Z3928⟩,⟨Z612,(R u63 Z1569 63),(R (R Z2959 u123 123) u125 125),Z612⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1910 34),Z3488,(R (R Z827 u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R u98 Z2154 98),Z3745,(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 Z340 69),(R u60 Z1403 60),(R (R Z2620 u55 55) u59 59),Z3969⟩,⟨(R u69 Z652 69),(R u98 Z1739 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u69 Z652 69)⟩,⟨(R Z940 u17 17),Z1971,Z3543,(R Z940 u17 17)⟩,⟨Z1182,(R Z2194 u59 59),Z3805,Z1182⟩⟩,⟨⟨(R u1 Z423 1),Z1457,Z2700,Z4045⟩,⟨Z723,(R (R Z1794 u67 67) u97 97),(R u63 Z3239 63),Z723⟩,⟨(R u82 Z999 82),(R Z2033 u48 48),Z3617,(R u82 Z999 82)⟩,⟨Z1235,Z2253,Z3847,Z1235⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u18 Z1302 18),(R u126 Z2361 126),Z3897⟩,⟨Z548,(R u32 Z1514 32),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z4135 u48 48) u112 112)⟩,⟨Z782,(R (R Z1875 u5 5) u33 33),Z3424,Z782⟩,⟨(R u69 Z1063 69),(R (R Z2115 u73 73) u97 97),Z3706,(R u69 Z1063 69)⟩⟩,⟨⟨Z310,Z1381,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3934⟩,⟨Z617,(R u32 Z1617 32),Z2965,Z617⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),Z3495,(R u82 Z906 82)⟩,⟨Z1132,(R u98 Z2161 98),Z3763,Z1132⟩⟩,⟨⟨Z353,(R u32 Z1411 32),(R Z2644 u123 123),Z3975⟩,⟨(R u69 Z659 69),Z1752,(R u63 Z3137 63),(R u69 Z659 69)⟩,⟨Z952,(R Z1984 u55 55),Z3572,Z952⟩,⟨(R u32 Z1190 32),Z2200,Z3817,(R u32 Z1190 32)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1468,(R Z2721 u55 55),Z4059⟩,⟨Z747,(R u34 Z1810 34),Z3317,Z747⟩,⟨(R u82 Z1009 82),(R (R Z2061 u112 112) u120 120),Z3632,(R u82 Z1009 82)⟩,⟨Z1248,Z2276,Z3858,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1262,Z2300,Z3868⟩,⟨Z522,Z1481,(R (R Z2747 u119 119) u125 125),(R (R Z4105 u48 48) u112 112)⟩,⟨Z752,(R u98 Z1836 98),Z3324,Z752⟩,⟨Z1025,Z2067,Z3641,Z1025⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u82 Z1323 82),(R u126 Z2374 126),(R (R Z3909 u48 48) u112 112)⟩,⟨(R (R Z564 u67 67) u73 73),(R u126 Z1536 126),(R Z2933 u59 59),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z794 32),(R u69 Z1887 69),Z3462,(R u32 Z794 32)⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3726,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1393 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3949⟩,⟨Z630,(R (R u32 Z1628 32) u64 64),(R u126 Z2998 126),Z630⟩,⟨Z922,(R u98 Z1943 98),Z3521,Z922⟩,⟨(R Z1154 u55 55),Z2175,Z3784,(R Z1154 u55 55)⟩⟩,⟨⟨Z403,(R (R Z1442 u96 96) u124 124),(R u56 Z2653 56),(R (R Z4025 u48 48) u112 112)⟩,⟨Z677,Z1766,(R u128 (R u126 Z3215 126) 128),Z677⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3579,(R (R Z969 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),(R (R Z2221 u111 111) u123 123),Z3832,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1282 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3882⟩,⟨Z529,(R (R Z1497 u95 95) u125 125),Z2753,Z4114⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1840 98),Z3333,(R (R Z773 u95 95) u111 111)⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2089 u33 33),Z3665,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨(R u69 Z282 69),Z1341,(R u63 Z2396 63),Z3919⟩,⟨Z595,(R u63 (R u32 Z1560 32) 63),Z2946,Z595⟩,⟨Z808,(R u69 Z1894 69),Z3467,Z808⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3739,(R u18 Z1094 18)⟩⟩,⟨⟨Z334,(R u32 Z1399 32),(R (R Z2615 u55 55) u59 59),Z3963⟩,⟨(R u69 Z646 69),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u60 Z3091 60),(R u69 Z646 69)⟩,⟨Z935,Z1958,Z3539,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2191 u59 59),Z3792,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z417 1),Z1454,(R u60 (R u56 Z2665 56) 60),Z4040⟩,⟨Z720,Z1778,(R u128 (R u126 Z3219 126) 128),Z720⟩,⟨(R u18 Z983 18),(R u56 Z2014 56),Z3613,(R u18 Z983 18)⟩,⟨Z1214,(R u60 Z2231 60),Z3841,Z1214⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3886⟩,⟨Z536,(R u32 Z1502 32),(R u126 Z2787 126),Z4127⟩,⟨Z777,Z1860,Z3341,Z777⟩,⟨Z1053,Z2102,Z3688,Z1053⟩⟩,⟨⟨Z305,(R Z1366 u59 59),(R u63 Z2402 63),Z3929⟩,⟨Z613,(R u63 Z1571 63),(R (R Z2960 u123 123) u125 125),Z613⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1911 34),Z3489,(R (R Z828 u96 96) u112 112)⟩,⟨(R u82 Z1114 82),(R u98 Z2157 98),Z3746,(R u82 Z1114 82)⟩⟩,⟨⟨(R u69 Z341 69),(R u60 Z1404 60),Z2636,Z3970⟩,⟨(R u69 Z653 69),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u69 Z653 69)⟩,⟨(R Z941 u17 17),(R Z1979 u55 55),Z3553,(R Z941 u17 17)⟩,⟨(R u56 Z1186 56),(R Z2195 u59 59),Z3806,(R u56 Z1186 56)⟩⟩,⟨⟨(R u1 Z426 1),Z1464,Z2706,Z4053⟩,⟨Z724,(R (R Z1795 u67 67) u97 97),(R u63 Z3240 63),Z724⟩,⟨(R u82 Z1000 82),Z2041,Z3618,(R u82 Z1000 82)⟩,⟨Z1236,Z2258,Z3848,Z1236⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1303 18),Z2362,Z3901⟩,⟨Z557,Z1532,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u32 Z783 32),Z1880,Z3439,(R u32 Z783 32)⟩,⟨Z1064,(R (R Z2116 u73 73) u97 97),Z3716,Z1064⟩⟩,⟨⟨Z317,(R (R Z1389 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3935⟩,⟨Z618,(R u32 Z1618 32),(R u60 Z2968 60),Z618⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z3496,(R u82 Z907 82)⟩,⟨Z1135,Z2166,Z3765,Z1135⟩⟩,⟨⟨Z398,(R u60 (R u32 Z1412 32) 60),(R (R Z2645 u119 119) u123 123),Z3976⟩,⟨Z660,Z1754,(R u63 Z3138 63),Z660⟩,⟨Z961,Z1985,Z3574,Z961⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2205,Z3823,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1469,(R Z2722 u55 55),Z4060⟩,⟨Z748,(R u98 Z1826 98),Z3318,Z748⟩,⟨(R u82 Z1010 82),(R (R Z2062 u112 112) u120 120),Z3633,(R u82 Z1010 82)⟩,⟨Z1251,Z2281,Z3860,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
