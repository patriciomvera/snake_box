import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2520702 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3539297) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 106115557105825) (lf 126459139874978)) (node (node (lf 87420906365063) (lf 548888) (lf 87420906365063) (lf 87420906365063)) (lf 15906218155) (lf 14832738507) (lf 925799)) (node (node (lf 118209782145171) (lf 1335402) (lf 118209782145171) (lf 118209782145171)) (lf 133602945163411) (lf 14832836821) (lf 9298276040562678857908)) (node (node (lf 88521357615247) (lf 15435874382) (lf 88521357615247) (lf 88521357615247)) (lf 1116998273120764072) (lf 9224371956382669815962) (lf 3375389))) (node (node (node (lf 4765048839) (lf 3424627) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 1876173) (lf 128108608413863)) (node (node (lf 7674566190327676371080) (lf 100066027552796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524510375) (lf 53331750412361) (lf 132506789224625)) (node (node (lf 32437673615379) (lf 136351119769646) (lf 32437673615379) (lf 32437673615379)) (lf 12685058227) (lf 119311441649815) (lf 16980599003)) (node (node (lf 35736342749213) (lf 14630559834) (lf 35736342749213) (lf 35736342749213)) (lf 1126003273486450858) (lf 139103053766869) (lf 3326251))) (node (node (node (lf 2885787659) (lf 3391869) (lf 2885787659) (lf 2885787659)) (lf 12416524455) (lf 5973352521) (lf 136904835915977)) (node (node (lf 12013707411) (lf 100066161770526) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 1080978823225868432) (lf 134706483716275)) (node (node (lf 120407194820747) (lf 12482797626) (lf 120407194820747) (lf 120407194820747)) (lf 101717107957911) (lf 53332287332377) (lf 139105067049149)) (node (node (lf 53330676293657) (lf 868453) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 9298154428528259072156) (lf 3375425))) (node (node (node (lf 95117487743115) (lf 119856431841296) (lf 95117487743115) (lf 95117487743115)) (lf 837765199746654370) (lf 58829979639883) (lf 7181262891)) (node (node (lf 116560313360530) (lf 11678277678) (lf 116560313360530) (lf 116560313360530)) (lf 132504104607889) (lf 981902380739747986) (lf 112434676543674628493180980)) (node (node (lf 121508719730843) (lf 15369502784) (lf 121508719730843) (lf 121508719730843)) (lf 35737953443865) (lf 1117015867454554312) (lf 3293443)) (node (node (lf 1008911880453062800) (lf 16643981418) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 139100905971869) (lf 123710025212113) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (lf 1876149) (lf 106115489988768) (lf 893029)) (node (node (lf 96217938911367) (lf 15033171992) (lf 96217938911367) (lf 96217938911367)) (lf 12684992653) (lf 14027432077) (lf 876623)) (node (node (lf 118209782145159) (lf 16644333688) (lf 118209782145159) (lf 118209782145159)) (lf 8929043885775664726162) (lf 14832803989) (lf 1693419988130267192)) (node (node (lf 122606352326799) (lf 16643981390) (lf 122606352326799) (lf 122606352326799)) (lf 1414163272303001642) (lf 68725987057755) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (lf 8486322024707362447522) (lf 47834058006599) (lf 1044962122311188646)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 792729753094504590) (lf 53331750395921) (lf 132506722107568)) (node (node (lf 85232590957988797898440714) (lf 12214452278) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 16443187381) (lf 122609976533143) (lf 16846119099)) (node (node (lf 53328528793625) (lf 131956025983066) (lf 53328528793625) (lf 53328528793625)) (lf 1126002723126591642) (lf 139103053766813) (lf 3326259))) (node (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (lf 11879653513) (lf 7047028745) (lf 136905372803241)) (node (node (lf 14161207443) (lf 10603839518) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 63228026216531) (lf 138005018468531)) (node (node (lf 8043492070650799079562) (lf 123157785346106) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 101167352135846) (lf 123709622509781) (lf 139104127525053)) (node (node (lf 123705863954589) (lf 16242221170) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 14967070935) (lf 3522881))) (node (node (node (lf 918828891648401546) (lf 9664544784) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 120410282221707) (lf 68726792478765)) (node (node (lf 30238650343447) (lf 12886237248) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 1744981) (lf 136905641320629)) (node (node (lf 8117288054694580748428) (lf 133053792796736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288719541) (lf 1558296054712647706) (lf 3514795)) (node (node (lf 417827) (lf 136355683172466) (lf 417827) (lf 417827)) (lf 9298023808194401632412) (lf 123710025113761) (lf 3539287)))) (node (node (node (node (lf 1006706695) (lf 3359083) (lf 1006706695) (lf 1006706695)) (lf 30239724199943) (lf 680003) (lf 1941733)) (node (node (lf 783713206245908614) (lf 868376) (lf 783713206245908614) (lf 783713206245908614)) (lf 26941189349415) (lf 5436465227) (lf 647215)) (node (node (lf 48932092911641) (lf 105564793733166) (lf 48932092911641) (lf 48932092911641)) (lf 3825639475) (lf 1540279456911474758) (lf 136905641238713)) (node (node (lf 720663361889681550) (lf 15369683030) (lf 720663361889681550) (lf 720663361889681550)) (lf 103916399648939) (lf 68725987057749) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 127008023060679) (lf 66527500755017)) (node (node (lf 3422724115) (lf 126454307012636) (lf 3422724115) (lf 3422724115)) (lf 96218677297294) (lf 123709085556881) (lf 1666395641519816786)) (node (node (lf 120407194837147) (lf 15369420854) (lf 120407194837147) (lf 120407194837147)) (lf 9002857885867424759956) (lf 999917878962077846) (lf 1711436585663037532)) (node (node (lf 18143888220177) (lf 15369764960) (lf 18143888220177) (lf 18143888220177)) (lf 68723839311931) (lf 123709890863261) (lf 3506487))) (node (node (node (lf 11476787339) (lf 86871082516496) (lf 11476787339) (lf 11476787339)) (lf 15637749897) (lf 14564335817) (lf 9150634525732254580904)) (node (node (lf 7748434236364146507923) (lf 10604027934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607919) (lf 120410953392339) (lf 1099011914909499570)) (node (node (lf 8043618172539877081226) (lf 12483117114) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1515577) (lf 136903762043081) (lf 1139548160517701820)) (node (node (lf 106113677893777) (lf 16913309820) (lf 106113677893777) (lf 106113677893777)) (lf 103916399599773) (lf 1843297) (lf 3293509))) (node (node (node (lf 25840603766799) (lf 10469212184) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 5436448843) (lf 139104396091597)) (node (node (lf 30238650327059) (lf 14362632278) (lf 30238650327059) (lf 30238650327059)) (lf 92487031319405306755432466) (lf 7852466261) (lf 139104933028053)) (node (node (lf 8117414157133615890572) (lf 14630469699) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614297257) (lf 122610379350171) (lf 3244303)) (node (lf 1466531) (lf 11806208974138999439392) (lf 1013431976714764496) (lf 3490139)))) (node (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (lf 127005338443943) (lf 1679561) (lf 57731273252903)) (node (node (lf 114908697059469) (lf 16912449560) (lf 114908697059469) (lf 114908697059469)) (lf 3288719375) (lf 5302214671) (lf 7583965233)) (node (node (lf 32437673631771) (lf 15369355310) (lf 32437673631771) (lf 32437673631771)) (lf 7852204085) (lf 122610110882003) (lf 136905574121656)) (node (node (lf 999886538786652302) (lf 133055269191766) (lf 999886538786652302) (lf 999886538786652302)) (lf 102816351084699) (lf 123709890978005) (lf 3260709))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (lf 3288670217) (lf 1646665) (lf 108807456308923179341512744)) (node (node (lf 5570256915) (lf 136349911810076) (lf 5570256915) (lf 5570256915)) (lf 62125695688721) (lf 132505178546321) (lf 138005152948451)) (node (node (lf 120409073885339) (lf 133053121708086) (lf 120409073885339) (lf 120409073885339)) (lf 1396146674501828630) (lf 53332287348761) (lf 139105067245805)) (node (node (lf 53328528777233) (lf 133055940280416) (lf 53328528777233) (lf 53328528777233)) (lf 35738221977629) (lf 9298167940976811344076) (lf 3440955))) (node (node (node (lf 13624500363) (lf 102264245534736) (lf 13624500363) (lf 13624500363)) (lf 90068884478223274941366282) (lf 14564270217) (lf 7315742763)) (node (node (lf 10182981059645553156114) (lf 131951999451166) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132503030833297) (lf 133605361377491) (lf 66528306159701)) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279136297) (lf 1008925627905638600) (lf 3162371)) (node (node (lf 864779649745649808) (lf 136354877866086) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472885) (lf 1585320401323032608) (lf 3342667))) (node (node (node (lf 43433863667727) (lf 11677319192) (lf 43433863667727) (lf 43433863667727)) (lf 7315234829) (lf 5436448781) (lf 1135039063399366828)) (node (node (lf 47832447049751) (lf 15033720928) (lf 47832447049751) (lf 47832447049751)) (lf 102816485367955) (lf 14564368595) (lf 9298276040563618513108)) (node (node (lf 1288047087694594062) (lf 14630469710) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 9150449853405433594024) (lf 8191345281055680184474) (lf 3424537)) (node (lf 1384611) (lf 1441187618644951072) (lf 1013430876934635680) (lf 3408225))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 106115288670369) (lf 133056209641634)) (node (node (lf 96216999387271) (lf 639000) (lf 96216999387271) (lf 96216999387271)) (lf 12685025453) (lf 15906480331) (lf 925775)) (node (node (lf 100615985488007) (lf 16107462768) (lf 100615985488007) (lf 100615985488007)) (lf 133603213598867) (lf 16443449557) (lf 2039929)) (node (node (lf 122606352326811) (lf 868430) (lf 122606352326811) (lf 122606352326811)) (lf 1531963) (lf 1810525) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 1876181) (lf 127008828350631)) (node (node (lf 7674638247921714299016) (lf 102265050841116) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524510351) (lf 62128917192783) (lf 132506990739664)) (node (node (lf 32437673615371) (lf 138550143057966) (lf 32437673615371) (lf 32437673615371)) (lf 16443154611) (lf 122609976631495) (lf 16980598971)) (node (node (lf 53328528793629) (lf 15369715802) (lf 53328528793629) (lf 53328528793629)) (lf 1126003273486450842) (lf 121510733455517) (lf 3162419))) (node (node (node (lf 1812062219) (lf 3416479) (lf 1812062219) (lf 1812062219)) (lf 11342766217) (lf 7047094345) (lf 136904835915945)) (node (node (lf 14161191059) (lf 102265185058846) (lf 14161191059) (lf 14161191059)) (lf 106114751783085) (lf 1728595) (lf 134706483585203)) (node (node (lf 120409073901723) (lf 12482887738) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 66526963769417) (lf 139104664527069)) (node (node (lf 53330676293649) (lf 1876074) (lf 53330676293649) (lf 53330676293649)) (lf 68723570745373) (lf 15101321435) (lf 3408193))) (node (node (node (lf 112709673787531) (lf 123154966773776) (lf 112709673787531) (lf 112709673787531)) (lf 783720904639398026) (lf 50033081278475) (lf 13355929156955920744490)) (node (node (lf 116560313417877) (lf 12215148598) (lf 116560313417877) (lf 116560313417877)) (lf 7084346957107568115856) (lf 1089988771796639890) (lf 112434676557187076642734132)) (node (node (lf 103914654638229) (lf 126456722931776) (lf 103914654638229) (lf 103914654638229)) (lf 66524816023593) (lf 1794139) (lf 3326211)) (node (node (lf 1335331) (lf 16912449642) (lf 1335331) (lf 1335331)) (lf 139100905906333) (lf 123710025212065) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (lf 1026919682631073954) (lf 106115221553312) (lf 958565)) (node (node (lf 711647915559436422) (lf 827416) (lf 711647915559436422) (lf 711647915559436422)) (lf 15906349229) (lf 15906611405) (lf 876591)) (node (node (lf 819742003734659206) (lf 16912449571) (lf 819742003734659206) (lf 819742003734659206)) (lf 8929061900174174208146) (lf 16443416725) (lf 1693419988130136120)) (node (node (lf 87421577519247) (lf 16912449614) (lf 87421577519247) (lf 87421577519247)) (lf 1414163272303001626) (lf 53332555816989) (lf 3408159))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 56630687948871) (lf 127558852591782)) (node (node (lf 1204243) (lf 119857237147676) (lf 1204243) (lf 1204243)) (lf 96768768688294) (lf 53331750363153) (lf 1085497268139327664)) (node (node (lf 87421711769747) (lf 117659958689846) (lf 87421711769747) (lf 87421711769747)) (lf 12685058197) (lf 999917878962176198) (lf 1135045111048782010)) (node (node (lf 35736342749201) (lf 133055537627226) (lf 35736342749201) (lf 35736342749201)) (lf 1548349) (lf 139103322218709) (lf 3359031))) (node (node (node (lf 10403029131) (lf 3383707) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 14027399367) (lf 132506789159081)) (node (node (lf 12013756563) (lf 117658348077086) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 50033618214931) (lf 1126034063570518226)) (node (node (lf 8043618172539944263826) (lf 12483076154) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 101167352135830) (lf 136903762043093) (lf 1139548161054703836)) (node (node (lf 106113677910161) (lf 16643981413) (lf 106113677910161) (lf 106113677910161)) (lf 139101174472891) (lf 14967070879) (lf 3547567))) (node (node (node (lf 918828892453707914) (lf 131951059927056) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 14631403723) (lf 68727060930637)) (node (node (lf 47830836387863) (lf 1335363) (lf 47830836387863) (lf 47830836387863)) (lf 63225878470707) (lf 6241820755) (lf 139104664576213)) (node (node (lf 8117414157133615939732) (lf 136352327729216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 1558296054712582170) (lf 3547567)) (node (node (lf 811043) (lf 138555109113976) (lf 811043) (lf 811043)) (lf 9298010295745849426076) (lf 123709890961617) (lf 3359067)))) (node (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 811075) (lf 2007269)) (node (node (lf 44533509398543) (lf 16107044888) (lf 44533509398543) (lf 44533509398543)) (lf 3288719403) (lf 5436465223) (lf 1974385)) (node (node (lf 84628054252200188107210772) (lf 11677581358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3557187605) (lf 1540279456911474710) (lf 136905641107641)) (node (node (lf 999887088878043286) (lf 126458199326806) (lf 999887088878043286) (lf 999887088878043286)) (lf 138001394393267) (lf 53332555767837) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 22541666230281) (lf 22541666230281)) (lf 3825541159) (lf 127008023044231) (lf 66527500754985)) (node (node (lf 5570207763) (lf 10469851164) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 102814874558611) (lf 126456051843126) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 999917328870719638) (lf 1711436585663037500)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 139103322218653) (lf 3522871))) (node (node (node (lf 13624270987) (lf 10939924496) (lf 13624270987) (lf 13624270987)) (lf 1400875) (lf 15638077641) (lf 9150666052578913616040)) (node (node (lf 1220629) (lf 15369224222) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 133605092925651) (lf 1126033512673722546)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 136904298930389) (lf 1139544861982818492)) (node (node (lf 123705863938193) (lf 15435907174) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021037) (lf 1585320401323098192) (lf 3342661))) (node (node (node (lf 43432789811215) (lf 10603446296) (lf 43432789811215) (lf 43432789811215)) (lf 3288702989) (lf 7315497035) (lf 139104396091565)) (node (node (lf 47832446984211) (lf 14630469667) (lf 47832446984211) (lf 47832446984211)) (lf 102816619602099) (lf 5973385237) (lf 139104933028021)) (node (node (lf 1302559) (lf 15033172035) (lf 1302559) (lf 1302559)) (lf 136902151184565) (lf 121510733439131) (lf 3178773)) (node (lf 1859747) (lf 1441187618913452080) (lf 1013431976714764448) (lf 3539291)))) (node (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (lf 100616656707719) (lf 1745097) (lf 6913024039)) (node (node (lf 97317584773263) (lf 86871887822876) (lf 97317584773263) (lf 97317584773263)) (lf 3154468903) (lf 5302181903) (lf 132507057856721)) (node (node (lf 50029859676187) (lf 126455514972206) (lf 50029859676187) (lf 50029859676187)) (lf 4094074901) (lf 119311441748119) (lf 136905573990584)) (node (node (lf 1318945) (lf 136353804124246) (lf 1318945) (lf 1318945)) (lf 138001260109995) (lf 123709890977997) (lf 3326245))) (node (node (node (lf 109962438189190) (lf 3187075) (lf 109962438189190) (lf 109962438189190)) (lf 7046832169) (lf 5436416071) (lf 136905372803303)) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (lf 35737416605713) (lf 132506252353681) (lf 138005152948435)) (node (node (lf 102815008776339) (lf 136351656640566) (lf 102815008776339) (lf 102815008776339)) (lf 1396146674501730326) (lf 66526426882121) (lf 139105067245789)) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 8265136760400524181660) (lf 3506491))) (node (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 15638012041) (lf 59930564976683)) (node (node (lf 99516339626131) (lf 133051511095326) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 120410953375891) (lf 68727597867093)) (node (node (lf 85837127663781805736280076) (lf 12885540928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524279136281) (lf 1117015867454570708) (lf 3187075)) (node (node (lf 1008894837821505680) (lf 138553901154406) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115557073053) (lf 1585320401054597152) (lf 3162451))) (node (node (node (lf 81605370723237347941498886) (lf 12214255640) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879686315) (lf 7315628109) (lf 1080994217999302828)) (node (node (lf 47832446984199) (lf 1876131) (lf 47832446984199) (lf 47832446984199)) (lf 133603213615283) (lf 14832804051) (lf 9298276040563618513076)) (node (node (lf 1288047087694561294) (lf 15033172046) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1116998273120780468) (lf 9224371956933029675162) (lf 3490073)) (node (lf 1417379) (lf 11806208974138999439392) (lf 1859683) (lf 3440993))))) (node (node (node (node (node (lf 1204359) (lf 3228003) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 106115490054320) (lf 827491)) (node (node (lf 96217938927759) (lf 14362001432) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 14832771277) (lf 925743)) (node (node (lf 118208171532423) (lf 16241279011) (lf 118208171532423) (lf 118208171532423)) (lf 6863008549520194945170) (lf 14564368533) (lf 66528305946681)) (node (node (lf 88521357582479) (lf 16107044942) (lf 88521357582479) (lf 88521357582479)) (lf 33539064487979) (lf 53332555817045) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3539315) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 125358554317000) (lf 127558852821190)) (node (node (lf 7674638256168252850316) (lf 105563585773596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524477583) (lf 53331750412305) (lf 132506990739632)) (node (node (lf 50029859659787) (lf 102266795671606) (lf 50029859659787) (lf 50029859659787)) (lf 12685090997) (lf 122609976631447) (lf 16846315739)) (node (node (lf 18144022437905) (lf 126458467762266) (lf 18144022437905) (lf 18144022437905)) (lf 1126003273486385306) (lf 139103053766861) (lf 3277107))) (node (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (lf 15637749927) (lf 5436416009) (lf 128108608430249)) (node (node (lf 10403111059) (lf 105563719991326) (lf 10403111059) (lf 10403111059)) (lf 97318524526737) (lf 50033618231379) (lf 138005018599635)) (node (node (lf 120409073868947) (lf 117660227125306) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 53332287234073) (lf 139104664527037)) (node (node (lf 88521357631633) (lf 16108003440) (lf 88521357631633) (lf 88521357631633)) (lf 106115557187765) (lf 15101321431) (lf 3440961))) (node (node (node (lf 112710479093899) (lf 15369109520) (lf 112710479093899) (lf 112710479093899)) (lf 837764100167843978) (lf 58829979607051) (lf 1941613)) (node (node (lf 1237015) (lf 12482723875) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 1089990970819895442) (lf 139104933028083)) (node (node (lf 121508719763613) (lf 12885770304) (lf 121508719763613) (lf 121508719763613)) (lf 66524816023577) (lf 51133398212635) (lf 3350935)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 7084401006900703232156) (lf 123710025179345) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 581699) (lf 1876195)) (node (node (lf 783705509597364358) (lf 1875992) (lf 783705509597364358) (lf 783705509597364358)) (lf 8707709976289488486540) (lf 14832738445) (lf 843855)) (node (node (lf 963857191810515078) (lf 16912769148) (lf 963857191810515078) (lf 963857191810515078)) (lf 8929061901273685835922) (lf 9003002018649834406036) (lf 1693419987324829752)) (node (node (lf 122606218076311) (lf 119861129461846) (lf 122606218076311) (lf 122606218076311)) (lf 1414163272302936090) (lf 68725718605901) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 8486322021408760414342) (lf 47834057990151) (lf 127008761233574)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (lf 96768768688270) (lf 62128917192721) (lf 1990771)) (node (node (lf 87421711769739) (lf 119858981978166) (lf 87421711769739) (lf 87421711769739)) (lf 16443220149) (lf 999917878962176150) (lf 2072701)) (node (node (lf 53328528793617) (lf 136354072559706) (lf 53328528793617) (lf 53328528793617)) (lf 35738222026805) (lf 123709890928797) (lf 3408183))) (node (node (node (lf 11476770955) (lf 9663873040) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 14564270279) (lf 136904835670185)) (node (node (lf 14161240211) (lf 119857371365406) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 102158438002440724053245970) (lf 1126034063570518194)) (node (node (lf 8043618172539944263818) (lf 15369453626) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 101167352037526) (lf 123709622509769) (lf 1139548161054703804)) (node (node (lf 123705863954577) (lf 16644874360) (lf 123705863954577) (lf 123705863954577)) (lf 103916399665309) (lf 14967038111) (lf 3178821))) (node (node (node (lf 918828892453732493) (lf 136349106503696) (lf 918828892453732493) (lf 918828892453732493)) (lf 3020251149) (lf 13691871370) (lf 68727060930605)) (node (node (lf 47830433718279) (lf 639011) (lf 47830433718279) (lf 47830433718279)) (lf 63225610002451) (lf 7852433491) (lf 139104664576181)) (node (node (lf 8117414157133615939724) (lf 138551351017536) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288719529) (lf 1558295504352788506) (lf 3383707)) (node (lf 1368227) (lf 9298023808193998979228) (lf 123709890896033) (lf 3391835)))) (node (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 630857) (lf 1892455)) (node (node (lf 44533509398541) (lf 16241279000) (lf 44533509398541) (lf 44533509398541)) (lf 26941189316623) (lf 5436465167) (lf 7584161873)) (node (node (lf 84628054252200188107210760) (lf 119858445107246) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852171315) (lf 1540279456911376406) (lf 136904835801273)) (node (node (lf 999887088878043278) (lf 14362165334) (lf 999887088878043278) (lf 999887088878043278)) (lf 103916399583387) (lf 68725987057741) (lf 3195173))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (lf 7046766631) (lf 117661167575174) (lf 66528037642313)) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 132506252353737) (lf 1666395641519685682)) (node (node (lf 120407060603027) (lf 12214681654) (lf 120407060603027) (lf 120407060603027)) (lf 11437233557518980268054) (lf 1777753) (lf 1711436585662906428)) (node (node (lf 53328528777241) (lf 15033253984) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 139103053717661) (lf 3359035))) (node (node (node (lf 11476885643) (lf 95667175669776) (lf 11476885643) (lf 11476885643)) (lf 32438747504683) (lf 14027399305) (lf 7315742819)) (node (node (lf 15944596496403) (lf 126454441230366) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766673) (lf 118211795902611) (lf 2007157)) (node (node (lf 51129237069845) (lf 133053390143546) (lf 51129237069845) (lf 51129237069845)) (lf 35737953558553) (lf 136904298930377) (lf 2056415)) (node (node (lf 123708011454621) (lf 131956831289446) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 12986944727638820388896) (lf 3162439))) (node (node (node (lf 43433863553039) (lf 286744) (lf 43433863553039) (lf 43433863553039)) (lf 7315267629) (lf 6241787981) (lf 132507057627309)) (node (node (lf 30238650327047) (lf 14631067738) (lf 30238650327047) (lf 30238650327047)) (lf 100617462112403) (lf 6241820693) (lf 136905641074869)) (node (node (lf 10551681742394114621454) (lf 868419) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 136902151184553) (lf 122610245066907) (lf 3277077)) (node (lf 434221) (lf 1441187618913452064) (lf 1013431976714698912) (lf 3318163)))) (node (node (node (node (lf 2617434119) (lf 3359091) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 1876169) (lf 128108608643271)) (node (node (lf 114909770817679) (lf 10940022812) (lf 114909770817679) (lf 114909770817679)) (lf 3154468879) (lf 1712209) (lf 132507057856689)) (node (node (lf 50029725442067) (lf 11677810734) (lf 50029725442067) (lf 50029725442067)) (lf 7852171285) (lf 122610110881991) (lf 136904768684216)) (node (node (lf 18144022470681) (lf 138552827412566) (lf 18144022470681) (lf 18144022470681)) (lf 138001260044443) (lf 139103322218715) (lf 3162407))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 7047028807) (lf 132506789404873)) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (lf 35737416572945) (lf 1080987069898653896) (lf 138005152948403)) (node (node (lf 120407194820755) (lf 138550679928886) (lf 120407194820755) (lf 120407194820755)) (lf 1396146124410372118) (lf 66526426882073) (lf 139105067180253)) (node (node (lf 35736342700049) (lf 138553498501216) (lf 35736342700049) (lf 35736342700049)) (lf 35738221912093) (lf 9298167940976811344028) (lf 3522875))) (node (node (node (lf 1155085) (lf 9664315408) (lf 1155085) (lf 1155085)) (lf 96218878664843) (lf 50033081294923) (lf 7181459531)) (node (node (lf 117110136348821) (lf 136350046027806) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 133605092909203) (lf 68727597867061)) (node (node (lf 121506840682651) (lf 119859653066816) (lf 121506840682651) (lf 121506840682651)) (lf 35737953542169) (lf 1117012018962530504) (lf 3227907)) (node (node (lf 1008911880453079196) (lf 16107044970) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139101174472877) (lf 12986944727638820388896) (lf 3277139))) (node (node (node (lf 87420906365067) (lf 12482723864) (lf 87420906365067) (lf 87420906365067)) (lf 12684992683) (lf 7315496973) (lf 1135037413527748780)) (node (node (lf 100615985488019) (lf 15436374118) (lf 100615985488019) (lf 100615985488019)) (lf 102816619585683) (lf 16443416787) (lf 9150688575524852891828)) (node (node (lf 1288046537603203086) (lf 827470) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1116994424628740264) (lf 9224371956933029609626) (lf 3522841)) (node (lf 1482915) (lf 106115557171377) (lf 63229100089443) (lf 3490145))))) (node (node (node (node (node (lf 1335431) (lf 3342691) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 106115490054304) (lf 860261)) (node (node (lf 96217938911371) (lf 14630469656) (lf 96217938911371) (lf 96217938911371)) (lf 15906250925) (lf 15906513101) (lf 876647)) (node (node (lf 118209782210711) (lf 16241680498) (lf 118209782210711) (lf 118209782210711)) (lf 8929061901273753084066) (lf 16443482325) (lf 1693419988130267224)) (node (node (lf 122606352326807) (lf 16241279054) (lf 122606352326807) (lf 122606352326807)) (lf 33539064487963) (lf 53332555817037) (lf 3522845))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 1630279) (lf 127558852821158)) (node (node (lf 7674638256168252850312) (lf 10469621788) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96218744414351) (lf 62127843434513) (lf 132506990543024)) (node (node (lf 50031738740763) (lf 105565330604086) (lf 50031738740763) (lf 50031738740763)) (lf 12416622741) (lf 118211661586583) (lf 16846315707)) (node (node (lf 35736342749209) (lf 14630600794) (lf 35736342749209) (lf 35736342749209)) (lf 9224218816401005428890) (lf 121510733389981) (lf 3309875))) (node (node (node (lf 5033385995) (lf 3506557) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 7047159881) (lf 136905372803273)) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 63228026200147) (lf 138005018599603)) (node (node (lf 120409073868939) (lf 119859250413626) (lf 120409073868939) (lf 120409073868939)) (lf 828762948696850582) (lf 66526963769369) (lf 139104664395965)) (node (node (lf 106113677910173) (lf 16241279077) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 15101321375) (lf 3506497))) (node (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 99740291179273090748661770) (lf 68727060930667)) (node (node (lf 17044108140563) (lf 12483584058) (lf 17044108140563) (lf 17044108140563)) (lf 8855301943827363070096) (lf 1089990970954113170) (lf 136905641320661)) (node (node (lf 6936696433977169445004) (lf 131954281152576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 66524279021593) (lf 1558296054712647754) (lf 3449251)) (node (node (lf 352291) (lf 138554572243056) (lf 352291) (lf 352291)) (lf 9298023808194401697948) (lf 123710025179297) (lf 3490135)))) (node (node (node (node (lf 89070240874630) (lf 3342697) (lf 89070240874630) (lf 89070240874630)) (lf 30239724216359) (lf 614467) (lf 1908965)) (node (node (lf 783713206245908618) (lf 15435874328) (lf 783713206245908618) (lf 783713206245908618)) (lf 1433647) (lf 15906480269) (lf 843823)) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (lf 1482805) (lf 1761367) (lf 136905641238745)) (node (node (lf 122606218076303) (lf 123159664394326) (lf 122606218076303) (lf 122606218076303)) (lf 1414162721943142426) (lf 68725718605853) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 1812111379) (lf 15369207836) (lf 1812111379) (lf 1812111379)) (lf 96768768655502) (lf 132506252353741) (lf 64329148424243)) (node (node (lf 102815008792731) (lf 123157516910646) (lf 102815008792731) (lf 102815008792731)) (lf 16443154581) (lf 972895731106496662) (lf 68727329235005)) (node (node (lf 53330676293663) (lf 138553095848026) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 139103322218701) (lf 3424567))) (node (node (node (lf 10403045515) (lf 85771570872336) (lf 10403045515) (lf 10403045515)) (lf 15637881001) (lf 15638012103) (lf 8855486620552901755048)) (node (node (lf 14161436819) (lf 123155906297886) (lf 14161436819) (lf 14161436819)) (lf 106114751783057) (lf 102158438020455122562727954) (lf 1126034063570387122)) (node (node (lf 8043618171440365453450) (lf 126456320278586) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 100617260679318) (lf 136904298930391) (lf 1139548161054572732)) (node (node (lf 123708011454623) (lf 16912449637) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 1008928926708973726) (lf 3260741))) (node (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 7315234859) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 47832447000599) (lf 1335374) (lf 47832447000599) (lf 47832447000599)) (lf 92487031301390908245950482) (lf 5704933397) (lf 134706483601589)) (node (node (lf 8117414155484147122316) (lf 639043) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136902151184567) (lf 122610379350227) (lf 3260681)) (node (lf 1400995) (lf 1581121) (lf 123709622460577) (lf 3440987)))) (node (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 11953940565911115726914) (lf 7047274535)) (node (node (lf 44533509398537) (lf 16643981336) (lf 44533509398537) (lf 44533509398537)) (lf 3288719399) (lf 5302214727) (lf 7584161841)) (node (node (lf 1269787) (lf 123156980039726) (lf 1269787) (lf 1269787)) (lf 4094107701) (lf 1540278906820018198) (lf 136905574121688)) (node (node (lf 999887088878010510) (lf 131955757547606) (lf 999887088878010510) (lf 999887088878010510)) (lf 138001394393259) (lf 68725987057693) (lf 3227941))) (node (node (node (lf 9740205152083120300038) (lf 3506553) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825606697) (lf 126457260597382) (lf 66528037642281)) (node (node (lf 3422773267) (lf 133051376877596) (lf 3422773267) (lf 3422773267)) (lf 62126769446959) (lf 123709085524113) (lf 1666395090623021106)) (node (node (lf 102814874558603) (lf 131953610063926) (lf 102814874558603) (lf 102814874558603)) (lf 1396146674501828646) (lf 66526963769431) (lf 1711436585126035516)) (node (node (lf 35736342732817) (lf 131956428636256) (lf 35736342732817) (lf 35736342732817)) (lf 68723570860061) (lf 139103053652125) (lf 3391803))) (node (node (node (lf 13624369291) (lf 100065222246416) (lf 13624369291) (lf 13624369291)) (lf 58827831894059) (lf 15638143177) (lf 7315742795)) (node (node (lf 46731190542357) (lf 10604068894) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 133605361361107) (lf 68727597867123)) (node (node (lf 85835946946058649289785356) (lf 136351925076026) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 66524816023607) (lf 9150593986187843240136) (lf 2048222)) (node (node (lf 123708011454609) (lf 133056342933606) (lf 123708011454609) (lf 123708011454609)) (lf 106115557138589) (lf 1585320401323098144) (lf 3342663))) (node (node (node (lf 43432789794827) (lf 1335320) (lf 43432789794827) (lf 43432789794827)) (lf 7315365933) (lf 7315529805) (lf 139104127393965)) (node (node (lf 47830836371463) (lf 15033172003) (lf 47830836371463) (lf 47830836371463)) (lf 133602945179827) (lf 7852433429) (lf 139104664330421)) (node (node (lf 1288047087694594070) (lf 14362001486) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 864792845495992488) (lf 9224371956933029675210) (lf 3375385)) (node (lf 10773348927599370633250) (lf 1441187618913386528) (lf 1013431976446263456) (lf 3375457)))) (node (node (node (node (lf 4764917767) (lf 3391859) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 1745101) (lf 128108608643239)) (node (node (lf 6493974569610265067656) (lf 95667980976156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 53331750412365) (lf 132507057660081)) (node (node (lf 50031738724379) (lf 131953073193006) (lf 50031738724379) (lf 50031738724379)) (lf 12416622771) (lf 122610110881943) (lf 16980599027)) (node (node (lf 18144022470673) (lf 123159932829786) (lf 18144022470673) (lf 18144022470673)) (lf 846779546229620890) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (lf 11879653543) (lf 4899528713) (lf 132506789404841)) (node (node (lf 10403094675) (lf 95668115193886) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 1008921229187940496) (lf 134706483716307)) (node (node (lf 102815008776331) (lf 105565599039546) (lf 102815008776331) (lf 102815008776331)) (lf 101717107957927) (lf 66526963769429) (lf 139105067180221)) (node (node (lf 53328528744465) (lf 15436914790) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311917) (lf 9298167940976811278492) (lf 3350935))) (node (node (node (lf 42333143965709) (lf 117657408552976) (lf 42333143965709) (lf 42333143965709)) (lf 102816082649227) (lf 58829979623499) (lf 7181459499)) (node (node (lf 116558702747794) (lf 138549069316126) (lf 116558702747794) (lf 116558702747794)) (lf 132503030800529) (lf 133605361344659) (lf 112434528969722038816768052)) (node (node (lf 103914386186381) (lf 123158187999296) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023605) (lf 1117015867454570696) (lf 3285391)) (node (node (lf 1008911880453079184) (lf 16241279082) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 139101174472861) (lf 123710025212121) (lf 3342675))) (node (node (node (lf 96216999387275) (lf 12885426200) (lf 96216999387275) (lf 96216999387275)) (lf 11611234445) (lf 14027432139) (lf 925803)) (node (node (lf 118208171532435) (lf 868387) (lf 118208171532435) (lf 118208171532435)) (lf 133603213631667) (lf 14295916693) (lf 9298262528114529304756)) (node (node (lf 88521357615255) (lf 1876046) (lf 88521357615255) (lf 88521357615255)) (lf 1116998273120780456) (lf 9224362949183415074970) (lf 3244315)) (node (lf 1417385) (lf 106115557171361) (lf 106993846205060452603936802) (lf 3514795))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xae615c82c11221 0xae442a82b710b5 0x1a0434189808573 0x27b6228842490ab) (w 0x246e4ea86851235 0x246c340868f123d 0x27be42587889237 0x27ce0bb89f18f82)) (q (w 0x5da4fac84b0f81 0x1dac3e449f7824e 0x1f1a4fcc3f90f93 0x27ee3c783f90ed2) (w 0x20ca4fec1170745 0x28063e289ff906a 0x1fea501c3f90e12 0x281e4198a05906a))) (q (q (w 0x176a504c70b0bb6 0x27bc3fb4a0b835e 0x20ba507c17b141b 0xd943854a119096) (w 0x285642587f69427 0x1fdc3dac84b0f69 0x284650887aa942f 0xd2a50cc5471109)) (q (w 0x9143294a1b86a2 0x287e2a38890943b 0x2242510c47f13d9 0x1dac3c84a2386ca) (w 0x289629e88888f23 0x22d2513c2b707f1 0x27da514c9a90b16 0x3ac4434a2b81f2)))) (q (q (q (w 0xfd41d788aa945b 0x28c6072834a945f 0x28ce25681bf0bb5 0x28d633f868713a9) (w 0x6bc51bc12702f1 0x6bc0d588629473 0x7c4181800e9477 0x28fe0e68196947b)) (q (w 0x1e4c3d1c83b0f45 0x662520c1f705de 0xd5c19b4a43820e 0x113c3108650948b) (w 0x29261d883f2948f 0x1cca525c3290e01 0x1a921d9c6dd0766 0xea526c6a9090e))) (q (q (w 0x11442984a4f804a 0xeac4fe4a518896 0x6a4074817a93fb 0x295618f830494a7) (w 0x295e13e82810e99 0xe2452cc7b50f81 0x296e0d783b107ea 0x288252ec78d02f5)) (q (w 0x15ec2f985f509f2 0x189a52fc5c30afa 0x1b943674a618442 0xfdc4f8817a94c7) (w 0x210442187f894cb 0x29a6478800e94cf 0x1ff2535c76d107d 0x29be3e38a6d8ffe))))) (q (q (q (q (w 0xb742054a718bb2 0x29d625a85f694e7 0x1e2253bc7670f5d 0x28342ec478994d6) (w 0x210442187c294d7 0x1faa53dc3f714f3 0x29f63fb87eb9096 0x1eda53fc7690f75)) (q (w 0x2a063c587b79086 0x3a53fca7f0fe1 0x1fac41f48f591ea 0x2436486800e9507) (w 0x3a474c8e9001d 0x239c00748f991f2 0x105c3b287d291cf 0x16ac2124a858f36))) (q (q (w 0xa1c2044a878b5e 0xaaa544c3dd0ea2 0x2a361688a8b8442 0xfda547c4d90a55) (w 0xf943a64a9194de 0x81c10486110c26 0x534004814a9527 0x53647d800e8297)) (q (w 0x212c3d548fb884a 0x2a5e508833a952b 0x1f0254cca010e15 0x2a7619d8a9b952a) (w 0x1ec254fc2e90715 0x1e3c19d8aa18ed2 0x1844309874a9547 0x2a9e41a87e4954b)))) (q (q (q (w 0x2aae28a8aa98f1a 0x20bc556c84b0fc1 0x2ac653b878c955f 0x1022471c8e3001d) (w 0x2ad61ee8ab38586 0x109255bc221069d 0x2ab43fb4ab98b4a 0x210642188409577)) (q (w 0x82a3b4c7690f1d 0x27d43f0478f848a 0x257c1ab89ba8fc3 0xb0c10549f5925e) (w 0xbc43af87a4957b 0x23c4105475f8f32 0x1f3420b48f19322 0x1844309874c9323))) (q (q (w 0x236434188c8957f 0x1a1434786389583 0x2b16341895a9587 0x1d943cd4ac792ce) (w 0x21c0ca476583ee 0x2b26372871a8f37 0x1d5a565c5c50ead 0xb2455e4acd8e46)) (q (w 0x101413d83a0957b 0x1ba43c74acf878e 0x7b438d871d0c26 0x2b4630986cc8f1f) (w 0xe82569c3cb0745 0x23e256ac3a300aa 0xd3a56bc91704be 0x66256cc1ed03e2)))))) (q (q (q (q (q (w 0x2b7609f8adb810e 0x21e256fc2d10809 0x1eb2570c8910d16 0x1c843ab4ae38f6e) (w 0x2b9e09e819295cb 0x12d45434ae981fa 0x2bb642187ec95d7 0xb444f34aef8fc6)) (q (w 0x2bac49b49239246 0x1c5a578c931127a 0x18fc3154af38dca 0x20d452e4af58432) (w 0xb5c20447af8f5e 0xd2257bc3dd14bb 0xd2257cc1ed03e2 0x2aac0bd4afb8642))) (q (q (w 0x166c0a5805a95fb 0x2bec55e4aff8902 0x247255ecaf90442 0x2bee4898af98d12) (w 0xac2580c2210c55 0x1a344644b038442 0x1a2446b4b0591aa 0x22ea584c8c9160f)) (q (w 0x2552585c3b1075e 0x25a2586c8b7075e 0x1ca4393895d0992 0x22cc1e089e2961f) (w 0x2c4e348895a9623 0x27ec0bd49119222 0x2386470800e962b 0x258a56ccad9001d)))) (q (q (q (w 0x264a58bc95b0d1a 0x3a58cc9770d1a 0x46c4cf48ef91de 0x184c3654b1b915a) (w 0x97c1564b1d8c1a 0x8ae0f6822a963f 0x1942590c2450d51 0x2c8e35386a508a6)) (q (w 0x2c96343868113b9 0x2c9e10a82c9055d 0x253c46a81191161 0xf1417983a09653) (w 0x183c30987189657 0x114422b86a8965b 0x2774345891e965f 0x1a1433f891c9663))) (q (q (w 0x26d2598cb311667 0x2cde48b8b358d16 0x22b44de858f133d 0x204642588109673) (w 0x2cee1db82570719 0xdee1bf820106f5 0xdfe0ff820506f9 0x208259ec2b507f1)) (q (w 0x212c40e4821906a 0x1a94243867c9097 0x2cfe101824f0d52 0xde60ff820506f1) (w 0x15ec2c0848108d9 0x8a612082289683 0x2d0e39a8a7907e9 0x1eb25a2ca790e69))))) (q (q (q (q (w 0x281c2ee4b479086 0x2d2619283ea8bbb 0x20cc39a87671089 0x20ce308867c8ecf) (w 0x2d2e18f83250745 0x1cc45a6c8411061 0x1f041fa4b4f8e12 0x2d4e52c838a96a3)) (q (w 0x20ec3ac4b5587ea 0x7dc000879316af 0x2d6e317870896b3 0x1c2a36cc6d90e15) (w 0x1b5c46e4b5d8a8e 0x207e421881e96bf 0x1aca5b0c2b30d4d 0x22223b6c76d103a))) (q (q (w 0x259240ec9bb06b6 0x237a5b1c9e106ae 0x1d640004b5f96be 0x1b5c35a47598eb6) (w 0xcec508870c8eb7 0xabc13d826496cb 0x7bc1584b678562 0x225a5b3cb6703da)) (q (w 0xe325b4c35506ae 0x2db61fa8b6b94b2 0x80416e83eb0809 0x95c4904b6f83fe) (w 0x1dac3de4b7192ae 0x1ef636b87348ed7 0x221a5b9c3b71155 0xd6c5ae4b7586b6)))) (q (q (q (w 0x17762a385dd16bb 0x12fa5bbc7b5107d 0x2de635286a708a6 0x1c325bdc35707f1) (w 0x94c1584b7d940e 0xd6c4414b7f841a 0x1b541d5874e9703 0x2e1657183369707)) (q (w 0x2ae25c3c3571189 0x140c37e4ab98b42 0xfd454d83389713 0xa0414382ac9717) (w 0x9f414182ac971b 0x2e4611f82ac971f 0x2e4e5b380550561 0x10125cac2eb0715))) (q (q (w 0x1a7c33d4b9786da 0x2e6631e86a28d3f 0x1f6a5cdc5070ea1 0x262a3edc7cd1076) (w 0x18bc3864b9d8dae 0x18a25d0c6a9173f 0x11640544ba38c5e 0x2e9e1e5874e974b)) (q (w 0x247e48f82b510d5 0x247a5d4c28f056e 0x83419d491f8572 0x2eb633387369757) (w 0x10925d7c35b12d5 0xedc4524bb18b36 0x2a5e54b87089767 0x14b45dac5010849))))))) (q (q (q (q (q (q (w 0x19425dbc48514a2 0x2ee635186a70496 0x2eee2a4854d0849 0x7242fa4bbd8a5a) (w 0x2f062aa8424977f 0x2d825a3cb470fd9 0x7fc1c04b618cca 0x2f1627d84249787)) (q (w 0x1c5c38e83290dfd 0x2f262cc8bb0978f 0x1c2a5e5c7290ead 0x2f3e36b8bcd8a7a) (w 0x193a5e8c31f06ed 0x2f4e38b871b049e 0x91c5eac24b0e39 0xabc158825d05ce))) (q (q (w 0x2f6636a870897af 0x102243bc877001d 0x1f325edc40b064a 0x1f3620b800116ae) (w 0x29541828321080d 0x1d1c196870096af 0xf2c1e485c097bb 0x7e60fc800e97bf)) (q (w 0x1024203824706f9 0x2f8e25a842497c3 0x2f9638b8613178d 0x17ca5f3c07d0329) (w 0x15745f4c5f7090a 0x7da5f5c419083e 0x11442f94a85950a 0x140c3a54bed8bea)))) (q (q (q (w 0x263408f88a897df 0x1f40e6819497e3 0x1806306860097e7 0xe610180390849) (w 0x175a5fac44d0869 0x107c2df4a919522 0x12b42ed45bd8b7a 0x2fde17f834e8b7f)) (q (w 0x1d3a5fcc5070d95 0x154438b4bfb8b3a 0x93c38d464d8c9a 0x2a6c1fc4bfd8e2e) (w 0x1d7e3af81f697ff 0x13dc23e82791509 0x1cd439b835f06c6 0x20fc1fa815902b6))) (q (q (w 0x175a13cc7c10f02 0x30060bb8781941a 0xd2a601c0eb02ed 0x210c3c54c0585ea) (w 0x75c25885f4980f 0xcc1b381149813 0x15a45a383388067 0x1f321b3c4c905d6)) (q (w 0x9e25a3c45d08c6 0x9e60d083c10236 0x302e229844b0c55 0x4646018a810719) (w 0x15dc02b846c981b 0x1ebc19c40578af6 0x303e1e083f48f5f 0x304619186c30df9))))) (q (q (q (q (w 0x130254cca9907e9 0x106c2f885f303a6 0x122c33e4c13883e 0x30560a183a28cfb) (w 0x173449684c91255 0xb743524c178b96 0x306e31d86a89833 0x307628a8abb0bb5)) (q (w 0x27dc3f6cc070fd9 0x1f32603c1270ad6 0x1aa260fc4cb098a 0x1c341598c218c5e) (w 0x30961b283f91847 0x2f8a5e0c5531781 0x46c2b54be3895e 0xa1c33e4c2788c2))) (q (q (w 0x82a614c6a90d46 0x88c10c800f04ba 0xc8c19683a09857 0x30be50685da985b) (w 0x1cc2528c3182f2 0x30d608c81769867 0x300c07585391555 0x30e63938756986f)) (q (w 0x30ee426819f10e1 0xea61ec71f0e95 0x8e05480a50046 0xac261fc5890ad5) (w 0x29f42eb4b919722 0x1efc3ec4c418ad2 0x119e00084670ec6 0x6523ecc2ff0d99)))) (q (q (q (w 0xba43674c438262 0x2a8655087e6988b 0x1b546224c478672 0x31261748338988b) (w 0x5dc625cab10671 0x1f9450285d6989b 0x2816554817a8fcb 0x30bc0bb4c4f8a26)) (q (w 0x2aae5558176985f 0x18fc3134c5181f2 0x12842ed4c53843a 0x31561ef84068943) (w 0x105a62bc4370a5d 0x28543d547d38fa6 0x285653c87368f57 0x1c5a53cc06f02f5))) (q (q (w 0x1ffc3f34c598d36 0x316e21b852a8fcf 0x317640087c9181d 0x14b23d9c7cb0f65) (w 0xe2a62fc52b005e 0x93c2054c61876e 0x1ffc423873698c7 0xb7420247fd8ffa)) (q (w 0x319e3d9833c98cb 0x5e262dcc5f18b5 0x2f4a634c5d9141a 0x153c2f84c6b8a9e) (w 0xd2c016822a98db 0x3e40bb4c6f8692 0x122c24385f098e3 0x316662c85f098e7)))))) (q (q (q (q (q (w 0x1b843e887f51051 0x2a9c2894c75882e 0x31e61b6834898ef 0x1c7263dc0c90695) (w 0x31f632186270482 0x1b3263fc21d0c4d 0x10d2640c6e905ee 0x320e31286270062)) (q (w 0x28763128a1d0c59 0x30f2642c63b0e2d 0x1fdc2ec4c878dca 0x322e122864e9913) (w 0x323637482f70d9d 0x174a647c1270ad5 0x1f4420b4c919576 0x324e50387068fa3))) (q (q (w 0x101a64ac54f18b5 0x1f6c20b4c978bce 0x1fc63ff87f08fb7 0xe3a2c0c1470b01) (w 0xce250bc5d9142e 0x168461e4c9981f2 0x317662e85d69937 0x30f264eca0107e9)) (q (w 0x101264fc6eb0b56 0x14042fb4ca18756 0xf241d14ca38bea 0x329e31786a4994b) (w 0x1a8a654c49d0bb5 0xd9454c4cab8c76 0x32be0398178995b 0x32c61a5802d0691)))) (q (q (q (w 0x293a659c36f0e35 0x7cc30042438486 0xc2e0f8830a8c03 0x1be2113c1ed044d) (w 0x184c37e46f98c26 0x1bfe30986fe8dfb 0xc22301c1f30c05 0x7bc130430983e2)) (q (w 0x9960f7826484c3 0x8b2131c1ef04c5 0x7c4186422d83da 0x291e3078a46861b) (w 0xc1a37dc6130df5 0x7c4182430783e2 0x292e3098a4a860b 0x19ea380c6130e01))) (q (q (w 0x183c327467b8c22 0x194e30786528c9f 0x194233cc6110cf1 0x7c452a46518c1e) (w 0x247e1f7891e949f 0x2e22114c1ed0451 0x184c6084a558c26 0x2f762838bdc9713)) (q (w 0x962608c5c518d9 0x181c31c425983ce 0x1b8630586e08c73 0x1b7a371c60b0dc5) (w 0x7a417846df8c16 0xbbe0f482ee85e3 0x133a337c6090cdd 0x104426644cf8822))))) (q (q (q (q (w 0x84e0f28212899b 0x17fa206c40d085d 0x181c561442f83d6 0x1a7e308869e8bff) (w 0x2fea561c5c717e5 0x7c45ab4bf38e42 0x29060f48a4096af 0x304a55ec3fd1579)) (q (w 0x7bc6154bfb8b5a 0x119e20784669827 0x2d1a57fc5b115fd 0x104460f440f881e) (w 0x2f5e0438bd6968f 0x23b0c7610001 0x1d7400047638ec6 0x1d763c981f68003))) (q (q (w 0x7da3c9c79503ed 0x1e640fb47958f2e 0x105e3e7841683ef 0x1de23c1c8430f05) (w 0x1ffc3bd4779906a 0x1e163ff87848ef7 0x1e1a3bec7cb0ef9 0x20ec40147878f96)) (q (w 0x1e6641d87d48f2f 0x1e4a3cec83b0f39 0x20b44024793907a 0x641680008f97) (w 0x1dba3cac82d0f29 0x206c40a476f9036 0x7de40d81f68f9f 0x1d8220bc81b082d)))) (q (q (q (w 0x1fd43e847618fea 0x1e863df87a08fa3 0x1d8a3d4c7bf0f51 0x7b400747638f7e) (w 0x7f60fe800e83db 0x3a0f9c1f3001d 0x7bc00741e383c6 0x7c60f8800e83df)) (q (w 0x3a0fdc1fb001d 0x22f400747bf91d6 0x1fd647e800e8fab 0x3a3ffc907001d) (w 0x227400748039206 0x2056484800e900b 0x3a40dc901001d 0x1c105400f90a6))) (q (q (w 0x2e005820a800f 0x10ba006c00d0415 0x180a105c6050826 0x914523442f8c1a) (w 0x20b627e8b888c07 0x1a7a41ac61317b9 0x123457f469f890e 0x20f60ce8c0c9077)) (q (w 0x30da421c1ad1865 0x47c63048538352 0x22f61a08a4e913b 0x1d5a475c71f0ead) (w 0x1c0f848fd8e4a 0xebc1fa49018016 0x241e24586a69207 0x18cc54249098806)))))))) (q (q (q (q (q (q (q (w 0x15413146318c62 0xe8c02a81488c67 0xe8c13e8262948f 0x1fb40bc4aff8752) (w 0x1d863b087a69713 0x1e9e3858aaf0a25 0x2ee25eec11b18e1 0x13ec5fc4c0d8ce2)) (q (w 0x1b3427e86d297f3 0x1aa41438832983f 0xa2c33d4c2b8d46 0x30de09783a29867) (w 0x15aa1dfc3bf0ec9 0x163c08f87371506 0x1b9c6424c61876e 0x32d61ed840898db))) (q (q (w 0x309a3c4c7890e6d 0x28541fb4cb78b1e 0x32ee06484e09973 0x38265ec0cf09c1) (w 0x5a40b680bd0656 0x1d8c4034cbf8326 0x330e0e985f49983 0x1c32662c5b10962)) (q (w 0x18bc500c3f91402 0x331e35386a30566 0x2c006800711c1 0x332e26186ce9993) (w 0x8343154ccd85d2 0xe02667c4270c5e 0x33465fb834b043a 0x300a669c005029d)))) (q (q (q (w 0x187c1a44cd58236 0x18ec6144cd78e32 0x286e1748a1a99b3 0x1aa433282b31971) (w 0x31da65cc63b0d46 0x328263bc78d0a7a 0x8fc1a44ca186a2 0x33762a98c6c99b7)) (q (w 0x15a266fc0ff03dd 0x2bbc2894ce19506 0x14f4075856919c7 0x3bc3d34ce58992) (w 0x339e2f087568f4f 0x24641b983751991 0x33ae3f6856899d3 0xacc39b86650d4d))) (q (q (w 0x47c670873499db 0x1f241fd4ce1876e 0x1abc2b443fb9092 0xfe2677c735113a) (w 0x2aa40ba4cf18fc2 0x33ce27e874e82eb 0x163c1e08a7b0e69 0x3ac63b4a7b8dae)) (q (w 0x33d6077851298ef 0x28c267bc02903d9 0xd6c3d34a3185d2 0x1d9e3b3870a8f4f) (w 0x14f407581a5189d 0x33ee075851299f3 0x20bc1fa8b830e15 0x33f63f48aad0f92))))) (q (q (q (q (w 0x205e33787d1102d 0x1e4e3c9880b0c71 0x2d12405ccc10415 0x65a5a2cc0f0b1e) (w 0x1abc3854cc18102 0x6946014cff8672 0x340e2e180569a03 0x27bc4ff87c11849)) (q (w 0x13e46814d058f1a 0x318e1258c629a07 0x2a12670c58f19c1 0x1022335c66d0cd6) (w 0x1d2a336c2d7078e 0x18ec6414d078de2 0x342e0938cae9a13 0x33be2c7811f19dd))) (q (q (w 0x343608d858f0ad1 0xe8a687c32d0df9 0x20843f74d1185d2 0x5b405f80e09a27) (w 0xac2994d1582e2 0x1d2c68787509a2f 0x332648c8cc89a1f 0x159a3edc7db0999)) (q (w 0x124c2e94d1988c2 0x18bc10686269a37 0x347e2e687569a3b 0x34862da85b70849) (w 0x2fbe687850117dd 0x1392691c1c107e9 0x3496298852b0192 0x1892693c8130cdd)))) (q (q (q (w 0x34ae2188d298c7a 0x1a8a696c2e10811 0x1a92697c44f0896 0xfe2698c6a708a6) (w 0xb843544d338566 0x1bac26986ca9a6b 0x120c2364d378e3e 0x34ee0e884089a73)) (q (w 0x1d5a69ec1b510f1 0xb842054d3f8b92 0x15826a1c1d11a83 0x299c2eb4d45889a) (w 0x29bc2eb4d478e6a 0x34f444f4d4987ea 0x18b422786269a7b 0x35361e583a49a97))) (q (q (w 0x1a8a6a7c32d0e01 0x10cc2984d51893a 0xe9419083089aa7 0x29ac0bb4d558752) (w 0x356609b83a49aaf 0x356e2be80cd09c5 0x2a7a6aecbe30be9 0x1c942bd86cf022e)) (q (w 0x9e62c782789abf 0xfca6b0c63d1855 0x1b6c3358363057e 0xafe39b87350dba) (w 0x35741b1c5490be5 0x112c69246dd8b8a 0x10c46924d638836 0x10646b04d658836)))))) (q (q (q (q (q (w 0x1e2c5768d0c9ac3 0x35a6236857c9acf 0x15c2718009019a 0x35b617f83489ad7) (w 0x10926b7c5cb0ead 0x1c622d1c5a70b46 0xfd439a83510daa 0x20043fc87c91082)) (q (w 0x169e65c849d0bb2 0x1e7e3ca879f04b1 0x10122d3c63b0b4d 0x1ff42ec4cb986de) (w 0x35ce2cb83b71ae3 0x189c3128031044d 0xd3418f830a9aeb 0x40c1128d77869e))) (q (q (w 0x35ee29a871a9af3 0x10926bec35107f1 0x152c2124d7f8c8e 0x1134641454b8aa2) (w 0x141c5e34d818c4a 0x27b26c1c63b190a 0x2f1a4f6c501090a 0x15da6c2c41b0c8e)) (q (w 0xec41fa4d5b9ab6 0x36261d883f69b0f 0x362e379836b0e31 0x1bcc6c6c3cf0e9d) (w 0xe9406583089b1f 0x3ac60e4d918742 0x114c5e34d938352 0xbf41a74bc78836)))) (q (q (q (w 0x365e1b5871a9b2b 0x36661e682f30745 0x1d426cdc32d0dfd 0x18841a64d9d87c6) (w 0xec45484d9f8a66 0x368e24e86a89b43 0xd2a6cbc6e91b2d 0xb643554da58a36)) (q (w 0x36a61d885a69b4f 0x1d3a6d5c4511ac1 0x3a40bb4dad8516 0x36c620f85589b5f) (w 0xbfc1d14db38832 0x1ba417d86ce9b6b 0x1d341ea85ba9b6f 0x36e638f86e5190e))) (q (q (w 0x1b326ddc6730e99 0x101265ec6cb197a 0xedc6774dbd878e 0x1f5c20a840c99df) (w 0x11c05a876308ce 0x14442b38569003e 0x13f421240478a26 0x192431d822a88cf)) (q (w 0x1f5e16c86a68457 0x109267ac53919e9 0x341e3908ab91a0e 0x10326dfc0c70745) (w 0x7e2898511003e 0xfe2023c4c9008d 0x175a34bc70d0d2e 0x106c2dd4a07940e))))) (q (q (q (q (w 0x370e35783389b83 0x29026e2c0f902f5 0xdbc20343118622 0x1f4441486de9b8f) (w 0x1374080852c9b93 0x373624186a29b97 0x1aa24fcc9f91001 0x107c2ab4dcf848e)) (q (w 0xc841824dd18832 0x1a9c14584089ba7 0x37346154dd585ae 0x375e0e384089b9b) (w 0x1fdc55687eb008d 0x190438b40478bae 0x376e17486b69bb3 0x2e2a6eec5370bb5))) (q (q (w 0x13925c5c3b105d6 0x324c2ed4ddf89f2 0x7e3cc801e9927 0x343a6f0c7e71045) (w 0x89a6f1c41f0ce2 0x121c6194227847e 0x19ea619c74f0e96 0x13242894de5883e)) (q (w 0x37a626485109bcf 0xe8a6f5c6d71531 0x13246274ded947a 0x3f40c94def81d6) (w 0x37ce53f838c9be3 0x1c6a6fac365198d 0x3a46034df78de6 0x1d2c4f687169bf3)))) (q (q (q (w 0x37f653e85d49bf7 0x17dc2fa8555150d 0x380607487ae9bff 0x1a8a701c6ed0e9d) (w 0xd9a702c4250916 0x18ec3124e0781de 0x382e06784e29c13 0x1a8a706c3750e39)) (q (w 0x383e338874b0e1e 0x175a708c2870e99 0x140c37f47fd8ffa 0x351a70ac7191c27) (w 0x15a270bc5970372 0x3240f64e19823e 0x1a244944e1b805a 0x24a270fc9351c3b))) (q (q (w 0x16246d04e218d22 0x388e09588e29b43 0x2a4262ec59718b9 0x21ea712c3c10b2e) (w 0x24a2713c93b0a7a 0xd9449d4e298d06 0x16245388d889c57 0x38be1db87369c5b)) (q (w 0x19aa718c2530559 0x388a31ac6350c6e 0xd946a44637825a 0x48c3b1466b8a8e) (w 0xeec1fa4d498242 0xc6439a435f86be 0x362218cc3bb07ea 0x1092711c3b116d6))))))) (q (q (q (q (q (q (w 0x17c4719c5b10b5a 0xeb41ae83f49c6b 0xe9419083a8875b 0x3400588e29c6f) (w 0x4e41d24e399262 0x3ac0398a0e9c77 0xa941134a0f8bb6 0xb4415542278052)) (q (w 0x38fe2c58c409c7b 0x24a271cc0071c71 0x1a444874e4180e6 0x38a671489369c87) (w 0x210a722c083055d 0x3ac43d4e47824e 0x392e16982ac9c93 0x393630f86a1055d))) (q (q (w 0x1a92727c2c70559 0x13e42704b8d971a 0x2e4411682b09ca3 0x198e2fd86629ca7) (w 0x37a272ac3210e9d 0xfda648c5891922 0x1cca5b0c73716c2 0x14045d84e578cb2)) (q (w 0x2bf60758afc9763 0x189a72cc2d3055d 0x7240ca4e5b8432 0x32ea72ec5c7025e) (w 0x29f42b34cbb89f2 0x106c2af4a7d8bae 0x24c471c455b8ab6 0x24c616a8cb48abf)))) (q (q (q (w 0x101a65ac3030745 0xf5c2af4e3987ae 0x2fc0b84e5f87b6 0x116c01140bf82da) (w 0x8b2128c0a904a2 0xac298445b848a 0x72c2054e61832e 0x399610c82aa9cc7)) (q (w 0x399e1e383c50abd 0x39a61d280cb0741 0x43a735c2830d4d 0xa240344e6d8012) (w 0x5e2737c16902d6 0x6e444d4e718236 0x2cec5bb8bac9ce7 0x2ae42bd4b3b876e))) (q (q (w 0xbac3594e758e42 0x39e619183089cef 0x39ee2958e1b0a61 0x18b4317820d16c9) (w 0xb1c5914e7d8c4a 0x1ca42c04e7f83fe 0x11fe23f84be8b03 0x14c254eca9d07f1)) (q (w 0x31c0f84ddf9bbe 0x3a0e16881e09d03 0x1b4c36583230609 0x2b9e07f8ae69d0b) (w 0xd326aac25f1aa9 0x7b41584e878442 0xd5454e4e8983de 0x41407f88f4953b))))) (q (q (q (q (w 0xebc0db83f69d17 0x2e165c2838a9d1b 0x21da747c0ff0325 0x652748c88501fe) (w 0x377c2994e938282 0x1d3424585ba9bbf 0xbac35a4e958e9e 0x3a6659689cc9d2f)) (q (w 0x2d6274dc2eb066d 0x36f2209c4130c0a 0x113c2984e9d85ae 0x1d1c6cd4e9f88ae) (w 0xa4015862c9d43 0x3a9636b87089d47 0x1ca41d24ea793fe 0x1354280852c9d53))) (q (q (w 0x40c07e8a689d57 0x39b60018e6c94d3 0x160427184fb0af9 0x284e29e8a128b03) (w 0xd341a481031d01 0x2d365a687329d5b 0x39d2757c42f0c59 0x33ce20d85a119e6)) (q (w 0x1d9a73ac63b0c4d 0x30823b3c6d70a8e 0x19dc3a84c21893a 0xa36146800a8cef) (w 0x562758c12d0329 0x1f6206ac11d01aa 0x1a8a08ec7230dca 0x1e44284eb38c8e)))) (q (q (q (w 0x1c442e407580ea 0x144a03ac0751192 0x6b442d4eb581f2 0x33d275bc95f118a) (w 0x4644534eb9988e 0x175a75dc9431192 0x3e43d74ebd8b2e 0x3b060dd889a9d7f)) (q (w 0x3b0e4ad80791189 0x272400580070ffd 0xb2416180068fff 0xb2416189009d8b) (w 0xaac13e82649d8f 0x2c00388e69d93 0x1ca41d44ecb929a 0x2240cb4ecd8286))) (q (q (w 0x7bc0f682aa9d9f 0x33da768c00b000e 0x33de15682ab009e 0x3b2a769c4c91881) (w 0x1c9c1844ecb801a 0x33da76ac3a5073e 0x347684ed79cd2 0x3b5e76b83a49da3)) (q (w 0x13ec2724ed984b6 0x2c3ea4edb8ae6 0x234c00688d3000e 0x163c1fd8bac9dbb) (w 0x1c2276fc3c1036e 0x344744b4d969a 0x3b864b080070016 0x292a771c2c719ed)))))) (q (q (q (q (q (w 0x20ca772c6cd183e 0x3b9e35286a9090e 0x3ba60cc87550745 0x3bae043808903f9) (w 0x7ba670c6d719c1 0xaac157825d0112 0x281c3854eed858e 0x3bc66a584349ddf)) (q (w 0xaaa779c3250741 0x18b277ac2470482 0xf4c6c84ef7884e 0x3bee27d84e09df3) (w 0x39fa5cdcb9b0df9 0x2e3c1d24efd8ce6 0xc7c7794eff84b6 0x91c12082a89de7))) (q (q (w 0x1bee5cd86fa9e03 0x2e6e25284ad1309 0x3c0e2c4858b1175 0x221a630c46118c1) (w 0x1aa2782c9ad0a8e 0xfec3de4f0797c6 0x3c262bc872a87f7 0x162c4514f0b88da)) (q (w 0x4ac7474f0d9292 0x173409d8e8e9e1f 0x214043800e9d1f 0x2240cc4f118112) (w 0x165c2ee4f13820a 0x41c56c45dd894a 0x3c5e10f834e9e2b 0x2b6278cc4a50bb5)))) (q (q (q (w 0x3c6e083807d0102 0xe8a0a1c1431d51 0x2340cc4ea98612 0x3aa65a58ea8811b) (w 0x26ba65ac7271969 0x3c0e78188ab0b2e 0x377a5cecb9d130d 0x2fa42e04ddf8e4e)) (q (w 0x1b943a64f1d8be6 0xe7c0638ed49e3f 0x1f963f28de69e43 0x27c053848900d5) (w 0x3c961e284069e47 0x2d1e231845d168d 0x3c9e3ab839d0561 0x1d3433dc48b0cf5))) (q (q (w 0xe5c77a4f298e9e 0x3cb636a8cca9e57 0x183420e860f1905 0x106420d85c09e5f) (w 0x2ce67818b389e63 0x102a799cf3117d9 0x3343674f3586ea 0x1d3a65accb50e4e)) (q (w 0x15cc77d467b8cf6 0x170c2e284e09e6f 0x14b462f810a9e73 0x3a8c11182ae9e77) (w 0x85e10b8e449e7b 0x3cfe393842f0c4d 0x3d0625884b70849 0x3d0e013802d055d))))) (q (q (q (q (w 0xd341a48f459d02 0xb341638edc9e8f 0x2a1c55c85ba9e93 0x3d2e2838d21090a) (w 0x1a1c57d822111a9 0x115c6454f4d8d16 0x1c727a7c7190e36 0x1bfc281841b1916)) (q (w 0x107c25f4f519e9e 0x3d5612386a49ea7 0xe8a7abc2a10691 0xc8c1968c2d00aa) (w 0xa1c1554c2d8eaa 0x1441324f598502 0x7fc77a8f5b855e 0x38ea7aec2470482))) (q (q (w 0xf2c2024e3b87aa 0x106c5f18d609ebf 0x19cc11f8edc9ac3 0x1d427b0c6a30d52) (w 0x1a927a5c74d1e96 0x1a444644f638c76 0x3d9e30f82aa9ecb 0x1d327b4c5371925)) (q (w 0x3dae39186f3079e 0x32147b6c68711a9 0x158c2dd85011edf 0x3dc60a985d111ae) (w 0x226c7b88a87119d 0x191c55c8d21119a 0x122c37988d30d52 0x3dc67b587231b1e)))) (q (q (q (w 0x3dbe46989ed1edd 0x23140e089f90bad 0x14d41a8837310e6 0x160c37987170e32) (w 0x2a1c2aa871693f3 0xacc34e89f9119e 0x3dac46b8f6f1ee2 0x1c8c46986f31b1e)) (q (w 0x1c743a18f549ed7 0x373a7aac64917fa 0x3dbe46989ed0c92 0x3dbc38c87430d45) (w 0x19244698f5513da 0x3dbe0e088729eab 0x17c27b8c3751ebd 0x368c2ed4f7397c6))) (q (q (w 0x7041fa87c714da 0x91c1d588c510e6 0x1c643a7835106ea 0x368e29a86490e46) (w 0x1f1c5368d510bb5 0xfdc15986a49eeb 0xeac1ea889b0376 0x10927bbc7230ea2)) (q (w 0x22fa7bcc8d3165e 0x3de47a48f7b8d16 0x3dd27bcc67111ae 0x1d447bb83d51d82) (w 0x368c37885351ef2 0x3b0632487231eaa 0x3b0446282dd1ebd 0x368e7aa8da30e26))))))))) (q (q (q (q (q (q (q (q (w 0x233c5e084af1c1d 0x1c8c7aa88d31b46 0x10bc3138b049b47 0x1c743728ec18482) (w 0x3b743248da317fa 0x189c7b64da39ed6 0x1924760871c9ed7 0xdc438e4ec18dca)) (q (w 0x3dd66428b049edb 0x1d5462c4ec19d82 0x3166543874f0ea6 0x3b0476e86f31ee9) (w 0x3dd631d8b049d83 0x233c35482b313f1 0x234c4f686711782 0x27e646989ed0d46))) (q (q (w 0x3b044fc8f551db9 0x373c38c49f99eea 0x10bc7b08f6a9b9f 0x373e46b8dcf0dca) (w 0x3d267a48f65117d 0x235c38c8f5d1ef5 0x3d861ba87189eab 0x19c421286f11ea9)) (q (w 0x11444698f490d4a 0x3b046d18edd1b9e 0xc9438c4dcf9eea 0x3d5637987531e93) (w 0x132407782eb1d71 0x236c46688c106a2 0x1c7c3908d8b0e32 0x1d3a6c5c6f31186)))) (q (q (q (w 0x21cc4678d8b1e92 0x19c42a58bc11196 0x27e46e786f31eaa 0x234c6d18ec11eea) (w 0x362e230856a93f3 0x3c726d1c4b90849 0x373e3aa85f30a0e 0x15ea64ac5c51929)) (q (w 0x10da75cc1390e52 0x3b062728d25000a 0x194a7a4c3e10e9d 0x6d44394f6588ae) (w 0x190c3134f6b9136 0x189c12582ae9eeb 0x1e9e29e87a69eef 0xf9e1f3820507d1))) (q (q (w 0x1d4a1f4c36f1b79 0xd227bccd2107c6 0xc473d4f7b86de 0xdbc38e4f7d8006) (w 0x289629b8a249eff 0x289444b85391375 0x286650c898e9f03 0x3e0e164836d0815)) (q (w 0x3e1620d841f0981 0x3e1e09e814103d9 0x3e267c08a191335 0x3e2e441853912ed) (w 0x1f527c6c3230691 0x11a42bc4f8f8202 0x113c62d44698b36 0x14e44484f918a56))))) (q (q (q (q (w 0xf742024f93936a 0x1441554f958586 0xd24063830a9f2f 0xf5c76e4f99869a) (w 0x3e5c1574f9b87b6 0x3e7607788729f2f 0x3e7e7cc83930691 0x13246f38de10d6d)) (q (w 0x92c12282ae9bc3 0x3e8e07f8e889f43 0x36ba7d2c6491dcd 0x113c38e4daf833a) (w 0x1c7c78f4fa78a56 0x3ea634789d29e3f 0x2c7a7d5c68d13a5 0xbe47744fad810e))) (q (q (w 0x8647684ee98276 0x1c5a7d7c60d0c02 0x184c211860f0ab2 0x15ec59c4fb1883a) (w 0x70c467457b8b06 0x157a51dca3b10a2 0x297a7d9c2d505b6 0x2eec2fb4a5f8b3e)) (q (w 0xba436a83309f6b 0x5641c5873501a6 0xedc3c187b71082 0x3926724892a9f6f) (w 0x2ec27dcc6f70849 0xa1c34f4bb18a9a 0x146e28d8cba8d3f 0x3b6a65dc5071d41)))) (q (q (q (w 0x184433e4ea1819a 0x322e3078c8a8cfb 0x363a547c5c9151d 0x41c5344d8f8e46) (w 0x290e2e68a4294d3 0x286251dca3b1d6d 0x1bac64d4a19944a 0x2be63488af8944b)) (q (w 0x2b9a621c5cb1885 0x344804ae78b9a 0x326e1038efc9203 0x11a271dc7231c75) (w 0x42478b44698b86 0x358e2288d629d6f 0x33526c2c41d1b09 0x7ac2094cd5833a))) (q (q (w 0x104e3aa8dde83d7 0x1f6a6efc5511f4d 0x146bc47db8822 0x37263058dc89af3) (w 0x33ca6c9c5391b25 0x2cb47a74cf38846 0x38960dd8e249db7 0x3e9277ec2071ef1)) (q (w 0x181c31a4f1783fe 0x18c630386308c6b 0x2422eec1b10bb9 0x3532047c08f0006) (w 0x1ca420940918e46 0x32d61818cb48827 0x35526a6c2071cfd 0x1c846794d558012)))))) (q (q (q (q (q (w 0x19ae0e0866a99e7 0x1ea73fc2c11dbd 0x3b2a76fc0010ee2 0x1c043664ecb929a) (w 0x9c68b4f4f983e 0x3de610f8d769a2f 0x12fa7d2c02d021d 0x47c7694fa7890e)) (q (w 0xc6694ed38b16 0x3eee1bf840499a7 0x3ef6018862108b5 0x3efe1b483d90809) (w 0x3f064c584a510dd 0x3f0e42784a5114d 0xaac7cb828104c9 0x3f1e1b484049f8b))) (q (q (w 0xda47684fc99da2 0x10644194fcb86da 0x90e20c82429f9b 0x1a92602c0fd1809) (w 0x36c425f4fcf9f8a 0xdb41b48cc89b63 0x183c30886a49fa3 0x262c21589da9fa7)) (q (w 0x3f5e2ed88ce9fab 0xa2c13e8a8b1a99 0x88410a8b229fb3 0x3f76013834c9fb7) (w 0x76a7e6cfcd0ca1 0x4ac6f84fdf813a 0x3f8e1108eda9fc3 0x3f47f2c301069d)))) (q (q (q (w 0x3f8e7f1834c9fcf 0x33da7f4c1b51149 0x352c3294feb80aa 0x30140064fed8c4e) (w 0x3fbe0438eb0980b 0x21c15680550321 0x3fce2e588fc9fe3 0x315206bc0d71509)) (q (w 0x71c71c4a85838e 0x3ab410f81ec98ab 0x3fde19687189feb 0x3fe643184a712f5) (w 0x21ca51fc085147d 0xedc3de4ffb837e 0x3ffe0068e889ffb 0xb0c1648ec50016))) (q (q (w 0x2c00687f4a003 0x3b1616482c31d8a 0x258e4df896306d2 0x1c005800d1029) (w 0x3bc43165003939a 0x267c6f3898e9de3 0x15b2802c9b9131f 0xe441a3500788c2)) (q (w 0x281e503870ca013 0x2b7a805c4fd0a59 0x2a0c39a500d8756 0x13c045500f9a1a) (w 0xf1c1e28ed0a023 0x405616b83e8a027 0x240628263073d 0x2cac31983a2a02f))))) (q (q (q (q (w 0x2e5a595c3c5040a 0x17a45904b9785ba 0x406e39383a0a033 0x1d42772c2ff1dc9) (w 0x1bec6dd501d8ce6 0x16c45dd501f8ce6 0x46c2c78ce4a043 0x40963068fcaa047)) (q (w 0x27344e486d713a1 0x243436b87fea04f 0x1c005800d102a 0x340f94815a04e) (w 0x409e30680070016 0x7b2814c2f31201 0x40b6005902b801a 0x1bfa817c2c31b79))) (q (q (w 0x85480946ff89fa 0x13fc27e8330a063 0x40ce36b893a89ff 0x406a81ac2c90809) (w 0x4cc1cf501b85fe 0xb41a550378792 0xd2a81cc2ff1ada 0x40ee016821b2052)) (q (w 0x1d3281ec54f0219 0x13c3ea503f8e46 0x410e37d903ea083 0x14b4299844d1769) (w 0x411629e8de6976b 0x40fa7c7ceb71f1d 0x1bf233dc7230cf6 0x19ec39190431bca)))) (q (q (q (w 0x1804219862a9bcb 0x41261948de4a08f 0x3f725d1c4271745 0x114438e4fdd8052) (w 0x87c158504b88a6 0x413e062834aa09b 0x410a820c0272081 0x3b9a828cde5050e)) (q (w 0x4041a54fcd9f9a 0x41561108348a0a7 0xd2c1a6821d2051 0x15a47968734a0af) (w 0x175c53387bc9e5b 0x385670a8f7e94cf 0x1b5465950598c92 0x41761648e64a0b7))) (q (q (w 0x2c1282fc3c91ed5 0x12746b850618c7e 0x418435286a90cca 0xeac82f8ac105ba) (w 0x165c1e383c51dba 0x226c1e588df119e 0x10ac4644d718792 0x1c64709871ca0bf)) (q (w 0x41861ba86431c27 0xd6c29e80ef16c9 0x418e0838e8696cb 0x409a832c2eb0671) (w 0x409a77acef31dea 0x3d8638c8f6106e6 0x419e1b58371204d 0x41a639183cf0745))))))) (q (q (q (q (q (q (w 0x3a42835c3770e35 0x21da748c50f020a 0x1c446800b001a 0x1c843a7506d911a) (w 0x2c003881aa0df 0x7ba838c9c3001a 0x3d3a839c00d000e 0xdbc1b68f4fa04e)) (q (w 0x41de2e48978a0eb 0x34005800711dd 0xbd41a4507992fe 0x1a3c34589d285eb) (w 0x22aa83ecafb20f7 0x5e451b907f8232 0x2544343894ea103 0x1c6431d907ca107))) (q (q (w 0x1a2c838508595be 0x422639183a0a10f 0x3322845c63b1ae9 0x4214379908da10e) (w 0x101416b8c6515be 0x1a2c71e8cc898cb 0x1c0f681ef20e2 0x1c0c74c800d0016)) (q (w 0x421663283d907ba 0x1c62847c7451831 0x11844cf50918dca 0x423c632509392f6) (w 0x192438c90850c92 0x1a244c04c65a10a 0x49c83f50858d0e 0x38f43458ce8a0ff)))) (q (q (q (w 0x1c83881ed03de 0x1844339800b001a 0x33a6632837506e6 0x2a1c2f987550e95) (w 0x183c38886470e2a 0x31941fe83ff0d4a 0x191c38a8c589c7b 0x1a8a847c60f0e22)) (q (w 0x425638b87530bd6 0x1cec35284030be5 0x339c35150978eaa 0x425438990970ea2) (w 0x339e6328e3d211e 0x2f8c78384030bf1 0x2f0438b86f10e86 0x319467386110ce2))) (q (q (w 0x2a1c1ff85f89c7b 0x1c44323869b18b2 0x18443388bc11c7a 0x301a34dcc6519ce) (w 0xf2c8444c5988c2 0x38f634787f499cf 0x26fa844c3cb207d 0x38f4003908f8d1e)) (q (w 0x38f6632837506e6 0xdd471e908f0015 0x3271ecc6506e6 0xdd41b98e3d211e) (w 0xdbc147908b18ca 0x31941b98375204e 0x423e7e98ed09c7b 0xdcc71e8cc905a2))))) (q (q (q (q (w 0x12fa664cc6506ea 0x1411682af013a 0x7ec1168f969c7b 0x317c7038992a12b) (w 0x16ec08f84fb212a 0x269449985831162 0x425e4eb888f1dfa 0x47c3f38cf51159)) (q (w 0x132483283670f62 0x94c155509981de 0x265284ec20d2137 0x29b42ea509f8d0e) (w 0x41944cf87b10a72 0x426684f80ef2132 0x47c29c8dfd0ad1 0x2284495892f0992))) (q (q (w 0x1ada495d099125a 0x17f408f85691a26 0x21c444284c905d6 0x24ac443887b1122) (w 0x24ac34389de9257 0x3bf421284fb18be 0x34c41039097212a 0x1a9c2428583093a)) (q (w 0x379c55d85d49257 0x317a2eac0ef0a72 0x3e5c4734bc5978a 0x17544a28bc5045a) (w 0x252443e8925128e 0x66c71e892b12aa 0x2bec2c184850812 0x42243a987550e42)))) (q (q (q (w 0x18ec38a849d1b76 0x1a9469886a70e22 0x31941ba836f06a2 0x3c7c16b82070d36) (w 0x17566748cc907ba 0x1a6e07c80e91109 0xb5c352863b20f5 0x17562ea8ce91992)) (q (w 0xb4416b83292119 0x221660c86a50ea6 0x2bec2178d7520f5 0x24ac1b490869257) (w 0x1a2c4d3492b95f6 0x3400388f898bf 0x6c44444c658016 0x2132664c863115a))) (q (q (w 0x1a20dcc1b9036a 0x33a60b8816b0096 0x344e12382d11255 0x24ac120862720f5) (w 0x387a495c42f15f6 0x176c40087b31d36 0x38f634489429bfb 0xd446fe909592a2)) (q (w 0x1a244c34dfd8336 0x37f66fe909793be 0x426644886891105 0x1a244c4509f8a8e) (w 0x427e84f90a193c2 0x3df26fec20d1bfa 0x1a244bd4f7d8eaa 0xa413282aca147)))))) (q (q (q (q (q (w 0x428c4da50a58006 0x3f2c7e28dfd2147 0x226a495c6111256 0x36ba6fec11f024e) (w 0x2ac66fe8e9b1562 0x24a44538943130e 0x429e58486891106 0x429c854c68912f1)) (q (w 0x42ae08d88a2a14f 0x22cc4d38ab111ad 0x277c4a88891126a 0x10bc313820d214e) (w 0x42941164ab186a2 0x2512114c2410452 0x429643e88c301d6 0x41f234dc69b1c91))) (q (q (w 0x8a655882291f8a 0x2ac61b490871fa1 0x7541148fcb06da 0x102424e892b039e) (w 0x18443398d130d52 0x1c8439185d5110a 0x1cfc35242298e3e 0x218a495c3fd110b)) (q (w 0x3a689c1a50352 0x26c46324e498016 0xb4460c8ab098cb 0x8a439e86a505ae) (w 0x1c3fa4ab19256 0x3f2e4df800b001a 0xb445588d7520f9 0x8a439e8c190d4a)))) (q (q (q (w 0x8a638f842f1256 0x8a611488850809 0x1ffa442c3d9080d 0x1a2c4c147ff801a) (w 0x2bec558c6911257 0x8a4843c2d11833 0x113c22b8a8e8453 0x112c2288a8e889f)) (q (w 0x429e07c833a951f 0x64a856c1cb0811 0xadc1fb50af804e 0x42ce0d38888a163) (w 0x42d61aa81a707e9 0x26da706c6431c19 0x7b285bc9b50cfe 0xcb41028c2d202e))) (q (q (w 0xca41a4834b005a 0x42cc4af4c2d8646 0xad40388b14a173 0x3a5e2648e96a177) (w 0xbbc36f87a91055 0x1b546bd46df862a 0x1c5a3d4c7350bae 0xa326bdc6130c1e)) (q (w 0x259a146c0510092 0x259215ccba90572 0x373a5d4c9e31492 0x1cee3aa85f30e76) (w 0x102250aca151491 0xcfc1554dcf859e 0x163c80750bd8742 0xbfc367500f8782))))) (q (q (q (q (w 0x43060428e4aa17f 0x2f0a861c2d50811 0x37cc2b54bc3840a 0x265433f8996a18b) (w 0x43261108f58a18f 0x432e2e381cf0329 0x348a866c7c91a45 0xeec1df50cf86ca)) (q (w 0x43461458ed6877f 0x434e2ca85910fa5 0x3e62250c5430941 0xbe41d150d58d5a) (w 0x7600e8212a1af 0x5da109c69b1195 0x2140ca50d981ca 0x2c7e03f8b1ea1b7))) (q (q (w 0x176286ecbc304c9 0x3a8c77850df8b12 0x438e2cb88a8a1c3 0x2f9a872c23f1ae9) (w 0x1a244bb4be7825a 0x43a631d8718a1cf 0x2652875c68312ed 0x8647ba50e7a1ce)) (q (w 0x1e563ca8d269eeb 0x349e7b182811dcd 0x43b63698c1f09c1 0x15aa877c20d0679) (w 0x1f6a32dc7370cb6 0x1a244ca47db8882 0x43ce66e8be2a1e3 0x3cb64208aed1e59)))) (q (q (q (w 0xaba718c06f1c61 0x3d6c73250f580de 0x43e65c78b48a1ef 0x1c6a87dca8102f9) (w 0x437a87ec6e906e6 0xdcc62a44ad895a 0x43fe07a8758a1bf 0x1f32880c2b307ed)) (q (w 0x13dc05680170882 0x176439a8479007e 0x5640bc81770bae 0x1da4536883f02b6) (w 0xe2c3dd87b50f0a 0x5e1db81190b2e 0x355a01fc2cf1a75 0x2b7a23cc1270b12))) (q (q (w 0x348269dc321063e 0x355e33987511a62 0x1a9a881c6d516b5 0x34c455c510597c6) (w 0x4426014845aa20f 0x1b8a885c58b1c31 0x191c78346e389da 0x35742a985f2a21b)) (q (w 0x3a6c84e8388a21f 0x1c7c372874ea223 0x314736814ea227 0x1f043da8b94a22b) (w 0x20043b58b94a22f 0x446e7ae837ca233 0x32ba7adcf5b0555 0x1edc5ca511d8f22)))))))) (q (q (q (q (q (q (q (w 0x44863488976a23f 0x1a9c597848b0849 0xd641078336a247 0xd6607890fe841f) (w 0x2d22508ca1120c9 0x2f0453a50ff86fe 0x1d743cb820aa24b 0x1acc37186b68f2f)) (q (w 0x3d82371c82b0416 0x33c18251278c86 0x44ae375874ea253 0x17d2371c8070dc5) (w 0x330a403c1cd0976 0x14048914cc38976 0x44b616e86a8a247 0x17ca897c3590eb9))) (q (q (w 0x49c7965131950e 0x2a7e0938a9f0b12 0x35fa899c65b0719 0x19d635386a90cea) (w 0x19d46bfc4b31b45 0x205c12b83889b47 0x13c46e481f5062a 0x210439b873508ee)) (q (w 0x1f043e184410f6a 0xec41fb8e2d1b42 0x2dc18841f58b12 0x3d12188c38d0712) (w 0x88474383491f2e 0x3b6c1918f508883 0x27dc518838a88ef 0xfdc3e089ef0f6a)))) (q (q (q (w 0xc943a64a31824e 0x3d167ed82aa9c5b 0x3d1a716c3291c59 0x115c6904f479f2e) (w 0x3d4656490912226 0x1b8263fc24f18fd 0x13c6384870d09e2 0x44d631e84b90d51)) (q (w 0x44de19083250691 0x109289cc079146d 0x8547cc464b8c96 0x18ec1688c6ea277) (w 0x1b5c45d513d86de 0x2c944e9513f916e 0xd5c4504a35946a 0x4506264875a964b))) (q (q (w 0x1c2a3b0c76105e1 0x1cbe41783f50e5e 0x450e1e683d10abd 0x1ad28a2c25b1dcd) (w 0x87c7a346b58992 0x356612f8d58a28f 0x176429b84a51311 0x1dfc09451498bae)) (q (w 0xa041d241298002 0x452e34389e08eff 0x1fdc3c588410f51 0xabc57d47a993de) (w 0x1bc1068295229b 0x2dc3b042958566 0x192435440b783d2 0x176c25590d28ec3))))) (q (q (q (q (w 0xd4c15e83f8a29f 0x3e46258c7086a7 0x454e34589e2a2a3 0x229a8aac04d02dd) (w 0x1a244f151578782 0x226c2e588aaa2b3 0xa2c1418f62a2b7 0x1e3453b90eea2bb)) (q (w 0x457e33f89a8a1df 0x21b28b0c06f1b89 0x45268a485d70a6e 0x458e344867f1309) (w 0x459645c8fc31bb9 0x165c4f58fc11bb9 0x24da8a4d14922ca 0x21aa8b2c9330c76))) (q (q (w 0x459e5cd885d0946 0x26fa8b4c68f1301 0x183c4bf8c830d1a 0x30028b5c60d083a) (w 0x1d5456a4c018236 0x45b6321862a95ab 0x1d540b2815d0745 0x45c6348885ca2df)) (q (w 0x176c2c484a512f1 0x1a447c551738bae 0x140422b8558a2eb 0xab28bbc71b0e32) (w 0x26128bcc25b058a 0x27728bdc6910d0a 0x1a14449517d8d06 0x21ec75f8872a2ff)))) (q (q (q (w 0x2da4715887aa303 0x2da45d7887e9c57 0x460e3448890975f 0x3e728c2c589140d) (w 0x220a7cec50f0d36 0x2c0c57d51878d22 0x3ac03c817aa313 0xb2c10a82aea317)) (q (w 0x463e344881aa31b 0x40fa839c00b20e5 0x32f28c8c6130c22 0x2c0a451938dca) (w 0xf4c0055195801a 0x30b481f519795aa 0x162c6004c2d879e 0xe8456a82629803))) (q (q (w 0x27243ff51998eaa 0x1d541e9877e8fff 0x27261e9901c8eff 0xd5c42b501d8eaa) (w 0x164131519b90da 0x1d44416877f0afe 0xf5409c874f0746 0x1dfe3aa8e3b0b52)) (q (w 0xd22416c0591a71 0x1c0058d3983da 0x108c2dd8aa49c77 0x27628cec7550842) (w 0x1624430514ba296 0x121425f519f90de 0x22d41e089e6a343 0x240483983a8a347)))))) (q (q (q (q (q (w 0x41cc8ca83a8a34b 0x441c3a851a78eaa 0x1a244ba51a98eaa 0xcf414d838ea357) (w 0xe3414983f6a35b 0x1e2c4f787b70f82 0x25e408f88a6a35f 0x46ce10e8f98a363)) (q (w 0x28dc14c829d1c45 0xa661d88127235e 0x46be30586070e0d 0x429a8dac63b0e39) (w 0x319c3f44a9b9536 0x46de17d919898cf 0x5b26ccc7551b31 0x140a451b980ce))) (q (q (w 0x24048d351bb8006 0x1c0068e48a34f 0x298e3aa8a629c93 0x1d541e783d32349) (w 0x46f61918900a34b 0x46fe001800502a1 0x46e28e0c6f10e35 0x16dc33b51b987c6)) (q (w 0x38ea33bc3e30eaa 0x7c469c4e3b9202 0x2dc65b889e09a73 0x34ca6a8c62f1aa1) (w 0x32c40f74d338f82 0x470e3aa83a115aa 0x471612782410c4d 0x471e46485cb12f1)))) (q (q (q (w 0x229c8e4c4611165 0x23042e5892ca397 0x473e3aa8d90a39b 0x47461ab85370e19) (w 0x474e1e883cd1db9 0x47564c186671309 0x41e20b4c9ed02d1 0x22e28ebc8a7079a)) (q (w 0xd5c4c44b25964a 0x3440251d99252 0x3b2a8edc00b000e 0x200a8eec3e307c2) (w 0x477e0058007001a 0x1ada8f0c1bb114d 0x3b9a8f1c2eb0992 0x269a8f2c6a50516))) (q (q (w 0x293a8f3c9e30b12 0x47a636586cd019e 0x44a436651eb8eaa 0x40fa894c7550d96) (w 0x2e12360c3a10d82 0x1ba438c51ed85d2 0x3bde1068ef6a3df 0x32aa8f8c1a31149)) (q (w 0xa2c35251f38ce2 0x47de13d9072a3eb 0x5e28fcc3dd203d 0x17544f051fb8232) (w 0x43b28fec9e313ba 0x409a8ffc901001a 0x39c2900c3dd07b2 0x213a901c58b14d6))))) (q (q (q (q (w 0x400a902c1a3035a 0x3ca2903c3dd07b2 0x43b2904c20507b2 0x1d548ff520b9202) (w 0x1b328ffc5cb0b9a 0x48363aa8321065a 0x483e4a9825713b9 0x48464ac8a3711bd)) (q (w 0x3d3a8ffd02723fd 0x17244784f4f9202 0x1d547a75213a34e 0x38ee0068e3a9e9f) (w 0x39ce9028e7310a1 0x48164a180791185 0x2eb290ac19f1159 0x29dc8d65217907e))) (q (q (w 0x46b63c5878d0f6e 0x3ca290cc6851005 0x1d54102921b8dda 0x430e1e390c2a43b) (w 0x487e1d18ad50291 0x1d3a910c2d70809 0x7044b35223a2ee 0x6a443f52259126)) (q (w 0x6bc7b75227835e 0x34813920a9edf 0x2c00388f4a417 0x42447cc5229801a) (w 0x21c2915c21d0c86 0x3dae7b581a90346 0x101c20282e103b5 0x477e4e291dea45b)))) (q (q (q (w 0x48be44185471311 0x255a914c9a32451 0x151c42652318a8e 0x176491784a510da) (w 0xdac6fb52338bae 0xb5616a90aca46b 0x40a4856d07319cd 0x21947245237a322)) (q (w 0x21c40df884e9c93 0x6d48ed41b98372 0xf7416a5239a0da 0x48f62c4898aa477) (w 0x48fe44c854713d5 0x25da918d23110f9 0x17247825241a0ee 0x2672921c5d11f12))) (q (q (w 0x174459c85c921c6 0x220c75d8c02a1c7 0x491e2cb88b8a48b 0x492645385971315) (w 0x176c2eb85891f81 0x493629c8f18a497 0x493e9198589247d 0x494644c85391339)) (q (w 0x492a923d24713d5 0x1a44453524ba49e 0x92c6b68e14a49f 0x38561b68201047e) (w 0x22ec4c580791ce1 0x6b60d68ffaa4a7 0x6b442881a91099 0x29ce1b68a72835b))))))) (q (q (q (q (q (q (w 0x41e47fdc68323bd 0x220c0da88a6a4ab 0x224c0da88b4a4af 0x495c92dc68324b3) (w 0x41b40da88aea4bb 0x44dc7cc5239a472 0x262c8ea8736a4bf 0x5b428480e0a4c3)) (q (w 0x1e044fb40e182ce 0x3a6448047818b12 0x250c3c08978a4c7 0x49960e88d2c8f03) (w 0x47e2933c0711bdd 0x2aa44fb51f9840a 0x9c5fb52699bce 0xe8c6798e0aa4d7))) (q (q (w 0x1c8c09c85a91d72 0x26bc782917299e7 0x382e919924b233e 0x41d275cd211135d) (w 0x1e0283ac3691202 0x32ca3c0c98b245e 0x369635d86c91b4a 0x45ce38c861f0da1)) (q (w 0x4846295870f0c49 0x484429086211efd 0xd2c7bd91730d72 0x148431646b99b4a) (w 0x32cc38c8d9f068a 0x369435c86c70d7a 0x367e06e83308d73 0x24c26d2c4850b71)))) (q (q (q (w 0x4240f9493183a2 0x3c2c3ab51738202 0x11342b08501083e 0x32c06785330a5a) (w 0x32e6bb834f0012 0x2caa785c2012365 0x3e7c3ab4b2b85e6 0xb742028201043a)) (q (w 0x80482c51b386da 0xf74910505986da 0x2c003902aa423 0x48140938978a057) (w 0x48160bd817700f2 0x1b2a708ce111e51 0x1c7c3728ac90a36 0x14b46a285329e53))) (q (q (w 0x3c3678689469a8b 0x402e52a900b0df9 0xd2c1a6823f2051 0x48861e591911ebe) (w 0xb74936c63f1dcd 0x1b543a9526f83fe 0xbc2908bf4a4e3 0x49ce33f889297eb)) (q (w 0x3dfa172c28705c9 0x27dc45552758c76 0x92c3135277986a 0x476a93dc21d24f3) (w 0x14dc70b51db915e 0x22c443389930dae 0x156270bc9db13ae 0x3f0a93ec5030a42))))) (q (q (q (q (w 0x265a7e0cfc10b2e 0x26a293fc8930a72 0x3e4c4ca5281975a 0x21c429c88a89f27) (w 0x3a4e03e8e92a507 0x1fd2942c1031981 0x1a1492c47f58d02 0x3c6c0838196a50f)) (q (w 0x1d5c3638ea29e37 0x4a2e6b988b2a513 0x47d616b91f50811 0x27c05284550075) (w 0x2e8624e8ba088ab 0x7ea52ec3db14b9 0x1c9c85f528d81fa 0xae614782b8a17f))) (q (q (w 0x3e720c5c18b2081 0xf548ee4f9d8666 0x358620e8d60a083 0x1f62762c9bf1d89) (w 0x1c9c6db47d98e4e 0x34fe3928d3e9b6f 0x47e2403c5c7100d 0x7145f351dd8baa)) (q (w 0x3a4e2e58e9297cf 0x418280bc0c7202d 0x41c7c750618402 0x44f6324913c9f1f) (w 0x3c6a82cc5d520b1 0x3f4c5914f1b8b9a 0x2f1e20e8bc69647 0x407a772c7271dc9)))) (q (q (q (w 0x1c8c821501f840a 0x205e3048816a087 0x44323cac6090f29 0x6ac85d510d8836) (w 0x47e61b8922aa177 0x4a3235cc36f0d71 0x68c00b522b8206 0x19d61038674802f)) (q (w 0x33ca6d1c2071b45 0x1c8c8284cf387aa 0x11de5968476a0a3 0x62a6abc2071aad) (w 0x171c51f418b818a 0x2f1e2288bc6947f 0x47e250ac3b11429 0x1d5435c51f98402))) (q (q (w 0x448e7e991228d73 0x30026d1c2d91b45 0x6ec62e4c018346 0x480e0d1920298bb) (w 0x175a6abc3e31aad 0x3d4a7e0c5db1f82 0x12143554f538836 0x3f40f7528d8916)) (q (w 0x107c6b4528f8206 0x35a65a084e309f6 0x4a46430858b109d 0x42b2949c28120e5) (w 0x47c71f50ad9202 0x4a5633986a69c7f 0x2ae43a78de31f71 0x21f294bc2090e42)))))) (q (q (q (q (q (w 0x221294cc859037e 0x1dac1c5488586d2 0x4a7634089b2a537 0x278294fc68d12f5) (w 0x4e465252a18d16 0x417e82f88d4994b 0x30d2951c59d1979 0xedc41e52a581d6)) (q (w 0x4aa65f388f8a54f 0x1572792c3691e49 0x22ea2aec5f71946 0x13e42bc4ca3823e) (w 0x4ab62cc8be2a557 0x213a81bc2fd206d 0x30ec43952af834a 0x237c0ce88ba9877))) (q (q (w 0x23640ce88b4a563 0x17d45108d5aa567 0x30ec0ce92ae9443 0x4abe16b90789ab7) (w 0x2c00681ed1ef5 0xf1470a9263000e 0xa0c1b78b2d0e06 0xcb489e87189c2b)) (q (w 0x2cea89ec36f0642 0x2e9401152b5823e 0x7b477840238bee 0x2e96003800b001a) (w 0x4ade4ca853d1121 0x406c204827b246d 0x17d295cc8850796 0x4a8c55252bb8b3a)))) (q (q (q (w 0x4a8e38f86130846 0x43295ec2c915f5 0xe441548fdd030a 0x3e641a4834d05fa) (w 0x10141008afb042a 0xaa61b68ab1257a 0x5d27ccd29f1365 0x2ac495e41758236)) (q (w 0x4af617e81f0a53f 0x3fb295fd29d136d 0x10bc51a92c18442 0xaa65588afb0552) (w 0x223a961c7912101 0x2bea962c9930a7a 0x31c08652c7a582 0x1d5c89b8f9ea593))) (q (q (w 0x110457d52cb8442 0xcfc0c0839ea59b 0x3b4414082ab055a 0xb441b48b231fa6) (w 0x4b3e57d8b9715be 0x18bc59c8a071f31 0x2743ab86a90e52 0xda47e98ed122f2)) (q (w 0x76c91682d106a2 0x66c55892cf15f6 0x452c7c482a9172e 0x40dc67b839e940f) (w 0xa041558a07067e 0xda45918fd31da2 0x2e5c57d8adf05a2 0x2522503cab10552))))) (q (q (q (q (w 0x1ccc7e088ad076e 0x20c441b884114da 0x276a81bc6d70e16 0x40dc967c9e30d0e) (w 0x71c0e5914b212e 0x2ca281bcf890336 0x1e440bc92450d1a 0x2c2458c8b299072)) (q (w 0x18bc8a58f890e1a 0x66c0ed809d0d52 0x235a968c06f05a2 0x35248a74f4d9e9a) (w 0x213444588751102 0x429407580f71112 0x29b40bd81790e62 0x20c441b87911082))) (q (q (w 0x275a07bc70b1072 0x3da43ac9df0d0e 0x21d49678b190dae 0x4b440e8914b1e9a) (w 0xaac156806f206e 0x3f4c76886650502 0xb441a883691646 0x66c5038afb15be)) (q (w 0x2ac41548f89172e 0xabc21790e081ef 0x3dc57d822105a2 0x402207bc2a91562) (w 0x85459382ab030a 0x10041ff8fd32026 0x15ec3c492ce9103 0x39408680c902f6)))) (q (q (q (w 0xe5435383470cca 0x2740418d710722 0x2c9c7cf82ab00de 0x3f4c0ed9013042a) (w 0x66c5588afb1102 0x10041ff83ab0552 0x15ee07b83c50792 0x2bec3ab82211f3d)) (q (w 0xffc55883c50af6 0x3f34591457b81ee 0x22064208e2e8f13 0x1fe44a188a72492) (w 0x222e70b8fc10d1a 0x222c503c68d1315 0x222e3328f991c2e 0x26ec4f592470ff9))) (q (q (w 0x1ff40e5888a8ffb 0x44fa445c19b0cca 0x352639b87330b2e 0x124c3468afd111d) (w 0x29b492285db092a 0x352442488470f22 0x66c7cc8b051632 0x3f544294d498cca)) (q (w 0x237c44c89590232 0x35244de899d1176 0x2c8c33287fd1116 0x3e2420083ab0336) (w 0x3dc1ff857b16de 0x3f74045457b8552 0x3b4410a8b271f2e 0x7440e383d707b6)))))))))) (q (q (q (q (q (q (q (w 0x4b2c2008fd30af6 0x3dc1ff8ab115f6 0x40441cf40f78552 0xaac156821f067e) (w 0x2b7c7e38ed104b6 0x3f4c0eb81cf172e 0x3d0c045457b85a2 0xaac7cb8391068e)) (q (w 0xffc8098215164e 0x3f4c0eb81cf0af6 0x10bc751434785a2 0x3e5c140808b1a9a) (w 0x1c2a2bdc2ab055e 0x21d458c86d71652 0x1a1c96247fd9e9a 0x4b3c8a587fd256e))) (q (q (w 0x88414082ad00de 0xd44768857b1fb6 0x66c5cb8adf1f8e 0xb447e981d703aa) (w 0x2ac40e78afb068e 0x219a2bdc2a901ee 0xa2c3c447fd8d1a 0xffc9658b6f1646)) (q (w 0x2bec16883470af6 0x2ac415480f703aa 0x3cfc6318fec81ef 0x28d41108757085e) (w 0xaa65588afb01ee 0xda44b1868123bd 0xd1e16182c907de 0x409c55e8369080d)))) (q (q (q (w 0xb0c16492c10c1a 0x218c90a88ce8af7 0x15ec51a48759ce6 0x9f45458a349117) (w 0x222c5ed840907d6 0x477c3408ec49117 0x222c1a3840707ae 0xd1e2bd82c30592)) (q (w 0x4b0434089bf1da1 0xf6c1b6902523be 0xd1c5ed84090816 0x2ac457d82a91116) (w 0x2f6c84742a981ee 0xd1e5398afb05a2 0x2bec145827d1e89 0xd1c10382d70812))) (q (q (w 0x3de55880f70552 0x4b0411086c70691 0x100c1648a350eae 0xaa655880f715f6) (w 0x223c45892a511a9 0x2672445c993129e 0x260a4b1c9bd0a6e 0x175a594c6830cfe)) (q (w 0x26dc4d48c638b12 0x35267c48b2913ce 0x254444892a71165 0x35c6875867f13c6) (w 0x254c44992a71169 0x7546b889e7132e 0x5ec4f787f71a92 0x48ac037819b1582))))) (q (q (q (q (w 0x4b04363834f01ca 0x1104129826506da 0x1c9415782ab1f2e 0xaa451a87570442) (w 0x3dc5588c3915f6 0x2ace1ed8ab28553 0x8842048f971d91 0x352651a857b8af6)) (q (w 0x2ac461c8afb0552 0x9147ad42a981ee 0x22ca6b8cee70f12 0x3e6270bc8b10d0e) (w 0x38bc4238a6d0bae 0x385c9678f891672 0x269434389a69ce7 0x3d3496188489d8b))) (q (q (w 0x39cc2c781cf1c5e 0x66c967806f1c2e 0x16343184e179d8a 0x15a44b988f71366) (w 0x1b4424e84c30bb6 0x18bc36a86db0d52 0xece1d9870d0e16 0x1fdc1d98c631375)) (q (w 0x27bc576884113fe 0x28dc093878b0f1a 0x71c0ea8f4d1f12 0xcfc8418ec51c2e) (w 0x102456f819b06a2 0xab4037828b259e 0x353433282811f8a 0xb4447e8d7104ce)))) (q (q (q (w 0x2ac43008c3915f6 0x3bb2133c0f70552 0xd3a1d9d28f1fca 0x8841578f432512) (w 0x5ec7eb463185a2 0x20e441b879114da 0xecc318808a8db7 0x9f4204809d0767)) (q (w 0x3e5c15786a704ca 0xb441108fc50556 0x2ac41338c3915f6 0x224a07bc0f70552) (w 0x4ac444c4267a566 0x18c60ce88ac8553 0x1fac1c58ccd1c31 0x80489d48f78f6a))) (q (q (w 0xf6c161840491fb 0x35c63408fca92e7 0x385e4f386831315 0x4b041b6927b0881) (w 0x39ce51a842f1662 0x15da764c42f2581 0xe2a2bbc4d90e4a 0x4ad27a2c3b70232)) (q (w 0x235c44d88cd0b1e 0xb247f64f4d9186 0x8841a484410d8e 0x22540ce88b69f3f) (w 0x3d367a688d89f83 0x3f361b682c90881 0x45ca7eac68312f5 0xd3c2bd84031f2e)))))) (q (q (q (q (q (w 0x39cc3638c391f3e 0x8843ab8fcd2582 0x15ee51a80f71662 0x3ff2363c3691c71) (w 0x2ac44904e398b1e 0x166c6b084249243 0x1f3c3d24e738b32 0x11f418e82ef0cde)) (q (w 0x35439b873504aa 0x163c1c6815b02b2 0x22cc44883b71e8a 0x3eac4c140d593c6) (w 0x23f2177d08504ab 0x73c065447d86da 0x10bc751808b020e 0x1a9c204809d0766))) (q (q (w 0x3b44949825b04fa 0x3e5c7e6844106d2 0xbbc11082ab055e 0x15ec60c82d11fa6) (w 0x2cac91b40cb81ee 0xf2c5cb8723203e 0x3de0658b311872 0x2e5c1688c9b1f91)) (q (w 0xf2c8c880f7146a 0x336c63740f78196 0x226c0d888508767 0xe222bdcd5b1876) (w 0x8547ad47a584a6 0x491446447cf8592 0x5d60ba90449877 0x336e46a8c351161)))) (q (q (q (w 0x3f4c7df87cf1da1 0x28d460c82d11936 0x4ae207bc0cb01ee 0x1024203905106da) (w 0x4b023e7c8850796 0x23ac566842f08fa 0x11f606580f71662 0x73c0678f531a89)) (q (w 0x10d4080808b069e 0x4a5401581fb013a 0x18b47cb82af15ee 0xb441108fbf1da2) (w 0x10bc307863d1832 0x1d5c47582292366 0x32e06580f708fa 0x3de1a482a10741))) (q (q (w 0x3da23ec25b20e5 0x3bac7584885a052 0x356e10a8f969a8b 0x11527cfc30120a5) (w 0x3eae156827f84fe 0x3dbe9138f6f1189 0x21f27ebc1bf10b5 0x37c27f2c93f0382)) (q (w 0x1fd44014df1838a 0x7cc7728d388feb 0x40262c587e49ffb 0x35b2808c08503c1) (w 0x13c8ca82151e02 0xea41e783d3028e 0xbfc391825f2036 0x40961b288949e03))))) (q (q (q (q (w 0x231281bcfd710fd 0x134c3675051a3e2 0x1f244ff8696a10b 0x280234bc8010ff6) (w 0x1a5c2ed86990d2a 0x7e40fe83808d2b 0x6bc44d46979a72 0x232234cd0510376)) (q (w 0x290a500c95b035e 0x1a1c4c05051810e 0x1fc72546879306 0x43ae1b28886a11f) (w 0x40460c990110331 0x356a606cc0d0849 0xc843a94d5b859a 0xaaa89dc30b0646))) (q (q (w 0x441a89fc2cd042a 0x33c63d51078e92 0x39561918e5498f7 0x299a8a5c2b31b11) (w 0x704426514f876e 0x362c46451958386 0x6bc4b051b391ae 0xec454f51f191a6)) (q (w 0x286c1c552158f6e 0x286e3e387bb07ea 0x220a913c2571c45 0x91c23e522b834e) (w 0x378a91bc2af0562 0x97c1d452478e42 0x3dec7988c8aa513 0x4212645c1d51efe)))) (q (q (q (w 0x1b9c63550858dd6 0x4a3e26e86d298d7 0x51c2c052b18602 0xab448f45818012) (w 0x2f1c26052b38566 0x183c30886a2a56b 0x4b1633e86a6a587 0x229c4a1858f1c5d)) (q (w 0xd3a965d1d512f2 0x14b429886c90c42 0x229c7a28942a5a3 0x121c5f752d39192) (w 0x3c2a5f7c54f1776 0x3a44484c7f98fe 0x84e7ce82129e17 0x243e49a868b121d))) (q (q (w 0x33020dbc1b71099 0x6cc4464cc1820a 0x4b5e29e8882a5ab 0x4b660d981bd109d) (w 0x2d0a0dbc1b710e1 0x4b761e092db8dae 0x284053828500d5 0x4b861e08baca5bf)) (q (w 0x2d0a971c1bd001d 0x1c7438b83510daa 0x1c6c52786d0a5cb 0x1b32527c6e709a6) (w 0x2f4638d8bfd17a2 0x25444a992e112b1 0x8fc78b52e19146 0x422c31d862725cf))))))) (q (q (q (q (q (w 0x4bae1068e9aa5d3 0x153c63684d31929 0x1bd41bb871c89a7 0x1bd66428c7d0c76) (w 0x4bb627d85070da1 0x3982977c1cf0be5 0x43fc2044e61820a 0x271421250ff8816)) (q (w 0x3ef41588c18a5e3 0x269a979c3331852 0x1fac2b4915fa2be 0x4bcc95983f90f82) (w 0x243a959c583175e 0x30a49688fbd0562 0x243e3aa85310e3e 0x243c7148b031661))) (q (q (w 0x108426185312566 0x1d5429684fb0b82 0x1a244ad490f8e3e 0x243c979c9652567) (w 0x1fac2b48c5e921f 0x468c1f852f58f82 0x259a1f8d2f5144e 0x22944b2896d1676)) (q (w 0x2bec15c83f1127e 0xd449688fbd17ae 0x243c642871b0e2e 0x53c0018055086e) (w 0x14c426184dd0d76 0x6040bf8f310a5a 0x66c0e481cd039e 0x1c7c3aa85830bee)))) (q (q (q (w 0x3aaa15cc1170e4e 0x53e78e814f01fe 0x12d41f8c67f23bd 0x7e40fe81fb1036) (w 0x23ea25ac10511f6 0x14c40cb890f8056 0x16b409584b514a2 0x12d624285ed029e)) (q (w 0x24b4492889d1141 0x2a543da833515e2 0xcc417483f90f82 0x2e44158800b041a) (w 0x13c02a80091dc6 0x1a4c1f7812d07ce 0xec486243359832 0x21bc42c846104ae))) (q (q (w 0xad442e886910c2 0xad615982ad15f6 0xcd40dbd2d9036d 0x45c2c184bb056a) (w 0xdec0278055025a 0x2cc219ace2b07de 0xba497686230562 0x4b84585838b15e3)) (q (w 0x1f043e187b51082 0x1c9c38f858307f2 0x468e1568b309d57 0x2d4c1f952f58566) (w 0x6cc45152f79616 0x2bc497b52f990fa 0xcd497a8eab25f2 0x41c62d852b1c56))))) (q (q (q (q (w 0x108c27d850901ca 0x3cc478e873b032e 0x12d40968055009e 0x45c393871f0eaa) (w 0x101a19ac2b90bda 0x7e40fe88e906fa 0x1d540cb8107020a 0x29444878530896b)) (q (w 0x4ac0b084b50316 0x5cc3aa814f0b5a 0x47b20b0c4850bda 0x249c1f38331076e) (w 0x24fc452896d06f6 0xac4168800b041a 0x45c7718cf71722 0x13c02a812d0012))) (q (q (w 0x12d634489508317 0x249a0c5c18b1831 0x421c205490f975e 0x17b40c58351121e) (w 0x33dc1678ac68317 0x228459d893694a3 0x26ba578c93d126a 0x2cee4f1898b1b16)) (q (w 0x62c2608a511661 0x65c2118509020e 0x13c7988f1d0e76 0x584004812d00aa) (w 0x1c9c38f8755066a 0x13e15c84850bda 0x112c38b86bb0a55 0x293a0b0c75508a6)))) (q (w 0x2edc295861d020e 0x134c63587170012 0x109439d814f09f6 0x13c6bd81611c66) (w 0x1d5415c85ed090a 0x27c7270e3e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,2535548817783202240660741470543901),(14,10847144907794660253719),(15,963220717485135060304172531784),(17,557140120736047996191108112524),(25,693282995252667918627511648273),(28,954875282531164297),(31,869298093920854161),(35,1282437145588709876344517400990511179273355296),(39,5091486517385893767331312198475931),(43,9224371956933029675212),(58,86871082655759),(70,549697971582620330679600234630),(71,95668115996815),(72,1139516821147566234),(91,282270278373146871828672757766),(95,8117414157133615882380),(101,136354341593271),(106,2329628210755845648178723637400778026594942445259818524698),(107,136125575894832257351907518491613175422997),(112,56826155070416369027793036),(123,619026846056123071536842547375),(142,9335174031210079281335),(148,1825580289944514897476308764278790),(161,986391685037899935),(165,981886983952629915),(166,125903880405126),(176,75869282753860159206465737),(180,564566249851307184059699069068),(186,20106906138682654987015912187284865038),(214,86871083065377),(219,85771571175457),(220,85771571437601),(241,80273610948643),(245,29922832695026112912244742),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(250,11419319741546961422224856298497859665496098856992),(251,14794739135668052885538),(252,92918531571846),(253,95117554827398),(254,99515601338502),(261,194620672491619),(263,11437526291494759424041),(265,963870386419064855),(267,792729753027223687),(275,100067437764751),(276,1139548710609158337),(277,9187564044322335940742),(278,1035927981128999046),(289,13758685321),(296,8597119583838905966732),(298,1884266),(300,10994736874783114616842),(304,102266259734699),(305,95669055742090),(306,102266125508746),(307,1080950782457413665),(316,560806112327559904653583697038207839625245),(319,435807186179695355393024835718),(326,584376614251204040031361687691),(330,3288653839),(332,37782289463144991374442527),(340,1134993977985957921),(346,41875103893083525335419281859345260570),(351,4237577169922119083631047376055497164277121058),(362,869298093786652817),(370,8855504605810728960144),(375,230),(376,11289920815357093109778),(378,828762948898177171),(386,837769598330101906),(387,1089973376620331187),(388,1089971177462849682),(389,1089973376486105234),(390,1089973376620322962),(392,52174511276858908223245567086349860904),(396,114859759342597481028821024),(419,8892199938872944361518),(425,11806208971389213605905),(428,117570471175457090184601610),(431,11806479223652350337056),(433,8302034753247283683488),(435,2332704912893443004169322554933270),(444,1116998273120780461),(445,136352328261814),(447,136351858475181),(470,11806208973589042167833),(473,8486331036855090684078),(479,123617277192009961460531234),(499,1135012671898730652),(500,9187347846252058771629),(504,1080962878159519851),(509,2535600816705977672617048215519264),(518,12027736546106405347334),(519,2028466290842674116885172300431366),(521,9261233907786281304210),(523,14794739153262386675778),(535,1982691),(544,1040432681274704047),(551,1094502817254269129),(554,53198934889708114599313542),(557,1049465169229701254),(563,1103507267192979656),(564,8302021236950171861131),(571,623997044361407791257462661287),(572,309514329630138465305336471574),(574,8412557569709665771688),(575,1008921229120831632),(592,12987052816778052313120),(598,106390084321065885076029457),(602,12482895930),(614,12470512451469814947858),(615,12470512453668838203410),(617,75264598474121708652110024),(632,931043344219167655751412285492),(639,7859263338288086687922),(653,119861331779735),(677,1121521666105204940),(685,136354476007638),(686,74961702850856957110714528),(687,819754099772031030),(699,8966117539901095993546),(701,86871888756769),(704,619043167846117597221368586379),(721,1026942225773822109),(723,5050916748228279694518374927663136),(734,1135030266232520860),(735,12987016787981636993041),(746,139104932995265),(750,2535600817008393658009086796701713),(767,1621353595046060072),(768,1884387),(769,136355079839911),(792,8264843959342521901081),(793,95669055742107),(794,2535600816102142132265419658395682),(795,6715331001493094449206),(796,13282160193960348811304),(805,8892380107599735521449),(806,1121530462063894697),(807,1080992019110232232),(808,1117020816129196200),(809,1117024664621220008),(813,7708172341677700124820318760296474),(817,13356465085861937627178),(821,4464548965583463874585),(822,1085473625619144864),(823,13429734148749316948012),(826,9187564032779745624237),(827,1139533315029967005),(828,138554573168812),(829,9335151511560124850348),(830,138554371711148),(835,1884238),(842,36574175444400737622622240),(843,9150449852303505703046),(844,864778000343506977),(845,117659958239255),(847,15906513073),(858,13651113095329869389874),(860,75869282753868405543542967),(864,626473226708308927564465266858),(867,869295345544462493),(876,13872496542212319518776),(877,933474495296642634549762899982),(878,8892357587952868188320),(879,36272091640008663909163026),(880,13724936101522781667380),(881,8276139231400080858977336694308914),(890,616566985868164852638690050230),(892,1135043461982863572),(893,75567014414489848808702132),(894,1117027414004367540),(895,1135041812513841332),(896,1135043461982617780),(919,8357145076113027251948350610014240),(940,14351864145614343323654),(941,13651153631026661179442),(942,14315123789751604543522),(943,2312442300355490579888528234397714),(944,1121528812326486185),(945,15089733908562725388294),(946,15089887040847405711394),(947,309521584070576447955929595929),(948,3514655),(949,3547451),(950,1860050425496748082),(951,3285257),(956,3449113),(957,3514649),(958,3547417),(959,76473708680108981215412381),(960,5111781304273026290135814220537878),(961,3416349),(962,3514653),(963,3547421),(964,76171477306276163790143656),(967,9187573042176412975271),(968,3547423),(969,2271889873848535090615370251567138),(970,277331515939561726010775109666),(971,262474119626695491017844785186),(972,3187015),(973,8191142586633432547467),(974,3186983),(975,2150183021712667094620374800023562),(976,3350827),(977,3186995),(978,1414224295265525810),(979,4464634531228745654297),(980,710652844971044110869247524896),(981,2892087),(983,16926990841650492131688462),(985,3547447),(986,3383611),(987,3416379),(990,14020088512500852293692),(991,80273610948675),(996,3547457),(997,3252579),(998,2028448957264014187361744988487686),(999,76473708756655881229623456),(1000,14942313105852063088706),(1001,15052993570294320398402),(1002,711649014735487006),(1003,1085497266528428177),(1004,1099011914909311159),(1005,2312442309725920209139147519655954),(1008,2810177),(1010,284755528881373903497283764246),(1011,3514711),(1013,3383643),(1014,2842911),(1016,3514715),(1018,1080990364205138054),(1022,126453501517840),(1023,1089970077414260850),(1025,1080944184179867760),(1026,702641815480746012),(1027,1085491220019667089),(1029,262474119589653374185372729350),(1032,3383659),(1034,76171477310752275358351477),(1035,277331515939597768003812868140),(1037,80273610948714),(1038,1117015859333111863),(1039,3416435),(1040,3449203),(1046,15906463915),(1049,138554371571884),(1050,136355885326525),(1053,557139818393957665187208216715),(1054,26296350451642499535708185),(1056,3416445),(1057,3579064710499651502097),(1061,3383667),(1065,3579060201952221806617),(1066,1884273),(1082,1008893188419747873),(1083,80273610948632),(1088,15385147566806989758493),(1090,41542999723190232451696673058490515624),(1093,708171223601909578370112077856),(1102,11585118278274758623261),(1118,837771247530205330),(1136,783706608773414958),(1137,819735405792378934),(1139,837749804301860922),(1140,864771402066083904),(1141,16980533470),(1143,80273610948686),(1144,963869287847886934),(1146,981864992377716826),(1147,68626466488985379665682959290887020570),(1148,1008886590141939808),(1149,7822338331537795268742),(1150,8929061902373466005673),(1152,1026919683100868776),(1153,11806208973589243494429),(1155,1085489020191482032),(1156,72845935029523422786298017),(1158,1134987379708313724),(1159,1116998272918487097),(1160,12886327360),(1165,16108011694),(1167,1080959577744744497),(1168,16644423800),(1169,9298028305192797995054),(1173,639023),(1176,106114483200145),(1201,9298167937122211668057),(1209,869295894897729693),(1223,846818694760842776950768074774),(1224,14315123807345938333762),(1252,9335178533709792370861),(1270,125359158403281),(1271,3383583),(1272,2629919),(1273,1445673074652561430),(1274,9150593972441799458873),(1275,10551947470165694996502),(1276,9335174030106943537182),(1277,1292568830941724704),(1278,1126002723125698587),(1279,3449209),(1280,864777996383928353),(1281,36574286156377732283760672),(1282,1544752266454679566),(1283,16912449639),(1284,36574286124865180886564896),(1285,12986944725439260139551),(1286,2892063),(1287,1967611635298214669523208527618065),(1288,13909362977973501091862),(1289,13872496542762008059929),(1290,37782916774043986778587184),(1291,240188175866959701463600988186),(1292,123159664599129),(1293,1059731987518848873676346228762),(1294,74962256293719262832951494),(1295,66527567814745),(1296,340322580692757486922289767791000758681760),(1297,66527567552569),(1298,1139544312226996437),(1299,11806425149669892284448),(1300,8855419025868775497821),(1301,86441553801713007995387935),(1302,981834202628743191),(1303,792347517355601883927392223264),(1304,3732416480631746550397719739105311),(1305,12987016787981636935697),(1306,1966310),(1307,10551947470165694996494),(1308,86441775180659589822799886),(1309,1008911880251637793),(1310,1094477525801844870),(1311,1013406134097330321),(1312,282280554095039643588122443794),(1313,968374535870169230),(1314,11437526296992653131814),(1315,5071142199596459437692559943762066),(1316,11806479192865622130736),(1317,1135043461982617785),(1318,132506722082992),(1321,10551974489564368805902),(1322,1117027414004408500),(1323,1139548161054187691),(1324,2629947),(1325,309514328670813196232205615135),(1326,1085473624679514269),(1327,75566276454642258394980506),(1328,1044962122311065775),(1329,9335174031209878143154),(1330,19647258394216945615552526),(1331,309521584070576447957808676896),(1332,824246153117778006),(1333,1292586425543950368),(1334,3514721),(1335,2892097),(1336,1445708812874547232),(1337,1085473625350676640),(1338,8892344075504450085024),(1339,3449143),(1340,1288108110657085462),(1341,309521584070549411513952895005),(1342,29319845736440270149992480),(1343,2842939),(1344,2580767),(1345,3121499),(1346,1139516820946149533),(1347,1139536065151606984),(1348,9335178522163108225184),(1349,1040432131049119914),(1350,8892371081157080899754),(1351,1094495120404390089),(1352,29319845722916825407553568),(1353,9335178527110843547804),(1354,3383607),(1355,36574286156372784414244886),(1356,36574286084320138514333728),(1357,11843201539279130247199),(1358,19647073926779507122053142),(1359,69292378575947752997978706248991203359),(1360,2810167),(1361,1292563883072208918),(1362,139105000005852),(1363,3449175),(1364,2810143),(1365,26599578080260235488083990),(1366,3383639),(1367,3088727),(1368,47),(1369,869290946961080477),(1370,1139516820342284448),(1371,1040432131183337622),(1372,1139536064883155144),(1373,2892119),(1374,69823878667341090608521391),(1375,139105000005820),(1376,16107421726),(1377,1013397337668722827),(1378,12885827648),(1379,16107700288),(1380,1139547611231617208),(1381,16779059415),(1382,16980361403),(1383,9224241334399545000109),(1384,1126033512875180210),(1385,9335178507319298637978),(1386,1004406083547447435),(1387,67706745750898610778406958),(1388,824241204979908742),(1389,8191142586083341156491),(1390,8191196638075298168971),(1391,1085473625686343855),(1392,1425432),(1393,2580791),(1394,16980361435),(1395,986406526632845459),(1396,8191340757661487718547),(1397,9335137994166656278737),(1398,3416411),(1399,2842967),(1400,5111761486350958520346888668307482),(1401,1139547611231748312),(1402,1085494517078286505),(1403,1139543209829310624),(1404,1425487),(1405,1425454),(1406,26599578080260235488075790),(1407,9224214307853307166858),(1408,1044962120432017583),(1409,1040432130981970062),(1410,15436333086),(1411,10603847710),(1412,1294366),(1413,1134992872366907451),(1414,8929061886975671803965),(1415,9261130318940826394688),(1416,1134992875118403645),(1417,12885426223),(1418,19647110820264355939139598),(1419,15436611648),(1420,15436791894),(1421,8265123215508995563547),(1422,137455262802130),(1423,842269899086766219),(1424,1085481871218122919),(1425,9150670557827942449320),(1426,9150404801458388541468),(1427,869295345141883022),(1428,113),(1429,9224241334399477915822),(1430,16711983288),(1431,132505715417264),(1432,1966254),(1433,1425521),(1434,15033172015),(1435,15033811040),(1436,1135030266030686301),(1437,12766281925968196763674),(1438,11806208971939372072977),(1439,9298244482376448442537),(1440,9224371956382669422730),(1441,37783211921949166198521888),(1442,309520072027714081350872203293),(1443,2028466291749516073564784185065478),(1444,9298010295746184970396),(1445,1126002723596443802),(1446,37783396497499936803749944),(1447,37783396497499936804012088),(1448,1855518784631537696),(1449,1445688469694595098),(1450,19647258443769736931311642),(1451,7121280982050149761170),(1452,2028404384168011861222355525255174),(1453,1693481561117065272),(1454,13872496542762679066649),(1455,9298275992726473170974),(1456,7708108003858232444792497196466208),(1457,1116998267818156087),(1458,4464580488031405129753),(1459,837765749099577482),(1460,136343804387383),(1461,1445688469694529562),(1462,19647258443769736394440730),(1463,76171218835662161023672476),(1464,1116994973847191595),(1465,8043483046404751335483),(1466,981851245260513335),(1467,3121467),(1468,8892393616199057277072),(1469,11806461178466844147744),(1470,1589837195895308344),(1471,96216797241383),(1472,66525688438839),(1473,1139548159443116093),(1474,18136064262251954405949466),(1475,7084261359569871495198),(1476,1562766664964194318),(1477,309519768837001462063827255318),(1478,8892375575410322546830),(1479,103915594293390),(1480,96218677321870),(1481,837765749099683982),(1482,11585073225236054728730),(1483,1085473625686335657),(1484,1085497268072218825),(1485,131947905556497),(1486,1135040155125456974),(1487,1693481561116835896),(1488,113647919167118731203190840),(1489,1040455769877454919),(1490,69823878815973622005727400),(1491,9335178535359059861691),(1492,96723363592932890121797680),(1493,1396207697464320022),(1494,14020088508102268911676),(1495,136352327213111),(1496,8412728729038447386839),(1497,7084252354570109820987),(1498,68916963067816319242567830),(1500,74962293209726508034818248),(1501,1026944424662982860),(1502,68917073752784361127248022),(1503,8302034753246813479069),(1504,1121521666642092236),(1505,136352328261805),(1506,564567761451555793583522513031),(1507,1135044011537080521),(1508,1026944424931451080),(1509,14899962043),(1510,13872496542762007986201),(1511,113643639274792352479641625),(1512,619045284278066755054710816950),(1513,75264635363109006095352008),(1514,1121515066820534441),(1515,5050914267817201515230301978230923),(1516,1693488158186733624),(1517,106115020226720),(1518,86441553801710807428620317),(1519,66801195268999683409158331),(1520,9150454358654328406176),(1521,1085492869623087313),(1522,9298280542513307254996),(1523,999886538987937931),(1524,1013431976446238880),(1525,9150598492536249622688),(1526,1013431976714641568),(1527,5132068672891940122809657764536529),(1528,8043744272225300602907),(1529,1139544861244612796),(1530,14564253847),(1531,1094477526070509718),(1532,1126033512673812693),(1533,8855450587357031080093),(1534,136905573990569),(1535,1400655221998616608),(1536,3579078226246335963158),(1537,10551929440923711389721),(1538,68915560944106289157628051),(1539,27808651491856696322809878),(1540,8302034753246612430993),(1541,127007620407462),(1542,626472622171585122908642083016),(1543,11806479192865420607517),(1544,1121520017039089872),(1545,69823878608786598065922194),(1546,9224358428539813773471),(1547,8228067599425534058550),(1548,174),(1549,1121528813870252208),(1550,29319698144468883111936022),(1551,1126033512673747122),(1552,132502963167313),(1553,113647919311233919278841905),(1554,7626978365443625745080110658355225),(1555,104576031414278396255133725),(1556,9298244508218461757648),(1557,1135039612819472588),(1558,76473265958233619731751086),(1559,29319698112917294823981078),(1560,29319698112917294823981070),(1561,9335178535360402260177),(1562,10551803340134145040406),(1563,9224218816401005338781),(1564,16309272763),(1565,86445059002895914815307808),(1566,1139544862452711644),(1567,12765709902292852490266),(1568,29319845736440270149648410),(1569,986376289995956366),(1570,1126033511599218739),(1571,1544765462205054998),(1572,1396214294534086678),(1573,1292563883072307222),(1574,16926990841650492131721238),(1575,26599578134303431016497166),(1576,26599578080272879938953242),(1577,1085494518957400233),(1578,869295895300268189),(1579,69521204589670402100478086),(1580,264946977058585753522872246294),(1581,8486502191785355919560),(1582,4612122915974116999197),(1583,14630469679),(1584,37782916841612276182507549),(1585,12987070831177367224352),(1586,1008905284121591904),(1587,1544764912113598486),(1588,29319845686869884500393998),(1590,9187573055923462799573),(1591,8486331036855090659496),(1592,10551929453568162258970),(1593,1067476821644869837),(1594,2515308503280075497729613917339700),(1595,10588976081698453446681),(1596,869295345343209638),(1597,116010826260627),(1598,1121523315976634537),(1599,8929264587446643253417),(1600,9224493566767821938869),(1601,1044962122311319752),(1602,1121530463808970968),(1603,1139547611231781084),(1604,1855536378965262368),(1605,2810232856133817155439244968482547005637673121),(1606,9224493566766748197045),(1607,12765561280205473407007),(1608,309519770017737215563648335942),(1609,36574286156395326617550880),(1610,9187514500331140169928),(1611,8302039255196167012536),(1612,11437373169657520209951),(1613,9335169526511208620205),(1614,1697892797673570336),(1615,1139544312227045589),(1616,106114683740217),(1617,9297861642867312123931),(1618,9224358431288592842909),(1619,132506990280809),(1620,1585381974309797920),(1621,1121528814205984976),(1622,36574286084320138514137113),(1623,10551893412126692425745),(1624,101167352135815),(1625,1121530462130938039),(1626,1099011912359174291),(1627,104576695564619044209549341),(1628,1121502422705299632),(1629,134706416558269),(1630,75566866831521262576779476),(1631,549711876184927797274760921228),(1632,8191322730618527293575),(1633,8892344075504718160017),(1634,1013431975707648145),(1635,596758433233301074223644999712),(1636,1008892088102420513),(1637,1126034063570124883),(1638,1126034063569346611),(1639,127000640020519),(1640,5030639290387257434695406313685142),(1641,981886983818403975),(1642,10551947485558790660121),(1643,75264635322574957228515506),(1644,76171514199764864455123152),(1645,708171221535739103332985470998),(1646,9187573055923462873301),(1647,7932870154652696526982),(1648,37783396492986989851140125),(1649,1562797455048327190),(1650,299616249518986732073845473305),(1651,1139516821147631786),(1652,544755279439118145865691332752),(1653,1292583676697788442),(1654,114856845130850747745271857),(1655,940939013525403965817992208413),(1656,1544770410074472480),(1657,76473487314676498885468317),(1658,12618009843415447429145),(1659,792729753094414482),(1660,36573216146123571549315086),(1661,12617969311018800898073),(1662,6957492967278382196123699555794976),(1663,7626953570371634206016490371997718),(1664,10551929440373620023313),(1665,75566165751659821826482380),(1666,710650428004830577800832614425),(1667,76473745632148873740386504),(1668,9187564043226314358984),(1669,86441553765684209432911889),(1670,12765709898993713274909),(1671,76473782579687914410311892),(1672,1126003273486254131),(1673,1008885483583037465),(1674,66498742345067554189582476),(1675,999917328870269063),(1676,12765628834750780817487),(1677,12986944727638820380743),(1678,127008760471591),(1679,16778977439),(1680,1139536064882999453),(1681,11806353092076122865689),(1682,73148203422957272563351750),(1683,76171514199765414411894955),(1684,1085494518957547718),(1685,1085494518957662409),(1686,1085473625686147217),(1687,132506990485703),(1688,132506990485680),(1689,1855580357618237472),(1690,1085495067505336465),(1691,1139544311555875029),(1692,828762946549137542),(1693,1085473625216540847),(1694,783712103579369505),(1695,16309248215),(1696,1085473625417711761),(1697,1085473625417687185),(1698,549700087793127493185800650891),(1699,37783211944482009621430304),(1700,74962256122559384362803360),(1701,127008761258150),(1702,9150670557827942441133),(1703,1135043461982617789),(1704,132506989699153),(1705,8523395679932774531207),(1706,75566792792319196463841419),(1707,9335178533706839466141),(1708,9224218816400803995787),(1709,1085468127255666827),(1710,72846193360510996046315680),(1711,6369280803736230665563365718851643),(1712,1135039612752502985),(1713,8929224050653896777929),(1714,73148535482366097423524041),(1715,10588994098295986184221),(1716,619043167846117597218147025034),(1717,619043167846122103570580537548),(1718,1094477526137757862),(1719,16779010207),(1720,1035926881885814897),(1721,37782916796570231252451357),(1722,8560329705972183711912),(1723,8929061901822569136274),(1724,8929264565456209174663),(1725,16711983320),(1726,1441253589946597408),(1727,1085492868750647441),(1728,1044962122311344342),(1729,623997044361412295409798979800),(1730,9298280542513911234761),(1731,11806479192865622130720),(1732,11806479192865622065184),(1733,12765628834750780792858),(1734,9335178535359059812533),(1735,1139547609687875765),(1736,75566792796825545340256426),(1737,3579060207452397232153),(1738,842273746773524627),(1739,1121529912375042229),(1740,8228090130622240235674),(1741,1135041812513849533),(1742,9335178530961013186717),(1743,73752334156245677089636509),(1744,309514329630174497402702397472),(1745,1121528812594897041),(1746,9298167940976811344081),(1747,8892393620597372199057),(1748,5050916748228279694518374927654944),(1749,1135039612752437449),(1750,9335178535360200933549),(1751,10551785325185745502233),(1752,8265118743802790084752),(1753,123159866687693),(1754,9224466514930870706330),(1755,1121529911972421813),(1756,5132066197314388150353245138157755),(1757,9335178535360469106861),(1758,869297544769175725),(1759,9224218816399394660499),(1760,8265136760399987286172),(1761,93696068076206599713513494),(1762,10551929453568162258958),(1763,1121502422705299616),(1764,297140974714950986839901093940),(1765,8966117537701804040339),(1766,1135039612819472587),(1767,869298093920878737),(1768,1117015867454570701),(1769,851282596369686674),(1770,1085481872359006368),(1771,869298093987979421),(1772,1121530463137759433),(1773,1666430276136091730),(1774,12987052816778589241376),(1775,9187478466036227449016),(1776,34760233285634986286137366),(1777,76473782579687914745856205),(1778,626472622208523625060424384684),(1779,12618090910408166268950),(1780,12618090910408166268998),(1781,309521584070535900715876286496),(1782,75566829690313690879967366),(1783,284753715345052483775252078606),(1784,67102135213101559642742929),(1785,1562782060006162458),(1786,596758433233301074223644803097),(1787,1139547609419415733),(1788,227808473021290068920909422617),(1789,626473226929705890196754301137),(1790,711654509138894875),(1791,76473745596118427655340192),(1792,16926990841650492131713038),(1793,9335178534809304006837),(1794,72846340947973834312122568),(1795,2332704912893443004169322554933273),(1796,1121528813870399686),(1797,106394770402113081007939616),(1798,1121523315305357481),(1799,626473226929692370600772370637),(1800,9335178535360401998001),(1801,9298280542513306992820),(1802,76171513983568989845381297),(1803,16913399932),(1804,12765561280206010277917),(1805,116009685147786),(1806,12214689846),(1807,1490998),(1808,12214255663),(1809,37781330205425513064038426),(1810,4612122915974116933661),(1811,1116992769119412278),(1812,16107618358),(1813,136351656190009),(1814,1139548160517415093),(1815,14020088505352482938909),(1816,96768767647759),(1817,1026944424931295389),(1818,68917073752784910748811421),(1819,1126002723327918234),(1820,114852565094406981922807837),(1821,8412544060560386654376),(1822,12483125306),(1823,29319808829438023770046493),(1824,819684821075894287),(1825,100067235717174),(1826,792729752825897095),(1827,29319808829436374502596625),(1828,810742502202146832),(1829,1085463728873414798),(1830,72846377854976078946623630),(1831,1085463729074946190),(1832,981904030141407378),(1833,8486322025257252274310),(1834,1139548159443640499),(1835,14020088509751536091179),(1836,1085463728604979342),(1837,1044962122311000233),(1838,1013412731167154318),(1839,7121294492848293650486),(1840,8191327264454791651463),(1841,869295894964723857),(1842,1040428282691272873),(1843,7121294495598012334134),(1844,1126003273486385299),(1845,1085497266528559277),(1846,117659959222411),(1847,544755278406032920444406988938),(1848,10551947455322220896270),(1849,76171219006822039359824091),(1850,1121528813870399654),(1851,13651113095330338922551),(1852,1103514961828012178),(1853,8191327264457341853834),(1854,571996609764109550677930729494),(1855,309519165923762277076787503121),(1856,98416425255046),(1857,72846045570359781772984464),(1858,75566829861463123251609746),(1859,1040432681274695830),(1860,788210208669253766),(1861,8043748777478558138458),(1862,11806208973588706598929),(1863,968376734960574611),(1864,968361341193633816),(1865,986376289995858059),(1866,626473226745148367570164220060),(1867,111829918476942290041921591),(1868,15369437304),(1869,11437499272096421175334),(1870,1085473625619234989),(1871,1049460773398061206),(1872,133055739748507),(1873,127008760782983),(1874,13872514559911175979064),(1875,15532721526545035624504),(1876,619043166591594869076782170258),(1878,828762947891486858),(1879,133056410730662),(1880,8191075032089131860107),(1881,1121528814205796553),(1882,12617969311018801094687),(1883,968374537145409671),(1884,708177872841491411418101317646),(1885,837756402579128347),(1886,12987070831177165439005),(1887,26296202859679909463449614),(1888,4908912643605202259445476209877192),(1889,864777994169081871),(1890,15436824666),(1891,68915892971992665942253714),(1892,74962330121229600699048104),(1893,837768498281513018),(1894,986391134678106271),(1895,8191142586633432514695),(1896,8412526042313250930856),(1897,284755528844466903999347687453),(1898,56826413423925238221193362),(1899,9224218816400871252138),(1900,9224218816400871252141),(1901,9187577558973266985127),(1902,810742502202261534),(1903,1582191371073917348503010435743750),(1904,864790096045736000),(1906,76171477315281164759933111),(1907,1135039612819210412),(1908,56826413419410092379496590),(1909,815247750492995727),(1910,8892118868581690892434),(1911,36574286124867380446691360),(1912,1040455773099180166),(1913,1126002723596443818),(1914,75566239389998634444882090),(1915,127008760193063),(1916,626473226671194738295756398762),(1917,995415378779332754),(1918,9335151509361906786461),(1919,9224214306203972616334),(1920,5132051337498636936644635561001099),(1921,1135026963334570077),(1922,1117012560865607769),(1923,8892375604000980631728),(1924,5111788739168145639693879095017626),(1925,58277807513623),(1926,8265123232005697019962),(1927,8191322730618527391891),(1928,788217355763310608),(1929,8191322738864864575623),(1930,7932924197847889428614),(1931,1135044011469701289),(1932,12986944725439192760337),(1933,7932924198398517723281),(1934,623989790068521253647527706780),(1935,1139547611231781052),(1936,56826413423925238221193367),(1937,435806883542358030672054009992),(1938,869297544702107808),(1939,8191196638075767971982),(1940,76473745663672971553079447),(1941,9261116808148521705641),(1942,8458383848191200402402953375744026),(1943,15504023766),(1944,1135028616763613340),(1945,76170628670473784838586524),(1946,1121502421899878560),(1947,995413179554291858),(1948,1013432525933666450),(1949,67103352950441142543171730),(1950,1040455770549117063),(1951,1130531065322496166),(1952,1026944424327389329),(1953,96768768532615),(1954,11585118260681968443421),(1955,828762948562706598),(1956,9335178535359059763357),(1957,76473782525637020488368316),(1958,594277112177051979172974813214),(1959,623996742166792328703500452008),(1960,76473745663674069051441309),(1961,123159598211216),(1962,9335174027362191507637),(1963,6789226075725338370219),(1964,130303873360038),(1965,837766299459616934),(1966,102266997956777),(1967,1139516821147680944),(1968,9187577554575019221164),(1969,1121528814205984944),(1970,1117024664621359272),(1971,8597223194668955984042),(1972,36574286156395326550442016),(1973,86871888371745),(1974,1121523865061089449),(1975,105563720261665),(1976,9335174003719671251113),(1977,72846193360510996046348500),(1978,1121523315976298665),(1979,8523413671788208767118),(1980,73146875099735434166681735),(1981,1121502422369714342),(1982,1130522268155568263),(1983,1121523865061171383),(1984,136354474958935),(1985,869295345141883040),(1986,131955691233424),(1987,986380138286637190),(1988,136354475982937),(1989,117654254461006),(1990,1103483076057931942),(1991,64986515114354246910296094),(1992,8597218688323234226386),(1993,123159664476249),(1994,1139516820946280621),(1995,96768768655499),(1996,15436873824),(1997,7121294485151041167390),(1998,86867257516055),(1999,1094492919300546707),(2000,128104850071694),(2001,64986219880867479893917830),(2002,963870387023831186),(2003,1067476271016509584),(2004,15435907119),(2005,435807790716392139002450395270),(2006,842269899086880907),(2007,8375632554165831827623),(2008,136904567423190),(2009,7121262966551994310710),(2010,68917073752784360993030304),(2011,69289822828910869351608530264234631194),(2012,9335156008563756302517),(2013,9150454358654328373421),(2014,128106460790951),(2015,1139516820879220912),(2016,1089956879381307423),(2017,702640713217220636),(2018,1067455378080784550),(2019,869298094457921712),(2020,564558995521729838427049132200),(2021,1035926881885814886),(2022,1040437629077020841),(2023,8892375580907947810982),(2024,7121276478999942758446),(2025,16175112368),(2026,15033311328),(2027,7084198295981418356761),(2028,74962292998031483535220909),(2029,614091105974070521880817033383),(2030,101167351849095),(2031,8265082685865290072207),(2032,8191178615430451536019),(2033,75264635363083714307678358),(2034,864793389546553377),(2035,1094475325906346131),(2036,7084252339176946802713),(2037,792729752087707787),(2038,9150666051479267508390),(2039,8191142586633432572043),(2040,6494042131852153766027),(2041,16309248159),(2042,6789226074074862731402),(2043,1121523863249158325),(2044,1008885488952279121),(2045,1080962878159519823),(2046,623996742166607659126263726214),(2047,564555066033151200969620537478),(2048,8412584591307564245134),(2049,1116991675178483832),(2050,846824135148410040490903928854),(2051,12765628834200420999194),(2052,284755528844466903997535723542),(2053,74962440810696296556298390),(2054,1085473625417834557),(2055,37783211917454912755327005),(2056,554664240067176916734906155158),(2057,68915893012529460567990440),(2058,9187564022332975931565),(2059,6936818040514165268627),(2060,72846082671014062343905441),(2061,1094478076094898346),(2062,9335137991417541386413),(2063,76473782579687914745594029),(2064,8412728729038313152669),(2065,309521584070549423607439925273),(2066,1089937637928083513),(2067,124806650757288),(2068,8412557571359201657000),(2069,1026919682631073959),(2070,8412526040113757872262),(2071,869297544769167533),(2072,564558995558641344821335548071),(2073,9150404784419448447030),(2074,869298094524981417),(2075,864770299802419233),(2076,1094477526137757831),(2077,68915671629080378624761991),(2078,75263934283211826116313222),(2079,1139544861982556347),(2080,1139514620849135674),(2081,76473708765686720051503284),(2082,103367622207080622914215958),(2083,1044959922549473415),(2084,5132063722038993922369994127515820),(2085,136903225057464),(2086,824254950485901447),(2087,828762948696760467),(2088,7932924206644854997131),(2089,968375087236792467),(2090,1040432681274720431),(2091,69823878640316744065187990),(2092,9187568552321285021865),(2093,1121515067424563317),(2094,1040437628540108969),(2095,1035914781552861214),(2096,9298280542513239957673),(2097,8523364137141049614495),(2098,11437499272096421175318),(2099,1121521114201645228),(2100,1139513522210095258),(2101,75264635255001721230229672),(2102,98967590600728),(2103,1139544860909068476),(2104,98967590600810),(2105,1026919682631098536),(2106,5111786263590519763154935995531432),(2107,122609975640142),(2108,98967590600782),(2109,1884207),(2110,1884334),(2111,981870484633411611),(2112,86446239585456102966550542),(2113,15436562490),(2114,9335178534808968667314),(2115,16174817457),(2116,1139544861982597307),(2117,75264524642109965081100456),(2118,98967724851368),(2119,1085463728873414795),(2120,1139547611231748280),(2121,1008926170479853643),(2122,1523770),(2123,1982578),(2124,24),(2125,96768768655403),(2126,96768767647783),(2127,16643792985),(2128,2031736),(2129,1835104),(2130,963872585442344983),(2131,11437373169657520111647),(2132,14630608986),(2133,6862891406993494630427),(2134,76472970675220451356410024),(2135,8191075032088930541703),(2136,11806425149670160719904),(2137,1008859097451470879),(2138,11806208974138932191257),(2139,16107962464),(2140,1008911876089978911),(2141,2398328957001978265617),(2142,619026846056127575136335683754),(2143,1099011913835569335),(2144,1085463728873529489),(2145,869297544030847121),(2146,27808651491857247890653210),(2147,16107880534),(2148,1067480117562171565),(2149,1013416029702013070),(2150,15975317252734481530905),(2151,11806461196059701379097),(2152,75566608324875160833597610),(2153,123315045737123898500644930),(2154,6863017558368784269427),(2155,9224218816401206624403),(2156,1288112508703596570),(2157,8191142586633432547473),(2158,9150449853955390660746),(2159,1121502422235340957),(2160,1040455773099180175),(2161,9298163401634934923350),(2162,70126220951324129169359015),(2163,1753174),(2164,1121530463808970936),(2165,981851245260578873),(2166,75566829861467523177136274),(2167,1292624905967648790),(2168,14362001487),(2169,75264598474125008059506897),(2170,96768768655375),(2171,69822329064270008021229734),(2172,76169300342752747478810766),(2173,1418650926796947470),(2174,1121529912375124149),(2175,623996740321928747607938826396),(2176,1441249191900184608),(2177,1693488165703065656),(2178,8892393618399490113712),(2179,76473450448211049077776560),(2180,1049465169229701263),(2181,12765583798204147130397),(2182,9187564041576979701936),(2183,75264524628598619127906464),(2184,52178486817342868605389232924977979442),(2185,1139547611231649980),(2186,65894353213230434428870807),(2187,11843327642267988451354),(2188,13023919262985399754778),(2189,9150422831807669371055),(2190,15975236169797300600849),(2191,15385102504420222361626),(2192,14362001455),(2193,1085489020795486384),(2194,616566985757479887894736347296),(2195,75264635322574957832405161),(2196,73753441132048326315131060),(2197,9335178534809304211644),(2198,1085495067505336489),(2199,16616688722534411402086030355577626634),(2200,76472970819354883301900448),(2201,63145348290970494991996903881989120026),(2202,1085494517279621265),(2203,103916131229862),(2204,86441553765684210439553055),(2205,76473487377727441545355410),(2206,75264524470952838343073969),(2207,1085468127255675049),(2208,111830250545370408986271794),(2209,6973711533059362496566),(2210,76171219011303095710113963),(2211,828762948562706567),(2212,871585959133831136440144814112),(2213,11806713413031996907552),(2214,96768164479022),(2215,2535600816706162261670368614023197),(2216,26296202859679909463449626),(2217,16912449583),(2218,66497856824778177679360139),(2219,702630266581557309),(2220,16912449615),(2221,1004388484850630684),(2222,1121528813870096557),(2223,16107913306),(2224,10552181672741024563231),(2225,1966187),(2226,9187527987483609186358),(2227,131951059804241),(2228,15435677743),(2229,1876182),(2230,1121523314097201318),(2231,8228243255208392794269),(2232,9664061456),(2233,1022435325195247754),(2234,117654254460975),(2235,9187577550176570228920),(2236,842269349196734606),(2237,1966127),(2238,16106995791),(2239,16106512408),(2240,450657930079738895810215215118),(2241,647192),(2242,309521583664748077786442694688),(2243,385048),(2244,1040432130646196270),(2245,86441406191725022686732313),(2246,824254950418817166),(2247,80273610948687),(2248,139103590383803),(2249,626473226929701381098629152980),(2250,79171347292193),(2251,626466576878210581934686666891),(2252,8228094636420689674412),(2253,9150404794861318774800),(2254,9335083948771970334876),(2255,9298140877039728304144),(2256,1008927826593251472),(2257,131953207885966),(2258,76472970810329540158881946),(2259,4624941576783459198285937898668188),(2260,626470506366924346622926618800),(2261,647235),(2262,86742604520875811462660118),(2263,206716307021912),(2264,981870485908709403),(2265,12765858518331776286746),(2266,1121528813870317752),(2267,73450471636225143254401196),(2268,76472675437228434505547921),(2269,981871590655615111),(2270,1103507265045233832),(2271,981886983952621703),(2272,1139547609419653304),(2273,67404551261561588951695506),(2274,127008761127081),(2275,122601586933790),(2276,702611574951075868),(2277,85768014487580),(2278,1004402778501988382),(2279,73148240181321486027882666),(2280,113643491624268673533354039),(2281,6973711525362110013470),(2282,131949784834126),(2283,6973711527561803710492),(2284,1116992768381034553),(2285,810742502202245148),(2286,9335178534260957520045),(2287,1080962878159519856),(2288,702614873418768417),(2289,111829881506892948957519927),(2290,1135039612819316912),(2291,1135026959979126877),(2292,75566866831521260429058230),(2293,73753441132048326315155638),(2295,1121529913448792245),(2296,1031429878388105249),(2297,9335174030110903369933),(2298,1085495066498539680),(2299,1026919682966642856),(2300,9335174024610325127337),(2301,10551803340134145040398),(2302,869262905857409130),(2303,73450656261288018413158559),(2304,1139535513248047272),(2305,3579078221848289452046),(2306,708167595791306904534069272598),(2307,9335169500120178032760),(2308,9335178535360402038965),(2309,619043470298928926162072993960),(2310,1094498969231794357),(2311,1080966172666880043),(2312,1139543209829400749),(2313,4624941567414025805824533147648086),(2314,8458383848189244921429799096246303),(2315,15200680128819680215100),(2316,1080944184179867695),(2317,76473782557168813540286636),(2318,9335147007962846298293),(2319,5071154588063832872629420101435538),(2320,76471679376112044857458838),(2321,626473226929705883598476247224),(2322,1080969471202172961),(2323,309517350985362228406894460954),(2324,981883686357368922),(2325,42885315829791),(2326,72846045642424524180013212),(2327,136345952133198),(2328,1116994968679555130),(2329,12987624799770459734048),(2330,1139547609419407541),(2331,68915671633582329186009230),(2332,6641602578040792817697),(2333,1139516820207952017),(2334,1134960438653182030),(2335,1135043453861503065),(2336,122601586999374),(2337,1117015309644677209),(2338,708157923351723334167001563167),(2339,76473708765689470978318541),(2340,1134992874514653262),(2341,106394770402072395923546144),(2342,106389051186294267465375761),(2343,10469367836),(2344,1135024762163830873),(2345,708177870553815886262413033503),(2346,131953476337832),(2347,85768417165345),(2348,1080949679992872993),(2349,1080949678986092577),(2350,131951865110561),(2351,8929075414271926919334),(2352,14020660535072926580796),(2353,6789212565475876470904),(2354,1085473625686122641),(2355,2332702436106670014641409597054993),(2356,284753715345052498618726211606),(2357,8965959893569615552647),(2358,9298244507665215881385),(2359,1135039612752240809),(2360,1139540462862303349),(2361,16107003928),(2362,9187564043225643098295),(2363,86446239585456102966550550),(2364,1040455770616176806),(2365,1040455771018895529),(2366,9039913521744646299799),(2367,1080981565830078553),(2368,940906973449409311594649436220),(2369,963856088674541596),(2370,8191178615430451437703),(2371,1080949678985830433),(2372,9224214307853374275723),(2373,386275075173875757743683887136),(2374,1085495068377850032),(2375,9224466535823470641299),(2376,8043483056850581823504),(2377,1067478468093370536),(2378,1139543210835968173),(2379,626472622208528145703354466485),(2380,837748702038147105),(2381,1950091627960090650),(2382,126458870505568),(2383,12953460905),(2384,16643981359),(2385,9335147001915733975254),(2386,86441406101644783734988825),(2387,37782141862161457011204121),(2388,554664238849610735929219137632),(2389,67103500542411981100499098),(2390,8892357587952935330001),(2391,8892199937224012529742),(2392,9224466535823470682259),(2393,12885778496),(2394,76171514204273410609610896),(2395,117655865213017),(2396,76473524077542662844252320),(2397,9335065933273680707744),(2398,842273747645841542),(2399,131956832206944),(2400,74962256293718160435437736),(2401,16175112400),(2402,9298244502169805258924),(2403,74962256293718160435380270),(2404,963868737152409734),(2405,114856808282432136000020558),(2406,1040432681274703918),(2407,16913318012),(2408,5091486519804114359456443248599190),(2409,94907539740198321588387890),(2410,125898443726877),(2411,66526426882126),(2412,702640711069343769),(2413,309521584070553915114385768480),(2414,309521584070553915114117136413),(2415,515044717463179285298995609736),(2416,940910601038799641240698101818),(2417,44131105699797613446176793),(2418,616564265231213465769741877280),(2419,1135044011469643943),(2420,76171514199764864320585902),(2421,11437733490063571353655),(2422,1094498969097773234),(2423,8302034753247350628511),(2424,1080980472493310064),(2425,1572928),(2427,623968930305139101836910133274),(2428,837755296960430113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520702,get4 s2520702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47c57d82b5244d 0x3a24474881b121a 0x3a2c47381ef100a 0x66c0c280ff020a) (w 0x62e8c788ee829f 0x14c40cc84dd0056 0x1c7c3aa814f0a5a 0x53e0e681cf0e4e)) (q (w 0xad674081f325d9 0x64c78e80ff020a 0x160c0a7871f0eaa 0x2f8c1f8414f809e) (w 0x7e40fe81fb1036 0x64c07f8105029a 0x53c0e485ad0bee 0x2daa0a6c04f0eaa))) (q (q (w 0x16c15983f904a6 0x31cc24684810d4e 0x53e58585ed0336 0xba41598b5307f1) (w 0x187430192ed1f2e 0x53c2e084fb0a56 0x3cc43aa8fa10ca2 0x17b49618c290336)) (q (w 0x425460c871f1616 0x328c4d7414f8e4e 0x16c17487a48573 0x123424083358662) (w 0x37e00485c101be 0x1424235806d0669 0xb1c00580df083e 0x1204235406d9f42)))) (q (q (q (w 0xa1413d805a81bf 0x1a9c125806d05c6 0x1ed442087370cca 0xfd436a87c10f86) (w 0x160c58582b91686 0x42549618c2901be 0x17b40cd8e2b029e 0xdec393871f07ce)) (q (w 0x53e8b1917c80db 0xfd43e1884124c2 0x254a19ac5831616 0x21644ac88a31cfe) (w 0xcd41f3c94712a2 0x6149798e2b00da 0x2b0c393871f020e 0x3062036c1cf0336))) (q (q (w 0x1b63aa806d15b6 0x1c7c19accd905dd 0x5340368d7b0bda 0xa1417343f1809e) (w 0xb9e02d82ad1722 0x4722235d281134d 0x21042358567023e 0xfd43e087c30fd6)) (q (w 0x46c415c852b0986 0x1ba438b8b6d0c42 0x1e3c1208377045a 0x2f5c173825304ba) (w 0x56a173cb0b0006 0x16c459805d80ba 0x2c2c5b6825304ae 0x22cc5d688b48903))))) (q (q (q (q (w 0x120415c846b023e 0xfcc3e187831082 0x2c2c1738afb123e 0xb9e56183e71586) (w 0xd541f3d2731121 0x160c1f88e2905ce 0x1c7c06f87270eaa 0x53403681cf0336)) (q (w 0x17402d42e7809e 0x43143f982530f0e 0x47c1db84611b16 0x22944b2895b12da) (w 0x160c173893f12ba 0x13c06f87270e3e 0x16e0e7819b029a 0x53402d80871831))) (q (q (w 0x10dc968871680b7 0x41c29685310d76 0x13c3aa806d00b6 0x1c7c798814d0006) (w 0x1763cd8c1880b7 0x13c0a6875500b6 0x1b62b4846a80b7 0x37e4208aed1676)) (q (w 0x53402d81c900b9 0x39ea027c755009e 0x31cc5dc405b9f7a 0x13ec36285c10c5a) (w 0x1c7c79887550a56 0x354c0c5405da586 0x13ec2e08c731772 0x3cc43aa852d09ba)))) (q (q (q (w 0x1a9a0a6d2c30e3e 0x22c04d82e79f8a 0x5340178c1916ce 0x16c393804f00ba) (w 0x17b438f92c31852 0x1c7c96183350eaa 0x1a0c45a405d8bda 0x1e2c4208fb72596)) (q (w 0x66c560927720fe 0x20d452587011c2e 0x39474086d125da 0x10dc26e86230a5a) (w 0x2d9c73d8f7d03da 0x1c7c79887550b06 0x2cc402e8727009e 0x53c4a1409b80ba))) (q (q (w 0x1f7411b81f6829b 0x362418c82690c16 0xfd439a84ed099a 0x2ec0f48b3b03ef) (w 0x37c3e0838b071a 0x27bc3db8aed1082 0x2c2483f90810f16 0x1c9c0a686ad1616)) (q (w 0x9c29841e98e3e 0x75c04583f18056 0x26c03781e925e6 0x1d542c1850f029a) (w 0x1740cd804f0e4e 0x269c89c89828137 0x388c3e0825713de 0xd545b641e987ee)))))) (q (q (q (q (q (w 0x7a415b8893241e 0x2bec7a6907f15e2 0x1d54972805b16ce 0x262a0f4cb0b0336) (w 0x7a4235c9e30d12 0x12063338c6083d3 0x25744b2895b12da 0x22ca266c967114a)) (q (w 0xedc45388ab1b16 0x1e2c3db8aed071a 0x2362284d07f24ee 0x232446b889b0902) (w 0x94c2844701919a 0x100c29682ad01ca 0x16c0f6871d09ba 0x1c9c3aa8b671efa))) (q (q (w 0x385c3808b310336 0x1c9c38f81e9099a 0x79c05d81f680b7 0x2c2c1c680df0716) (w 0x27bc3e088410f6e 0x41fc84081e98f16 0x1fb475c41f78e02 0x7dc39dc2b91676)) (q (w 0xfc404581d7099a 0x1ab4287805b00de 0x1c9c0cd871f0eaa 0x1e446d7887c80b7) (w 0x46c61387878fe6 0x251c4a189511146 0x26c02d88c3124a 0x1c9c027858300ba)))) (q (q (q (w 0x94c41d85c080b7 0x3cec5b684fb00bb 0x2c2c584907f1c56 0x1c9c0cd871f0eaa) (w 0xb44130409b8012 0x31cc41d86a704f6 0x17b479d84fb0b82 0x26c97947a58012)) (q (w 0x1c9c38f87550f4a 0x21043e08b608137 0x2c24840878b13de 0x3e5a3d2c71f1616) (w 0x23c29882d11f7a 0xc3aa81d70216 0x1e9439d408f8012 0x26c037808f25e6))) (q (q (w 0x30a40cd87270b06 0x23e2f6871f2586 0x336421b810b0a61 0x26e961871f0eaa) (w 0x3cc404d808f2129 0x1c9c02785ed0e3e 0x23e02d80090006 0xfd426180df0f85)) (q (w 0x1d545858e2b1e76 0x1c0483f819b0e3e 0x37c2b48b728e77 0x20fc03640df95da) (w 0xe343dd87b50fe2 0x229c039884e80db 0x1e2c840806d076e 0x170441d825301be))))) (q (q (q (q (w 0x75c79d84c309f6 0x1d542c1873b25e6 0x240cd87270e3e 0x3cea2e0c70120fe) (w 0x42043c580df0986 0x1c0483f85c100de 0x66c38f87550b06 0x170638f846b0012)) (q (w 0x130c27d805d00d9 0x160c5858f3b00bb 0x24393871f0eaa 0x2bea036c70120fe) (w 0x100c8408f9700ea 0x1c6c38b8fbd0f16 0x130c35d853101be 0x1d540eb8f3b0216))) (q (q (w 0x24001819b0e3e 0x1b206fc70120fe 0x37c26681f700de 0x1c7c35685830a1e) (w 0x2262036c5c10336 0x26bc2308c0701d2 0x237c49e89e31316 0x66c38f858300da)) (q (w 0x32dc08d878680db 0x250c4a889591146 0x1b44618925128e 0x1c9c38f805b011e) (w 0x180c1a7405b809e 0x1d5429685310d92 0x23bc62c88f480db 0x39408487d51036)))) (q (q (q (w 0x37e7be834e811f 0x23c2968ad90d92 0x269a047c7551b96 0x41fc57d825701aa) (w 0x194454681d881ab 0x210406a8d5b211e 0x1e2c12987830f6e 0x39458492770a12)) (q (w 0xccc38f86ad00da 0x356349819b011e 0x1aec6d18cb303b1 0x365c3248c5b0016) (w 0x30a43aa84d319b2 0x7662f6871f2586 0x278c4c58c59135d 0x35407284d391be))) (q (q (w 0x4b0c61481d900da 0x23c2f6871f1e62 0x160c027819b00b6 0x39402e852c81ab) (w 0x7dc03781e924ee 0x1ab42c1850f1616 0x41fc393871f0eaa 0x1d54065405d8e02)) (q (w 0x32cc35e8c8a83d3 0x17426681e90d72 0x160c0cd808f0e3e 0x1b2455b843680bb) (w 0x494c296853115f6 0x1fcc603879101ca 0x26bc15c8b3b08c2 0x17446f89e31316))))))) (q (q (q (q (q (q (w 0x160c047800301aa 0x1c7c798804f0eaa 0x1b202ec05b0336 0x35639388c321b2) (w 0x239c364810901bd 0x35466c81d918b6 0x17b40cd871f1852 0x1c9c4a687551b96)) (q (w 0x1cc482d81e881ab 0x254c9708667127e 0x1fac3c8883f01aa 0x228c08d8c270fe6) (w 0x251c4a1895112b2 0x160c02d805d1186 0x1c7c798804f0e4e 0x2d9c31192ec80b7))) (q (q (w 0x1763938e810116 0x2bec02e80091e75 0x2fa42118bc51562 0x3cc425d852d18b6) (w 0x1c7c78e84fb0a56 0x13c3aa805b0bee 0x21040a792ca80bb 0x134c38092770f16)) (q (w 0x37e0a788a681ab 0x22444418481110d 0x766380819d04ce 0x37a0fbd1631305) (w 0x39406a81d983b2 0x11ac2c1871f0e4e 0x13ec296804f00ba 0x1d5438f805b1e3a)))) (q (q (q (w 0xb446c492f280bb 0x88415587c10566 0x142457d89ef04a6 0x42545848ab124ee) (w 0x12ec2bd846b0e4e 0x1a2445942b98e3e 0xaa2266c8a70903 0x17415c80d503b2)) (q (w 0x316c29680e5212a 0x16c2fb8f1d09f6 0x1c7c3aa85831e62 0xbba02dc04f0e4e) (w 0x17b49618e331ac2 0x35602d871f00bb 0x7664bf86891385 0x3542fb82a997c6))) (q (q (w 0x35602d85ad0eaa 0x220c16083551429 0x47544c2885d12b6 0x74c2c1814f1252) (w 0xae606a805b03aa 0xbba269c1270ad1 0x112c29586c50c4a 0x25fa229c75508a6)) (q (w 0x17dc2298e33029e 0x35402d87550572 0x1c9c84a871f08d6 0x27dc3f684d281ab) (w 0xaa402e85f68573 0x19fc4e1405d8b5a 0x2852229ce3525e2 0x256c44182c106ca))))) (q (q (q (q (w 0x47544c2885d1312 0x27741d882be8a13 0x23fc4e0896513c2 0x104423088410f82) (w 0xae4603878b13de 0xec45d642bf93ee 0x32bc434886b10b6 0x1fcc3f58791107e)) (q (w 0x39429684c309a6 0x14248af8127057e 0x28541a88a30857f 0x21744ad83b10582) (w 0x17068ea898512f2 0x277443482c11751 0x27bc23087c112ca 0x3941a889f7180e))) (q (q (w 0x3a7a160c52d1bbe 0x1aec15c871701ca 0x1c7c3aa82c10986 0x10e415f85c122be) (w 0x7540e98ac108a6 0x16b42c1819b0bda 0x16c02e80d50b62 0xafe3aa871f009e)) (q (w 0x5840f4814f0a11 0xec490b41618982 0x7a46c589610fd6 0x35ec4e189c5024e) (w 0x5847a089a312fe 0x160c15f85f71582 0x17406a85b10b5a 0x1d5438f804f00b6)))) (q (q (q (w 0x1c9c84a871f08d6 0x37241879078809f 0x2bec2a28541058e 0x2d0c15981f51b42) (w 0x121424583510d4e 0x1aec2dc871b08de 0x36a43248f9109f6 0xec4335898925ca)) (q (w 0x25bc4bc895b1106 0x1ab42c1897b12fa 0x1a4c027871f0eaa 0x1761d8866a80b7) (w 0x26d44b289e11122 0x10da0b0c68901ab 0x41c521853107e2 0x4b0c19a816083d3))) (q (q (w 0x16f40e3805b0b06 0xafe0cd871f009e 0xafc160cf531b49 0x1c7c02785bd038a) (w 0x256c0e1805a857f 0x10e6027897b10ba 0x1f0441f8ced1491 0x58421c44538762)) (q (w 0x2d9a21cc04f0b06 0x3bac6a281971c36 0x7b2171c20505c6 0x7a41a7812d1efa) (w 0xb8c1bb8755020e 0x16e438d848b0d4e 0x137427d86c90d76 0x336432486471f22)))))) (q (q (q (q (q (w 0x16f439387550872 0x4b0c61482bf009e 0x421c35341e98e3e 0x7a4171ca5d0cfa) (w 0x1c7c15f804f0b7a 0xec4335888283d3 0x5844bd895b1312 0x297417092c48873)) (q (w 0x15063aa8e608a13 0x7a428483350871 0x13c2de85832586 0xad20f4c2bf0e3e) (w 0x13ec5f3852d01fe 0x7a424285b91ea6 0x16f43aa82bf0a82 0x1c7c235871f009e))) (q (q (w 0x1fac3308c8e83d3 0x260c8ec845316da 0xcd41d88979024e 0x23244ad92c30b06) (w 0x32bc4f78452856b 0x2784434812706ae 0x1a2446b893512ca 0x10e634489a6857f)) (q (w 0x7a40ef42bf857e 0x130c7c84453809e 0x160c3c082b919b2 0x32cc065454192f2) (w 0x3a429689290d76 0x2324441854101ca 0x13c393875512f6 0x1c7c9618c2903d2)))) (q (q (q (w 0x424c6fc88ce8a83 0x151649789b51112 0x1a2446b8d0b10d1 0x151491988010f22) (w 0x242438d45c18872 0x3e4427d86bb0b72 0x30a4027875519b2 0x17022f6c71f2586)) (q (w 0x114c2a085ed0196 0x7a43aa85830336 0x114e38f804f0582 0x160c15a8335057d) (w 0xafe51d82c12586 0x231446e805d10e5 0x7d44624541919e 0xae446788d1118e))) (q (q (w 0x233458a895c83eb 0x2bec1a8807503ea 0xb1c38d80e50566 0x13ec35d85310cea) (w 0x3e4421b800b0986 0x336432486471b2e 0xc02d81610e06 0x160c51d82bf011e)) (q (w 0x7a434987550d5a 0x13c16092c31852 0x344c46741f58e3e 0x7d20d6c1ad1112) (w 0xb042de845305c6 0x1c7c235871f009e 0x2bec3448fa883eb 0xc1f882651c96))))) (q (q (q (q (w 0x137427d809b1b46 0x58466c86471f22 0x7d439387550b06 0x30a402781e9056a) (w 0x25e204dc71f2586 0x26d20b0c97b08f2 0x58421c8c5908f2 0x13ec29680e51612)) (q (w 0x26c24e84850b72 0x1c7c0f487550b06 0x28044bd409b809e 0x26d40d7896482c3) (w 0x5845848689056b 0x13c0f4809b057f 0xb8e27d8da28137 0x19246cb8f911dba))) (q (q (w 0x1d542c1854119b2 0x10de38f92c31852 0x26b44ae805d110d 0x3540728c59133e) (w 0xb8c005405d80da 0x33643248d971f22 0x160c047805b00ba 0x1c7c9618c290eaa)) (q (w 0x7a40fa809b086e 0x3dbc85c405d809e 0x7a4027843700ba 0x16a02ec09b03ea) (w 0x321406a868902c2 0x16e427d850718b6 0x160c02e84850972 0x7a4027871f0eaa)))) (q (q (q (w 0x4bb447d405b83ea 0x2c6988901090a 0x14240068007204e 0x2f6c33e8ee7049e) (w 0x24c46a181d11fa6 0x241a02ec71f05c2 0x2bec24e85b905a6 0x14b489c85d909f6)) (q (w 0x1fac07287910fee 0x6bc6478c070fe6 0x262c4d7896d08c2 0x16c4de88df13c6) (w 0x160c0f481f500ba 0x1c7c02785bd0eaa 0x256c0e1885c809f 0x1fc450d405b92f6))) (q (q (w 0x23e0a781f680db 0x1a2c57d404f809e 0x1c9c02790948137 0x1fac420865a809f) (w 0x2db46c387c10f86 0x220c71983652362 0x153c2a683b11312 0x262c4bf897912b6)) (q (w 0x3562c1897b1306 0x70e38f804f0d12 0x2784448848b1be9 0x25942f5854f1776) (w 0x70c29a89b51386 0x53c06a41c3809e 0x3560e1871f009e 0x38cc44181b3114d)))))))) (q (q (q (q (q (q (q (w 0x25ec4bf895b0a9a 0x22440d988b28387 0x4b0c71992f30d12 0x7a602785eb0a9a) (w 0x70c0f486891369 0x70c0a7804f01aa 0x22aa06ac04f01aa 0x23120e1c8cd0342)) (q (w 0x7a6452887f033a 0x43120fac1a710e1 0x7de230811f076e 0x13c2f590872245) (w 0x315438a856085c7 0x30a489182dd18ca 0x71c52e8419090a 0xb8c2de85b91362))) (q (q (w 0x35402785010e3e 0xb8c06a4437811e 0x218c88e87f285c7 0x233c02e8c8f024e) (w 0x267c4bd89b52126 0x1c7c2c182e30b7a 0xb8e047843701aa 0x448c71982e10af5)) (q (w 0x10e62f5854d2586 0x10e42de805d0359 0x10dc171808f0e3e 0x224202ec04f01aa) (w 0x158206ac9650382 0x12142108419066a 0x13c28085d10b72 0x294a027c71f00ba)))) (q (q (q (w 0x13c047405d80e6 0x39f2027c727212a 0x13c56542e386b6 0x42d407489f2866b) (w 0x10e60278756886f 0x16e2229c04f1a3d 0x3212284c4190836 0x6f443145418dd2)) (q (w 0x3cd22f5d1951112 0x42a44d345ed85ba 0x1f244208b608c07 0x12942ec88010ff2) (w 0x267c4ae88610762 0x1f0c6c34651a0ee 0x4764333d2150cb7 0x1e2c657466b92f6))) (q (q (w 0x1a244da8869242a 0x452c1734675824e 0x19ac90a82210f86 0x4bcc66c867512f6) (w 0x10e43288b0905de 0x28ec9618ab115f6 0xe0c02785830582 0xb9a328c33508a6)) (q (w 0x13ec2dc46758442 0x199435386cf090a 0x1cdc16982e90daa 0x20fc57d838b0e6a) (w 0x1fcc3f582570ed6 0x49c2308d8b218a 0x3b9a35cc583056a 0x1aee31d8c6d1b46))))) (q (q (q (q (w 0x278490a83570cb5 0x19ac34489b5126a 0xaac1298b6c8cb7 0x196c220822106a2) (w 0xec45588afb05de 0x1ae40b0465b824e 0x4bcc1d88b090cb6 0x180c5588afb05a6)) (q (w 0xbbc57d82d30d76 0xcd402786511562 0x29ac657445388a6 0xb649144651894a) (w 0x121448342df85be 0x49c6f984d28cb7 0x1ae669681ac8cd7 0x1aee66c8c6d1b49))) (q (q (w 0xb4435ec92b15f5 0x1b261708bda8d8b 0x24c4160867506fd 0x1b3c69d902712e6) (w 0x16e427d850717f2 0xb447e9865b0d76 0x2ac41778afb24de 0x31c62b47018b7a)) (q (w 0x13c3804715800a 0x11ac19a838308a6 0x1c060d3884c88a7 0x134c58447358356) (w 0x114e229808e8e77 0xc123c0c4b70bed 0x31c45e478789ba 0x1f566bd8bd28f4b)))) (q (q (q (w 0x9423eec7b7153d 0x1b2a128c485091a 0x1e1a246c7170c3a 0x1c6c36586cd06e6) (w 0x2f5479a47879966 0x1234295483b86ea 0x7d60d081f4917b 0x235a463c5090ac1)) (q (w 0x177c46348d19a32 0x231e22985010872 0x1a8c300870f0d95 0x122c0478b1d19b2) (w 0x2c744f685010b72 0x10e42ef88c70a32 0x2172229c04f08a6 0x231e4ad88c90356))) (q (q (w 0x1834101860f1ae9 0x25e488588a691f7 0x684467490792f6 0x1a6634c895f115a) (w 0x233a468c4d311a1 0x1f6a484c95f2166 0x17642eb80ad09e6 0x1da4536815924ee)) (q (w 0x117c1c687bb0f0a 0x37f439d856b0cc2 0xe341598e30815b 0x1e443b583f72102) (w 0xebc05687f30f92 0x37f44be88a71306 0x24d2056cab115f6 0xfd41a883570882)))))) (q (q (q (q (q (w 0x109428388f70f82 0xebc16991350cb6 0x194445989e110d2 0x2bec85180ad0d12) (w 0x160c9798ab11612 0x13c2878dfd0d5a 0x17342e28453233a 0x5da056c2ef011e)) (q (w 0x24c03d41599546 0xfe451b85d90ee2 0x1f243c887f70002 0x23bc3f987eb007a) (w 0x14bc26184dd09a6 0x56407280f101ea 0x24a45588afb0446 0x49c476896f23b2))) (q (q (w 0x18ac580820d1192 0x431e808e8003 0x30644bd85cd0862 0x256c69082ef0b8a) (w 0x2b4229858312fe 0xb4c89a40018872 0x270c4348d2100f7 0x1a2457d81270ca2)) (q (w 0x114c0478ab11612 0x17348518001015a 0xbbc2c184390b8a 0x2c7429186248003) (w 0x2422056c60d0c1e 0x47b785c50b9a 0x630184390b9a 0x3702279c683136d)))) (q (q (q (w 0x4a6c40045238832 0x1e1634189a88ee3 0xdda484c5eb206d 0x257a48fce95064a) (w 0x2d42495c5eb206e 0x22b46fe83af11ee 0x280634c899f12be 0x1e9629287a514c5)) (q (w 0x187429784fb123d 0x14ba48fc5c523d6 0x23444ae448d891a 0x1f243f583f5120e) (w 0x459c2ec88010fee 0xeac1f2828304a2 0x130c27d85bb1d2a 0x247c6cb81dd091a))) (q (q (w 0x13c2c1863b1402 0xd443728bfd0e2e 0x1a641c18ac90f4a 0x196a0eec5cd0b8a) (w 0x3a5418f89010506 0x1f5469b86cd0b76 0x13c29181dd0c02 0x1b945fe8d7b1592)) (q (w 0xaac59841dd8b8a 0x24041f18a571c22 0x1b348f5833f063e 0x348432386410c02) (w 0x35ec1c1804f03ba 0x1b9438b8ac917fa 0x621c84530002 0x77632386411469))))) (q (q (q (q (w 0x3f3a3c0c1d70f01 0x31c297861d0c46 0x2fe48428d3b060a 0x1714168865b0b76) (w 0xc161c1804f1832 0x180474287150da5 0x148c1c1804f060a 0x21d42e043058b8a)) (q (w 0x16ec32d82e10d8a 0x42c1830509f6 0x10e42e284530b9a 0x1fac39d4305811e) (w 0x48cc36787f70986 0x7443768d3b0a8a 0x10247ae8ed10336 0xb4456f8fd31aae))) (q (q (w 0x17342e2804f0b06 0x418283df0872 0x180c60c838308a6 0x66c6e781ac860b) (w 0xc16182808e8a8b 0x24047ac8f4b05cd 0x18047e682212402 0x196c2dd8bf9210a)) (q (w 0x148c8ce82d11f7e 0xe0c0278c190b8a 0x37f41c545c188a6 0x42e0808e8e2b) (w 0x3b422e0c3050872 0xb447df8fd31aae 0xc1460c83df172e 0x114c00085c1009e)))) (q (q (q (w 0x1e942974305811e 0x187421284fb0a56 0x3c7c300848b0c82 0x1c5c5fe87872402) (w 0xc143728ac91af6 0x114c1c1804f0002 0xc162a68a868003 0x15822e0d1e112b5)) (q (w 0xc14280861d8a46 0x13c22980011526 0x38ac1fc473b8706 0x409c17b92f30f0f) (w 0x1b3c300862b047e 0xacc3a182870d96 0x2c744f691230d46 0x20043e48457011e))) (q (q (w 0x428c29a8f6f0bae 0x146458e873b1a42 0x14742ef85cd009e 0x160c22980010872) (w 0x10e42ef861c8e77 0x2cba30ec0010a02 0xf7c55f8d21210e 0x1874229804f0e76)) (q (w 0x1d5a30ec08f0002 0xe2c17486cf0a32 0x47c6c587f30ed6 0x153c4bd89b5115a) (w 0x128c912473b8dca 0x174e2eb85d30b82 0x37f438a8ccd0ad1 0x1fdc3f588010ed6))))))) (q (q (q (q (q (q (w 0x180465585d28e87 0x14642e686cb0e86 0x122c24285350872 0x3a541d5873b0b76) (w 0x18742a786e50a02 0x160c02784530002 0x1cee08f88f68ba7 0x1d0e3008f291fc5)) (q (w 0x1b2c48091270c01 0xf74475851914c6 0x10842e985d52412 0x1b942808e950b76) (w 0x430e854f08a6 0x121489145d3809e 0x6d454882b30b76 0x267c2c185351156))) (q (q (w 0x1b942808e950756 0x221c027854f08a6 0x1e964ae80010c3a 0xadc57d84410e85) (w 0xd5449687a51352 0x20043e48d2306a2 0x257454885d70566 0x3a541d585350b06)) (q (w 0x13c22986e50a02 0x267c44388ab036a 0x430e854f0ba6 0x1d0c2ea87848e87) (w 0x114c30e85d312f2 0x258486687f28ba7 0x11841d583df0ace 0x223455f84c306a2)))) (q (q (q (w 0x25fc58e8b2d1386 0x174c69089b11346 0x153c229804f0b06 0x6000861d0aa2) (w 0x7d443981b31135 0x455c4c541e983d2 0x114e19a85bc83eb 0x1546453819d1105)) (q (w 0x24ec2dec11b1b5d 0x174e44b88b911ba 0x18764538d0d1191 0x11844598d0d11ad) (w 0x33623a1c5670c3a 0x14042b085b90842 0x96c48044218a12 0x45bc1d2850985f6))) (q (q (w 0x42540ae81650eae 0xb049618c290c7e 0x1e960ff926c82cb 0x1aea468cd591bd9) (w 0x121421046bb9af6 0x4252210c5010b72 0x14241d148f78002 0xa540bd4509874a)) (q (w 0x1e443d9833b07f2 0x220c40080e90f92 0xa568ec89291c16 0xfe40bd82bb225d) (w 0x1e44420831906a6 0x49440087f90f92 0x129403986510bb2 0x2784434893506ae))))) (q (q (q (q (w 0x1a248d588ff1382 0x4bcc58490a3052a 0x13c5658d1f0b06 0x2f0c12f8ef4852b) (w 0x35b40808ee51ffa 0xbfc1108eb7069e 0xd4c14a846a86a7 0x336214ac04f11ee)) (q (w 0xb0414a8353a586 0x391214ac04f1596 0x7bc67b42c18446 0x1b3a483c1370266) (w 0x3e5c1c881ef09ba 0x41c248fc2191cca 0x247c8eb89618d12 0xf441e68153106a))) (q (q (w 0x19f47b1890711a2 0xb0448388d107a2 0x114c47b829505a6 0x47c46324295809e) (w 0x3d8c41a891f1da2 0x23441e683d10cfa 0x28ec16982c1120e 0x2b2c47b8d1f052a)) (q (w 0xa56301804f08a6 0x30e248fcd611c65 0x173461c4a018b8a 0xa5614a8c189463) (w 0x2fda521ca3d15fd 0x7ba084c2250212 0x406c6da80550266 0x108621086ba949f)))) (q (q (q (w 0x1aee500894d123d 0xbba48fcfe51291 0x5945594295852a 0x34ec9378f4f1262) (w 0x1404367860118da 0x16e427d850717f2 0xb442e28fd30cb6 0x596000804f0eae)) (q (w 0x16e68cc82fb1e9d 0x36f40ae8db506fd 0x2b42dc82d714ba 0xbbc1e4926f0eae) (w 0xa540b2804f11ee 0x1aec21040ad88a6 0x114c056800105de 0x8742928bf68003))) (q (q (w 0x8648b640ada17e 0x10cc111862c82cb 0x4cc0f783a0852b 0x10866ac88d1147a) (w 0xbfc833821d0691 0x4dc09988ee88a7 0x1aee12f81ee8b73 0x23a0aec15d0811)) (q (w 0xeac76b40018002 0x1e1a468c3f50566 0x140462d494d8f82 0x141c85f4a0189f6) (w 0x6ac6574a5189f6 0x36dc5fe906a94d7 0x21f2546c4fb0a0e 0x7342fb4a938352)))))) (q (q (q (q (q (w 0x27fc2784a9f896e 0x105c3e2830f104e 0x14fc2a183f920f2 0xacc16382cd0c5e) (w 0x122c32d86a3198e 0x25bc4be846f090a 0x3c422f87da904f 0x15a42b585d90bae)) (q (w 0x27bc3f58a6d02ee 0x28f222fc7c10f8e 0x97c609863f208e 0xeac81f8ed72526) (w 0x117c1fc83f50566 0x2fe484282fb0606 0x209c2dd84e90a0e 0x232408d8ab11226))) (q (q (w 0x2624453898323b2 0x25ec4be897912b6 0x76439686ad0a1e 0x28c434c8583009e) (w 0xc0e19a88f70002 0x421451e825f211d 0xb4c160865b0b76 0x22cc08d865110d2)) (q (w 0x2c248518689123a 0x28c402785831562 0x23dc51886990002 0x218222fc303066a) (w 0x176418784a505be 0x20a44ff8a6d09e2 0xfe43e887c50f8e 0xacc31785430a7e)))) (q (q (q (w 0x122c32d86a3198e 0x25c42c1846f090a 0x3c142eb42df9342 0x14fe4cf87c714da) (w 0x150c4ff863909e1 0x1b842ec8a090ff6 0x1aa4407882b093a 0x48a4117863f0eca)) (q (w 0xeac1de83b91b76 0x14fc1fc83f50566 0x13a4283908505f6 0x267c1ab82df0b76) (w 0x23cc45589ad12ba 0x1a64181845f1342 0x1ab42c186931462 0x23dc000872d009e))) (q (q (w 0x387c0478615066a 0x27bc4a642df85de 0xcd696a88ae8607 0x25ea1dcc8d107f1) (w 0x1f2c40943bd8b82 0x96c7ac86c088bf 0x18f4322921d000e 0x10841118295208e)) (q (w 0x3064278c3d5157e 0x10e455f8d2105de 0xb7c02788f707aa 0x291c67342df8002) (w 0x1374361853f8796 0x2741578c188b83 0x240431f82411a6a 0x196c2dd908505f6))))) (q (q (q (q (w 0x13c55f81db0806 0x19161e5922d06fe 0x10245f082d1236d 0xf2c916837f0c8a) (w 0xb7c04785cd0b8a 0xbbc21c800111ee 0x10e427882ee8c8b 0xf2c55f86451a42)) (q (w 0x402788f705be 0x140454642df9832 0x18040b28c1889e3 0x2ff428c851d0d96) (w 0x3a541e783d32426 0x1b94027850f09e2 0x10e42e2919d0b9a 0x59600082df11ee))) (q (q (w 0x2a1c8dd810b1d3d 0x42a278c5c5039e 0x22f424685cd2376 0x148c74a87d509f6) (w 0x244734840909e2 0x2ff41b992931c22 0x122c2a58ac90e2e 0x17541e59089157e)) (q (w 0x1b9447b804f02ca 0x2f420b2c00105be 0x152c38b86410c02 0x16dc37283d5157e) (w 0x12361ea8abf1a42 0x4a4c708815d0121 0x1c5c323848d06e6 0x34842a58f510c9a)))) (q (q (q (w 0x16cc1ea8db9157e 0x1b940b285b70b6a 0x402788f705be 0x256c58a88c88123) (w 0x98c5e1903882bb 0x36d402a901a82cb 0x4154716921285bf 0x3e7c0fd448d858e)) (q (w 0x30b490991970702 0x1a8c084863f091a 0xbfc287865b181a 0x122c24285cd14a2) (w 0x14a48b98a1c891b 0x17341108f0117ee 0x465c3a380ac89e3 0x3342056c2ff15aa))) (q (q (w 0x4040a4464585fe 0x30b40568a430c8a 0x46742e6810909e2 0x17142dd848b0a46) (w 0xb7c0a440ad94a2 0x4ac43ec88351b6a 0x16ec24680ad0c02 0x17142e6919d0a46)) (q (w 0x2944000804f0872 0x592056c09111ee 0x293c80d82df1d6e 0x23dc17f80ad07aa) (w 0x2b60488001009e 0x52605680cb0121 0x180431185610a5d 0x170408092b11b2a))))))))) (q (q (q (q (q (q (q (q (w 0xbfc74a85230a7e 0x4ae20b2c3cb14a2 0x5948b787cf14e6 0x13c0a485c50b9a) (w 0x23dc17f8001015a 0x114c81340ad8122 0x7cc16f83cf07a6 0x42fc26e811d0212)) (q (w 0x146c1a541098dca 0x47408486008293 0x404880ad11ee 0x28047604001809e) (w 0x2622027c00118b6 0x1a244f04091973a 0x38e45bb889c815b 0x38cc8108d648213))) (q (q (w 0x12642488c68823b 0x5e424a85d882cb 0x1fcc3f587910fee 0x7ba0b2c1650ad6) (w 0x4061a78eb70202 0xd3c1a882e916a9 0x41320f9c2211d0e 0x383c5e042df804e)) (q (w 0x13e5e4804e8873 0x2302229c2ad15f5 0x498a109c69b0426 0x524368448b85ee) (w 0x12361688afa8293 0x482a26ec60d17c5 0x1c5c38e86e9048e 0x44347598647050e)))) (q (q (q (w 0x2aa428b44f19af6 0x2a1c5e084f08a7f 0x167465e860d09ba 0x1c7c37285ab0b5e) (w 0x1c5c3238a8689bb 0x1b9426e854f1af6 0x24a475f88c889bb 0x3afc49944f192ee)) (q (w 0x29722b0c99311aa 0xa411645c183aa 0x220c95389428c47 0x19164c588a71192) (w 0x3b42326c5e70e35 0xab234dc37506e6 0x1872360c2ab2212 0x25dc4c589790992))) (q (q (w 0x5dc4fb90aa8c3b 0xf2c1b98d908d87 0x11f2365cf5f0e46 0x3dc43658373157e) (w 0x5ea23ecf5f0796 0x1c8c77c46cb80e6 0x1d962ce8d628dc3 0xdda08ec59f0239)) (q (w 0x3fc0cb47cb8652 0x18ec9738f3e8f9f 0xddc1238f068fab 0x1f6e19485d50de2) (w 0x361a407c4af23e5 0x209e51b881393e2 0xfd41a882b32599 0x1c6a414c3f72162))))) (q (q (q (q (w 0x3bc2415c36b1f1a 0x20d616282c1085e 0x119a45ed1230bed 0x119e38e871b0c8e) (w 0x25cc1458fdf0d4d 0x3e3487448d1971e 0x2408648f786d6 0x2e43e649138006)) (q (w 0x2bc3e640b989d6 0x19cc73544f589ea 0x32ac1438c1a8f9b 0x25363918750923b) (w 0x39c08980af02ed 0x39e0438e4e815f 0x38ca4b8c0091fd5 0xea500c5f3153e))) (q (q (w 0x29dc8534a1d88b2 0x8c41df4a318f1a 0x42fa1dfc3f907ea 0x3141d44a438986) (w 0x69443f4a4785fa 0xbf4523834a94a3 0x3245a042fd8eaa 0x2f320a2c729028a)) (q (w 0x291e82286d7155e 0x290a2c0c7290b01 0x8843164a438daa 0x2a8e7938198951b) (w 0x145a554c53f02f9 0x29dc553833d1dee 0x10ac31589b2955f 0x4648a84ac3884e)))) (q (q (q (w 0x1c72578c2eb15b3 0x19247b687170fb6 0x177c2f284388fb7 0x37a221cc7550fb6) (w 0x13242b647db8fce 0x2c76192874e95ff 0x2bea4fcc9f911b9 0x1fb42b64b3b859a)) (q (w 0x2d5631d8d8096a7 0x3ffa5b0c08703d9 0x2e325b5c00b000e 0x45c2b44b6d858e) (w 0x1d4a5b9c3a315da 0x2f725bbc67304fa 0x2bea5c6c11b16a6 0x115c38c4b9d8562))) (q (q (w 0x98c02c8580976f 0x1606390805680b3 0x249a5dcc0091cdd 0xe325e2c87f01de) (w 0x243a137c27704de 0x16746b542779c56 0x2f4e7368ada97a3 0x2f560e68f410be9)) (q (w 0x464a5ebc1a72315 0xbac19e4bf98e3e 0x73454f913097fb 0x16cc0e485f2953f) (w 0x309e53a9130981b 0x367202cc05904c1 0x10bc63e4c2d8ce6 0x368a62bc64915e6)))))) (q (q (q (q (q (w 0x1bc63398efd0de2 0x2d4e0938b53146d 0x19cc7b182c70d79 0x32143798c5720f2) (w 0x316e55c906e98b3 0x257c4a489031159 0x49dc361894698c3 0x31a62f5895e8d87)) (q (w 0xb1c76c4c6b8372 0x316662c82ee98e7 0x10da54fc5c7153d 0x8547a34437834e) (w 0x320c22586249917 0x32de0eb840a9947 0x33ea666d1d912b5 0x43847bb4cd18a7a))) (q (q (w 0x40041574cd99fda 0x32de16d8cb699cf 0x4b4c17483851e59 0x23244a181270f6e) (w 0x300a1c2c8a70b1e 0xfd44fe8ced834e 0x69c3aa87c90f22 0x69c159815c93fb)) (q (w 0x220c03782ab01d6 0xdbc581822112b6 0x1b3a0aec3511192 0x33ee3aa832d0642) (w 0x1012685c36d2069 0x40bc3aa8d0b110a 0x8547cb808a910b 0xf144424d19964e)))) (q (q (q (w 0x75436348858412 0x21c407586ca9a47 0x66c0eb884f1a6f 0x354e63d810c9a8b) (w 0x36d26acc3c9007d 0x1a847b34d918e4e 0x36867c28cbe9b3b 0x1aa20b4c09902d1)) (q (w 0xc947fb4da38c7e 0xf1c1618ed69b4b 0xdcc8f74db584b6 0x36f601584349b73) (w 0x1f2e38b87cb0e39 0x13826e0d15d18e5 0x1b4c60f80cd0aea 0x1c9c17d920d0746))) (q (q (w 0x86493c8e648da7 0xab431182aa983f 0x372e06783088c47 0x3c1a251c4a30bb5) (w 0x377e54385ab0c7a 0x36f211dc23b0f25 0x368c15786290896 0x3b9a314c63f0432)) (q (w 0x280a3c9c6a521a2 0x1a9c35182b30c5e 0x3bcc3198b4a9407 0xdfc9084ded8e46) (w 0x1b3a6fac5d51be7 0x80417d85091e6e 0xe826fcccb50e4e 0x1382319c3a30c66))))) (q (q (q (q (w 0x15ce27d8573019a 0x384639b86570ad5 0x1e4a5becb7d1d79 0x302c6de4793a28a) (w 0x3b447d78af5055e 0xf441e68ed09817 0x24d426490069b7b 0x385e49c892d1252)) (q (w 0x3ad483287051d2d 0x2a9c3f987b301f2 0x1c1626487ef1042 0x3092517ca2f12b9) (w 0x47da612c7c1105e 0x38c62048407048e 0x379a71ac5390bb5 0x38e629c85db1576))) (q (q (w 0x44138831b16b1 0xfe405781130472 0x13a18dc17b022a 0x2d662e28c110a9e) (w 0x28d2608c1a11205 0x3a1c51a4e458442 0xc6e18d83f49c97 0x25724f9c9f307e9)) (q (w 0x163c45941c38386 0xd5c49f4e6193c6 0x46c4594e6b92ae 0x251c0e18a2e9cff) (w 0x28be1be84048387 0x1edc4208e570711 0x7fc3398b229caf 0x1c2c35785129d0b)))) (q (q (q (w 0x36bc3c689ff154e 0x3a2e29e80e922a2 0xdbc6e38e150815 0x359e6b385bc9c2b) (w 0x3992540ca811e89 0x8e401b4e65859a 0x8e68098fc8806f 0x42f2442c3691109)) (q (w 0x40bc161825b078e 0x1a0c42e4e958eaa 0x3aae55090649d3f 0x3ad60778eb38a2a) (w 0x46487d4ec18a7a 0x3bc71c4ee39e8a 0x251c4a4887d12aa 0x3bae24d85149dcb))) (q (q (w 0x29c054804900d5 0x36fe0628dbe9de7 0x2fb225ecbfb0979 0x2d2c7184bed8392) (w 0xf541d281c7150a 0x69c7004bfb825e 0xf5461b4e3186aa 0x3be65568cf49def)) (q (w 0x14fe07c853f1b89 0x2402780c9ed2245 0x44fc1558f05858e 0xb3451a4f1d85e6) (w 0xb7c21791f724f6 0x4af417982ff228e 0x23a16fc341165a 0xb7c83e4f27a03a))))))) (q (q (q (q (q (q (w 0x18ac31d8b309e53 0xbc1a282df1e52 0x14e442642dfa57a 0x41f412f8f1c9e53) (w 0xd1416f8341165a 0xd1417f842f1cea 0xd0693f89b685bf 0x18b216fc2df011d)) (q (w 0x47021a2cef10a52 0x40f438d45298aa6 0x459c7fc89b68aa7 0xc03084549e63) (w 0xdc43248e1280c3 0x3cde8ae82ee9e6b 0x11da7a2c22105dd 0xdc479a834d20ae))) (q (q (w 0xb7c17982ff1202 0x245e69e891688ef 0x379269ece951831 0xdb45cb922105be) (w 0xbfc1e591911202 0x42326f2cd3d05e6 0x10140478b9705a2 0x404a79acd3d05e6)) (q (w 0x3064168913f1fa6 0xe4679a808f0722 0x212c35985fd1385 0x151c4df870b105e) (w 0x2054836860f0c4e 0x1ffc8138c652006 0xd4419f836d1202 0xbcc17f82e90722)))) (q (q (q (w 0x11da1c8cde51a7a 0xe44381836f1d32 0x38ea1c8cd3d1bca 0x38ea2fec885042a) (w 0x3a642fe87551656 0x246a69ec36f0e06 0x147c3738559165e 0x8fc7098f6d0e32)) (q (w 0x34f41008245043a 0x1d5456785fd0696 0xe447bd87031d32 0x2ac4470491b86de) (w 0x246c1e58ad5202e 0x2b3c1a58cb10bfa 0x1c0c1b78f7b1d32 0x3062470c3910eaa))) (q (q (w 0xd243aa8acf0bfa 0x1e2451a45fd8722 0xbf610182fd0542 0x68c4e284ad1c91) (w 0x234c16882cf1346 0xea409f8971028e 0x29b417e81ed04be 0x22bc2cb87bd108e)) (q (w 0x32c41a483ab0792 0x82430687d90ffe 0x27441018755159e 0x415430986112112) (w 0xbf64e68ab11232 0x246417e80f70809 0x1d542fe89b11562 0x3f4a07bc8e10722))))) (q (q (q (q (w 0x1a044e242fd85a2 0x3f4453089bf05fa 0x1834103860f1562 0xff41d044ad81ee) (w 0x1d5474a823920e6 0x12b460c836d06d2 0x28d207bc39101ee 0x38b4191905515be)) (q (w 0x38ea11cc7550e9a 0x34fc00043919f2a 0xd4436a8eee895b 0x2ad48ff43918722) (w 0x3e241c8819b0a8a 0x160c11c86fb095a 0x2afc685874d0ea2 0xdb47a342398eaa))) (q (q (w 0x38ea1c8c2c9042a 0x27121feced107fa 0xf641fe82fd0d06 0xe441fe897f07ba) (w 0x8e611c83dd07b2 0xf741ec839107f9 0x3fb43fa42fd8c22 0x2c81382d103da)) (q (w 0x36003800d1da2 0xbf456f83232411 0x1d541b483490472 0x17f63f289a887fb) (w 0xda41fe8adf1c89 0xbf43088d0b001a 0x19cc51a400d8472 0x8e400683fda192)))) (q (q (q (w 0x27943418988801b 0x16ea340c00d0473 0x1a046ab865b2352 0xff43a687510a0e) (w 0x27343aa82c307ba 0xe4490343fd801a 0xda456f82388d03 0xff43408d0b2006)) (q (w 0x283475e400d801a 0x266c44b9243254a 0x172c46e81a30b92 0x2acc8014239935a) (w 0x283a1fec6c71f06 0x21b444b9243094a 0x22e41fe819b03a2 0x23744c4899b0472))) (q (q (w 0x8e64d685cb0b92 0x237409386511311 0x66c0e881c710da 0x255c11c858907fa) (w 0xff600689eb01ee 0x2ec27686af0dbd 0xedc2c48e3f1a8e 0x23740b289888ca3)) (q (w 0x22e408f89eb0b12 0x3e22340c0f712ae 0x1dc2340c6810b9a 0xccc3408ebd0ca2) (w 0x22e408f89eb076e 0x225a328c0f712ae 0xff445c8651036a 0x3dc4ab89eb0472)))))) (q (q (q (q (q (w 0x43e47314239801a 0x3dac16780851b9e 0x41e21fec19b0372 0x3e0c3638ab30d06) (w 0x2acc1a391df0336 0x66c7c183fd0d8e 0x4b046b8465195f6 0xd1c81391df0d03)) (q (w 0x2bec7c186c71566 0x1b7e4b090788d8f 0x17344bb46fb8722 0xbdc44e88b68ee3) (w 0x34ec51a47d985d2 0x3943fac34b1d0e 0x20043c8836913ee 0x34ec82a48478bae))) (q (q (w 0x211c1b48ac1160a 0x49c0b2922e913b 0x8e444e854710e6 0x3edc67d8998913b) (w 0xedc3fc84c314ce 0x2fc445485d71882 0x22742e68c551432 0x22761b485630472)) (q (w 0x41540c383471469 0x45043ec48d38696 0xda462a88d305d2 0x130c67d88da8fb3) (w 0x226c6208fb719de 0x1fac400876b1bfa 0x175c3fc88410fee 0xf5c56f8ac091c3)))) (q (q (q (w 0x1dac42587d911c2 0x175c42388010fee 0xda4235889d0a6e 0x3411c86510df6) (w 0x262a3ecc0f715f6 0x237c43781271086 0x1b1c62a81d1247e 0x158c3ec85891672)) (q (w 0x2bec00686fb06d2 0xf5c56f814c8d8f 0x2bec36386fb06d2 0x39436147d981ee) (w 0xda407b82f70696 0x18d46c587949087 0xf0c4a1823d08e6 0x131c77787070e62))) (q (q (w 0x210c4aa86d714ce 0x228c686811b0ad6 0x1bec18785630fb2 0x20043c888e51282) (w 0x1fe442087f70fd6 0x16242eb87fb13fe 0x8e432886c712b2 0x11ce07b8afb001a)) (q (w 0x2d4076823d03d5 0x1c1c1e18c410d62 0x299c2648de7179e 0x1fdc4258aad0dae) (w 0x16242eb87fb13fe 0x255417b88d2816b 0x228c43e803d016a 0x31546028ff5128a))))) (q (q (q (q (w 0xe4423988c30b9a 0x1bec1b4830f0412 0x1b1c4ac82390ca2 0x48c407b8afb001a) (w 0x425205ac0f70d8e 0x3f6c72240ed81ee 0x102413e828b0556 0x28d20f5c2c3040e)) (q (w 0xab411082811fb6 0x7ac0c4823d99ce 0x7ae1618207040a 0xb0c10382050479) (w 0x1a9c86482ee847b 0x27bc3fb85d9093a 0x23c0378b09146e 0xf0e11e81eb0586))) (q (q (w 0x16fc2ed8ba113cd 0x467c91f89ff0fee 0x24c43c689ef06a2 0x162459c8eb912e6) (w 0x8e400680f70786 0x1bc2b181eb0586 0x194405a80ed047a 0x3b607b8afb001a)) (q (w 0xa2c0f5cb231469 0x8f61618391080a 0x3ac49886cb10cd 0x1a3444788d51116) (w 0xf0e2eb88010f22 0xff60cd8ab307f9 0x33420f5cf5903d5 0x471c44180911996)))) (q (q (q (w 0xcfc77783c30daa 0x2ab40f5823d06a2 0x1d5429b85d70fee 0x172c1fe82c30722) (w 0x3411c86030b92 0x180c2e48b1901ee 0x8f6352808e83d7 0x1fec4ff870d0c5e)) (q (w 0x3d1c1a892430bae 0x8e40f590c90442 0x3dc00683fd0586 0x15fc20f846c83d7) (w 0xd3c36780c51496 0xcfe3aa84df0602 0x176c24e86a722cd 0x18bc38689ff0ff6))) (q (q (w 0xd44041802b1602 0x20d2041c2211e8e 0x24c478185c9067e 0x160c04181fb0116) (w 0x6247a38f972192 0xb0c155827d0812 0x814103822119ce 0x7ac177924307fa)) (q (w 0xa3c07680f7001a 0x3d14155400d8472 0x20e1618cb904fa 0x173a006d0a3001a) (w 0x32cc1a3851f030e 0x7ae006828f1db6 0x415441582f71d91 0x76a19fc3690442)))))))) (q (q (q (q (q (q (w 0x13cc1b48adf07ae 0x341c88c6512f6 0x11047cc43c3830e 0x31941b483c3059e) (w 0x4a721e1c00d0722 0x102c20389b7157a 0xda44d8828f068e 0xff6006839118ca)) (q (w 0xd2c7438d3b257d 0x31941b483fd0786 0x1fd21e1c00d0722 0xb4451a43fd86d2) (w 0x8e429b8ebc88db 0x165c4f787a90fee 0x276c4588cdb1326 0x11ce1e180f7129e))) (q (q (w 0x229a26fcebb02ed 0x137c4f787f71d7a 0x281c29b868d238e 0x8e4076819b1632) (w 0x11cc1e1828f01ee 0x3efc20283ab07ae 0xff4072818708da 0x1ea226fc3690336)) (q (w 0x471c922898b2492 0x7ac2b18b190d1a 0xf0c07b847309be 0x66c1fe818701ca) (w 0x44dc1eb83ab1f7e 0xda42368405065a 0x26ac9218a6683d7 0x32cc11c80ed135e)))) (q (q (q (w 0x149428f90e319f6 0xcb40f5850f0b92 0x3efc20283ab07ae 0xda41e1828f08da) (w 0x2d9a0f5c19b07fa 0x43448982399fba 0xff40c382f501ee 0x11ce1b481eb0442)) (q (w 0xb44239851f067d 0x8041fe81eb0882 0x2af423641eb86d2 0xda40f5840b080e) (w 0x3ec471d41eb8412 0x1a040f5800d06de 0xa3c1a391df204e 0xcfe00681eb1f06))) (q (q (w 0x1c0c1b78e991c75 0x172491480b507fb 0x341478f83067e 0x38ea05ac1eb0786) (w 0x1c0c1b78e990722 0x3b41c89228867f 0x3414785c9067e 0x3b42076c1eb0786)) (q (w 0x45ac19fce3b0806 0x2d40f5800d0722 0x6b2006cc1901da 0x247205ac19b0d92) (w 0x41ca076c20721e6 0x43a20f5c2411696 0x365a1e1c36b0dd2 0xdac17b86e90292))))) (q (q (q (q (w 0xc7518b668293 0x102a236c2211de2 0x1562239c1d7059e 0x306c2818b2f17c6) (w 0x137e7e990e9236a 0xadc26f86911309 0xd44159850f15f6 0x110426f8e28856f)) (q (w 0xd44159850f056e 0x110449042b786aa 0xd4415982b71276 0x145215bc35506ca) (w 0x147e29c84f381de 0x14966e383cb1c29 0x392a31acbc10e39 0x2152328c0cb06de))) (q (q (w 0xdbc16186818882 0x2152363c9850196 0x193a364c9850442 0x2fd438c84571d5e) (w 0x3b1c245882b0646 0xdbc59687030592 0x1a040658f7b018e 0xdbc4c286c70d92)) (q (w 0x232a063c6510196 0x2a0461a46519f1e 0x31e0638b308d03 0x4aba363c1cf2079) (w 0x29cc6e3840b227a 0x127490146c986de 0x229c35386fb80de 0xdbc22086868e3b)))) (q (q (q (w 0x31c60c82d10196 0x1e2c7968986818f 0x2624441924519ca 0x66c32683ab0b1e) (w 0xc84196898b114e 0x3efc6918bdb1f8e 0x17144bb875506d2 0x250c2e18979024e)) (q (w 0x193606385c71192 0x33943c58385130d 0x26244418645248a 0x17a442e86c9033e) (w 0x17144bb87550976 0x171c4648943024e 0x25e4453898b0b1e 0x67e063800d0b86))) (q (q (w 0x66c92288810f15 0x1a9c332828b0812 0x23244c5858f033e 0x170c4bc89430b8e) (w 0x170445385c512ee 0x1d420cfc0c7001a 0xf7474286731bbe 0x25fc3aa819f0baa)) (q (w 0x1af20cfc0c7001a 0x19340cf90790722 0x23c36280c7001a 0xb7e16f834c833f) (w 0x3da1c2c36f1ef6 0xdbc3c78c390bce 0x23c80a83850a4a 0x1b1c93e4645833e)))))) (q (w 0x49d48748e091b56 0x2b7c1d9842f202e 0x416481683c51f8e 0x11dc81d834b0c8a) (w 0x14942ea8385202a 0x23c0cf836f165a 0x767 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619799),(3,1026919682631073927),(5,1026919682631073931),(6,123160269168823),(7,657604719695413264),(11,2535548817783202240660741470543901),(14,10847144907794660253719),(15,963220717485135060304172531784),(17,557140120736047996191108112524),(25,693282995252667918627511648273),(27,9740205157030922625030),(28,954875282531164297),(31,869298093920854161),(35,1282437145588709876344517400990511179273355296),(39,569521335145027714113662017736),(43,9224371956933029675212),(44,73148203427459769927303339),(45,1008911879311573025),(46,86441775126610894857117713),(48,53199119393185895252344971),(54,859185701154617269142688104474),(58,86871082655759),(61,1085494517279613073),(65,1121502422369689773),(70,549697971582620330679600234630),(71,240),(72,1135043461780512846),(77,1425515),(86,16643981391),(87,708186330525489717430808944659),(90,8892339555959554949153),(91,282270278373146871828672757766),(92,16617236416925606785221221818539524102),(95,8117414157133615882380),(99,122058744193102),(101,136354341593271),(106,105560230600737),(107,136125575894832257351907518491613175422997),(111,16107405340),(112,56826155070416369027793036),(115,8892118868581959327883),(118,9187573055923462873261),(123,1008928925031030967),(128,64986515114354248252702858),(132,37783396492986988307562525),(142,599232802892935527474352808093),(148,1825580289944514897476308764278790),(161,986391685037899935),(162,8191340759859906896010),(164,9187573047676252905653),(165,981886983952629915),(166,16107651130),(167,1966159),(172,16926990787607296603275286),(174,5050891975526987234980849873772622),(176,1008911880251097121),(178,29319845736435318991872026),(180,4624926718781908451817054773846159),(186,20106906138682654987015912187284865038),(197,9799024774),(207,106115355828302),(214,123155906691105),(219,85771571175457),(220,85771571437601),(225,792347518684199853932508037176),(236,229),(238,16712016073),(241,80273610948643),(244,105563720744993),(245,619038935314323715380433182874),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,4685689757393953241241532473016346),(250,1134992873239355453),(251,309517351981630540618521722909),(252,92918531571846),(253,95117554827398),(254,99515601338502),(261,194620672491619),(263,11437526291494759424041),(265,117659959279639),(267,792729753027223687),(275,100067437764751),(276,1139548710609158337),(277,9187564044322335940742),(278,1035927981128999046),(284,56221839838154331956265095),(285,2271889873848535090615370587144226),(286,15839592624),(289,13758685321),(296,8597178146578054250641),(298,1884266),(300,10994736874783114616842),(304,102266259734699),(305,95669055742090),(306,102266125508746),(307,1080950782457413665),(311,1414190210337841178),(315,136352328237113),(316,560806112327559904653583697038207839625245),(319,435807186179695355393024835718),(326,584376614251204040031361687691),(330,1040455773166362759),(332,37782289463144991374442527),(340,132506252378321),(346,1008911876761067551),(347,8522787610959347589145),(348,27808651527885493341773846),(351,123158188507169),(352,1040428282691068039),(362,869298093786652817),(367,9187320823005027131558),(369,571996609764109550677863374870),(370,8855504605810728960144),(371,8892267494516890919078),(375,230),(376,11289920815357093109778),(378,828762948898177171),(382,9335119960524277080239),(385,10589548091076791107616),(386,9335079445721964552407),(387,1089973376620331187),(388,1089971177462849682),(389,1089973376486105234),(390,1089973376620322962),(392,52174511276858908223245567086349860904),(396,114859759342597481028821024),(397,239478555724302879372056982676053456799775627191435274),(410,125904550895649),(415,564558995337248886341114331297),(416,1080987070233444441),(418,8523413698176286384262),(419,8892199938872944361518),(425,9298280541963484373200),(428,117570471175457090184601610),(431,11806479223652350337056),(433,8302034753247283683488),(435,2332704912893443004169322554933270),(444,1116998273120780461),(445,136352328261814),(447,136351858475181),(450,1121502422638190758),(456,106115154436265),(470,11806208973589042167833),(473,136902151168078),(476,792357189906239797223871676448),(478,1008911880116879393),(479,8296297847301297351307029557559328),(481,9187573055923462529205),(499,1966104),(500,9187347846252058771629),(504,999917878961627271),(509,2535600816705977672617048215519264),(510,9187347844052834156712),(518,12027736546106405347334),(519,2028466290842674116885172300431366),(521,9261233907786281304210),(523,14794739153262386675778),(528,75566829690313692289409158),(535,1982691),(539,2398346975798534291481),(540,76473745654666872280047785),(544,1040432681274704047),(551,1094502817254269129),(553,96768432914478),(554,53198934889708114599313542),(557,1049465169229701254),(559,2990435),(563,75264524628593670587252920),(564,8302021236950171861131),(565,2064508),(566,8523413693229826498735),(569,1013416031379906705),(571,76171514141193877023252652),(572,309514329630138465305336471574),(574,5132068675008076671835990320873647),(575,1008921229120831632),(576,10469629980),(581,73449032767664997121982584),(582,132504104607790),(592,12987052816778052313120),(593,12987016787981637378080),(598,16309264599),(602,12482895930),(606,594278322209923965346588983453),(614,1277980),(615,12470512453668838203410),(617,12765561280206010277919),(622,9335174031211086225629),(623,9187564043225508806832),(632,529893348768457662137108791310),(633,12617969311017995788313),(634,16617236399593237087901235419493253126),(639,7859263338288086687922),(644,619043470298793803329509327002),(653,119861331779735),(655,12618009843414642122777),(657,1008927827197239452),(660,1139547610023633080),(671,26297162157928485549760526),(672,9187573055923462799541),(674,8265010643115799986209),(677,1121521666105204940),(680,85767141728287),(681,616567892340979451651708567686),(685,136354476007638),(686,74961702850856957110714528),(687,819754099772031030),(688,4665484102188652763256395961466894),(697,121510397894811),(699,8966117539901095993546),(701,86871888756769),(704,9335052421375286984908),(721,1026942225773822109),(723,5050916748228279694518374927663136),(732,842259452384034894),(734,10551947467966604615705),(735,12987016787981636993041),(736,1085491218207842461),(745,86447346507248549999083611),(746,139104932995265),(750,2535600817008393658009086796701713),(757,123154966519841),(758,1121528811319795872),(766,39881261723601134788936035002602487830),(767,1621353595046060072),(768,1884387),(769,1785946),(782,856730677555863145197710762062),(785,8486322025807343861928),(788,72846304045474636931391657),(792,8264843959342521901081),(793,9224218816401005461676),(794,9187523509180333392056),(795,6715331001493094449206),(796,13282160193960348811304),(805,8892380107599735521449),(807,1080992019110232232),(808,453139858034494109173211119646),(809,1117024664621220008),(813,132505983885488),(817,13356465085861937627178),(819,41543303803326638014227901128359804959),(821,27808651527886044909617183),(822,1085473625619144864),(823,13429734148749316948012),(826,72846303964394450945704111),(827,1139533315029967005),(828,138554573168812),(829,9335151511560124850348),(830,138554371711148),(832,37781108803955435071840278),(842,36574175444400737622622240),(843,9150449852303505703046),(844,1008911880251736097),(845,75264044855604722401665196),(847,15906513073),(858,13651113095329869389874),(860,72846045642424522569400353),(861,842269349062525062),(864,8597218666330316988586),(865,86446239720617418101612566),(867,616562149648228911029689663622),(869,10551893412126692392977),(873,8966135555948537143477),(876,13872496542212319518776),(877,933474495296642634549762899982),(878,8892357587952868188320),(879,12081004712),(880,76473487157030168680571050),(881,8276139231400080858977336694308914),(888,76473745654651475627057297),(890,616566985868164852638690050230),(892,1135043461982863572),(893,7711383090889727664157),(894,1117027414004367540),(895,1135041812513841332),(896,648554082684100624),(898,859166961513258265664530341919),(906,94906506713487256108621874),(910,4888645075377087362923800149213215),(919,8357145076113027251948350610014240),(922,79169199546399),(925,8377254210081223103721064366563357),(929,104577913270422983351689298),(940,14351864145614343323654),(941,13651153631026661179442),(942,14315123789751604543522),(943,2312442300355490579888528234397714),(944,1121528812326486185),(945,15089733908562725388294),(946,626470808192523857961066045641),(947,309521584070576447955929595929),(948,3514655),(949,3547451),(950,1860050425496748082),(951,3285257),(952,122606217510990),(956,3449113),(957,3514649),(958,3547417),(959,76473708680108981215412381),(960,8302034751047320739985),(961,3416349),(962,131956025802831),(963,11807033199941621514272),(964,76171477306276163790143656),(968,3547423),(969,76171551093253558878208175),(970,277331515939561726010775109666),(971,262474119626695491017844785186),(972,3187015),(973,8191142586633432547467),(974,3186983),(975,2150183021712667094620374800023562),(976,3350827),(977,3186995),(978,1135039612752101545),(979,4464634531228745654297),(981,2892087),(983,16926990841650492131688462),(985,3547447),(986,3383611),(987,3416379),(990,14020088512500852293692),(991,80273610948675),(996,3547457),(997,9187523502581048852648),(998,1139543210836074669),(999,8191322730618527309966),(1000,14942313105852063088706),(1001,15052993570294320398402),(1002,76171588022775454071480489),(1003,1085497266528428177),(1005,15827824379233628250182),(1006,8458383848189244921429798760701983),(1008,2810177),(1010,284755528881373903497283764246),(1011,3514711),(1013,3383643),(1014,2842911),(1016,3514715),(1022,126453501517840),(1023,1089970077414260850),(1025,1080944184179867760),(1026,702641815480746012),(1027,1085491220019667089),(1029,262474119589653374185372729350),(1031,9335174030110903509197),(1032,3383659),(1033,10588994084000791724064),(1034,76171477310752275358351477),(1035,277331515939597768003812868140),(1037,80273610948714),(1038,1117015859333111863),(1039,3416435),(1040,3449203),(1043,309512515282083774287235506190),(1044,96722588789153246367678496),(1045,1121515066753458342),(1046,15906463915),(1049,138554371571884),(1050,73148535446313658018480273),(1053,1121515067424448672),(1054,26296350451642499535708185),(1056,3416445),(1061,3383667),(1065,3579060201952221806617),(1082,1008893188419747873),(1083,80273610948632),(1090,8228117154419162128559),(1118,72846082666535204345479328),(1123,864777999538044961),(1128,40047537110673792343730278093211050142),(1137,819735405792378934),(1139,837749804301860922),(1140,864771402066083904),(1141,16980533470),(1143,80273610948686),(1144,963869287847886934),(1146,981864992377716826),(1147,9187564043223428407462),(1148,1008886590141939808),(1149,127008962429102),(1150,8929061902373466005673),(1152,1026919683100868776),(1153,11806208973589243494429),(1155,6899875013319594303622),(1156,1008911879311728673),(1158,1134987379708313724),(1159,1116998272918487097),(1160,12886327360),(1161,117658348609675),(1163,1008901984511967265),(1166,1121528813870252205),(1167,1008911882129981473),(1169,9298028305192797995054),(1173,123158188392481),(1176,106114483200145),(1190,1139540462862303419),(1200,98967590600783),(1201,9298167937122211668057),(1208,96768768565387),(1209,869295894897729693),(1223,846818694760842776950768074774),(1224,14315123807345938333762),(1252,9335178533709792370861),(1270,125359158403281),(1271,3383583),(1272,2629919),(1273,19647258430245742634549270),(1274,9150593972441799458873),(1275,10551947470165694996502),(1276,9335137963375833579550),(1277,1292568830941724704),(1278,8782835536162544072894824801624089),(1279,3449209),(1280,564568668182813962463232630929),(1281,596758433233301089616807788576),(1282,1544752266454679566),(1284,36574286124865180886564896),(1285,12986944725439260139551),(1288,13909362977973501091862),(1289,13872496542762008059929),(1290,37782916774043986778587184),(1291,240188175866959701463600988186),(1292,123159664599129),(1293,1059731987518848873676346228762),(1294,119308287025286),(1295,66527567814745),(1296,340322580692757486922289767791000758681760),(1297,66527567552569),(1298,1139544312226996437),(1299,11806425149669892284448),(1300,8855419025868775497821),(1301,86441553801713007995387935),(1302,981834202628743191),(1303,74960522106096258303525032),(1304,10588822942266880737311),(1305,12987016787981636935697),(1306,1966310),(1307,10551947470165694996494),(1308,86441775180659589822799886),(1309,1008911880251637793),(1310,1094477525801844870),(1311,1013406134097330321),(1312,282280554095039643588122443794),(1313,1094477526070108243),(1314,11437526296992653131814),(1315,309521584070549423609117614102),(1316,11806479192865622130736),(1317,1135043461982617785),(1318,132506722082992),(1319,75566829690313692826280070),(1320,864726315042070545),(1321,10551974489564368805902),(1322,1117027414004408500),(1323,1139548161054187691),(1324,2629947),(1325,309514328670813196232205615135),(1326,1085473624679514269),(1327,75566276454642258394980506),(1328,1044962122311065775),(1329,9335174031209878143154),(1330,19647258394216945615552526),(1332,824246153117778006),(1333,10551893430268634284049),(1334,3514721),(1335,2892097),(1336,1445708812874547232),(1337,1085473625350676640),(1338,8892344075504450085024),(1339,3449143),(1340,1288108110657085462),(1341,309521584070549411513952895005),(1342,29319845736440270149992480),(1343,2842939),(1345,3121499),(1346,1139516820946149533),(1347,1139536065151606984),(1348,9335178522163108225184),(1349,1040432131049119914),(1350,1040455772025577647),(1351,1094495120404390089),(1352,29319845722916825407553568),(1353,837722860897443871),(1354,3383607),(1355,36574286156372784414244886),(1356,36574286084320138514333728),(1357,11843201539279130247199),(1358,19647073926779507122053142),(1359,9335079445721628532881),(1360,2810167),(1361,67102282859116691494977678),(1362,139105000005852),(1363,3449175),(1364,26297162157915291007500302),(1365,26599578080260235488083990),(1366,3383639),(1367,1042415336882693115867868577814),(1368,47),(1369,869290946961080477),(1370,1139516820342284448),(1371,1040432131183337622),(1372,1139536064883155144),(1373,2892119),(1375,139105000005820),(1376,16107421726),(1377,70125962426643834552836167),(1378,12885827648),(1379,16107700288),(1380,1139547611231617208),(1381,16779059415),(1382,16980361403),(1384,1126033512875180210),(1385,9335178507319298637978),(1386,1004406083547447435),(1387,67706745750898610778406958),(1388,215419400557778545337688121373),(1389,8191142586083341156491),(1390,8191196638075298168971),(1391,1085473625686343855),(1392,1425432),(1393,2580791),(1394,16980361435),(1395,986406526632845459),(1396,8191340757661487718547),(1397,9335137994166656278737),(1398,3416411),(1399,2842967),(1400,284752505349182113926925770781),(1401,1139547611231748312),(1402,1085494517078286505),(1403,1139543209829310624),(1404,1425487),(1405,1425454),(1406,26599578080260235488075790),(1407,12765664862997775466522),(1408,1044962120432017583),(1409,1040432130981970062),(1410,15436333086),(1411,10603847710),(1412,1294366),(1413,1134992872366907451),(1414,8929061886975671803965),(1415,9261130318940826394688),(1416,1134992875118403645),(1417,12885426223),(1418,19647110820264355939139598),(1419,15436611648),(1420,15436791894),(1421,8265123215508995563547),(1422,9335178535359059796149),(1423,842269899086766219),(1424,1085481871218122919),(1426,9150404801458388541468),(1427,869295345141883022),(1428,113),(1429,9224241334399477915822),(1431,132505715417264),(1432,1966254),(1433,1425521),(1434,15033172015),(1435,15033811040),(1436,1135030266030686301),(1437,132503030800430),(1438,11806208971939372072977),(1439,9298244482376448442537),(1440,9224371956382669422730),(1441,37783211921949166198521888),(1442,309520072027714081350872203293),(1443,2028466291749516073564784185065478),(1444,9298010295746184970396),(1445,1126002723596443802),(1446,37783396497499936803749944),(1447,37783396497499936804012088),(1448,1855518784631537696),(1449,27506087995559712257204238),(1450,9187564043226314383574),(1451,7121280982050149761170),(1452,75264118800228997047910600),(1453,1693481561117065272),(1454,13872496542762679066649),(1455,9298275992726473170974),(1456,6457112614357087412358),(1457,1116998267818156087),(1458,4464580488031405129753),(1459,837765749099577482),(1460,136343804387383),(1461,8412526041763293757582),(1462,1085495065290580110),(1463,76171218835662161023672476),(1464,1116994973847191595),(1465,1032517557564551106297108062290),(1466,981851245260513335),(1467,9335151512112028033195),(1468,8892393616199057277072),(1469,11806461178466844147744),(1470,309521583664748076135027572765),(1471,96216797241383),(1472,66525688438839),(1473,1139548159443116093),(1474,18136064262251954405949466),(1475,7084261359569871495198),(1476,1562766664964194318),(1477,309519768837001462063827255318),(1478,225331384312115152915699851293),(1479,103915594293390),(1480,96218677321870),(1481,837765749099683982),(1482,11585073225236054728730),(1483,1085473625686335657),(1484,1085497268072218825),(1485,131947905556497),(1486,93469629595694),(1487,1693481561116835896),(1489,1040455769877454919),(1490,69823878815973622005727400),(1491,9335178535359059861691),(1492,96723363592932890121797680),(1493,1396207697464320022),(1494,14020088508102268911676),(1495,136352327213111),(1496,8412728729038447386839),(1497,7084252354570109820987),(1498,68916963067816319242567830),(1499,1121530462198112440),(1500,544755278406032920444407013520),(1501,1026944424662982860),(1502,68917073752784361127248022),(1503,8302034753246813479069),(1504,1121521666642092236),(1505,136352328261805),(1506,864791189852258327),(1507,1135044011537080521),(1508,1026944424931451080),(1509,14899962043),(1510,13872496542762007986201),(1511,113643639274792352479641625),(1512,5132068672891829428833866667950284),(1513,67103279014826817004716171),(1514,68917073752787110040166545),(1515,86441406191734919298015257),(1516,1693488158186733624),(1517,106115020226720),(1518,86441553801710807428620317),(1519,66801195268999683409158331),(1520,9150454358654328406176),(1521,1085492869623087313),(1522,9298280542513307254996),(1523,999886538987937931),(1524,1013431976446238880),(1525,9150598492536249622688),(1526,8302034753246343717021),(1527,5132068672891940122809657764536529),(1529,1139544861244612796),(1530,14564253847),(1531,1094477526070509718),(1532,76473745663672971553325268),(1533,76473782489588980539187357),(1534,11437499272096353927190),(1535,1400655221998616608),(1536,3579078226246335963158),(1537,10551929440923711389721),(1539,27808651491856696322809878),(1540,8302034753246612430993),(1541,40047679174208306557639469903325290668),(1542,9335065933273478979741),(1543,11806479192865420607517),(1544,11806208973589243486237),(1545,69823878608786598065922194),(1546,9224358428539813773471),(1547,8228067599425534058550),(1548,174),(1549,1121528813870252208),(1550,29319698144468883111936022),(1551,1040455770481967273),(1552,132502963167313),(1553,113647919311233919278841905),(1554,1020135437826175646525613670425),(1555,76473450448213248302579872),(1556,9298244508218461757648),(1557,1135039612819472588),(1558,9335178533709792256157),(1559,29319698112917294823981078),(1560,29319698112917294823981070),(1561,9335178535360402260177),(1563,9224218816401005338781),(1564,16309272763),(1565,86445059002895914815307808),(1566,1139544862452711644),(1567,12765709902292852490266),(1568,29319845736440270149648410),(1569,986376289995956366),(1570,1126033511599218739),(1571,1544765462205054998),(1572,1396214294534086678),(1573,1292563883072307222),(1574,16926990841650492131721238),(1575,26599578134303431016497166),(1576,26599578080272879938953242),(1577,1085494518957400233),(1579,9335174030110903435433),(1580,1139547611097399374),(1581,9335151504965135564988),(1582,4612122915974116999197),(1583,14630469679),(1584,792349332072929274772731658272),(1585,12987070831177367224352),(1586,1008905284121591904),(1587,1544764912113598486),(1588,1008911879311720481),(1589,1008911880117420065),(1590,9187573055923462799573),(1591,8486331036855090659496),(1592,10551929453568162258970),(1593,9224457507731615899821),(1594,2515308503280075497729613917339700),(1595,10588976081698453446681),(1596,869295345343209638),(1597,116010826260627),(1598,1121523315976634537),(1599,8929264587446643253417),(1600,9224493566767821938869),(1601,1044962122311319752),(1602,1121530463808970968),(1603,1139547611231781084),(1604,1855536378965262368),(1605,828762948562706601),(1606,9224493566766748197045),(1607,12765561280205473407007),(1608,309519770017737215563648335942),(1609,36574286156395326617550880),(1610,9187514500331140169928),(1611,8302039255196167012536),(1612,11437373169657520209951),(1613,9335169526511208620205),(1614,1697892797673570336),(1615,1139544312227045589),(1616,106114683740217),(1617,1044962122311319761),(1618,9224358431288592842909),(1619,132506990280809),(1620,1585381974309797920),(1621,1121528814205984976),(1622,36574286084320138514137113),(1623,10551893412126692425745),(1624,101167352135815),(1625,1121530462130938039),(1626,1099011912359174291),(1627,1013416031379857553),(1628,1121502422705299632),(1629,134706416558269),(1630,75566866831521262576779476),(1631,549711876184927797274760921228),(1632,8191322730618527293575),(1633,8892344075504718160017),(1634,1013431975707648145),(1635,596758433233301074223644999712),(1636,1008892088102420513),(1638,1116998272918601785),(1639,127000640020519),(1640,12618117929806504124441),(1641,981886983818403975),(1642,10551947485558790660121),(1643,75264635322574957228515506),(1644,74962256293718162515812518),(1646,9187573055923462873301),(1647,7932870154652696526982),(1648,37783396492986989851140125),(1649,1562797455048327190),(1651,8412584591307429953678),(1652,544755279439118145865691332752),(1653,1292583676697788442),(1654,10551929459065653248025),(1656,1544770410074472480),(1657,76473487314676498885468317),(1658,12618009843415447429145),(1659,792729753094414482),(1660,36573216146123571549315086),(1661,1094497319091937461),(1662,6957492967278382196123699555794976),(1663,7626953570371634206016490371997718),(1664,10551929440373620023313),(1665,75566165751659821826482380),(1666,710650428004830577800832614425),(1667,76473745632148873740386504),(1668,9187564043226314358984),(1671,76473782579687914410311892),(1672,1126003273486254131),(1673,1008885483583037465),(1674,66498742345067554189582476),(1675,999917328870269063),(1676,477900170014446292195693691014),(1677,12986944727638820380743),(1678,127008760471591),(1679,16778977439),(1680,1139536064882999453),(1682,73148203422957272563351750),(1683,76171514199765414411894955),(1684,1085494518957547718),(1685,1085494518957662409),(1686,1085473625686147217),(1687,132506990485703),(1688,132506990485680),(1689,1855580357618237472),(1690,1085495067505336465),(1691,708148853788291758570403495953),(1692,828762946549137542),(1693,1085473625216540847),(1696,1085473625417711761),(1697,1085473625417687185),(1698,5801326277998667512979586556354588),(1700,74962256122559384362803360),(1701,127008761258150),(1702,9150670557827942441133),(1703,1135043461982617789),(1704,132506989699153),(1705,64685316704144713632112774),(1706,75566792792319196463841419),(1707,9335178533706839466141),(1708,869297544165040273),(1709,1085468127255666827),(1710,72846193360510996046315680),(1711,6369280803736230665563365718851643),(1712,1135039612752502985),(1713,8929224050653896777929),(1714,73148535482366097423524041),(1715,37782289539703984942719001),(1716,619043167846117597218147025034),(1717,619043167846122103570580537548),(1718,1094477526137757862),(1719,16779010207),(1721,37782916796570231252451357),(1722,8560329705972183711912),(1723,8929061901822569136274),(1724,8929264565456209174663),(1725,16711983320),(1726,1441253589946597408),(1727,1085492868750647441),(1728,1044962122311344342),(1729,623997044361412295409798979800),(1730,9298280542513911234761),(1731,11806479192865622130720),(1732,11806479192865622065184),(1734,9335178535359059812533),(1735,1139547609687875765),(1736,1094478076094898330),(1737,3579060207452397232153),(1738,842273746773524627),(1739,1121529912375042229),(1740,8228090130622240235674),(1741,1135041812513849533),(1742,72846377854976078946623658),(1743,73752334156245677089636509),(1744,39881343113236276421264775677996040332),(1745,1085494517749383337),(1746,136904768463029),(1747,8892393620597372199057),(1748,5050916748228279694518374927654944),(1750,9335178535360200933549),(1751,10551785325185745502233),(1752,8265118743802790084752),(1753,123159866687693),(1754,1126006022265495725),(1755,1121529911972421813),(1756,1121529913448865973),(1757,9335178535360469106861),(1758,68915745429563624255717533),(1759,1126003273486229651),(1760,75567051289957547115929773),(1761,93696068076206599713513494),(1762,10551929453568162258958),(1763,1121502422705299616),(1764,297140974714950986839901093940),(1765,1089987120515678387),(1766,1135039612819472587),(1767,869298093920878737),(1768,1117015867454570701),(1769,851282596369686674),(1770,1085481872359006368),(1771,869298093987979421),(1772,1121530463137759433),(1773,1666430276136091730),(1774,12987052816778589241376),(1775,76473450461725696653500592),(1776,34760233285634986286137366),(1777,76473782579687914745856205),(1779,12618090910408166268950),(1780,12618090910408166268998),(1781,309521584070535900715876286496),(1782,9334894776144325099692),(1783,284753715345052483775252078606),(1784,67102135213101559642742929),(1785,9335169526508725649581),(1786,1139543209829384365),(1787,1139547609419415733),(1788,4949509651067026421044859769364655),(1789,626473226929705890196754301137),(1790,711654509138894875),(1791,76473745596118427655340192),(1792,16926990841650492131713038),(1793,9335178534809304006837),(1794,72846340947973834312122568),(1795,2332704912893443004169322554933273),(1796,1121528813870399686),(1797,106394770402113081007939616),(1798,1121523315305357481),(1799,626473226929692370600772370637),(1800,940939006552453628518105317402),(1801,9298280542513306992820),(1803,104581012602681879198875674),(1804,12765561280206010277917),(1805,116009685147786),(1806,12214689846),(1807,1490998),(1808,12214255663),(1809,37781330205425513064038426),(1810,4612122915974116933661),(1811,1116992769119412278),(1812,16107618358),(1813,136351656190009),(1815,14020088505352482938909),(1816,2398324455051618361358),(1817,1026944424931295389),(1818,12986944724889504055321),(1819,1126002723327918234),(1820,284755528844462396549617623062),(1821,8412544060560386654376),(1822,12483125306),(1823,29319808829438023770046493),(1824,819684821075894287),(1825,100067235717174),(1827,29319808829436374502596625),(1828,810742502202146832),(1830,72846377854976078946623630),(1831,1085463729074946190),(1832,981904030141407378),(1833,8486322025257252274310),(1834,1139548159443640499),(1835,126035128903319903525101618),(1836,1085463728604979342),(1837,1044962122311000233),(1838,1013412731167154318),(1839,7121294492848293650486),(1840,1134992875118633051),(1841,869295894964723857),(1842,1085494515534741673),(1843,7121294495598012334134),(1844,1126003273486385299),(1845,9150449853946866901047),(1846,117659959222411),(1847,544755278406032920444406988938),(1848,10551947455322220896270),(1849,76171219006822039359824091),(1850,1121528813870399654),(1851,13651113095330338922551),(1852,1103514961828012178),(1853,8191327264457341853834),(1854,571996609764109550677930729494),(1855,702619822093230107),(1856,98416425255046),(1857,72846045570359781772984464),(1858,9335169526511208628397),(1859,1040432681274695830),(1860,788210208669253766),(1861,20106906128769766346185588702034739225),(1862,11806208973588706598929),(1863,968376734960574611),(1864,968361341193633816),(1865,986376289995858059),(1866,8228117154419162079405),(1867,111829918476942290041921591),(1868,15369437304),(1869,11437499272096421175334),(1870,1085473625619234989),(1871,9664602128),(1872,133055739748507),(1874,13872514559911175979064),(1875,15532721526545035624504),(1876,619043166591594869076782170258),(1877,12654984380961251581974),(1878,828762947891486858),(1879,133056410730662),(1880,8191075032089131860107),(1881,284752808613717738307371589654),(1882,284752808613717738307371589657),(1883,968374537145409671),(1885,837756402579128347),(1886,12987070831177165439005),(1887,26296202859679909463449614),(1888,299616249334424700353090347033),(1889,864777994169081871),(1890,15436824666),(1891,68915892971992665942253714),(1893,837768498281513018),(1894,986391134678106271),(1895,8191142586633432514695),(1896,8412526042313250930856),(1897,284755528844466903999347687453),(1898,56826413423925238221193362),(1899,9224218816400871252138),(1900,9224218816400871252141),(1902,810742502202261534),(1903,1582191371073917348503010435743750),(1904,864790096045736000),(1905,37781108803954885181751310),(1906,4908897787114623842608251532664864),(1907,1135039612819210412),(1908,56826413419410092379496590),(1909,12617969311018599497743),(1910,8892118868581690892434),(1911,36574286124867380446691360),(1912,1040455773099180166),(1913,515044718053547161499015979144),(1914,75566239389998634444882090),(1915,9335178504020159619229),(1916,15237447501882203758617),(1917,995415378779332754),(1918,9335151509361906786461),(1919,9224214306203972616334),(1920,1085492869354692784),(1922,72846193157825370428661928),(1923,8892375604000980631728),(1924,5111788739168145639693879095017626),(1925,58277807513623),(1926,8265123232005697019962),(1927,8191322730618527391891),(1928,788217355763310608),(1929,8191322738864864575623),(1930,7932924197847889428614),(1931,1135044011469701289),(1932,12986944725439192760337),(1933,7932924198398517723281),(1934,596756014607177867081553363110),(1935,1139547611231781052),(1936,56826413423925238221193367),(1937,435806883542358030672054009992),(1938,869297544702107808),(1939,1139533316036714669),(1940,648571678628700176),(1941,9261116808148521705641),(1942,8458383848191200402402953375744026),(1943,15504023766),(1944,131956428898385),(1945,76170628670473784838586524),(1947,136905372442797),(1948,1013432525933666450),(1949,67103352950441142543171730),(1950,1040455770549117063),(1951,1130531065322496166),(1952,1026944424327389329),(1953,96768768532615),(1954,12282355879),(1956,9335178535359059763357),(1957,76473782525637020488368316),(1959,623996742166792328703500452008),(1961,123159598211216),(1962,9335174027362191507637),(1963,6789226075725338370219),(1965,837766299459616934),(1966,102266997956777),(1968,9187577554575019221164),(1969,1121528814205984944),(1970,1117024664621359272),(1972,36574286156395326550442016),(1973,86871888371745),(1977,72846193360510996046348500),(1978,1121523315976298665),(1980,73146875099735434166681735),(1981,1121502422369714342),(1982,1130522268155568263),(1983,1121523865061171383),(1984,136354474958935),(1985,869295345141883040),(1986,131955691233424),(1987,986380138286637190),(1988,136354475982937),(1989,117654254461006),(1993,123159664476249),(1995,96768768655499),(1996,15436873824),(1997,7121294485151041167390),(1998,86867257516055),(2001,64986219880867479893917830),(2002,963870387023831186),(2003,1067476271016509584),(2005,435807790716392139002450395270),(2006,842269899086880907),(2007,8375632554165831827623),(2008,136904567423190),(2009,7121262966551994310710),(2010,68917073752784360993030304),(2012,9335156008563756302517),(2013,9150454358654328373421),(2014,128106460790951),(2016,1089956879381307423),(2017,702640713217220636),(2018,1067455378080784550),(2021,1035926881885814886),(2022,1040437629077020841),(2025,16175112368),(2026,15033311328),(2027,7084198295981418356761),(2028,74962292998031483535220909),(2029,614091105974070521880817033383),(2030,101167351849095),(2032,8191178615430451536019),(2035,1094475325906346131),(2036,7084252339176946802713),(2038,9150666051479267508390),(2039,8191142586633432572043),(2040,6494042131852153766027),(2041,16309248159),(2042,6789226074074862731402),(2045,1080962878159519823),(2048,8412584591307564245134),(2049,1116991675178483832),(2050,846824135148410040490903928854),(2052,284755528844466903997535723542),(2053,74962440810696296556298390),(2054,1085473625417834557),(2055,37783211917454912755327005),(2056,554664240067176916734906155158),(2057,68915893012529460567990440),(2058,9187564022332975931565),(2060,72846082671014062343905441),(2061,1094478076094898346),(2063,76473782579687914745594029),(2064,8412728729038313152669),(2065,309521584070549423607439925273),(2066,1089937637928083513),(2067,124806650757288),(2068,8412557571359201657000),(2069,1026919682631073959),(2071,869297544769167533),(2072,564558995558641344821335548071),(2073,9150404784419448447030),(2077,68915671629080378624761991),(2079,1139544861982556347),(2080,1139514620849135674),(2081,76473708765686720051503284),(2082,103367622207080622914215958),(2083,1044959922549473415),(2084,5132063722038993922369994127515820),(2085,136903225057464),(2087,828762948696760467),(2088,7932924206644854997131),(2089,968375087236792467),(2090,1040432681274720431),(2094,1040437628540108969),(2095,1035914781552861214),(2096,9298280542513239957673),(2097,8523364137141049614495),(2098,11437499272096421175318),(2099,1121521114201645228),(2100,1139513522210095258),(2102,98967590600728),(2104,98967590600810),(2105,1026919682631098536),(2106,5111786263590519763154935995531432),(2108,98967590600782),(2109,1884207),(2110,1884334),(2111,981870484633411611),(2113,15436562490),(2114,9335178534808968667314),(2117,75264524642109965081100456),(2119,1085463728873414795),(2120,1139547611231748280),(2122,1523770),(2123,1982578),(2124,24),(2125,96768768655403),(2126,96768767647783),(2127,16643792985),(2128,2031736),(2129,1835104),(2130,963872585442344983),(2131,11437373169657520111647),(2134,76472970675220451356410024),(2135,8191075032088930541703),(2138,11806208974138932191257),(2139,16107962464),(2141,2398328957001978265617),(2143,1099011913835569335),(2144,1085463728873529489),(2145,869297544030847121),(2146,27808651491857247890653210),(2147,16107880534),(2149,1013416029702013070),(2151,11806461196059701379097),(2153,123315045737123898500644930),(2154,6863017558368784269427),(2155,9224218816401206624403),(2157,8191142586633432547473),(2158,9150449853955390660746),(2159,1121502422235340957),(2160,1040455773099180175),(2162,70126220951324129169359015),(2163,1753174),(2164,1121530463808970936),(2165,981851245260578873),(2166,75566829861467523177136274),(2167,1292624905967648790),(2168,14362001487),(2170,96768768655375),(2171,69822329064270008021229734),(2173,1418650926796947470),(2174,1121529912375124149),(2175,623996740321928747607938826396),(2176,1441249191900184608),(2177,1693488165703065656),(2178,8892393618399490113712),(2179,76473450448211049077776560),(2182,9187564041576979701936),(2183,75264524628598619127906464),(2184,52178486817342868605389232924977979442),(2185,1139547611231649980),(2186,65894353213230434428870807),(2187,11843327642267988451354),(2188,13023919262985399754778),(2189,9150422831807669371055),(2191,15385102504420222361626),(2192,14362001455),(2194,616566985757479887894736347296),(2196,73753441132048326315131060),(2197,9335178534809304211644),(2198,1085495067505336489),(2201,63145348290970494991996903881989120026),(2203,103916131229862),(2205,76473487377727441545355410),(2206,75264524470952838343073969),(2209,6973711533059362496566),(2212,871585959133831136440144814112),(2214,96768164479022),(2215,2535600816706162261670368614023197),(2216,26296202859679909463449626),(2217,16912449583),(2218,66497856824778177679360139),(2220,16912449615),(2221,1004388484850630684),(2222,1121528813870096557),(2224,10552181672741024563231),(2225,1966187),(2226,9187527987483609186358),(2227,131951059804241),(2228,15435677743),(2229,1876182),(2232,9664061456),(2234,117654254460975),(2235,9187577550176570228920),(2236,842269349196734606),(2237,1966127),(2239,16106512408),(2240,450657930079738895810215215118),(2241,647192),(2242,309521583664748077786442694688),(2243,385048),(2244,1040432130646196270),(2246,824254950418817166),(2248,139103590383803),(2253,9150404794861318774800),(2254,9335083948771970334876),(2256,1008927826593251472),(2257,131953207885966),(2258,76472970810329540158881946),(2259,4624941576783459198285937898668188),(2262,86742604520875811462660118),(2263,206716307021912),(2264,981870485908709403),(2265,12765858518331776286746),(2266,1121528813870317752),(2268,76472675437228434505547921),(2270,1103507265045233832),(2271,981886983952621703),(2273,67404551261561588951695506),(2274,127008761127081),(2275,122601586933790),(2277,85768014487580),(2278,1004402778501988382),(2279,73148240181321486027882666),(2280,113643491624268673533354039),(2281,6973711525362110013470),(2283,6973711527561803710492),(2284,1116992768381034553),(2285,810742502202245148),(2286,9335178534260957520045),(2289,111829881506892948957519927),(2290,1135039612819316912),(2291,1135026959979126877),(2292,75566866831521260429058230),(2298,1085495066498539680),(2299,1026919682966642856),(2300,9335174024610325127337),(2301,10551803340134145040398),(2302,869262905857409130),(2304,1139535513248047272),(2306,708167595791306904534069272598),(2309,619043470298928926162072993960),(2310,1094498969231794357),(2312,1139543209829400749),(2316,1080944184179867695),(2317,76473782557168813540286636),(2318,9335147007962846298293),(2319,5071154588063832872629420101435538),(2321,626473226929705883598476247224),(2324,981883686357368922),(2325,42885315829791),(2327,136345952133198),(2329,12987624799770459734048),(2330,1139547609419407541),(2331,68915671633582329186009230),(2332,6641602578040792817697),(2333,1139516820207952017),(2334,1134960438653182030),(2336,122601586999374),(2337,1117015309644677209),(2339,76473708765689470978318541),(2340,1134992874514653262),(2341,106394770402072395923546144),(2342,106389051186294267465375761),(2343,10469367836),(2344,1135024762163830873),(2346,131953476337832),(2347,85768417165345),(2348,1080949679992872993),(2349,1080949678986092577),(2350,131951865110561),(2351,8929075414271926919334),(2354,1085473625686122641),(2355,2332702436106670014641409597054993),(2356,284753715345052498618726211606),(2357,8965959893569615552647),(2359,1135039612752240809),(2360,1139540462862303349),(2361,16107003928),(2365,1040455771018895529),(2367,1080981565830078553),(2369,963856088674541596),(2370,8191178615430451437703),(2371,1080949678985830433),(2372,9224214307853374275723),(2373,386275075173875757743683887136),(2374,1085495068377850032),(2375,9224466535823470641299),(2376,8043483056850581823504),(2377,1067478468093370536),(2378,1139543210835968173),(2379,626472622208528145703354466485),(2380,837748702038147105),(2383,12953460905),(2384,16643981359),(2385,9335147001915733975254),(2388,554664238849610735929219137632),(2389,67103500542411981100499098),(2390,8892357587952935330001),(2393,12885778496),(2394,76171514204273410609610896),(2395,117655865213017),(2397,9335065933273680707744),(2400,74962256293718160435437736),(2401,16175112400),(2403,74962256293718160435380270),(2404,963868737152409734),(2406,1040432681274703918),(2407,16913318012),(2411,66526426882126),(2412,702640711069343769),(2413,309521584070553915114385768480),(2414,309521584070553915114117136413),(2415,515044717463179285298995609736),(2417,44131105699797613446176793),(2420,76171514199764864320585902),(2421,11437733490063571353655),(2423,8302034753247350628511),(2425,1572928),(2427,623968930305139101836910133274),(2428,837755296960430113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e5c83c88851655 0x1d5404783cb23ba 0x470a292c0c7033e 0xda41e2834b1b7e) (w 0x25fc3aa90792052 0x408c4414645833e 0x25dc04785c1114e 0x26244c387551596)) (q (w 0x25e42e388c90766 0x3dc292898b0b86 0x33e2292c0c7033e 0x2bec441885d00ea) (w 0x19141c8836d196e 0x23244bc84c90a4a 0x170c4bb89871312 0x1d5407b85c71596))) (q (q (w 0x1d61d9819f018e 0xb74539901918f1 0xece14086a6818f 0xb5c1e385e92036) (w 0x3dc06386450cda 0x67c03a82ff011e 0x1d60cf80751872 0x49aa063cf2d0f85)) (q (w 0x48ac46440f78052 0x14968138ad0833f 0x3c1a322c2050dc1 0x2eec7b9464b8c96) (w 0x14dc2eb464d8b3a 0xb7e16f83488d0f 0x288210dc21b06e2 0x17cc95d850317de)))) (q (q (q (w 0x1af61aa88908a07 0x4a4a362cdbf0331 0x149483946c98c22 0x1b861948be08a4b) (w 0x15da3c7c5cb15d1 0x1c8c5d345778b92 0x1f663918ef68f53 0x44323fac7291829)) (q (w 0x1c7c842441d883a 0x211e2d292469087 0x39a42ac12b1be1 0x1c8c5fd40e784ba) (w 0x222e2e192ba9103 0x4a8a44ec5c717d9 0x1c9c210460d8c1a 0x232e3938a4e8843))) (q (q (w 0x7da284c7270a11 0x1c8c3ea41f78b1e 0x51600481448fab 0x182469cfd31e01) (w 0x29a4328406183fe 0x23569618c288ca3 0x41d2470cabf1e95 0x5cc902491986da)) (q (w 0x24862ce8e729237 0x1e7a4a0c5c717a9 0x17147da479f83ce 0x8ee303823a928b) (w 0x3b024c9c2051bd9 0x3ac0ba499986b6 0x2e620880b882eb 0x18a2208c1c51401))))) (q (q (q (q (w 0x106c25e4629859a 0x19362e2864c897b 0x2f424d1c1ff1f55 0x7941df49bf8e42) (w 0xefe2e38c0c83cb 0x5d221cc2030871 0x171c2084175833a 0x11f6391847c8823)) (q (w 0x268a25ec41f0979 0x170c4df49a3858a 0x13e2e2804e937f 0x37124e2c2c91a31) (w 0x3b9a4e6c1290086 0x33f428949d18c76 0x1ea42b986ce93cf 0x3bba2b9c3cb0746))) (q (q (w 0xf3c8134a018a6e 0x51c9444a0787a6 0x28365c388c0828f 0x1d3a507ca6f0d0d) (w 0x18642064a21940e 0x293e15990f48c33 0x14aa3d4c6d50f51 0x134432646bf8d7e)) (q (w 0x299e08f88ac8c9b 0x340a534c00d0195 0x1c845528d5d095e 0x32a539c88b0b86) (w 0x2be2540ca690b86 0x2c1a55ec07505a2 0x2afe03a8a69039e 0x17140ea8d451151)))) (q (q (q (w 0x2b7a565c19b1ce2 0x244c70d8a3519f6 0xbdc1a5834920aa 0x45ac0e789191e9e) (w 0x2bec3aa83910b8a 0x32c53480750d22 0x223c81189d69233 0x276c45889a513b2)) (q (w 0x1a044a949d79632 0x248c07282e9116a 0x1104743905515be 0xcfc1b48885226e) (w 0x24644eb82210722 0x2afc0ea819b1502 0x1a0c34685c522d6 0x32c03a869115f6))) (q (q (w 0x19d44e9433f94d2 0xcfc1618e95029e 0x1a24346869115f6 0x29a403a80cb0bd2) (w 0x476c0ba906c867f 0x497a0bac8f12452 0x2e5c16e83cb1642 0x44b471d436d86da)) (q (w 0x1c1c1a8862f2422 0x27fc8c1853d179a 0x28b21c8c0750f1a 0x19d60cd817b1596) (w 0x30f43a782fd1831 0x1d433a83910daa 0x2a942f48abf1502 0x1d5419f8a690bc6)))))) (q (q (q (q (q (w 0x171403a90f10196 0x380a17eca690196 0x53c17e839187b2 0x2b42f18755067e) (w 0xbf603a8a690196 0xda41ec8adf15f1 0x5d43ff436980ea 0x53c8ee836906da)) (q (w 0x17142f480ad05fa 0x2a0403a80cb0eaa 0xcfc55f8a6903aa 0x3ac24d8aaa815b) (w 0x32c2e2885f0a7a 0x46c426886d0336 0x1cc43081d5109e 0x2a0455f8075015a))) (q (q (w 0x1022056ca6903ae 0x2be405682d71fb2 0x464485640cb80ea 0x12407041758796) (w 0x32c348834681c3 0x1d2065c0ad00ea 0x2be217ec0cb1ff6 0x1d41e384090586)) (q (w 0x3e0c57c433f815a 0x1d4792833f05fa 0x1a4403a42fd815a 0xcfc6a48afa867f) (w 0x2b606582fd015a 0x2fd475740cb87fa 0xd1e19f8afa85fb 0x11021b4c22115f1)))) (q (q (q (w 0x1a0c435436d8566 0x32e41e280ca87fb 0x3a021f4c0ad07d2 0x415474383850472) (w 0x28d4056836f0442 0x1a344d94239868e 0x122c17e882a870b 0x11047e682c31d8e)) (q (w 0x3a647bd834d1832 0x24056836f0e06 0x28d41b48a350472 0xacc773423980ea) (w 0xb448188ade85fb 0xb7c11c87031d32 0xd1c1b4c0ad06de 0x19d68ae89d08917))) (q (q (w 0xb44220838500e9 0x2bec056836f0472 0xc047844075867e 0x2b7a180c1ed18f6) (w 0x2bec168840b11a2 0x8e4056836f067e 0x243475e8804870b 0x267475e88a890bf)) (q (w 0x27bc3fb885f20a6 0x66c2ea865102f6 0xcfc57d82d10816 0x3f7403780750472) (w 0x2b41b7834b01ca 0x156420f883280eb 0x27435380750a1e 0x32cc29a81db00fe))))) (q (q (q (q (w 0x34ec6d2832d0c8e 0x102c56f85d507d6 0x122c19f8afb05a2 0xe1411c80ad06de) (w 0xf5c4e280ca80eb 0x2b7c7ee80751a86 0xdbc11c833f15f6 0x28a03ac385015a)) (q (w 0x244c026854b0966 0x32cc50e81db04ca 0x34ec1eb832d0696 0xab4593821f20e6) (w 0x3a641c28075055e 0xb442058adf0e06 0x8e4245833f15f6 0x1a9a03ac0ad06de))) (q (q (w 0x156420f8f531066 0xd2c3238cb3020e 0x41cc69d8da5065a 0x1c0c74c82ad171e) (w 0x71c5b781cb15be 0x2bec168840b00ea 0xdbc2ea848b067e 0xc02051c239015a)) (q (w 0x34c423f84bf0cb6 0x34ec065828b0d4e 0x604043834b069a 0x2dbc0518fdd030a) (w 0x102c03a81cb038e 0x2bec168875715be 0xdbc006848b067e 0x3605682390baa)))) (q (q (q (w 0x17bc5f186e71965 0xc2c065828b0d4e 0x343818e991a76 0xb44205836915be) (w 0x1d6056836f0472 0x2d6464a84af08cd 0x1d41a586c7021a 0x73c4e2808b0012)) (q (w 0x11cc20e840b0882 0x8e43818e9905a2 0x2b41b78fdd001a 0x28e0eb8d4080eb) (w 0x102c141913d0195 0x2b41b78dc70bda 0x2af411c41858472 0x20e04180ac8603))) (q (q (w 0x1c0c74c901508ed 0x2b411c85d506de 0xfac04183468617 0x175419081d50616) (w 0x340c283011972 0x1aa2185c0ad0472 0x61411c8f7f0bde 0xcfe0568301001a)) (q (w 0xab42a9800904c9 0xfa40658075065a 0x8e419f86490456 0x32e40068185039e) (w 0xd2c1a4802d0602 0x36056836f0616 0x340ff808318dd 0xc0465c830b0cea))))))) (q (q (q (q (q (q (w 0x2b41b782390baa 0x1d62648cea801b 0x14e49288589110d 0x20e28785db0bb2) (w 0x2222056d0eb1359 0x39fa065cf6b0c62 0x61630181650d12 0x2402115c11b02c9)) (q (w 0x2acc45942399caa 0xc060cd82b50346 0x49c4a883d11db1 0x1a243018165030a) (w 0x23c3488afb058e 0x162c6ab88b28617 0xb1c180830b23ce 0x180c047869115f6))) (q (q (w 0x1092180d0a30d12 0x3e5c3388a3d1086 0x1e9421884331f8a 0xb3457a82190d4a) (w 0x162c115430b8c7e 0xf841ec88b3056a 0xcfe34486ed0e9e 0x49c4a883cd0a11)) (q (w 0x2bec0b28185022e 0x1a244e186030d22 0x61405a82b4830b 0xc2c838833f23ce) (w 0x180c4e190a30602 0x1a2457d808f05de 0x17142e487550d22 0x6162e68b09095a)))) (q (q (q (w 0x19aa05ac0b502c1 0x250c261861f2136 0xeac1e28cfb241a 0xd448c242b585a2) (w 0x428415a8405245e 0xb44773862f0c76 0x2ac457d82ef011e 0x15a215ac46b0b12)) (q (w 0x2d2c08b833f9712 0x3e5c157826500de 0x1b34261861f0556 0x1d54194831f0d9e) (w 0x46c8eb8508868f 0x1b3a1b4c97f022e 0x1e3426189ff17b2 0x7b219fc179067e))) (q (q (w 0x97c30f8223251e 0xcfc03782ad055e 0x2c243aa82fb06d2 0x41e405a85c912f2) (w 0x2ac457d897f0616 0x18bc2e685c5030a 0xbbc047863b2142 0xdbe3ee87c2867f)) (q (w 0x476419f86671285 0x3b9c31d83470882 0x256c23585890eaa 0xc2c83c80b5056a) (w 0x2bec047897f05de 0x25e42e2897b1562 0x6142e68b090b92 0xec41b78d88867f))))) (q (q (q (q (w 0x31e06383f6868f 0x1b3c1b7c4c30ad1 0x280c3e086d50fd6 0x1a7485091d907f2) (w 0xa548238e4d0c76 0x108415082a30202 0xeac0fa83a115aa 0x250c17d8369018e)) (q (w 0x256c19f82b3068e 0x1d542358589056a 0x25ec2e489791612 0xbbc1859079016a) (w 0x23c5588afb12fe 0x31e2e685c5030a 0x162c39d91d916a1 0x250c4ad8ac920aa))) (q (q (w 0xf641928519114e 0x1b3c1d583e1079e 0x31c3768e550e9e 0x17343aa9079016a) (w 0x25ec2e48979095a 0x25fc177830b0b8a 0x2ac457d808f030a 0x1a9c37d8b8e816b)) (q (w 0x355c33988a70ea2 0xecc15640c7858e 0x28dc2ec806f093a 0xad6163878b0ff2) (w 0x195c1c78c450e61 0x134c64784c30cc2 0xad43db8aed1082 0xad62c48755024e)))) (q (q (q (w 0xab41e8828b0e39 0xc2e163825b1db2 0x5840d18a5d114d 0xc2c4a182b50336) (w 0x2bec05a80c708d6 0x1d540478ab11306 0x25e42e68b09095a 0x17140c2897b0b92)) (q (w 0x31e0748882816b 0x58644380e91259 0x5c20c2c06702dd 0x52e0a8814b0096) (w 0xad643e836512ad 0x10cc316802d0a5d 0x25e409389428617 0x36b43a5433f9192))) (q (q (w 0x14004808a868f 0xe1650688dc86d3 0x487a1d9ce6b1249 0x112c25f43c58eaa) (w 0x1a9435486711afe 0x444c1458c8687d3 0x10861ab8d86883b 0x256c44183b1086d)) (q (w 0x10ce494833f1286 0x92e353824b0d45 0x7fc3008faf21ed 0x1bc52944678592) (w 0x344c365886288ef 0x20043c8805c8917 0x6a44c48e0b10da 0x45c1b7405d912e)))))) (q (q (q (q (q (w 0x228c1e0895886df 0x1bb47a444ad9616 0x52e0a5816a8a33 0x3c12297d23d12f1) (w 0x7149424553859a 0x19463cc88088c63 0x4f60a0813d11d1 0xbac2b68a7f071d)) (q (w 0x27b4702465b8992 0xb343b046618a02 0x19ae1668c8a8ccf 0x2eec7a084bb0979) (w 0x44ca25eccc5128a 0x1cf446a46c7876e 0x439546cd8d46 0x18ec3308d828dcf))) (q (q (w 0xd9e6fe83668df7 0x2d3a084c2eb0211 0x1aa4353862f0cca 0x1d8626487a68e3b) (w 0x22323eec7ed19a9 0x1aa3f6c8af033a 0x93405380a900fe 0x2ad41ec906d1e82)) (q (w 0x16cc6e782cf08e6 0x278203fc5af0b56 0x29e4b2893516f6 0x23c054c2c71831) (w 0x24b457888cc9013 0x217e1ab89349087 0x226c461811f2365 0x261a442c7eb0b06)))) (q (q (q (w 0x15ac73884c90932 0x27bc08d81a10ad2 0x16cc2c184cd0fd6 0xf166df83c48933) (w 0x2d2c8d291f70749 0x45c08d8dfd1146 0xf12454c2470eaa 0x1f0448143c58eaa)) (q (w 0x2314461888511a3 0x37f445148859136 0x126446848d58236 0x16cc4578a868933) (w 0x41fc46a894691a3 0xf74404840891e3 0x1d241258ac09013 0x3476e883b17c2))) (q (q (w 0x230c6718e18921b 0x439c36785730986 0x230c5b987e29233 0x236c26483671bce) (w 0xca446e853d1232 0x101c1a88373063e 0x21cc460890d07b2 0x160c3aa88cd1136)) (q (w 0xd9e006821321ce 0x154403c807f10f1 0x5dc0be8cd10af6 0x1fcc3f78791154e) (w 0x84c87385830ad2 0x177c4048367001a 0x170c2d985e10bc6 0x2d1a03fc5c70b8a))))) (q (q (q (q (w 0x2bb4216856b0852 0x31c429e878b18a2 0x271c4828939112a 0x1fc2648fc1130e) (w 0xd9c00690e70b06 0x17842f185df1012 0x170c2e385c50b66 0x27a403a85d2885b)) (q (w 0x348738583085a 0xf6420388a906e6 0x177c40483670412 0x2f6c2e285c30bc2) (w 0x1d62e385b30bc6 0x255c15cc19d0571 0x1fc2e9c8b9112e 0x1d436785730986))) (q (q (w 0x84c2c187551152 0x17842ef880906ce 0x8242e385c30b66 0xdcc194831f17b6) (w 0x17142f183d9080e 0x31dc3614075801a 0x439c36785730986 0xe8c08b8e8a80ff)) (q (w 0x1fc4d58843128e 0x24b44d68887033a 0xc7c19480751156 0xf64203835106e6) (w 0x3410990e70eaa 0x178c2ef880906ce 0x17142e185b30bc2 0xba403f40758b8e)))) (q (q (q (w 0x251c4218ad91356 0x26b43a38bdf06b6 0x221c41d819d17c2 0x439c455892d2452) (w 0x3bca03fc00d0426 0x23a01cc2db0072 0x20ec5f087490496 0x1d4006860d2416)) (q (w 0x178c2ef88090bc2 0x1fce3aa85c50b86 0x10b44f484c90ba5 0x20ec5f08bdf11aa) (w 0x84c87385830406 0xd9c03a807f001a 0x178c2ef88090bc2 0x170c2d985ab0b5e))) (q (q (w 0x1fcc3aa85c70b8a 0x3b2c26482b88407 0x5d483691db0ffe 0x1d403f87f30406) (w 0x439c109880906ce 0x17142e38755001a 0x16ac2d985830b86 0x177c2f185e10b5e)) (q (w 0x2c3415b83f680eb 0x225445b89551206 0xbbc2b484c912d2 0x1e2c4f78aed0f82) (w 0x171487388d50d86 0x171c03a81e90b06 0x5da03fc5c30b66 0x46c266420399d6)))))))) (q (q (q (q (q (q (q (w 0xade84b84c90406 0x7a42c185c521ce 0xae62d985c700ea 0x42621b3c5c521cd) (w 0xae41b3842d81d6 0x170c30185c71612 0xd9e2e186028573 0x1a9a2e9c6731731)) (q (w 0x482c2f086730152 0x171415c860d0eaa 0x30622f1c08f0b86 0x16ac047864b059a) (w 0x178c15c860d0b5e 0xadc58442b98b8a 0x7a487382130c06 0x18cc55b82ee856f))) (q (q (w 0x1d5415b82f3078a 0x1d42c185c30b8a 0xf3c10285b30b8e 0x37e431942b78572) (w 0xf3c15b86ed05f6 0x82410285c50eaa 0x2adc60c42b78572 0x324061833106f6)) (q (w 0x32f430086cf09c2 0xc0c36140c38dda 0xbdc1098b0925e6 0x13746ef82b30186) (w 0x171c03a81e9243a 0x180415b82090b66 0x171415c86ed197a 0x30e3aa85ab0b86)))) (q (q (q (w 0x30c3a48b99011d 0x171465e85e10c02 0x1bb454385ab0b86 0x30e15c82090eaa) (w 0x251a064c8851199 0x22ac4d5892d15e2 0x84c1a880c900fe 0x177c2e192351bee)) (q (w 0x16cc2e3807503d2 0x171415b90e70572 0x3a2c49642b98186 0x22ac44389ab135a) (w 0x9dc06488f100fe 0x1d40f485c30426 0xadc87385b30b8e 0xc0e15c80c30b8a))) (q (q (w 0x1fc36189f10385 0x171c03a81e90b86 0xf1606182b70b66 0x221c43f849910e1) (w 0x170c1e280eb214a 0x16cc2e3807503d2 0x30c2e282b721ce 0x15a41d7806c878b)) (q (w 0x221c43f88710992 0x7a407280eb214a 0x2572036c8f121ce 0xf14036807f015a) (w 0x16cc2c185c50b8e 0x170c06182b700ea 0x322036c3030572 0x21cc46288dd06ca))))) (q (q (q (q (w 0x40944b4407f83d2 0x1fc1e2806d13d2 0x1d415b80c30572 0x1b62e185c70b66) (w 0x290465880ab1a71 0x1c54134891305d2 0xebc41e8a1b07ee 0xad44e589ad1172)) (q (w 0x1e2c3db876904ee 0x439c60189ef0f82 0xd541a881e911e2 0x1d61b2836106ba) (w 0x2ac53189c71481 0x32c41a4810d1c36 0x1c54134891305d2 0xebc41e8a1b07ee))) (q (q (w 0x1f043c587b70ed2 0x1fe8738c0313de 0x91430f8e0f0c9d 0x44dc2f28bc10aaa) (w 0x2b248488bf907ca 0x2554056c41d2226 0x1b455285c30b8a 0x22da061c5290eaa)) (q (w 0x2a94061807f015a 0x7a4478875500da 0x14a41b0835d06aa 0x171c2e285c300ea) (w 0x383c714407f86a2 0x24e456485e51782 0x2b63aa806d154a 0x286c1f2851b1919)))) (q (q (q (w 0xebc20e91131592 0x30c03f88ab1356 0xd441aa8075015a 0x300c3b4806d0eaa) (w 0x170c47885c521ce 0x255a03ac5c703d2 0x1b545e688b91822 0xeac586874f2226)) (q (w 0x1b43aa807507ea 0x27bc3e0878d13fe 0x23c42e290e71806 0x1d62e381e90b86) (w 0x125c0478c591311 0x41142b685170a6a 0x24b203fc4c91bce 0x2bec4d283f706da))) (q (q (w 0x1a341d7835106aa 0x22ac4a381c30d22 0x3ac03a807f12f2 0x1e34553878b15da) (w 0x439c60189ef0f82 0x7a42e188f10b8a 0x3ac03f40758b8e 0x1e34553878b15da)) (q (w 0x2b62e290e71806 0x1d684c807525e5 0x30e45383af12b5 0x2e541758aaf0f71) (w 0x302c35440c981f2 0x2bec31f8e5b059a 0x7fc1008ab105de 0x70e2e38b08821b)))))) (q (q (q (q (q (w 0x14f4612407580ea 0x92e5f1824a848b 0x1d4400682871f75 0x23a134c75500da) (w 0x10142f4824f0d52 0x1b94134920b0812 0xe4455285c50b86 0x4a7c3aa806d00ea)) (q (w 0x170c55282692416 0x1b943aa806d0722 0x3362134c0750b8a 0x92c04742b58432) (w 0x9a41ee87452416 0x170c2e28aa50dd6 0x1d5403680750722 0x44a42338af88497))) (q (q (w 0x92c1a3920b001a 0xe4455285c50b86 0x9a63aa806d00ea 0x220a15bc2dd1b45) (w 0x260c57d8257107a 0x9a4453894308ce 0x1d3c894920b0756 0x170c1c8824b068e)) (q (w 0x439c3aa806d154a 0x70c03a800d0b8a 0x2bc41ad89888497 0x24a42a888830baa) (w 0x229c0478943130e 0x1d400685c521ce 0x2e5212bc24b0386 0x1e2c3db90651942)))) (q (q (q (w 0x95a134c78d14ee 0x10ac4e942b98d12 0x1e345538aaf0a2e 0x269c6d782eb0992) (w 0xae444889df1166 0x439c2e181c311e2 0x171c03a800d0426 0x92c21782570b8a)) (q (w 0x22843ee8e168573 0x439c15c887b125a 0x23c403a800d0b8a 0x92c2e385c30386) (w 0x2e545c18e968573 0x2542181c81f0f6e 0x6742648b8d08c2 0x251c4aa88a3124a))) (q (q (w 0x70c87382b910fa 0x1d400685c30496 0x180a03ac2570b8a 0x439c2e1909700fe) (w 0x2a9c3c58aed0b8a 0x49c301407f8f1a 0x1fe2e1807f0497 0xf843a7832f02d5)) (q (w 0x74c8c691b92452 0x5ec57d886100de 0x25740d38bd70d96 0xcfc093892d001a) (w 0x1b42e18755022e 0x1d42e385c521ce 0x5ac827892684af 0xca419784070296))))) (q (q (q (q (w 0x157a15cc3e10e9e 0x8e415c8ee1001a 0x2a2497942b9954a 0x216c8c68afa86bb) (w 0xd8603789271d86 0xf7c2048fb310ad 0xae41008361001a 0x5f4680819b06ba)) (q (w 0x1fc12b8ced02ee 0x439c03685c30eaa 0x1fe03a85c70b8a 0xd2c0a580c502d5) (w 0xf843a78329065e 0x5ae552906d0472 0x5ac8dc91bf1345 0x1e44268afb231a))) (q (q (w 0x5f40cd81ab00de 0x21fc443812713ee 0x125c28b4079801a 0x1e345768aa70ada) (w 0x49c26480790f16 0x220c443887b112a 0x171c036875500fe 0x171487385c300ea)) (q (w 0x1fe24b8de880f3 0x1714873842d00f1 0x23a03cc5c71612 0x95e2e2816b821a) (w 0xae63aa806d154a 0xae49058c2d011d 0x171403c82b98a32 0x1d540368aa50b86)))) (q (q (q (w 0x170c15c407980ea 0x1d43aa806d154a 0x69c97942b98b8a 0x419418187ac86bb) (w 0xc0e4438895024e 0x49c24d89991359 0x425c17591511c02 0x2b21b0c5c306ba)) (q (w 0x256c19f8987034e 0x1d54181836112f2 0x3e7415c8baf00da 0x170c03c85c521ce) (w 0x2b62e38b090b8e 0x75420386e10e9d 0x1b43aa80ad07be 0x2b603c833300ea))) (q (q (w 0x1d3c389869f0bf1 0x75420484070ea2 0xc0e036875507be 0xddc5588f5d15f5) (w 0xd544ae43618666 0x3424177436d910e 0xae42e2842f011e 0x77431a42b9815a)) (q (w 0x2a941b082b90832 0xc0c03c875500da 0x77605686f300ea 0xd8404790e905dd) (w 0x1d540ee874f07c2 0x1d4056830300da 0xe8203ad09500f2 0x469c11c90732082))))))) (q (q (q (q (q (q (w 0x1e61c18755154a 0x23a056c21d05bd 0x171c6c780790872 0x77603a806d0b86) (w 0x352c31e82a10d51 0x87637b8be3084a 0x41e41e7874f0742 0x2bec217810d0472)) (q (w 0x1d455285c51562 0x23c17781dd1bc6 0x87215cc75500da 0xf3c3a783a1085e) (w 0xbbc08682390dbe 0x1b455285c51bc6 0x2bec0ee80750eaa 0x77604782b90d22))) (q (q (w 0x25744d68a13110d 0x1714086421d931a 0xf3c03c8755154a 0x171c03a85c300da) (w 0x6845ee410d811e 0x68646b88b3126a 0x1e215cc68910d1 0x4343a786ed02d6)) (q (w 0x1d40ee806d154a 0x1d542e385c50b86 0x1b603680751e4e 0x1dca03acbbb1ac9) (w 0xd406c840d0f32 0x44c08a84ef0626 0x33e43c680bb0ef2 0x45201ac53d02f6)))) (q (q (q (w 0xd43c680150ef2 0x14f40748e0102f6 0x67c4ad403586b6 0x1d541948b1c80f3) (w 0x14542498a0a8177 0x27bc3fb878d154e 0x379c5778e18821b 0x72c7e1419f8992)) (q (w 0x123460d41dd838e 0xc4e3568d848607 0x2ab454a8dc30a25 0x7960f2833a86c3) (w 0xf167b184871835 0xf9638f85b52255 0x22b2206d1e90e35 0x111427a442d8366))) (q (q (w 0x119e7198bbe8873 0x39d47b1823f2115 0x1cd4528885a847f 0x132438284d28933) (w 0x137623090c489a7 0x310a270cfdb055d 0x13be09885cb215e 0x14a626481270ad9)) (q (w 0x265446b8ced1121 0x8e655282388aa3 0xd341a7824f2051 0xd345e1855f8c1e) (w 0x27c44fb434d801a 0x177e1a8856d9b0e 0x32b22f1c0051ef1 0x6540f4460d9432))))) (q (q (q (q (w 0x1a24453460f8336 0x189c1278fec8c6b 0x2ab43e4872e8c97 0x774504469f8fd2) (w 0x289c53784a283bb 0x1b8634188a68d87 0x13722c6c58d0fa5 0x13764ab89e116e2)) (q (w 0x361a37bc0b511d5 0x6fc007471394de 0x1c5607f81051d22 0x109422586bf1a55) (w 0x321457980b51856 0x3f4c1e2854b18da 0x409c73a46bf8c76 0x3e8c0cb472fa056))) (q (q (w 0x1cd604281c517ce 0xbc6bb839b069d 0x10bc7578ef1000a 0xbc5518d788e93) (w 0x8845468ef10056 0x97c66f8ef08fa7 0x1f7631682b1005e 0xfee49d8e2b07f5)) (q (w 0x1fce0e485c71fc1 0x1ffe0e485c70329 0x436a404c53914f9 0x1004809483b839a) (w 0x20f62e68f0e8803 0x65c0cc81c719a5 0x20f2421c5cd020a 0x45743604879838e)))) (q (q (q (w 0x1734873488584fa 0x225607280ef0332 0x37043938bc7097d 0xdfc0ff825b0c46) (w 0x19b48178e4f013a 0x1aa4773848704b6 0x461244bc00d0d4a 0x17449d48a98a8e)) (q (w 0x174454909880bb 0x425a02ec5630e5a 0x1fec4ff90a11d4a 0x428a45bc72d2496) (w 0x22a4439405d80ba 0xd4402e88cf11ba 0x340ed83c915be 0x1cb40cd88970c5e))) (q (q (w 0x1d5c0c1850880bb 0x2b7c1a888b70e4e 0x66c396926f0802 0x3f4c02e90a305de) (w 0x17639688970c5e 0x188c56f825b0d35 0x17478b863b0802 0x1cb444b8fd3001a)) (q (w 0x19b41278ed080bb 0x22de7e9840b17b6 0x32d43c68ea71371 0x26ec58d8ad71b5e) (w 0x233c456892f1112 0x1a2491748d5851e 0x22a4448887116fa 0x8340ac48dba142)))))) (q (q (q (q (q (w 0x2c6c46a80e90556 0x236c467892f1112 0x3b443c483290582 0x18bc7e9800d0d36) (w 0x1740e58d590336 0x93c45b83ff06a2 0x1763968563112e 0x96c1bf863b0d81)) (q (w 0x1cb444b800d00ba 0x56693782ee80bb 0x22dc02e8adf0802 0x1767e9872d112e) (w 0x24bc4448b651375 0x23561ad8b7c912f 0x12f246dc63b05dd 0x4ab44a241d383a6))) (q (q (w 0x1c8c56944bd8dba 0x36bc1ad8c4a91e3 0x30245e0490581d2 0xc9c0b3490d8be6) (w 0x244e3948ca482cf 0x10f430c86510c71 0x147c19d88a90422 0x14dc077835b0066)) (q (w 0x2ab440087b30efa 0xce2c486870fee 0x443c2cd91251791 0x22f42fa42118b86) (w 0xabc72c8e82887b 0x176168805c8b37 0xcea328c2a11dcd 0x1e8440c48bd86b6)))) (q (q (q (w 0x17c32c82590cde 0x56c39b826d0082 0x17e29e84f28083 0x2ada12cc493185d) (w 0x18ec693426d863e 0x19661108d9489e7 0x209a3d0c06f14c9 0x153c7b2481980e6)) (q (w 0x43fc795837c9233 0x342048bdb0816 0x234c53a8e329247 0x18ec6518c1a9273) (w 0x25a618f838092ab 0x43724c3c00d25e5 0xbdc2a94999801a 0x33e24ced0550882))) (q (q (w 0x3840ca49ab8986 0x26ce08f88a481c3 0x102a4dcc9cd02ed 0x357a4e2c87103aa) (w 0x49c24e3d09709b2 0x75443849cb8756 0x47947dd8ee6939b 0x41524e8c00d05a2)) (q (w 0x39c79d49d785d2 0xca41a18d750e5e 0x46d46428e7518fa 0x2f22073c52d0c76) (w 0x13021a1c001151e 0x12142e292b50eca 0x1ecc3b591108983 0xf346df476585d6))))) (q (q (q (q (w 0x1f2c7c049d98eaa 0x4ac43b49db8a6a 0x16142c3899093bf 0x3a6c148838893d3) (w 0x34b41f3429185d6 0x2836824867a9417 0x6040448a3d11e1 0xfa457a82ee9427)) (q (w 0x1bac1be824f1e0e 0x3437b85730652 0x10148c88db50d36 0xf2c3918ed70732) (w 0x1b449746eb811e 0x1b542538acd1412 0xd44006867b126e 0xf2c204819b080a))) (q (q (w 0x2bf42158560894f 0x24ec42b84a715ea 0x464434d8e011c4e 0x1bdc87382e92302) (w 0x10141a884090336 0x417a253c00d0796 0x1ec43f385150c56 0x2374460853d0672)) (q (w 0xac2789181094e 0xba451e824f042e 0xa9c37588f10a12 0x10240cd835100de) (w 0x1a6c8738ed704be 0x10148c887231b6a 0x1bdc00682130796 0x5d43768572842f)))) (q (q (q (w 0x1c8c0f582410732 0x85a0f5c3cb2322 0x97c0f582af1426 0x1c8c6da8ed70dee) (w 0x7ae1e58409080a 0x262210bce4110ad 0x5d21ccc86d00e6 0xb4416482c32436)) (q (w 0x7ae1e5872303d6 0xb0e4648c3112f5 0x173a253c2d1011d 0x2d2c05d81830ae2) (w 0x3aa22b0c06d0e46 0x173c0ed83690272 0x1aa41578189013a 0x1584768824f0482))) (q (q (w 0x11f4506875700da 0x3425384050812 0x7ac1e591910e46 0x11f412d864488fb) (w 0x2cc40f5c00d03d6 0x17541bf8e9c88fb 0x11f22b0c00d08fa 0xbec2b9467b8baa)) (q (w 0x24da2b9c7230dda 0x2bea375c89301de 0x2bf2478c1eb22d2 0x23c201ac071006a) (w 0x1ea2478c1eb15f2 0x3449447a98b06 0x7ac0068e42941b 0x109c3154a0d941a))))))))) (q (q (q (q (q (q (q (q (w 0xce43d887e70a2a 0x284e391863305d2 0x10141a88241049e 0x101250cc3cb05b6) (w 0x5d423e82e11326 0x72c7c482131432 0x7ac1e590e703ae 0x23c4006867b0ac2)) (q (w 0x1dfc679447d941a 0x1d843d487e48eff 0x27e446788cd0f53 0x1c443449f990e6) (w 0x2182345cdef0d16 0x26b201ac68b006a 0xd601a886d24ce 0x21346f380711409))) (q (q (w 0x1a4401a4071910e 0x54c3bf89f900e2 0x7ac87381db15f6 0x283447886150ac2) (w 0x19ec7c4847d0336 0x1ea44554035a12e 0x402462f40719172 0x22040389009122a)) (q (w 0x221a038c3cb2322 0x220403888712012 0x18ca038c3cb2322 0x1fa43d9833905d2) (w 0x439c038881d200a 0x15840f583cb0e46 0x19ec7c4819b141a 0x1c62b98035212e)))) (q (q (q (w 0x1c40a185cb00b1 0x7ac1e58573006a 0x90450940358ac2 0xb7431f840506a2) (w 0xf2c873803502ea 0x23c4506856103d6 0x2b8201ac67b1f12 0x7ac873803501de)) (q (w 0x1b43ab4035941a 0x45ec391803500b3 0x175a01ac1eb15f6 0x4012038c5bf2522) (w 0x28a20a1c88901de 0x29b40a185d700e2 0x28a42fe40718fce 0x264a0bac9b70dd6))) (q (q (w 0x19ec0068be103d6 0xd61e58035080e 0x1b720f5c1d51165 0xb760368c27060a) (w 0x16740368a73184d 0x13c1a186fa88fb 0x1c9c84b45619af6 0x16fe61c90968ae7)) (q (w 0x1d4a2fec6132379 0x3a484c46138ce2 0x8e7a080228c67 0x18ec9748db9085d) (w 0x3487f467b801a 0x17540068df28d17 0x9a613481768e4f 0x1dfe3538d3111c1))))) (q (q (q (q (w 0x189a3d4c8eb212d 0x12ec21e48e1a1ca 0x3c43b186e291d7 0x23c62e58b408dc7) (w 0x150648e85410e5d 0x1e445568eeb1b89 0x245607c88010fee 0x1bc1108e5910d1)) (q (w 0x46c73881a1195e 0x8dc3ca41a19166 0x1cdc60783f704e6 0x21043e0815b0632) (w 0x6843c589ef0f06 0x22cc5888e610236 0x56e349868911fe 0x9ce57688411c21))) (q (q (w 0x24a418cc0e51d0d 0x303c5ee817706a2 0x46c13987c30f16 0x7d445389830b1e) (w 0x180c57d90e702b6 0xbbc558846b011e 0x4bcc05a81e908de 0x47623cac06d0b86)) (q (w 0x303c0bb83510632 0x46c13987c30f16 0x7d445389830b1e 0x2ac457d846b05de) (w 0x10544f7827884e7 0x23fc4ba88b30342 0x9cc344815b1382 0x35842128cdd2142)))) (q (q (q (w 0x23c30190e715f6 0x45ac1778ab108d6 0x4bcc05a81e90f2a 0x56e584806d0b86) (w 0x250a0d0c4371105 0x1a444c589790532 0x43848778dc484e7 0x426213cc0f900de)) (q (w 0x47d4773431981de 0xbbc047863b05a2 0xb2c1628b6a882b 0x17946bd8be2858b) (w 0x264e25d808e8f2b 0x171c1e883c702b5 0x3e1466e82ee878f 0x1e5404749f99326))) (q (q (w 0xbba4fcc9f90f2b 0x1e547c285e5190a 0xbbc2178ca28f2b 0x17144fc87950e22) (w 0x27e62178d088f2b 0xbba3cac9930f29 0x23c3ca85e5236a 0xa141418d148f2b)) (q (w 0x5c42448ce8940b 0x2142506c327064a 0x6ac43947018e02 0x23a380c701037a) (w 0x125c5544a138552 0x139c0668bb89433 0x374674832d0a1a 0x322273c41f040a)))))) (q (q (q (q (q (w 0x4bcc21789350762 0x95c4b0897305de 0x425c3488afb0d12 0x95e2e083788193) (w 0x32412b8f5d0dbd 0x17942f085c309ce 0x3e1421187950bd2 0x2bec0e181271426)) (q (w 0x439c84b84c90d22 0x286457f40c98b8a 0x213c38280f900e6 0x13240938ce11142) (w 0x3e41758ee284af 0x95c49d88b90732 0x439c3ca90970192 0x43b2064c1c30b8a))) (q (q (w 0xda41778d9d16ae 0x2d245c791f504fa 0x56c168840b0812 0x1b42e185c70eaa) (w 0x284c7c285e90b8a 0x6ac1ab881884af 0x4bcc850893510d2 0x22421bcc6890b82)) (q (w 0x374377850d1356 0x42844348f4f00e6 0x17942f0806d02d6 0x108c2e290e70f2a) (w 0xde434481c31426 0x1a4457d80c904ae 0x70c5098f850f2a 0x33a41eb84328193)))) (q (q (q (w 0x170c0b58f4f01ba 0x17842e3806d0b8a 0x107c21187950bd2 0x5da1bcc1c31426) (w 0x231c666895b1026 0x3e142e083788867 0x95c60c43799426 0x24a407c843306f2)) (q (w 0x49c06485c521ce 0x95e2e387950386 0x425c04887611105 0x2624494825706f3) (w 0x439c3ca806d0192 0x11ac2e186030b8a 0x10bc23640c980da 0x32412bc5c505de))) (q (q (w 0x10ce3488afb212a 0x26740d583511031 0x34177886925e6 0x3e1421184330d12) (w 0x425406481c31426 0x170c301869115f6 0xd4403788268867 0xb343358215055e)) (q (w 0xa6412b8afa88db 0x171c00688c712b6 0x3242e1843312f2 0x266212bc1c3212a) (w 0xbbc2208a8b04ba 0x354c1a544e7858e 0xbdc50686cf1962 0x56c27386df0dde))))) (q (q (q (q (w 0xa6457d846d04ae 0x10cc4bc88c712b6 0x171c2e285c30eaa 0x3e143ca85e90bc2) (w 0x32400681c31426 0x326036846b212a 0x19b416888b71dcd 0xd2e15c885c84af)) (q (w 0x1f042b381e50b19 0x125c2148aed14ee 0x14fc3c5878d13de 0x25940d583571b8a) (w 0x2f8c12b80f909d2 0x11ac49a89c112ea 0x439c06485e9011e 0x17148b5834b00e6))) (q (q (w 0x1b43488afb0d12 0x1f041af875e83cb 0x3afc4f782bb057a 0x6ac1ab8dc5162a) (w 0x270412b80f912ca 0x23c235893511fe 0x1714873838300da 0x17a40f284c90996)) (q (w 0xd2c03990e70192 0x1a4457d86890b8a 0xd9c3ca868913c2 0x367a0d5c5c71612) (w 0x7963778a0d05f6 0xb1c0a9907923ae 0x2bec12b879302b6 0x1b43aa816b1562)))) (q (q (q (w 0x17142f485e10b8e 0x10bc4bf808f17c6 0x79217dc0c90356 0x56c12d90731b7a) (w 0x1b42e382570556 0x2f8c06485e90bc2 0x187c60c897f011e 0x10bc17d863f0d42)) (q (w 0x2bea0f2c1ab011e 0x3b64666895b2176 0x1b4c83c83c70cda 0x23c3ca85e90eaa) (w 0x1714873892901f2 0x1a841bc85c71192 0x1b40f28ca30c7e 0xd2c2e290e70192))) (q (q (w 0x262404785c312f2 0xbbc0d589290f2a 0x33445218bcc8357 0xbfc4fe87e91072) (w 0xd9452381e5a12e 0x132480742fb81d6 0x256c17d88828697 0x262c4bc89771312)) (q (w 0x1b42e185c71192 0x3406487950b8a 0xd9e8c1835f8356 0x2fdc1a6842f14c1) (w 0x6ac11080c90f2a 0xd9c17d89e0869b 0x6ac4c380c90d12 0x1b48ac835f0f2a))))))) (q (q (q (q (q (q (w 0x17141af90f106be 0x3d0c1b488f48193 0x8841a68f97055e 0x10ac57d82b3134a) (w 0x3ac57e90bb162a 0x221c29e836500e6 0x3244c689ad10c2 0x17142e189870e02)) (q (w 0xd7c0d587950b8e 0xe2a064c9930386 0x409a0d5c1270762 0x125460e41c3879a) (w 0x14e4086817b0936 0x3bc441434d81d6 0x3bba1b3c77106bf 0xe3a1bcc0910a5e))) (q (q (w 0x492477743c795c6 0x136484b44298122 0x10ce39290968857 0x425a17bc2f7212d) (w 0x1bb484b446d8dd2 0x132e36790968937 0x1be226cc6d1212d 0x1ab437e44e78d5a)) (q (w 0x10be356842e89d3 0x1392184c6ad0611 0x1c7c84b44e58d5a 0x14fe37290968a1b) (w 0x138a26bc4d7212d 0x1ab439544e38d5a 0xc36356830c8b1b 0xc1a17fc2ff212d)))) (q (q (q (w 0x1ab452a43078d5a 0x17863568be48b83 0x425a2f2cc3d212d 0x323484b45e997ee) (w 0x19b664f90968cd7 0x3492367c6ad1a1d 0x337484b46d18d5a 0x1b9651290968da7)) (q (w 0x35aa374c6ad1ac9 0x1ab46bc46ed8d5a 0x1be66af90968ddf 0x358a37ec6ad178d) (w 0x365c84b47058d5a 0x1c963568d768e3f 0x366a395c6ad1aa9 0x1ab465d475f8d5a))) (q (q (w 0x1e563568ea08f27 0x407a409cff3212d 0x1ab440a48198d5a 0x209e80d9096902b) (w 0x425a45bcd6d212d 0x1ab482148c79e3e 0x264e3569060931b 0x425a4ccd0bf212d)) (q (w 0x2a3c84b49ab9b6e 0x113e227909693fb 0x425a506d113212d 0x320484b4a139592) (w 0x286e79690969433 0x402a50ec6ad239d 0x1ab494b4a258d5a 0x28a635691dc944f))))) (q (q (q (q (w 0x211a47ec6ad11f9 0x1ab489d48478d5a 0x28f63568c7e945b 0x425a000c001212d) (w 0x232c84b45778aee 0x1cee39d90969197 0x242284c509212d 0x1ab46b440918d5a)) (q (w 0x26fe35689be9483 0x425a521d20b212d 0x43f484b4a5195e6 0x20d6356883494ab) (w 0x1bfa531c6ad1cf1 0x1ab477246ff8d5a 0x29a66dc909694cb 0x425a537cdf9212d))) (q (q (w 0x33ec84b4a739b22 0xf0e1e1909694ff 0x425a540c6ad1c25 0x149484b40ed81da) (w 0x140e35685028a4b 0x425a07bc0f7212d 0x1ab432241498292 0x107620e90968c8b)) (q (w 0x425a03ac6ad00e9 0x146484b43918722 0x2d605a90968a33 0x425a37bc6f7212d) (w 0x1ab437d43e587ca 0x178e35685e28df7 0x372a3e9c6ad0fa5 0x1afc84b4a8f8d5a)))) (q (q (q (w 0x103620690968d7f 0x425a3a4c6ad0e91 0x1ab408e4aa59fce 0x26764ce9096823b) (w 0x13021a1c343212d 0x1ab40a144c18d5a 0x1c635680708287 0x425a2a0c541212d)) (q (w 0x1ab44fc415b82b6 0xde6356837893f3 0x216a214c6ad0851 0x17f41a446ada336) (w 0xd2610282010652 0x2d9a554c1c11fad 0x2abe07e80091b2a 0x1754168867515bd))) (q (q (w 0x2afe0448842957b 0x104a564c1c71fdd 0x17343ab8aa30062 0xc60448105000a) (w 0x139421184ff2055 0x3f4c0ac90128847 0x7fc59f415985a2 0x121c37e84be89ff)) (q (w 0x73c35486a513a2 0x2a8e16882570396 0x18ec34d825b0d81 0x1b061688fd3001a) (w 0x2b2e301805d08d5 0x1b041be8b4b0e52 0x2b7c27f85091546 0x3412b81cf02b2)))))) (q (q (q (q (q (w 0x173456682d11fa6 0x4fc0c54159811e 0x564360c13b0062 0x2a8e34488ee82b3) (w 0x2a8a567c13b0315 0x2a8e018881b0062 0x14140b1832b01c5 0x4282071c52d01a2)) (q (w 0x7841aa854f1bd6 0x14d44b2819b1122 0x39ec7de823c82c7 0xa0c14582ab02c6) (w 0x214747833320e2 0x1b042e680ff0332 0xeac4f181590ae6 0x4b720b1c723072e))) (q (q (w 0x24640f0423d86ae 0x278487487190e36 0x22cc0b18325047a 0x664042819b1cc2) (w 0x5644b28729134e 0x38c26a875f13c6 0x1b0407f8e8f0726 0x10bc60f87230b9a)) (q (w 0x41c2071c3970ae6 0x307c07183cd07a2 0xbbc1cb8573085e 0x2ef2071cd1f1546) (w 0x1aa41cf84bf019e 0x3cfc11382a7149a 0x173407f8199010a 0x15cc2178d2b0d82)))) (q (q (q (w 0x72470589b4819f 0x1f2453683f51622 0x1b5c3848839106e 0x2140cd90a106ae) (w 0x18ec4f1815912ca 0xbbc04780cf0c5e 0x15cc39189c301c6 0x3a3c1998d1f0e52)) (q (w 0x2a8c07f85cd0332 0x236c04740e38d82 0x4764048870882c7 0x382c85141e192b6) (w 0x29b41fa81f50392 0x78441c88370f92 0x58c85083570d12 0x214747819b0c5e))) (q (q (w 0x15cc39485cd0332 0xccc07f92f30e46 0x479211ec1590d82 0xbbc31380cf044e) (w 0x3fc2e68199011e 0x15cc21787230d82 0x1a2411e833312fe 0x2a8c2e680e30eae)) (q (w 0x38e78a88e2819f 0x3fc70f865905dd 0x33e01880cf01c6 0x1d9a071ca9d2131) (w 0x89e43f896b04ee 0x2b7407280e325e5 0x5642e6879b0336 0x8347d682b30d82))))) (q (q (q (q (w 0x33c043825f0562 0x169c5d6893681c7 0x16243e183fb1082 0x24b449e892f07ee) (w 0x66c0718927126a 0x394c2b985cd0f36 0x1c8c018825f010e 0x1ca4360905102b2)) (q (w 0x33c68f8fad0566 0x2eb48b287ca81c7 0x1f0c49d88410a9e 0x22841fb8a7b0b1e) (w 0x249c49a892d127a 0x8f454e92f2847b 0x39407187ff2132 0x17343cd819b15ba))) (q (q (w 0x56439185731722 0x18547d682b30e52 0xc436090511ca6 0x97c68f82b1041a) (w 0x387a071c0cf010e 0x8f606786c120a2 0x1e1c44890e924e5 0x2a543e092f3153a)) (q (w 0x298c18f823d067a 0xeac1cf8ed505d2 0xac4159820d01c6 0x347c2b98fad1ca6) (w 0x41443cd80e50336 0x2412f808715ba 0xc40ac86c1019e 0x163c36340318b9a)))) (q (q (q (w 0x4b456d40e3823e 0x3d041a1836282b3 0xec97b80a105d6 0x3ccc08b8b910566) (w 0x436c025805512e2 0x201445680851d26 0x4b641aa81c1115e 0x173497c90990366)) (q (w 0x41407f819b0062 0x6f439a800e847b 0x41411e8fef1d22 0x8f60cd85cd01fe) (w 0x3c44145c1bd10ed 0x224043819b107a 0x8f40cb8085036e 0x30a11ec5cd0336))) (q (q (w 0x2e141d7832b8902 0x382445c436385d6 0x234c217816f05c6 0x134047846b0dee) (w 0x148408980d31d12 0x17340cc8f130a6a 0xdec21140d3855a 0xcaa1fdc52b1c12)) (q (w 0x1ce4212833101ba 0x39c3528a4d06f6 0x304c1fd85271f7a 0x1ba42178d1f1fa6) (w 0x23c23586f7061a 0xeac0698e8904ba 0xab41fa8d871206 0x2a54159877b0f82)))))))) (q (q (q (q (q (q (w 0x225419d8a9d0f62 0x3c4c1aa80310332 0x2d8410c820d0b9a 0x7b2069c5cd1e26) (w 0x39e2e68f1315b6 0x2e2c4ab86d71405 0x11ac0b186a10d3a 0x9767cb8627011e)) (q (w 0x255c43e86d716b9 0x23c23584f31b0e 0x12b415687ff2146 0x20bc1fc83f50566) (w 0x83419d8a950f82 0x2b6c072808704ba 0x97611e80310b9a 0x1f0454a8e9b2129))) (q (q (w 0xac41fa820d0657 0x9740968055095a 0x9760438031047a 0x4262195c32b07f1) (w 0x25c4572909501a6 0xc42e6832b0566 0x83412e83330012 0x45c1b192f881a7)) (q (w 0x34c0cd81951fde 0x83404380310b9a 0x1f0454a906481a7 0xfe4195d09504bb) (w 0x1e6c56d819b01ca 0x3e5c15882b300aa 0x21c01885cd01a6 0x34c1aa909881a7)))) (q (q (q (w 0x304c15643fb87de 0xd541fd88768847 0x62a1fdc0ff052a 0x3fc14a83fb01a6) (w 0x10bc77840d387de 0xfee00182210317 0x37419786130849 0x1548aa432f9a42)) (q (w 0x1d3c3388fb88a4f 0x1d22104c2090ea2 0x116c77345a78442 0xc00682d11f2e) (w 0x15e420f84e288b7 0x1d54390867d1066 0x184e02a80090502 0x2b6c82880d31269))) (q (q (w 0x3d43714659885e 0x304c19e8a45061e 0x29ac4348e59041a 0x1ee43b48a771042) (w 0xbac047838f0f76 0xbbc30a82530c22 0x244c188ff12ea 0x9843968051007a)) (q (w 0xf639189510502 0x1b2434e882b2581 0x28f415787250a42 0x10bc1108a61151a) (w 0xa0413080510012 0x148401e89348a43 0x1d5432c88d7024e 0xa04130805505de))))) (q (q (q (q (w 0xf2360c72312a2 0x169c49a8951024e 0x1c8c13082ef0d82 0x2f4c46b403d8502) (w 0x1d5436085a7007a 0x1c8c130805505de 0x129450b403d8502 0x26d415c811f0b16)) (q (w 0x432c0cd81cb1166 0x269c3aa879b1592 0x3e5c1a892ea8d83 0x1ee41688adf14ee) (w 0x235c093838f011e 0x259449a82eb0d82 0x9844a8803d130e 0xa0412987230e7e))) (q (q (w 0x14402a89a71306 0x1b0612f8c18807b 0x169a01ec03d0b1a 0x1722d3c2210202) (w 0x36c0b746c79812 0xd5c5a68b110dc7 0x33c04586c712ca 0xabc36b81ef1de2)) (q (w 0x1a744f086c91e7a 0x189c73a862f0c7e 0x269c21786650eaa 0x19e433e8397073a) (w 0x1c8c419848f13c6 0x9941cd85a7126a 0xbbc01e828104c6 0xd5c56f8964819f)))) (q (q (q (w 0x21144ff870906a2 0x1b5c3718e610e62 0x3b9c36489e10c5e 0x86411181ed09e6) (w 0x169c49a80cf0542 0x20cc33c89e3091e 0xe741cb839b0cfa 0xf413282630e46)) (q (w 0xbbc1408665134e 0xe241a8900c807b 0x20943d9876b1d36 0x8344f080cf8eb6) (w 0x94c1688f9709e6 0x2242363c2eb13c6 0x235c3da87c1216a 0x25941d886590712))) (q (q (w 0x130c49a82eb0d8e 0x15430985790a42 0x254433e867913c6 0x1ca4390826504c2) (w 0xa041298755007a 0x13ca01ec2ef105a 0x425232cce750542 0x3332363cb4d0762)) (q (w 0x189a374c3ef0d12 0x1ba436346518ca2 0x1b1e23590a10dae 0x4bcc49482eb019d) (w 0x11ac84a86892142 0x1a747cb820d0d8e 0x130c32c86510c5e 0x19e430985790a42)))))) (q (q (q (q (w 0x19943aa858d0cfa 0xbbc217882d04a6 0xa041308055007a 0xe3c34491b0819f) (w 0xbac74d87ad0f6e 0xd4419385271c3e 0x98401e825315be 0x1cf439f87210502)) (q (w 0x304c71e92b3019e 0x2401e8611041a 0xa0413082ef130e 0x3f1434e86268a43) (w 0x1b1e06e816e8c27 0x24a48ec91b106c5 0x439a1b1c3ef0d12 0xcbc4418d2b16ca))) (q (q (w 0xd8c494898902de 0xf42908e3d0d12 0x1cfc390804d00aa 0x88410680cf0e7a) (w 0x184421786131826 0x24177828104c2 0x32142a58ca2809b 0xa84026863b1836)) (q (w 0x10bc30886710c26 0x1ce4140826105de 0x23a026c08f019e 0xd8c97942298452) (w 0x19c4047432f9c7a 0xcbc38b8d810a96 0x1c8401e83270a4e 0x304c10687390e7a)))) (q (q (w 0x189c11480090c22 0x1cfc21782ef14c2 0x134317828104c2 0x3c1c1f44363819e) (w 0xcc419780dd011e 0x304c11483630e32 0x189c186820d0542 0x1343178a610c4a)) (w 0x33c390873f0e72 0x10bc140861104c2 0x1b04004803d05de 0x9b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121510666362994),(3,1026919682631073927),(5,1026919682631073931),(6,1581239),(7,657604719695413264),(11,2535548817783202240660741470543901),(14,10847144907794660253719),(15,963220717485135060304172531784),(17,4624946529753464478608754077737100),(24,118210050777247),(25,11419330889195640156312102913899290736802249515025),(26,139102583791803),(27,9740205157030922625030),(28,4300385880692834866341770484220049),(30,1130533810074443882),(31,869298093920854161),(32,4237528169261099874800303179665015762296455185),(35,1282437145588709876344517400990511179273355296),(38,1130533810074640499),(39,69521647356570215791648968),(43,9224371956933029675212),(44,16980590817),(45,1008911879311573025),(46,72846045642423973819949147),(47,12618117929805699014681),(48,6494033124651959435403),(54,16980386015),(56,4783836553379868741941067148853209993633521696),(58,4685801187111718690931717124464755),(60,105563720106017),(61,1085494517279613073),(63,103367400738063698075705419),(65,106394770266938567907999776),(70,549697971582620330679600234630),(71,240),(72,1135043453391888462),(77,1425515),(81,1085491218207932561),(83,96723216019022085041291296),(84,16174686381),(86,9187518983037966016681),(87,708186330525489717430808944659),(90,14967038066),(91,282270278373146871828672757766),(92,2028471242300489109506482273075206),(93,1139533316036698293),(95,8117414157133615882380),(97,864776895597092923),(99,42884644724759),(100,15101321425),(101,1008893188418838559),(105,4685796232327512740683547532599351),(106,105560230600737),(107,136125575894832257351907518491613175422997),(111,16107405340),(112,4503160451873007694020214525149323),(113,940939013525403961419945697309),(115,64986219916900675764797586),(118,9187564043226246914162),(123,842273745229897842),(128,64986515114354248252702858),(132,37783396492986988307603485),(134,710606902247952746125117874198),(142,571997215223598474663392682099),(148,1825580289944514897476308764278790),(158,8080538682834816122944),(161,6937138747480824028780692069081143),(162,999919526350086291),(163,9224358427989453955211),(164,9187496482082192269426),(165,4462669911486872350414054800654482),(166,16107651130),(167,1966159),(172,8191142586083542483083),(173,8302039241449922592882),(174,5050891975526987234980849873772622),(176,981884780364947479),(177,2040041),(178,29319845736435318991872026),(179,56826339632434347766923404),(180,4624926718781908451817054773846159),(181,15302574249),(186,39881383673095563170409568009250856992),(194,66497856833785376934101137),(197,1040449172807925875),(207,284754017687192385712879280150),(208,2877984842463509209114),(213,94905288935630121780789279),(214,123155906691105),(219,85771571175457),(220,85771571437601),(225,8375673092609590755485),(233,8412728729587934273681),(236,229),(238,32070891259958790131618393433917620252),(240,7626810007713313096615689295036494),(241,80273610948643),(242,37056023646223041410304920798164672537),(244,105563720744993),(245,1013416029835837468),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,4685689757393953241241532473016346),(250,1134992873239355453),(251,37782879876059936313393181),(252,92918531571846),(253,95117554827398),(254,99515601338502),(257,27808651527870649867649046),(260,76473782548150619974631605),(261,194620672491619),(263,11437526291494759424041),(264,9187564041576979849376),(265,117659959279639),(267,819734300642762767),(269,1121499123834757255),(270,113648177610738081756774490),(275,5030513005691436847615824055763004),(277,29319845736435318991872029),(278,1035927981128999046),(284,9335178522162168692904),(285,277330306866150144393750085666),(286,76170259523890683440455713),(287,75264524664630714949877934),(289,13758685321),(290,1020135437826175645975857856537),(293,119850727104539),(296,8597178146578054250641),(298,1884266),(299,9298244486775233175712),(300,240186966904300631986192728086),(302,11843327641718031310870),(304,102266259734699),(305,95669055742090),(306,102266125508746),(307,1080950782457413665),(308,3914940843157395123115444261830678),(310,8523229028602338467990),(311,1414190210337841178),(313,76170370253843043344187423),(315,136352328237113),(316,4685796232024100369847218736463903),(319,435807186179695355393024835718),(325,5387070839943407607825),(326,584376614251204040031361687691),(328,6369444173129812637842476311650351),(330,1040455773166362759),(332,37782289463144991374442527),(340,132506252378321),(346,74962256293718162515812521),(347,1085494517749522601),(348,9664323600),(351,123158188507169),(352,1040428282691068039),(353,554644893416712428833380450318),(354,8412526042863006523534),(362,869298093786652817),(366,9335137994166656229536),(367,1121499123901980838),(369,571996609764109550677863374870),(370,8855504605810728960144),(371,8892267494516890919078),(375,230),(376,11289920815357093109778),(378,828762948898177171),(379,100617462112370),(381,37056023646224250594396978953014468633),(382,1135039612819177521),(383,102816619585650),(384,9224380963029684707359),(385,9187564043225106227246),(386,9335079445721964552407),(387,837769598330101875),(388,819754100241612915),(389,8523413694331284504711),(392,52174511276858908223245567086349860904),(393,9298280541962477576307),(396,5838921751),(397,239478555724302879372056982676053456799775627191435274),(405,11843647428077900193814),(410,125904550895649),(415,981886983951990811),(416,1080987070233444441),(417,8412728729038178885746),(418,8523413698176286384262),(419,1139548161054572717),(420,134702456807590),(421,309520072913274905323253260317),(422,29319661214943689786515481),(425,9298280541963484373200),(428,117570471175457090184601610),(430,105555331112985),(431,47833990750231),(432,1022573837773095336522956595222),(435,1004390133312970775),(436,86871284777103),(438,981890277923299383),(439,1558361479949549659),(444,41875712444584986988392238206501191712),(445,136352328261814),(447,136351858475181),(450,9150449851754554531870),(456,9335178522163108290674),(460,1116971880478400527),(470,11806208973589042167833),(473,9150449853955188408377),(476,792357189906239797223871676448),(478,1008911880116879393),(479,1139534415279677597),(481,9187564043223428407410),(482,1121528813870227632),(483,1400651923061030938),(498,1139527816330846322),(499,1966104),(504,999917878961627271),(509,8523359632991129264243),(510,131951059656720),(512,68915893012529460500824225),(518,619045284277990188361474031730),(519,2028466290842674116885172300431366),(520,8412728726285641293969),(521,9261233907786281304210),(522,1135044008248467616),(523,14794739153262386675778),(526,1139547609687761010),(528,96718677800160054364004384),(529,571997213563184317154685239438),(532,41875712291080422117005084119009787936),(533,120410953375858),(534,8264843959344669401113),(535,1859699),(537,16846119026),(539,2398346975798534291481),(540,136128400686889749762659555718424179056646),(542,8892344075503913009312),(544,1040432681274704047),(551,1049459124130619506),(553,96768432914478),(554,53198934889708114599313542),(557,76171219002299194923122827),(559,2990435),(563,68917073752780512165093533),(564,8302021236950171861131),(565,2064508),(566,136905640812658),(569,1013416031379906705),(571,10552181678238582693913),(572,309514329630138465305336471574),(574,9335137994166656262304),(575,1008921229120831632),(576,10469629980),(581,708169407630230618701450911766),(582,132504104607790),(588,105562780213279),(589,139104664068210),(592,12987052816778052313120),(593,12987016787981637378080),(595,12953460911),(598,1135009371148263485),(602,12482895930),(606,72846193360509346443264160),(608,616566683415326501548720259187),(613,1126034061355532402),(614,1277980),(615,12470512453668838203410),(617,299616249518986732075724759071),(619,120410819158130),(620,1099002567986659442),(622,5030498147992929212796438984491034),(623,9187564043225508806832),(624,614091105974070521880817033358),(625,963886882650996851),(626,981901281160478835),(627,1135043461982617715),(628,1117027411990839411),(631,986376289995956359),(632,529893348768457662137108791310),(633,9298280541963484004523),(634,16617236399593237087901235419493253126),(639,1135039609665093801),(641,42041906575758413721778006905268207731),(644,68915708536074926610923634),(646,16980598898),(652,9335178522162302787698),(653,119861331779735),(655,12618009843414642122777),(657,1008927827197239452),(658,75564505355516162006646898),(659,8117414163180929843339),(660,104576326557677776622018591),(663,1135026959375114318),(671,139104933027954),(672,616566985868173859837609050226),(674,8265010643115799986209),(677,1121521666105204940),(680,10552501467350653476890),(681,8892357563211104788655),(685,136354476007638),(686,74961702850856957110714528),(687,8597025012095827361942),(688,5111783787105867728240463497011400),(694,309512515282083774287235506198),(697,16845856882),(699,990912328974811250),(701,86871888756769),(704,9335052421375286984908),(710,1135045109437907059),(717,72846045561347634715918478),(721,1026942225773822109),(723,621515721939653710764311658611),(732,842259452384034894),(734,10551947467966604615705),(735,14899699826),(736,1117027412326383731),(745,9335137995814782705837),(746,139104932995265),(750,2535600817008393658009086796701713),(751,458075596825053846703043764246),(752,9298280537014675341427),(753,6863013050369096867955),(754,1139544861982818418),(756,842273746773524594),(757,123154966519841),(758,1121528811319795872),(766,134702188298408),(767,1621353595046060072),(768,1884387),(769,1785946),(774,554661819595834264948295598105),(775,8191219145627738947617),(777,72846525428928117323718822),(780,98531328466168114862940166),(782,856730677555863145197710762062),(785,8486322025807343861928),(788,8892371099301103132841),(792,8191178614880561406087),(793,3691241495),(794,10469859356),(795,6715331001493094449206),(796,13282160193960348811304),(802,9334894774494520754291),(805,9150666051479267647654),(806,626470506071762928445400178892),(807,1080992019110232232),(808,623994626140793145928648589483),(809,1117024664621220008),(812,76171514199764864320528555),(813,284753715308100463677694885914),(816,8892375604000712237256),(817,13356465085861937627178),(819,1121528812326477993),(821,9224493548622994382962),(822,1139540463198052466),(823,13429734148749316948012),(826,9298280541963484111024),(827,1139533315029967005),(828,138554573168812),(829,76171514199764862105985198),(830,138554371711148),(832,37781108803955435071840278),(835,12987052816778924843040),(837,76171477090079192420450460),(842,36574175444400737622622240),(843,9150449852303505703046),(844,1008911880251736097),(845,75264044855604722401665196),(847,849264650346164774728439889952),(854,9150449851753615007760),(858,13651113095329869389874),(860,72846045642424522569400353),(861,842269349062525062),(862,58278478815287),(863,9187564043225575850098),(865,279803768576604373966018437152),(866,619037121962496781635378372750),(867,66498779238556251163148428),(868,130304208887976),(869,10551893412126692392977),(870,1130536013192208592),(871,76473782579684614801621107),(872,67103426741923787801411699),(873,9187564043226247241842),(876,13872496542212319518776),(877,933474495296642634549762899982),(878,8892357587952868188320),(879,12081004712),(880,10469908508),(881,66497856869814173953056908),(882,1139540462795399282),(883,9298289538166750372026),(884,1116992770327191609),(885,1080963973643952151),(886,619037123143232547781328076915),(887,8523233532200489115763),(888,76473745654651475627057297),(890,616566985868164852638690050230),(891,16980303986),(892,6369280797389296321101713841291323),(893,623997044324473769616368795763),(894,1135044009322422387),(895,1135041810433212531),(896,86871082803233),(898,8191336271657335070835),(905,13023964301730452537376),(906,64985629549024475609833505),(910,596749969571990183645884940344),(911,1121515066753458290),(914,6863013045421294633075),(915,139104395731117),(917,75564763627949240576204915),(919,75264524642111064458494120),(925,8377254210076463843750047302246429),(929,104577913270422983351689298),(940,14351864145614343323654),(942,14315123789751604543522),(944,36574286205931623916429337),(945,15089733908562725388294),(946,1072109273214080734491128037431),(948,3514655),(949,3547451),(950,1860050425496748082),(951,3285257),(952,122606217510990),(956,3449113),(957,3514649),(958,3547417),(959,9335178533710866120880),(960,8302034751047320739985),(961,3416349),(962,131956025802831),(963,11807033199941621514272),(964,76171477306276163790143656),(967,986388934446801043),(968,3547423),(969,134705007009907),(970,121510196109427),(971,262474119626695491017844785186),(972,3187015),(973,8191142586633432547467),(974,3186983),(975,262473513392659557448776220682),(976,43221496398194943306489878),(977,3186995),(978,1135039612752101545),(979,4464634531228745654297),(980,16980361330),(981,2892087),(983,16926990841650492131688462),(985,3547447),(986,3383611),(987,3416379),(990,14020088512500852293692),(991,80273610948675),(996,3547457),(997,9187523502581048852648),(998,1139543210836074669),(999,8191322730618527309966),(1000,14942313105852063088706),(1001,571996610649972153216123789427),(1002,9261387053816064991401),(1003,1085497266528428177),(1004,1139513522008613021),(1005,15827824379233628250182),(1006,571996609358524418324065083534),(1008,2810177),(1010,284755528881373903497283764246),(1011,3514711),(1013,3383643),(1014,125904550633503),(1016,3514715),(1017,1013410532143898771),(1018,986391685037965471),(1022,126453501517840),(1023,1013397337870123150),(1025,1080944184179867760),(1026,702641815480746012),(1027,1085491220019667089),(1028,240188176272914189469111025689),(1029,262474119589653374185372729350),(1031,9335174030110903509197),(1032,3383659),(1033,14698143858),(1034,76171477031524700146016371),(1035,277331515939597768003812868140),(1036,76473782579687361432887411),(1037,80273610948714),(1038,1117015859333111863),(1039,3416435),(1040,3449203),(1043,846779546565165170),(1044,96722588789153246367678496),(1049,138554371571884),(1050,69823362077433436214272115),(1053,8302034728504513478801),(1054,968361891486474387),(1056,3416445),(1057,65894390138245978464043143),(1059,9335169526510470668403),(1061,3383667),(1065,3579060201952221806617),(1066,8191178614880561422481),(1071,819721659748982841),(1082,1008893188419747873),(1084,968380033428332691),(1088,9335079428127496331421),(1090,616566985941785177053134708909),(1093,1139534415481405600),(1099,74961665777164343940145190),(1102,1013430875927601309),(1108,309521583664748077784295014425),(1115,842274297670320242),(1118,11437526291493953937430),(1123,1139547610761625714),(1125,6936818045460960821362),(1128,1139534415615557660),(1129,132505983983792),(1130,2535600813381616239697596120277017),(1133,16712081641),(1136,8560329705972183736494),(1137,819735405792378934),(1139,837749804301860922),(1140,864771402066083904),(1141,8892344075501765394577),(1143,80273610948686),(1144,9224358440632562434186),(1146,981864992377716826),(1147,9187564043223428407462),(1148,1008886590141939808),(1149,127008962429102),(1150,6863017558368448749683),(1152,1026919683100868776),(1153,11806208973589243494429),(1154,36572035410387666330664985),(1155,6899875013319594303622),(1156,1008911879311728673),(1158,616563056637872164008528969873),(1159,1116998272918487097),(1160,12886327360),(1161,986394433817034909),(1162,106690950599804599530684447),(1163,1008901984511967265),(1165,86446239720557494717898774),(1166,1121528813870252205),(1167,1008911882129981473),(1168,8892371100401353335003),(1169,623997649045466828586660135068),(1173,123158188392481),(1176,106114483200145),(1180,596756016009306080158757945501),(1184,8412728728488221335697),(1186,8412728725739174199456),(1190,1139540462862303419),(1194,9187564043226314358960),(1200,98967590600783),(1201,9298167937122211668057),(1204,1116998273120755880),(1209,869295894897729693),(1219,1499200),(1222,76473708738638733941047411),(1223,846818694760842776950768074774),(1224,14315123807345938333762),(1225,9298280536463375671411),(1228,1098993770350174322),(1230,72846304054465343981478002),(1233,6457139636504540332166),(1237,1121511768487010418),(1241,7084252335878412132379),(1244,26125345419253054536899987026500122338348176130054),(1247,76472860111864444965453939),(1250,8301904129064261877784),(1251,6369280797389296321104462620360763),(1252,9335178533709792370861),(1253,1139540462861721661),(1254,1013416029835198488),(1256,9298276038363923882159),(1259,1040432681274695731),(1260,8228090129521117946003),(1261,70125962543784709300363351),(1263,5866771765802547855384),(1267,344407298161287724538416036308078697906198),(1268,117269494288334069109948482),(1270,125359158403281),(1271,3383583),(1272,2629919),(1273,19647258430245742634549270),(1274,9150593972441799458873),(1275,10551947470165694996502),(1276,9187564043225508937843),(1277,1292568830941724704),(1278,986406529921523826),(1279,3449209),(1280,36574286124867380379582496),(1281,596758433233301089616807788576),(1282,66498742309037108775616669),(1283,1139535512979595432),(1284,36574286124865180886564896),(1285,869298092914122776),(1286,1139547609687883890),(1287,11843354684208932642848),(1288,13909362977973501091862),(1289,1139547609419415666),(1290,37782916774043986778587184),(1292,9224493557419087405170),(1293,8458383828544200429253820173221914),(1294,67404551261560489238675571),(1295,66527567814745),(1296,76473782561665268489609384),(1297,66527567552569),(1298,74962440720620453369135219),(1299,626472622171535567917967384691),(1300,9335178533707980316787),(1301,86441553801713007995387935),(1302,76473265944722270825103475),(1303,74960522106096258303525032),(1304,10588822942266880737311),(1305,12987016787981636935697),(1306,1966310),(1307,10551947470165694996494),(1308,86441775180659589822799886),(1309,1008911880251637793),(1311,1013406134097330321),(1312,619037123106316508645993562227),(1313,619038936458152456737732755570),(1314,11437526296992653131814),(1315,309521584070549423609117614102),(1316,11806479192865622130736),(1317,1135043461982617785),(1319,96218407903247),(1320,1139547610493419634),(1321,10551974489564368805902),(1322,1121515067424546930),(1323,1139548161054187691),(1324,2629947),(1325,309514328670813196232205615135),(1326,1085473624679514269),(1327,75566276454642258394980506),(1328,1044962122311065775),(1330,4543799549294396355838402066047008),(1331,8264843959346414444571),(1332,1121523863517569138),(1334,3514721),(1335,4949472510749969303799839336030322),(1336,1445708812874547232),(1337,846779546565034098),(1338,8892344075504450085024),(1339,3449143),(1340,1288108110657085462),(1341,309521584070549411513952895005),(1342,29319845736440270149992480),(1343,1004418178309595250),(1344,9298280537012527595635),(1345,3121499),(1346,1139516820946149533),(1347,1139536065151606984),(1348,9335178522163108225184),(1349,1040432131049119914),(1350,1040455772025577647),(1351,950359589014364275),(1352,29319845722916825407553568),(1353,837722860897443871),(1354,3383607),(1355,36574286156372784414244886),(1356,36574286084320138514333728),(1357,11843201539279130247199),(1359,9335079445721628532881),(1360,2810167),(1362,824250001945419890),(1363,3449175),(1364,864770299802165273),(1365,26599578080260235488083990),(1366,3383639),(1367,6752296552182622347406),(1368,47),(1369,869290946961080477),(1370,1139516820342284448),(1371,1040432131183337622),(1372,1139536064883155144),(1373,2892119),(1374,9187564043224099520687),(1375,65894390138245979537924231),(1376,16107421726),(1377,70125962426643834552836167),(1378,12885827648),(1379,16107700288),(1380,8191223659673062449291),(1381,76171218975291342262329519),(1382,16980361403),(1383,842260551895695494),(1386,1004406083547447435),(1389,8191142586083341156491),(1390,8191196638075298168971),(1391,1085473625686343855),(1392,1425432),(1394,16980361435),(1395,986406526632845459),(1397,9335137994166656278737),(1398,3416411),(1403,1139543209829310624),(1404,1425487),(1405,1425454),(1406,26599578080260235488075790),(1408,1044962120432017583),(1409,1040432130981970062),(1410,15436333086),(1412,1294366),(1415,9261130318940826394688),(1416,1134992875118403645),(1417,12885426223),(1418,19647110820264355939139598),(1419,15436611648),(1423,842269899086766219),(1426,9150404801458388541468),(1428,113),(1431,132505715417264),(1432,1966254),(1433,1425521),(1434,15033172015),(1435,15033811040),(1436,1135030266030686301),(1437,132503030800430),(1438,11806208971939372072977),(1440,9224371956382669422730),(1441,37783211921949166198521888),(1442,309520072027714081350872203293),(1444,9298010295746184970396),(1445,1126002723596443802),(1446,37783396497499936803749944),(1449,27506087995559712257204238),(1450,9187564043226314383574),(1453,1693481561117065272),(1454,13872496542762679066649),(1455,9298275992726473170974),(1457,1116998267818156087),(1458,4464580488031405129753),(1459,837765749099577482),(1460,136343804387383),(1461,8412526041763293757582),(1462,1085495065290580110),(1463,76171218835662161023672476),(1464,1116994973847191595),(1466,981851245260513335),(1467,9335151512112028033195),(1468,8892393616199057277072),(1470,309521583664748076135027572765),(1471,96216797241383),(1472,66525688438839),(1477,309519768837001462063827255318),(1479,103915594293390),(1481,837765749099683982),(1482,11585073225236054728730),(1485,131947905556497),(1486,93469629595694),(1487,1693481561116835896),(1489,1040455769877454919),(1490,69823878815973622005727400),(1492,96723363592932890121797680),(1493,1396207697464320022),(1495,136352327213111),(1496,8412728729038447386839),(1497,7084252354570109820987),(1498,68916963067816319242567830),(1499,1121530462198112440),(1501,1026944424662982860),(1504,1121521666642092236),(1506,864791189852258327),(1508,1026944424931451080),(1509,14899962043),(1510,13872496542762007986201),(1511,113643639274792352479641625),(1516,1693488158186733624),(1517,106115020226720),(1521,1085492869623087313),(1523,999886538987937931),(1524,1013431976446238880),(1525,9150598492536249622688),(1529,1139544861244612796),(1534,11437499272096353927190),(1535,1400655221998616608),(1536,3579078226246335963158),(1537,10551929440923711389721),(1539,27808651491856696322809878),(1540,8302034753246612430993),(1547,8228067599425534058550),(1548,174),(1549,1121528813870252208),(1550,29319698144468883111936022),(1552,132502963167313),(1553,113647919311233919278841905),(1554,1020135437826175646525613670425),(1555,76473450448213248302579872),(1558,9335178533709792256157),(1559,29319698112917294823981078),(1560,29319698112917294823981070),(1561,9335178535360402260177),(1563,9224218816401005338781),(1565,86445059002895914815307808),(1567,12765709902292852490266),(1568,29319845736440270149648410),(1569,986376289995956366),(1571,1544765462205054998),(1572,1396214294534086678),(1574,16926990841650492131721238),(1575,26599578134303431016497166),(1576,26599578080272879938953242),(1577,1085494518957400233),(1579,9335174030110903435433),(1580,1139547611097399374),(1581,9335151504965135564988),(1582,4612122915974116999197),(1583,14630469679),(1584,792349332072929274772731658272),(1585,12987070831177367224352),(1586,1008905284121591904),(1587,1544764912113598486),(1588,1008911879311720481),(1589,1008911880117420065),(1592,10551929453568162258970),(1593,9224457507731615899821),(1594,2515308503280075497729613917339700),(1597,116010826260627),(1601,1044962122311319752),(1602,1121530463808970968),(1604,1855536378965262368),(1608,309519770017737215563648335942),(1609,36574286156395326617550880),(1611,8302039255196167012536),(1612,11437373169657520209951),(1613,9335169526511208620205),(1614,1697892797673570336),(1616,106114683740217),(1617,1044962122311319761),(1619,132506990280809),(1620,1585381974309797920),(1621,1121528814205984976),(1631,549711876184927797274760921228),(1632,8191322730618527293575),(1633,8892344075504718160017),(1635,596758433233301074223644999712),(1636,1008892088102420513),(1638,1116998272918601785),(1639,127000640020519),(1640,12618117929806504124441),(1641,981886983818403975),(1643,75264635322574957228515506),(1651,8412584591307429953678),(1654,10551929459065653248025),(1656,1544770410074472480),(1658,12618009843415447429145),(1659,792729753094414482),(1663,7626953570371634206016490371997718),(1666,710650428004830577800832614425),(1667,76473745632148873740386504),(1668,9187564043226314358984),(1672,1126003273486254131),(1675,999917328870269063),(1677,12986944727638820380743),(1678,127008760471591),(1680,1139536064882999453),(1684,1085494518957547718),(1685,1085494518957662409),(1686,1085473625686147217),(1687,132506990485703),(1688,132506990485680),(1689,1855580357618237472),(1690,1085495067505336465),(1691,708148853788291758570403495953),(1693,1085473625216540847),(1697,1085473625417687185),(1701,127008761258150),(1702,9150670557827942441133),(1703,1135043461982617789),(1704,132506989699153),(1707,9335178533706839466141),(1709,1085468127255666827),(1710,72846193360510996046315680),(1712,1135039612752502985),(1715,37782289539703984942719001),(1719,16779010207),(1721,37782916796570231252451357),(1722,8560329705972183711912),(1725,16711983320),(1726,1441253589946597408),(1727,1085492868750647441),(1728,1044962122311344342),(1731,11806479192865622130720),(1732,11806479192865622065184),(1734,9335178535359059812533),(1735,1139547609687875765),(1737,3579060207452397232153),(1740,8228090130622240235674),(1744,39881343113236276421264775677996040332),(1745,1085494517749383337),(1746,136904768463029),(1747,8892393620597372199057),(1748,5050916748228279694518374927654944),(1752,8265118743802790084752),(1753,123159866687693),(1754,1126006022265495725),(1757,9335178535360469106861),(1758,68915745429563624255717533),(1760,75567051289957547115929773),(1762,10551929453568162258958),(1764,297140974714950986839901093940),(1766,1135039612819472587),(1767,869298093920878737),(1768,1117015867454570701),(1769,851282596369686674),(1770,1085481872359006368),(1771,869298093987979421),(1772,1121530463137759433),(1773,1666430276136091730),(1774,12987052816778589241376),(1775,76473450461725696653500592),(1776,34760233285634986286137366),(1779,12618090910408166268950),(1780,12618090910408166268998),(1781,309521584070535900715876286496),(1786,1139543209829384365),(1789,626473226929705890196754301137),(1791,76473745596118427655340192),(1792,16926990841650492131713038),(1795,2332704912893443004169322554933273),(1798,1121523315305357481),(1804,12765561280206010277917),(1805,116009685147786),(1806,12214689846),(1807,1490998),(1808,12214255663),(1809,37781330205425513064038426),(1810,4612122915974116933661),(1812,16107618358),(1813,136351656190009),(1815,14020088505352482938909),(1816,2398324455051618361358),(1817,1026944424931295389),(1818,12986944724889504055321),(1819,1126002723327918234),(1820,284755528844462396549617623062),(1821,8412544060560386654376),(1823,29319808829438023770046493),(1827,29319808829436374502596625),(1828,810742502202146832),(1831,1085463729074946190),(1832,981904030141407378),(1835,126035128903319903525101618),(1836,1085463728604979342),(1837,1044962122311000233),(1838,1013412731167154318),(1839,7121294492848293650486),(1840,1134992875118633051),(1841,869295894964723857),(1842,1085494515534741673),(1843,7121294495598012334134),(1844,1126003273486385299),(1846,117659959222411),(1847,544755278406032920444406988938),(1850,1121528813870399654),(1851,13651113095330338922551),(1853,8191327264457341853834),(1854,571996609764109550677930729494),(1858,9335169526511208628397),(1859,1040432681274695830),(1860,788210208669253766),(1862,11806208973588706598929),(1865,986376289995858059),(1867,111829918476942290041921591),(1869,11437499272096421175334),(1871,9664602128),(1877,12654984380961251581974),(1878,828762947891486858),(1880,8191075032089131860107),(1881,284752808613717738307371589654),(1882,284752808613717738307371589657),(1883,968374537145409671),(1885,837756402579128347),(1886,12987070831177165439005),(1887,26296202859679909463449614),(1890,15436824666),(1894,986391134678106271),(1895,8191142586633432514695),(1896,8412526042313250930856),(1897,284755528844466903999347687453),(1899,9224218816400871252138),(1900,9224218816400871252141),(1903,1582191371073917348503010435743750),(1904,864790096045736000),(1907,1135039612819210412),(1908,56826413419410092379496590),(1910,8892118868581690892434),(1911,36574286124867380446691360),(1912,1040455773099180166),(1914,75566239389998634444882090),(1916,15237447501882203758617),(1917,995415378779332754),(1918,9335151509361906786461),(1919,9224214306203972616334),(1923,8892375604000980631728),(1925,58277807513623),(1926,8265123232005697019962),(1928,788217355763310608),(1931,1135044011469701289),(1932,12986944725439192760337),(1933,7932924198398517723281),(1934,596756014607177867081553363110),(1936,56826413423925238221193367),(1937,435806883542358030672054009992),(1940,648571678628700176),(1943,15504023766),(1944,131956428898385),(1945,76170628670473784838586524),(1947,136905372442797),(1948,1013432525933666450),(1950,1040455770549117063),(1951,1130531065322496166),(1952,1026944424327389329),(1953,96768768532615),(1954,12282355879),(1961,123159598211216),(1962,9335174027362191507637),(1963,6789226075725338370219),(1965,837766299459616934),(1966,102266997956777),(1968,9187577554575019221164),(1969,1121528814205984944),(1972,36574286156395326550442016),(1973,86871888371745),(1978,1121523315976298665),(1982,1130522268155568263),(1984,136354474958935),(1987,986380138286637190),(1988,136354475982937),(1989,117654254461006),(1993,123159664476249),(1995,96768768655499),(1996,15436873824),(1997,7121294485151041167390),(2002,963870387023831186),(2003,1067476271016509584),(2006,842269899086880907),(2008,136904567423190),(2014,128106460790951),(2017,702640713217220636),(2018,1067455378080784550),(2021,1035926881885814886),(2025,16175112368),(2026,15033311328),(2030,101167351849095),(2032,8191178615430451536019),(2036,7084252339176946802713),(2039,8191142586633432572043),(2040,6494042131852153766027),(2042,6789226074074862731402),(2045,1080962878159519823),(2048,8412584591307564245134),(2049,1116991675178483832),(2052,284755528844466903997535723542),(2056,554664240067176916734906155158),(2057,68915893012529460567990440),(2064,8412728729038313152669),(2068,8412557571359201657000),(2069,1026919682631073959),(2073,9150404784419448447030),(2077,68915671629080378624761991),(2079,1139544861982556347),(2082,103367622207080622914215958),(2085,136903225057464),(2090,1040432681274720431),(2094,1040437628540108969),(2097,8523364137141049614495),(2098,11437499272096421175318),(2099,1121521114201645228),(2100,1139513522210095258),(2104,98967590600810),(2105,1026919682631098536),(2108,98967590600782),(2109,1884207),(2110,1884334),(2113,15436562490),(2117,75264524642109965081100456),(2119,1085463728873414795),(2122,1523770),(2124,24),(2126,96768767647783),(2127,16643792985),(2128,2031736),(2129,1835104),(2130,963872585442344983),(2131,11437373169657520111647),(2139,16107962464),(2144,1085463728873529489),(2145,869297544030847121),(2147,16107880534),(2151,11806461196059701379097),(2153,123315045737123898500644930),(2154,6863017558368784269427),(2155,9224218816401206624403),(2159,1121502422235340957),(2160,1040455773099180175),(2163,1753174),(2164,1121530463808970936),(2173,1418650926796947470),(2175,623996740321928747607938826396),(2176,1441249191900184608),(2177,1693488165703065656),(2178,8892393618399490113712),(2179,76473450448211049077776560),(2183,75264524628598619127906464),(2186,65894353213230434428870807),(2187,11843327642267988451354),(2188,13023919262985399754778),(2189,9150422831807669371055),(2191,15385102504420222361626),(2192,14362001455),(2203,103916131229862),(2209,6973711533059362496566),(2212,871585959133831136440144814112),(2214,96768164479022),(2215,2535600816706162261670368614023197),(2216,26296202859679909463449626),(2217,16912449583),(2221,1004388484850630684),(2222,1121528813870096557),(2224,10552181672741024563231),(2225,1966187),(2227,131951059804241),(2229,1876182),(2232,9664061456),(2234,117654254460975),(2235,9187577550176570228920),(2236,842269349196734606),(2237,1966127),(2239,16106512408),(2241,647192),(2243,385048),(2244,1040432130646196270),(2254,9335083948771970334876),(2256,1008927826593251472),(2257,131953207885966),(2262,86742604520875811462660118),(2263,206716307021912),(2264,981870485908709403),(2266,1121528813870317752),(2274,127008761127081),(2275,122601586933790),(2277,85768014487580),(2278,1004402778501988382),(2280,113643491624268673533354039),(2281,6973711525362110013470),(2283,6973711527561803710492),(2285,810742502202245148),(2289,111829881506892948957519927),(2290,1135039612819316912),(2291,1135026959979126877),(2298,1085495066498539680),(2299,1026919682966642856),(2300,9335174024610325127337),(2301,10551803340134145040398),(2302,869262905857409130),(2304,1139535513248047272),(2316,1080944184179867695),(2321,626473226929705883598476247224),(2327,136345952133198),(2329,12987624799770459734048),(2331,68915671633582329186009230),(2332,6641602578040792817697),(2333,1139516820207952017),(2336,122601586999374),(2337,1117015309644677209),(2340,1134992874514653262),(2342,106389051186294267465375761),(2343,10469367836),(2346,131953476337832),(2347,85768417165345),(2348,1080949679992872993),(2349,1080949678986092577),(2350,131951865110561),(2354,1085473625686122641),(2356,284753715345052498618726211606),(2359,1135039612752240809),(2365,1040455771018895529),(2367,1080981565830078553),(2369,963856088674541596),(2370,8191178615430451437703),(2371,1080949678985830433),(2373,386275075173875757743683887136),(2374,1085495068377850032),(2378,1139543210835968173),(2380,837748702038147105),(2383,12953460905),(2384,16643981359),(2388,554664238849610735929219137632),(2389,67103500542411981100499098),(2395,117655865213017),(2400,74962256293718160435437736),(2403,74962256293718160435380270),(2404,963868737152409734),(2406,1040432681274703918),(2407,16913318012),(2411,66526426882126),(2413,309521584070553915114385768480),(2415,515044717463179285298995609736),(2417,44131105699797613446176793),(2420,76171514199764864320585902),(2423,8302034753247350628511),(2425,1572928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d32067c2a71de1 0x4bcc36b8ccd03ea 0x199423586892142 0xe6c2d38659007a) (w 0x3cf40f786e30c5e 0x194431f86c90d3a 0x19e4177842f04c6 0x1c8c33e8833091e)) (q (w 0x134132839d072e 0x163c38e40dd8502 0x180c85086d7114e 0x10141a8846b0d12) (w 0x121c394803d01ba 0x3cf40f786e30cb2 0x194431f86c90d3a 0x19e4177842f04c6))) (q (q (w 0x1c8c33e8833091e 0x134132839d072e 0x7dc452403d8502 0x3982026c96512b6) (w 0xfd206ec58f0c6a 0x1cdc42487c90c1e 0x1d5402684ad01ba 0x19f41938527212a)) (q (w 0x14347ae86c9064a 0x99402a805104c2 0x94c01e85730502 0x472c2b3404d8cca) (w 0x38bc26640519c32 0x130c02887eb107e 0x3747cb861f09b2 0x13422d82d113a2)))) (q (q (q (w 0x292c33c8665212a 0x149c18f8833083e 0x994286867d064e 0x9847ae86c9064a) (w 0x11ac01e85730502 0x10cc301803d0a1a 0xbdc7ab404d807a 0x356c4ce86c90f12)) (q (w 0x15cc13082650c22 0x7de140850d0cf2 0x8a601e84330c05 0xeac1d88adf25e5) (w 0x17c485185890e6e 0x4254235870d0a6a 0x98433287550c5e 0x121c2b986790cfa))) (q (q (w 0x134140850d1066 0x20fc4178229007a 0x262c524895a84c7 0xc3684a8ba90d12) (w 0x98c77382b305a2 0x19e42b982610f82 0x98e01e82810a1a 0xec450a85650719)) (q (w 0xcbe15982d125e6 0x39456d80c71611 0x1543aa820d0676 0x184c1978662818f) (w 0x199434480c71f8a 0x19e4130826504a6 0x11ac2b990950502 0x235a063c03d0a1a))))) (q (q (q (q (w 0x398409389b508ce 0xec450a838d0b12 0x1d5415982d125e6 0x98412986650c22) (w 0x20cc24384190cf2 0x11ac2b990950502 0x2c22197c03d0a1a 0xcec0728adb1e16)) (q (w 0x31c1978f97041a 0x2a543da88111c3e 0x154130875504c6 0x7dc2b9828104ca) (w 0xbbc114803d009a 0x1cdc5418050809b 0xf5c26c80dd0986 0x1b2430f909508d6))) (q (q (w 0x1aa46e98d4f1f2e 0xeac22d82d1056e 0x387c1ab890f15be 0x2433c82610cca) (w 0x20cc243841f04ca 0x7dc2b9850d0502 0x14601e804d06a2 0x7dc0288b751259)) (q (w 0xf4219804d06a2 0x18040a4404da142 0x31c19740518786 0x1f0454a87b51022) (w 0x3d841598351061a 0x196431d84f321d2 0x1b240288e1f08da 0x20cc24382610cce)))) (q (q (q (w 0x14341408679009a 0xbbc01e85730866 0xf601e84330c06 0x14dc3438abb1bd1) (w 0x5440b6404d8b16 0x1c8c7ad4055817e 0x5264f68752818f 0x23e20a8c1c12131)) (q (w 0x330495441f79982 0x9862d78dd08453 0x17541e282d125d1 0x10942448cbe84c7) (w 0x39b40b48e6e861b 0xc3420f85490a0a 0x22742fa87ff0326 0x7242e381310b3e))) (q (q (w 0xcbe01a893c82d3 0x8641658085055d 0xd8e28584e88597 0x297a1e1c0cd1e71) (w 0x42a1f4c1310866 0x7241f4410b86d2 0xfbe2cf800087d3 0x116e301858b0999)) (q (w 0x10744638283220d 0x1a8a243c673040e 0x1ab2227c44f13fa 0x28046498ccd094a) (w 0x27d450144cd8a6e 0x1a8c31784cd12be 0x31ac5d78a00899b 0x113c87392a1166a)))))) (q (q (q (q (q (w 0xa0c57d874d0daa 0x34c416c82d7058e 0x16a42c186730e42 0x113e1038ab90b3a) (w 0x428226cc2831d09 0x15dc87390a31ed2 0x2f8c23f862f18d6 0x1f34352849d1afe)) (q (w 0xf7414186d51a62 0x113c3a88c2d068e 0x19cc3728721040e 0x191c6fd86aa889f) (w 0x231c2d282831a0e 0x81c227841d0a7e 0x369a227c7210ce6 0x1a4462c44b98972))) (q (q (w 0x1a8c16389ed15f6 0x81c55c86471a62 0x3cdc3a845058ce6 0x141639086730a0a) (w 0x1c8428284d91031 0xa441f944d9889e 0x1f2457d8b7106ae 0xbac3b583890f66)) (q (w 0x31ac86086988523 0x439a290c19b08fa 0x16042e48b8f04f2 0x13f42908d6f1612) (w 0x81c55c83470d9e 0x9f41f188471452 0x136414186731a62 0x10bc39085051032)))) (q (q (q (w 0xd1a13cc44f05d6 0x2784883835717b2 0x9e4148809b1072 0x18bc1e983ab040e) (w 0x206414186730d4a 0x4bcc22787210a0a 0x425422787211452 0x1c84282881907a6)) (q (w 0x379c10e4279889e 0x1ec454a87e7105e 0x247c7c4831920ca 0x1c8c4e44291a1ce) (w 0x19cc0548d308633 0x2bdc13c829089b3 0xa460cd8207184e 0x3bf463584b30fad))) (q (q (w 0x81c10284e9084a 0x12ce0cd8af70ce6 0x14165bb90c11831 0x4304160808504fd) (w 0xb645588afb1a9a 0x7fc77e8c6b0d32 0x81c6138af70ce6 0x136414886d50336)) (q (w 0x2064366875284ff 0x3bf41f1845708a2 0xa4610285c10ce6 0x1b3435582831031) (w 0x1404130842508ae 0x986339820713da 0x2bdc63585050d31 0x6dc97944d98336))))) (q (q (q (q (w 0x1f3426c84bb0a03 0x170414882610ea6 0x2bdc339820504fe 0xf4c4c642618336) (w 0x19cc130827f840a 0x430457c83bc84c3 0xf8c13e8c6b0d32 0x1d54036881909b3)) (q (w 0x9860cd8af704c2 0x66c57b806d09b1 0x143416c877e8a0b 0xb1c57c45218ce6) (w 0x31ac33b805b16f2 0x1b457b85050a42 0x14343ab819b0ce6 0xf7426c405b84c2))) (q (q (w 0x9860cd820705ba 0x16c0cd820705b9 0x348469786d089b3 0xd8c0b845058b6a) (w 0x173414885050ea6 0xb641428c6b1476 0x1bdc0cd8207040a 0xa3403041718ce6)) (q (w 0x7fc10280ff03f6 0x2fc0a54061840e 0x3d4c030869900ce 0x142c27e8a250616) (w 0x66c10287530b82 0xc2c030852c80cf 0x234c27d8c6b0d32 0x10bc25980670b6a)))) (q (q (q (w 0x4a543aa8d311d0a 0x1bdc40c817104fe 0x136457b819b0ce6 0x66c13c805b04c2) (w 0x66c57b8bae80b7 0x6ec4a4405b80b6 0x37fa030c93f1146 0x19e0cd910f15d6)) (q (w 0x31ac16c8f6305dd 0x2fe339805b0baa 0x19cc37886470971 0x175405f89090297) (w 0x2fc0a58c6900b6 0x19a05fc05b0baa 0x81c02d80bf00da 0x3d8c163908a80b7))) (q (q (w 0x10bc177806783fe 0xf8c33988c70666 0x19e2178066817f 0x34a20a5c0bf0521) (w 0x81c69041719a5e 0x6ee339842f02e2 0x27dc57d80d31611 0x41943d887691562)) (q (w 0x39421792f306ae 0x9862968603212a 0x14dc2ed8d510e0d 0x212c417882314da) (w 0x22241df8b08850b 0x20943c88a2b050a 0x16c3b0887d1d2e 0x2fc36a814b04fe))))))) (q (q (q (q (q (q (w 0x19cc1f181bb0ea6 0x439a142c2790c06 0x16c13c828504c2 0x2064393875504fe) (w 0x81427484fd0296 0xf8c0dd8753017e 0x52e05f90a10ce6 0x2fc0a58c9b20f9)) (q (w 0x52e1638afa817f 0x2fc28680a91aad 0x2fe1998df48153 0x6ee41c870d2141) (w 0x30c8d891171205 0x1a2484a92f3114e 0x1c8c054805b04f2 0x2fc19982770a1a))) (q (q (w 0x240c1d7911684c3 0x22cc4b28951023e 0x9dc1308285934e 0x2a402d82790666) (w 0x9862868723017e 0x26a146c6890185 0x1af41424291858e 0x2a402d827912ca)) (q (w 0xc2e2868723017e 0x1a2462c870f0291 0xccc1308207110a 0x19cc35286a70616) (w 0xc2c148830b0136 0x9864d9895c8293 0x2522033c67300cd 0x1d2c2c18ddf0bb2)))) (q (q (q (w 0x27fc53687090daa 0x24fc1fa87c50f8e 0x1a9431789570766 0x1764533899e8617) (w 0x1f1c3da8a6d172a 0x47c88c43638f82 0x31844ae88a50bb2 0x26b21b1c36307ea)) (q (w 0x2c941ab83e3823e 0x20043b58b9504c2 0xccc1b189f50bb2 0x127418585831bbe) (w 0x20641d582830f9a 0x9e4054806704fe 0x16c05f814905de 0x9fe19982070ce6))) (q (q (w 0x256c185cc9d0e11 0x1621b1cccd1312 0xc0458444b38292 0x1a447a98afb2182) (w 0x1b3c40c87cd04fa 0x9e417780670ce6 0x12cc0a4827f0666 0x9fc1a386d506c6)) (q (w 0xeac14186a50c5e 0xccc17780671032 0x52405f805b0ce6 0x9fe1ab830a80cf) (w 0xf8e13f83e31171 0x1074469868d18b1 0x428413f92f28973 0x1a9431780bf00b6))))) (q (q (q (q (w 0x1f3446344d98ce6 0x180420645058ce6 0x107429f850513da 0x81c19984d91ec6) (w 0xe0c03381490ce6 0x317c26684dc881b 0x18bc57d838306c6 0xb1c16c805b0d46)) (q (w 0x48738583017e 0x16ec03388c7090a 0x1d4413c874d0a0e 0x524339840d0506) (w 0x9821b1c3330152 0x1a8c317836307c6 0x19c46380bf00b6 0x1d3428385bb090a))) (q (q (w 0xa0c3a880a904f2 0xd8e0a48673081a 0x255c1418ca704fd 0x16c33983190ea2) (w 0xa4465343198292 0xa464ab895104fe 0x18bc04d827f13c1 0x16ec2428c730d46)) (q (w 0xa441e9903f0a0e 0x2a402d82790ce6 0xa461b183190292 0x24fc1e98c731221) (w 0xd8c0a480bf0522 0xa0c25c894e8523 0x231c18cd15d07a6 0x19c33983630522)))) (q (q (q (w 0xfd424e8a708523 0x252418c83b30d4e 0xa0c1e98673127e 0xe2c8e882608633) (w 0x1fec850876b13fe 0x160c18c85d91002 0xba424e805b017e 0x1a9431784fb0996)) (q (w 0x12142dd800121ce 0x36ec14180a90d4e 0x1b5413c86730bca 0xccc0a480670522) (w 0xd445094261a146 0x14143e089ed18c2 0x81c4cf88ad0e76 0x19cc2f285830632))) (q (q (w 0x32221b1cdbb07a6 0x26943e6873b093a 0x45741b184b91162 0x160c141831904c2) (w 0xa4436a85e51b76 0x16c13c86730666 0x19c0a480bf0152 0x81c2e98a8684c3)) (q (w 0x81c5f1826105de 0x19c13086730cda 0x1d4414191048523 0x19b40a482070522) (w 0x81e03382610ce6 0xb1c05f809b16c5 0x141c2dd84850d4e 0x1d4413c84b30e9a)))))) (q (q (q (q (q (w 0xeac46380a90292 0x2fe0338673040e 0x2cdc04d8a0113c1 0x2fc2c1800121ce) (w 0x16ec24286a7058e 0x231c36a85070966 0x81c1d587510e9a 0x16c054814900ce)) (q (w 0xcda02dc67304f2 0x34b200ec339003a 0x3dac46740a987b2 0x1ae20a4c0cb017f) (w 0xafc0cd814907be 0xf7c2a288be840f 0x98610388d90d0a 0x26dc1ef85451665))) (q (q (w 0x5cc2d98207057e 0x228c26988b88523 0x67c44343199156 0x14d418c819d10fa) (w 0x66c25b87811bfe 0x387c319806d0af6 0xd487380cb001a 0x160c543817303d2)) (q (w 0xc660b980cb0b3a 0x1fb418c8f411289 0x15ec06585ab0b5e 0xa42065c1730336) (w 0x81c8bf80cb0352 0xafc1ef854515f6 0x32e0b980cb0b66 0xa461f382d115c1)))) (q (q (q (w 0x26c59b81bf10d1 0x81c6eb8d2d05a2 0x16cc84c83df0336 0x379c1a88c46840f) (w 0x26a41a08a8505d6 0xc6601a88d912a6 0x263c6f38a3310c1 0x25221b1c7e714da)) (q (w 0xdcc632438ba532 0x1ec41b185391f12 0x91c1a8838b20ca 0x2acc6e78409080e) (w 0x66c18c868515f6 0x387c077803507be 0x426410390e7001a 0x81e06585b30b52))) (q (q (w 0x26dc1c5c07b15f5 0x25ec7cc86830d22 0x26c44af84250bd6 0x16d42db820702a2) (w 0x81e10392f30b66 0x20f45f38cc111d1 0x257c55483b38b9a 0x16cc0cd82bf2132)) (q (w 0x486457d43e3840e 0x373c5f38cc11a5a 0xf9e43c85cd07be 0x65c206c71511f1) (w 0x12162e6819b1086 0x12145da8d170819 0x17342db85b31102 0x16a42da887909ca))))) (q (q (q (q (w 0x10360cd820707ce 0x26c444681bf10c9 0x1240b380e0890b 0x1214206812d1d62) (w 0x173443c8a8507ce 0xf7c10385b30336 0x3862d980cb04c2 0x7da0b3cfef15f1)) (q (w 0x66c0b3883d0b9a 0x7044bd81c10b9a 0xafc84c83e30bd6 0x3862d9820701c2) (w 0x257a0b3c1c10859 0x59e84c81671fd2 0x28fc0428e6d25bd 0x1a4444f41f79832))) (q (q (w 0x652103c085114e 0x98696f80a10096 0x21410381b315c1 0x3d04036819b04c2) (w 0x7a419a8a9f08b2 0xcd454381b702ce 0x59c2d585af25e6 0x2eec0fb420781c2)) (q (w 0x2a1c54f8f4108b2 0x81c00680e10336 0x67a0fbc5af0b56 0x47c0778e070222) (w 0x1d5c3a08dce8223 0x1b400682ef11f6 0x67e0fb82070336 0x218445581b1110d)))) (q (q (q (w 0xd4088885883ef 0x6c40068e1f21ce 0x1d603a82ee8223 0x6c44328a870222) (w 0x16bc03682070b06 0x446070859d03ee 0x16742d7806d00e9 0x44446880e1115e)) (q (w 0x1d1c320871880eb 0xd441ad84071172 0x14d436a8dd884c3 0x41146f386b51172) (w 0x1ec43d687e7103e 0xbac177826120ca 0x439c01a80ef1146 0x66c08888d100ea))) (q (q (w 0x7dc103800d1c3e 0x4264070859d033e 0x245a03ac0cb1612 0x2a46e792590d0a) (w 0x4972054c19b07b2 0x2a491c80391afe 0x10640da88af0336 0x1d405f923b0836)) (q (w 0xe610380cb01c2 0x495c0428691122d 0x17340cd80ff032e 0x27c1268e628223) (w 0x12c054923905b6 0x444402807d032a 0x48ec0cd85cd1982 0xd44731404b836a)))))))) (q (q (q (q (q (q (q (w 0x1ecc91c906505b6 0x228c6f387e90152 0x439c01a928301de 0xe455c88ab0096) (w 0x3470f81b5115e 0x38403a80bf2476 0x1d485182070196 0x6e46644039a132)) (q (w 0x38403a80390097 0x1d62e68cc08073 0x25e4476896f008d 0x458c0ba86830153) (w 0x49fc3418f8a817f 0x42dc065d0e7017e 0x1734006861501c3 0x172c0e38b390336))) (q (q (w 0x1a4405441118b8e 0x44455e867a8153 0xf64911411186e6 0xdcc088819f8de6) (w 0x4462e385cd0eaa 0x1c641a3864324a9 0x1b248d14207a2ee 0x100c1ff83750e9a)) (q (w 0x320a103c5d5040e 0x35d2126c523085e 0x1d4436482ad085e 0xffc3888375049a) (w 0x936103800d0806 0x1d14202900105c9 0xf749008ba484c3 0x9863aa82610ea2)))) (q (q (q (w 0x29942fd88231ced 0x14d470f8d8100e2 0x348738e0d0c86 0x32c59b40719e62) (w 0x160c3c984052002 0x1b54126807104c2 0x185408885d5040e 0x72c0cd800d0eaa)) (q (w 0x171c2e5919d0312 0x1c62e68035038e 0x81e67390010845 0x2cc451482b70dbd) (w 0x142c7a980d1040e 0x72c3aa84e909fa 0x46740c381830312 0x171c03881c70b96))) (q (q (w 0x342e68035060e 0x339c10c8b6a81a3 0x46743aa8a291832 0x86452b8b6a840f) (w 0x1d546739001055a 0x62406882071662 0x171c0e385cb233a 0x3a6c3d5868681a3)) (q (w 0x428484a90a308b6 0x2b7c2cd8351041a 0x3b4c4bd42078336 0x53434188a712f2) (w 0x81c70f424d82ea 0x66c00690e7049a 0xd40e385cb0312 0x30642e685c71f12))))) (q (q (q (q (w 0x1c603880d107b2 0x216443e86d70bb9 0x256445189431292 0x45240a140d192ae) (w 0xe22103c7e714da 0x1ec43dd8e9b1942 0x439c06882eb040e 0x24bc71f88a081a3)) (q (w 0x2494130d1cd182e 0xab4106825301a2 0x5cc12682d10b36 0x3487385c70b96) (w 0x72c0e3819b0b9a 0x125c02640d18312 0x24ec450887b1012 0x473460b8929125e))) (q (q (w 0x2ce42e690e702e6 0x2fa026c5cb0b8e 0xade59c800d1596 0x20744448bcf1375) (w 0x81c41b82b7137a 0x172c30a80d1009a 0x173400690e70b8e 0x1c40e581c70336)) (q (w 0xa047b1808e81a3 0x264c8008b6b055a 0x173406881111f62 0x34603881890b8e) (w 0xab43648f6301c1 0x35ec70681112002 0x185406885351f12 0x6240cd85cd001a)))) (q (q (q (w 0x171c0e380711672 0x2ce407040d18b96 0x81e18989f881c3 0x172c2e6800d01c1) (w 0x11447d342818b8e 0x247410382d70d4a 0x264c140872f0c76 0x171c2e686150222)) (q (w 0x23ec0e581c70336 0x446006807101a2 0x262c42e80331311 0x1a144bc897b1106) (w 0x44402680338d22 0x72c03880d115f6 0x172c30a819b038e 0x173400690e70b8e))) (q (q (w 0xb4412b90fe80e3 0x2fc7ea40d1801a 0xcc57d80d102ea 0x439c30a8f89009a) (w 0x2ce403885cd001a 0x2a2019c5cb0b8e 0x2ce48ba90e70136 0x105457d8b3515f6)) (q (w 0x1c42e686150066 0x171c02585cb0b8e 0x12e36b87a68067 0x2be2026c5c72145) (w 0x495c341925901a2 0xb849438afa8153 0x496a05fcbdb059e 0x2fc91c82d522ba)))))) (q (q (q (q (q (w 0x13492b80a91326 0x2622026c03300e2 0xd4434880a98852 0x3447318f8915f6) (w 0x32c69682e10cea 0x1c42e6800d0c2a 0xcc2e585c71672 0xce2e390a3009a)) (q (w 0x41c402590df13c1 0x132434489351122 0x439c2e58603001a 0x12c850404d8b9a) (w 0x24a483c84c921be 0x172c02689791106 0x11ac2e6800d21ce 0x264c93782b48097))) (q (q (w 0x2acc2e6842f0096 0x1d82025c0710066 0x1a444bc89890122 0x13687391871c42) (w 0x437c8bd8a5d0dbd 0x12c57d804d1326 0x173400685cb0066 0x32c444403380e2)) (q (w 0x1d5454485830072 0xa446eb404b801a 0x2ad457d404d87be 0x12a068c6df017f) (w 0x5aa025c7551452 0x3e246204111a2d6 0x162c08f81b90992 0x221c43e8a0b06e6)))) (q (q (q (w 0xf6420388711112 0x13402581110dbe 0x439c2e585c70c2a 0x1734019803500e2) (w 0x41941b187b08097 0x38a412680ef0632 0x2bec16782d1029a 0x2ec7c480391562)) (q (w 0xf64203835106e6 0xd400690e717b6 0xdd48bd80d0809b 0x5ac1be40d18baa) (w 0x1348b5800d01a2 0x5cc2e585cd0b8e 0x34603880330096 0x102c1ee929f0dbd))) (q (q (w 0x5cc02680d1080e 0xcc03885c70b96 0x37a2019c04b0b9a 0x1fac55387f71a36) (w 0x125c648404b8fde 0x132402585670922 0x1362178ca28097 0xabc038c42f21c1)) (q (w 0x1ada0b5c22101a3 0x1f2442583f5070e 0x29f440087f70cba 0x13243438c41008e) (w 0x247404740478a6e 0x1a1c24e898902eb 0xee43e38a6d0bb2 0xf4c1de852f04b6))))) (q (q (q (q (w 0x81e4ad897b07a2 0x28741d2818f1605 0x1d5483c825b040e 0x1dc42e580330b8e) (w 0x12e2c4804a831f 0x29f43fb8aad00fd 0x376a03fc4c90bae 0x1fdc32e90691096)) (q (w 0x31042eb8a7d022e 0xf3c3a785831306 0x9362178628840f 0x17f477787d908b5) (w 0x9340c782070daa 0xde434a898500ce 0x24a44c484c90a6e 0x25e44bd895b199a))) (q (q (w 0xcc2e585c70eaa 0x4252033c5cd21ce 0xcf43d687b70712 0x3ec079880a831f) (w 0x1f9c410851723c6 0x1eec3dc8463092e 0xbac264838f0cb6 0xbac63340f38d12)) (q (w 0x3ee29a8e1f1bce 0x23bc0f187bf01e5 0x3c3403f40f391ce 0x1864a1894900c2) (w 0x1fe04482230561 0x37e06f8e3f216d 0x78e2ab83c50849 0x42dc941858b0195)))) (q (q (q (w 0x32e87384c901be 0x5340658785238d 0x3d4c62b85e08197 0x3e2431d8c1b13b6) (w 0x38e430140dfa1ce 0xa467c5897a8503 0x5aa15acf2910c5 0xb5660c82b78b9a)) (q (w 0x34410c81630f95 0xb6e01982d50b9a 0x49fa172c7ab0bb5 0x37e06f82910d06) (w 0x1a242648cf51269 0x12942ed87f7155a 0x8740778360860f 0x1fdc13b90e7125a))) (q (q (w 0x176c18387fb13fe 0x279a10ed0e7094a 0x21bc3f283078b06 0x216c264804b01de) (w 0x874430886d10ae 0x9dc87387552306 0x11c1838378843b 0x26244a184c901de)) (q (w 0x256c441892900ce 0x8744bc88ed12de 0x185406f82db04ee 0x171c49585cb0eaa) (w 0xcc16a85cd21ce 0x19e3418340808f 0x11e2e380472145 0xd546f387e11679))))))) (q (q (q (q (q (q (w 0x220c494885d06ce 0x37c348897912b6 0x439c0238afb166a 0x24ac2e585cd05aa) (w 0x3cc2023c5c70066 0xa0206fc49d1836 0x428c84c821d81de 0x24ac2e590e71c3e)) (q (w 0x11c2ad80df0066 0x78a140c5c70b9a 0x78e5978c1b1ea6 0x3cbc0f182b71661) (w 0x1734023855b0502 0xca439740478b8e 0xb3416391b5190a 0x3e24148806703c7))) (q (q (w 0x173479785c70a6a 0x19e5588afb008e 0x3a1a140c5cd218d 0x1bac15bc7c91afa) (w 0x176c71c880101ca 0x26dc4d4889312ce 0x39415b892885ab 0x176c71c821d1002)) (q (w 0x25e44bd895b1106 0x3cc414082d50d06 0x171c019892b0b96 0x2ac457d80470566) (w 0x1bbc0c5421d80ce 0x26241b28379040e 0x1d5411088f70692 0x25ec2e589790b9a)))) (q (q (q (w 0x220c019895b0b8e 0xd546788cf4840f 0x41e426482071252 0x25e44bd895b1106) (w 0x171c019892b0b96 0xb1c16680670566 0x11c5588afb043a 0x124c6f48860840f)) (q (w 0x2ab453685db094a 0xa061fc87c10f8e 0x1bcc1aa804b1131 0x43a470f836d0e5e) (w 0x12e140835104ee 0x216c5e284a51c71 0x428c025895d10fe 0x3ab2025c92b1e5e))) (q (q (w 0xade11085cd07f6 0xadc1a882812145 0x1734103804b130e 0x171c019892b0b96) (w 0xb1c16680670566 0x11c5588afb043a 0x32a023c5cd21ce 0xb4c047404b82ce)) (q (w 0x3ba40fe4067808e 0x45e483980e1079e 0x5cc0b3804b163e 0xab42e385cd0b96) (w 0x3cc47a40cb810a 0x45c097812b0c6e 0x172c0e281911fe2 0xab412985cd21ce))))) (q (q (q (q (w 0x175c0a140e1810a 0x251a079c7e714da 0x116c0a1406180c2 0x3a6c3d887e701e6) (w 0x439c7c4827700c2 0x1ec4fc40f382ce 0x3cc13080608287 0x439c2e581731f12)) (q (w 0x59c04282af041a 0x19c16080e10b8e 0x185401985cd008e 0xfd4113896c80c3) (w 0x3ba483483ab1672 0x3ce13b816705f2 0x238c47a80ef2011 0x6ec3e480f3100a))) (q (q (w 0x60c641862f112e 0x45e48398f23085e 0x9dc0309099163e 0x1ec01d81431f12) (w 0x83407081670196 0x19c16082ad055e 0xcc2e585c70c2a 0x2142e690e71e5e)) (q (w 0x1aa030c0470596 0x268c22a8f230486 0x1f72035c2c1055e 0x12c71b82a1085e) (w 0x5cc03582c505a6 0x171c2e587550c2a 0xb2c0428f2f0066 0x39b40c68187008e)))) (q (q (q (w 0x992019c5cd00c2 0x43c4d1907313b2 0xcc03382c1055a 0xb2c03081871cda) (w 0x11c2e68f2f010a 0x315c3e540339832 0x18616c84de8097 0xdc41b590671749)) (q (w 0xc0c540679e5e 0x20d455780671fea 0x21401982210b9a 0x10bc960406b808e) (w 0x2141658e5900d6 0x306401980470442 0x11e39187570067 0x4ec73482a70d89))) (q (q (w 0x23c16686de80d7 0x32e1ab83f480f7 0x2b72070c67f0681 0x107c27340f39cda) (w 0xcc56781988287 0x43c0a28aca8307 0x60c0478257039e 0x11c25382af0446)) (q (w 0x43e006803301e6 0x3b4469d80cf073d 0x10240c0842f0f4a 0x33e1688fd30112) (w 0x3f4c067926f2025 0x11c087808f05a2 0x43e044818a819f 0x7b20c0c6d716b5)))))) (q (q (q (q (q (w 0x224567839f05f2 0x23a0c3c2a7010e 0x62e192832d21d2 0x217a06ec0dd08d5) (w 0x159c0f0870908c2 0x20fc42287eb13fe 0x132431780dd0f7a 0x11ac30191e50dae)) (q (w 0x42841d592f3011e 0xc84766818b031b 0x3cbc81581871b7a 0x88415382a521ce) (w 0x33c023810f0432 0x386c5a0818c821f 0x88c0c18397072a 0xcc1578fad055a))) (q (q (w 0x1fc7444187879a 0x62e09d813f072a 0x1ca40a381451481 0x21043de80dd0c06) (w 0x428423583f70f86 0xc840c382b325e6 0x66c0cc83ab079a 0xcc873818b032a)) (q (w 0x2dac306888c828f 0x61e77088152006 0x63610c807b055d 0x51c1f68e5d030e) (w 0xeac0c581950336 0x63436f41478066 0x13243fa8602830f 0x62e35986b105d2)))) (q (q (q (w 0x78438584470475 0x212c3e4882f07e6 0x19a432a818b104a 0x1b5c047869325e6) (w 0x333447690a108d6 0xbf41f9418d8d12 0x2d34424862f0f92 0x33340c681e18e66)) (q (w 0x1b5c979808f0d12 0x42820c6d0a108d6 0x786235808f03c2 0x81e8508bcf1121) (w 0x9d4105845f0cdd 0x1f2442583f30316 0x11ec1038839105e 0x428436b808f0d26))) (q (q (w 0x9d429d823a8317 0x27fc1f9870b0e12 0x1ef442488450f92 0x23fc5b181e10316) (w 0x1a4c36b818d126a 0x4284047846b25e6 0x439c0c3830f0c2a 0xcec49d4187828e)) (q (w 0x62e4ff8a770e12 0x2a5c1e08e5d1141 0x428423592f32146 0x12740c587fb0106) (w 0x320c31786530d4e 0xf436a84e70836 0xdec1cf83310542 0x1ac17c8145017a))))) (q (q (q (q (w 0x3940ca819b03da 0x439c0c18277159e 0x8341008033085e 0x1ae01980f30446) (w 0x27fc28b8ba30e11 0xfe43e087c5155a 0x180c39488f08107 0x5fc04184c30992)) (q (w 0x7d2041c42f0336 0x20a05ecb110d12 0x6640ca827701ca 0x4bcc36b80bd025e) (w 0x97c15990a108d6 0x439c03582b1055e 0x18a436f406b8066 0x61c0358083811e))) (q (q (w 0x33c0878147085e 0x2d54189406b808e 0x10bc04780cf9a12 0x1f4a023c04700d6) (w 0x2bec0198047085e 0x12b45d9896c808f 0x3ce1688c1a80d7 0x2ac48508303011d)) (q (w 0x51650780ca821f 0x24fa0a3c96313d5 0x230a035c06b095a 0x8345ce417f9526) (w 0x61e0ec81d28307 0x1c2438686d7028d 0x62e0ec8424828f 0x2ae20c6c1d9150d)))) (q (q (q (w 0x7645dd41d383b2 0x81e0ec8bc083c3 0x1a005c1d90015 0x7642a5400783b2) (w 0x8760ec86dc8417 0x27b2113c1d91ab9 0x7642d1423b83b2 0x9860ec8d208487)) (q (w 0x3d02132c1d91201 0x764783428183b2 0xade0ec8ed0854b 0x40ea160c1d92051) (w 0x76480942c583b2 0xb560ec90728597 0x248216cc1d91c75 0x76491b42db83b2))) (q (q (w 0xc0e0ec830485fb 0x2f22182c1d90a11 0x764810430783b2 0xc660ec8e328627) (w 0x316a190c1d91afd 0x764521432d83b2 0xd1e0ec869a866b 0x10421b0c1d9153d)) (q (w 0x7644a0436383b2 0x13e0ec804e86cf 0x36f21b6c1d9184d 0x7644a2438783b2) (w 0xef60ec91f6872b 0x40aa1e9c1d914dd 0x76478e43dd83b2 0xf9e0ec850287c7))))))))) (q (q (q (q (q (q (q (q (w 0x19821f6c1d90c99 0x7642a943f383b2 0xfee0ec86fa87ef 0x10021ffc1d90e5d) (w 0x764270440183b2 0x10360ec84668807 0x12f2108c1d90421 0x764486441183b2)) (q (w 0x10660ec910e882b 0x47216ec1d905b9 0x76423e411d83b2 0x10960ec89388847) (w 0xd0a011c1d90045 0x7644ce434383b2 0x10b60ec85408853 0x5a2186c1d90619))) (q (q (w 0x7641f4416983b2 0x111e0ec8bb087d3 0x22f20ecc1d903c5 0x3d7415b41e381de) (w 0x2974228cbdb0816 0xf2c12b4455838e 0x132a12bc2d10812 0x458415743cb8daa)) (q (w 0x14943e082cd13de 0x96c1d583cd0196 0xba410683a90746 0x45222ccc99214e) (w 0x10e623a81130872 0x8141b582c505bd 0x117e344896e858b 0x2df2230cab308a1)))) (q (q (q (w 0xdfc4b944638c5e 0x117e22f897486ff 0x912233c2d30879 0x143402c447b955a) (w 0x11f6219875680b3 0x1e441fc8a4f02f5 0x1bc58a44858f92 0xf3486b44918566)) (q (w 0x12b62178572894f 0x23a20e1c1c30609 0x12ce42a863117ce 0x12e632183711501) (w 0x1a0c3c5c5030d 0x2d42e740078436 0x12f64fd81788437 0x662264c4d10315))) (q (q (w 0x69446240818102 0x666380887f10b6 0x31d2266c0b50221 0x134e22f85870b0a) (w 0x2400288550119 0x782046c0fd0256 0x6cc48140fd9812 0x229c6b388c889b3)) (q (w 0x262c494888312f2 0x1aec253826489bb 0x129e1d183a51dfe 0x2f6c20582112235) (w 0x1386168800d039e 0x1a272c969069d 0xcc3e94007858a 0xf341e88334858b))))) (q (q (q (q (w 0x139e05a87551196 0xf04459812f0aa1 0x45c61f8a1b0cae 0x1fe42c480b50eaa) (w 0x1fdc3f588010f22 0x29cc1b7899889d3 0xeac1d886d5212a 0x1fdc3f587370e62)) (q (w 0x30621b7c7f91082 0xeac1fa835120aa 0x1f2417f84e914e6 0x261c0a8836f1002) (w 0xa4c57d44e98b12 0x8dc13a84410622 0x361c6c483510566 0x182427490950762))) (q (q (w 0x5442c4833306de 0x20043b587c9130e 0x133421680e0846f 0x14d47c98f89093a) (w 0x54411b85d70bb2 0x16242e880b5130e 0x306c7a985e0816b 0x8de69b915a81c3)) (q (w 0x1cc36591fb2149 0x30ec11b8b090527 0x21d42e490e70ac6 0x21ca188c5cb0b86) (w 0xdbe46791c7249a 0x13a68738e352145 0xaec15e80d702ad 0xebc74683ad012a)))) (q (q (q (w 0x27bc3e0878b0f06 0x1294851409588be 0x460c4f787f709d2 0x170c2e488750622) (w 0x17544ad40d78b96 0x12a4255898b012a 0x3aec71a91671d7a 0x220c4be88ed1286)) (q (w 0x439c06b897b1f16 0x170c2e588750b92 0x35e18889ef0fee 0x22b47e18e3510e1) (w 0xc444f787f701ae 0x172c43a85c921ce 0xd9463040d78b86 0xf2c5e6415792be))) (q (q (w 0x24141ad82e905d6 0x130c0ab800d125e 0x27bc62786db0f82 0x122c4dd80730232) (w 0x38d44bd8949115a 0x3ac06b8f890eaa 0x172c2e1887506de 0x1ce2e490e70ac6)) (q (w 0x4640abc4931555 0x3ac4bd8949115a 0x8430c42bba1ce 0x24a40f1835b0376) (w 0x256c53b8799001a 0x1e343c88aab1322 0x30ec4c48593012a 0x25f447689431d76)))))) (q (q (q (q (q (w 0x48cc7e184a90956 0x3ac03982bb094a 0x21d4873856306de 0x170c06b8f890b96) (w 0x2c22010c45f0b92 0x165c8a740738b96 0x8dc1498072812b 0x158c40087911876)) (q (w 0x170c2e5887521ce 0x3c6444140738b92 0x3e2403980211112 0x172c43a85c901ae) (w 0x55c87340218b86 0x213c08c80eb185e 0xad4426885910a2 0x21d4010886310ba))) (q (q (w 0x172487385c30b96 0x2a9c249851e8043 0x245456040738f1a 0xb3c4b340d78bb6) (w 0x8de55b8afa82af 0x6bc4cb834d1125 0x69c5c541af936e 0x294a149c35501d2)) (q (w 0x24dc06b8073092a 0xd040d48967001a 0x23644c28893035e 0x240a039c9b7132e) (w 0x88455240d784ba 0x9761aa84d8835f 0xad606589f11b89 0x1b41ca85af0be9)))) (q (q (q (w 0xaf622f87628577 0x1f42188c45f082d 0x117c4c8434188be 0xeb622f875886df) (w 0x205a1e5c45f1b91 0x117c869441788be 0x5e22f80168917 0x4a21acc45f06b1)) (q (w 0x117c05b412988be 0x129622f84f4816f 0x3b7a18dc45f0635 0x117c4dc44a988be) (w 0x136622f89e88957 0x397a21cc45f0871 0x34733445f801a 0x13d62e3883a89d3))) (q (q (w 0x4bba281c5c702b5 0x12b477a45058b8e 0xdb6036836c8a13 0x14621c8c50d0721) (w 0xc455f450b8a1a 0x12ce00684b28a2f 0x2882115c1a30455 0x171c20645218e46)) (q (w 0x4762e2811c881b 0xd32291c2051409 0x3434b434d8352 0x20e04182ee8a4b) (w 0x3b9a1f3c72107cd 0x4aaa293cf971f7a 0x10844f045398476 0x278c49a896512a2))))) (q (q (q (q (w 0x13fe27f8b6e8a83 0xdba2a2c35b0871 0x1b64176854b875a 0x31ec72842ed8672) (w 0x154638f866b06d6 0x33fa2a9c22111ed 0x764070455786ae 0xb4c17340e18c76)) (q (w 0x13947ee455b8442 0x7fc00680270052 0xac300862b02c6 0x18b417744e58052) (w 0x1396014802b09ca 0x93c31586a91469 0xc7c2728335048e 0x9c7ee834f0e4a))) (q (q (w 0x1d5400280290056 0x162e285c30192 0x388a013c06d08d5 0xabc12982b30332) (w 0x2bec4c38e590562 0x9ca014c225001a 0xa3c348891100f2 0x1b400681270052)) (q (w 0x2c2400285c70b86 0x425404785c7004e 0xa62e18c5e804f 0x9c0148b6715f5) (w 0x9e0028003044a 0x388c9674029a0f6 0x94c1598199162e 0x87c15882af1cb2)))) (q (q (q (w 0x3b14093802915f6 0x1b42e185c7001a 0x2c14013808f000a 0x9c84180270b8e) (w 0x262448e8006800b 0x23c464888305f6 0x171c03691530d22 0x44844c380050192)) (q (w 0x1e2e18c5f0b8a 0x894017842f0c59 0xbcc1fb808e804f 0x2bec0688027069e) (w 0x89400285c5000e 0x27bc0bb8b08800f 0x17e40cd83f90f82 0x45c26583d30a36))) (q (q (w 0xacc89b8d990692 0x171c3aa8f4305fa 0x3dc17f89870192 0x22dc1a885e901ca) (w 0x142e285c3044a 0x306400680070a06 0x9bc39b400585de 0x542554007876a)) (q (w 0x1f9c08a80af0a2a 0x32643d8877b0ed2 0x44094402781d2 0xa60218115015e) (w 0x111400885870949 0x45408985d70bb6 0x10c3d8877b14da 0x6a47008339189a))))))) (q (q (q (q (q (q (w 0x49421c402b81d2 0x294c2eb85db0022 0x1da4536811502ee 0x4607481a90ef6) (w 0x4942c386af1881 0x1e8c1d6831105e2 0x13dc06c87730eea 0x44c22480130162)) (q (w 0x10e18a81a9022a 0x161c22182ed016d 0x175c2ed81250032 0x27bc400817714a6) (w 0xc5402187770efa 0x1ec45ae870d0676 0x3a40158011106e 0xda008c5470352))) (q (q (w 0x223a00cc445012e 0x2622015c867037e 0x93c1be40379702 0xb442058bdb0d52) (w 0x25e2e185f48087 0xb4452e8bdb1c91 0x1a0c015886b0432 0x24ac0dc885d0d1a)) (q (w 0xae0df85d10336 0x4bca057cbdb25e5 0x350c4ea40b18382 0x53a05bc2410432) (w 0x2c405b82b714ba 0xac0e0819b015e 0x55a057c6830d1a 0x2bc45940b185a6)))) (q (q (q (w 0x6d434486830162 0x4992057c02b0382 0x28d404f819102be 0x2141118025005a) (w 0xd1c1be4025859e 0x268c2058bdb0482 0x21400682cf004a 0xac057925712b6)) (q (w 0x2c2012c1c10336 0x21415782cf158a 0xac0df885c8057 0xac15c81c1004a) (w 0x2c240e081bf004a 0xdd41ff40258352 0xac3d2837c8057 0x49946a18bdb07be))) (q (q (w 0x261400682e114ba 0x260457d86850d22 0x495c57d868f0d22 0x9457d86910336) (w 0x217401281c11222 0x6fc0128afb0d22 0x23bc3418802804b 0xb601290988057)) (q (w 0x27e1ed83d71c91 0x1c2a057d0fb071d 0x347438640b79422 0x2ab43d9882f03c6) (w 0xb8c21385150fd2 0x3461ad80ef085e 0x3de8328bcb2129 0x20bc38586d708d5))))) (q (q (q (q (w 0x2b941ad80f7152a 0x9404a81dc81ef 0x425485184551246 0x13843ab82d10dae) (w 0x2c24047846b0062 0xd6c07b80e90e06 0x25606890e715ca 0x3212068c5cd1611)) (q (w 0x46d207bc3c50416 0x23c094c3c50416 0x19cc1ee414f85de 0x10bc2358e75238a) (w 0x17643fc88410e62 0x127433286d50652 0xbbc60d8f6301ee 0x17142e6821b029e))) (q (q (w 0x3a4626414f8b92 0x53e0a7808e82af 0x57e2178e5b05dd 0xca407b41918c92) (w 0x64436f82ef0252 0x17342e4821b011e 0x355c29741298b8a 0x4a4047845b0602)) (q (w 0x1d540a78ab115f6 0x4a606885c50b92 0x1d5413d82830749 0x14742178624829f) (w 0x17342e4821b03b2 0x2bec177863b0b8a 0x428c094808f1562 0xd6c0ab41298b8a)))) (q (q (q (w 0x6462e290a282af 0xe3a0dac26d1d0d 0x85c1758a4516fe 0x1ed40bc806f0732) (w 0x6d20dcc9ef152a 0x29a0dfc221068a 0x6e43e083f90dd2 0x4bcc14a8127037e)) (q (w 0x1b7c217860305de 0xb1c16682d105a6 0x17142e685c90436 0x6fe159812901a2) (w 0x77617581571105 0xfe210bc9891252 0x256c66681b90f82 0x6fe0df808e8373))) (q (q (w 0x30620abc2eb02ad 0x127468241bf837e 0xaba10fcc311472 0x261410f806f1e8a) (w 0x220c91783650d2a 0x4904006895b1312 0x4a40c881bf1832 0x3d6a10fc50f01a2)) (q (w 0x87c17783010442 0x6fc60c83830eaa 0x92c2e485c501a2 0xb920dfc5c901a2) (w 0xd6c7008339092a 0x26b40b088872486 0xcfc49682eb125a 0x32a0b0c383024e)))))) (q (q (q (q (q (w 0xe3a10fcb9514b2 0x1ec43dd8a45213a 0x92e0ab8890844b 0x4a40df81610d12) (w 0x17142e6821b01a2 0x24d485081910b92 0x9b609481bf0d12 0x83412983c71d35)) (q (w 0x5e403782af055a 0x33344ad82250ed2 0x89649482eb1312 0x9be26385430a95) (w 0x175c2ec8471008a 0xd44106833684f7 0xeac12984050556 0x1ec43dd8b95071e))) (q (q (w 0x9b410b428385d6 0x172410d81bf02c2 0x4a406885c50b9a 0x16e41d141618322) (w 0x15a20dfd1d7114e 0x6fc2c5856b04f6 0xa5436f81ef05f2 0xbbc10c825b04be)) (q (w 0x3c415782ad085e 0x5e40bb806f01ea 0x1d543b487f114da 0x17142e685c90436) (w 0x25f4920819101a2 0x250c094898911da 0x220a0bbc50f02c2 0x143c92080d10b7a)))) (q (q (q (w 0x11c4232826e82f3 0x15ac2b485d70bb2 0x1e2c4f78aed0fee 0x17342e4821b02f2) (w 0x2624476897d0b8a 0x143c920858b0252 0x3002055c0ab0322 0x1aec05580f5245e)) (q (w 0x49040c8812901a2 0x2ae28781611286 0xeac16580cb25e5 0x5e40558ed682f3) (w 0x26243aa82951306 0x1f1c0b089430252 0x172410d842f02ee 0x57a055c5c50b9a))) (q (q (w 0x256a0afc08f0c7e 0x96c6da8ccd0772 0x2ae05582ee82f3 0x6fa0afc15f05dd) (w 0xbbc14a86bb05f2 0x2ac8eb8ed7085e 0x5dc3e381790dbe 0x250c0af81290eaa)) (q (w 0x17142e6821b02c2 0x1aea055c3330b92 0xe8c14a86df05f2 0x10bc1778ed91dae) (w 0x45c08d88a7070e 0x57c28792410eaa 0x17242e285cd0436 0x97c160810082ef))))) (q (q (q (q (w 0xbbc545822104b6 0x57c0bb80ab1252 0x17142e685c90436 0x30640b0894301a2) (w 0x398411588b28157 0x5de34483cd079e 0x45c483845b02c9 0x3b5c35d82f90746)) (q (w 0xc0414a86df02ee 0x3443aa842f0c06 0x1a4457d815f0322 0x17142e6821b0156) (w 0x58484a82ef0b92 0x5dc14a84a68157 0x38dc151842f0902 0x86c3aa82cd0dbe))) (q (q (w 0x2bec11585c50b9a 0x59408b814f0d22 0x3440c88161212a 0xbbc04780ab0b92) (w 0x2b541508100829f 0x29ec4c583cf0742 0x1b7c1608eb7037e 0x86c3aa82c7059a)) (q (w 0x425415985c50b9a 0x26242e481610156 0x3064006895b0252 0x420afc08f029e) (w 0x48bc01b80e91802 0x26240af89291106 0x3440a7897d11da 0x180c0b081910252)))) (q (q (q (w 0x34ac10440e98b92 0x10bc177817723ce 0x86c16382cd0dbe 0x3a42c185c50b9a) (w 0x6440b090950c06 0x1d542e480d10156 0x23c3488afb0d12 0xbbc14a81be81a3)) (q (w 0x23c1668239085e 0x25341438ab115f6 0x34429788a707aa 0x3a42c186030b16) (w 0x6440b080ab212a 0x17342e4821b0eaa 0xdc405640ab8b8a 0x2bea056c4b923f2))) (q (q (w 0x16243de40d19602 0x6440d4909881d3 0x9443941298156 0x173405581910252) (w 0xca418f84ca8157 0x20f405582288253 0x57e01690a2829f 0x2ac1b0830301f9)) (q (w 0x5de34888ee82c3 0x5e642c81b11145 0x2ac2a48313197d 0x21ac0d888b48323) (w 0x21bc0d888ba837f 0x22e40d8886c842f 0x7f40fc89608453 0x340b4851711de)))))))) (q (q (q (q (q (w 0x2acc0558ac9107a 0xaa428b802a8457 0x14142fb85ad0b3e 0x2ac41e8ac90456) (w 0x1bf42b084c08457 0x1b840d88e9e8473 0x8e434582d1037e 0xc411583430072)) (q (w 0x17dc84c8ab115f6 0x57c282819b0156 0x7dc08486e08073 0x85c22381bf0002) (w 0x5e415d85f50086 0x8ac2a782290062 0xe484c800d1c3e 0x66c0af8ab115f6))) (q (q (w 0x12bc04741098156 0x57c01c81e10212 0x2d2413e82ac8073 0xb3c042818702c2) (w 0xc401c84731b9e 0x66c0af8ab115f6 0x14ac31082aa8073 0x13c28384fb0e2e)) (q (w 0x153c01184150f02 0x1a2c0ff827d0512 0xc9416780ab07d6 0x8e0c384731b9e) (w 0x93c77386e104cd 0x2c24861819d23b6 0xb3c01c90990046 0x11cc0cd8dcf064a)))) (q (q (q (w 0x6342f94023830e 0xaec25884b703c2 0x8e0cd80ab0046 0x9041e48ab31eb5) (w 0x13e04f82c90816 0x13c20482d107f9 0x42640cd81a510ba 0x13e01c80230af6)) (q (w 0x27e20482d11581 0x2ac56084250439 0x13c04f8f9b0592 0xe40cd80230af6) (w 0x2cd2011c02d2146 0x27e57d804f805a 0x17ca084c1870046 0x2cca07ec0ab01fa))) (q (q (w 0x94494641618046 0x99c17084bb072a 0x4240a480fd02c2 0x41ea07ec0390336) (w 0x6b42bd83ef023a 0xe40118afb01fa 0x42410e917a8213 0x8c57d80fd035a)) (q (w 0x1aca011c19b0072 0x62a01cc20f0f2e 0x6f48b840fd8862 0x22484c8afb1626) (w 0x66c0558075032e 0x662082c1050046 0x8c084c1e9030e 0x41401182bf020a))))) (q (q (q (q (w 0x66c05585f4820b 0x8c08482be8293 0xac412383bc8213 0x4d42bc4161855e) (w 0x64a09ac0ab09b6 0x5a42f941798156 0x6dc563419d8b3e 0x17dc2cc84110502)) (q (w 0x66c05585f317d2 0x6dc47441bf8046 0x784223836708d2 0x2b9c08281bf0a92) (w 0x5e40558107033a 0x42620bcc0230336 0x4f40cec8050366 0x8c0bc81410262))) (q (q (w 0x4f60cd8ae7020a 0x5043ca821d0055 0x10ac0cd8ae7020a 0x4140ce4179827a) (w 0x6da0cec19b15ce 0x6760cd819d1d26 0x42640d88e9310b5 0x8c0ce88a511d2)) (q (w 0x6760cd8ae7020a 0x167c44e830d0819 0x4f42688179033a 0x23a209ec19b0156) (w 0x41401188f902a2 0x42409e819b15ce 0x66c749892a82f3 0x42409e802302f2)))) (q (q (q (w 0x5e60118166827b 0x53e0bc819b029d 0x8c0cd81510765 0xea0a7c14f02f2) (w 0xee05080a50492 0x286011814f1255 0x17cc00087050631 0x8c28080ab03c2)) (q (w 0x8c28040a58336 0x5e60cd8394829f 0x19609680650321 0x426403292e311d1) (w 0x66c2d8883d0bf2 0x53c0bc81050046 0x3c0de909880cb 0x20f4082802311d2))) (q (w 0x8746d0400f8336 0x16c405241798156 0x4b4758804902f2 0x1940cd80ab001e) (w 0x3e050813d029e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666362994),(2,123710024900743),(3,114859537981668596111482906),(5,98967590600843),(6,1581239),(7,118208171474977),(8,164713282907300581937537245383196120678425),(11,309515236545769524621889232925),(12,1188994835135143942),(14,767611684168065468537604784168),(15,963220717485135060304172531784),(16,1004423125910388880),(17,14429986849),(18,6509830169),(19,1003653327783565184292127319654322263709417497),(20,214036185039945389884543622185169514101459907418177551),(21,131951194357894),(22,794657),(24,118210050777247),(25,127008559587443),(26,139102583791803),(27,136344676802615),(28,276895188119542529707702894009510433681369394770706466),(29,62871522038245865408266374),(30,16846266539),(31,869298093920854161),(32,4237528169261099874800303179665015762296455185),(33,74962293083605374416052384),(35,69823362131476081516896302),(37,626472924403049035414726246582),(38,1044962121505972339),(39,15032770593),(40,9187564036076602826866),(42,4462669911486872350414054800588938),(43,9224371956933029675212),(44,16980385906),(45,139104395567159),(46,72846045642423973819949147),(47,12618117929805699014681),(48,75264524642103368145543313),(51,9187518997881440100524),(53,1135012671697158205),(54,16980386015),(56,1040449172807999603),(57,1080987070233821296),(58,968361891486376071),(60,105563720106017),(61,98967926202540),(63,1040427732599824519),(64,8191070525740255682695),(65,1017931175610933420),(70,8191178623127032930451),(71,240),(72,1135043453391888462),(74,38385961615497530835629935999955951641),(75,1013430877135962272),(77,1425515),(79,15033810977),(80,123159732019233),(81,1085491218207932561),(83,96723216019022085041291296),(84,5111781285532056648456095901614112),(85,1827031),(86,9187518980838674210931),(87,17833500702891379806879758),(88,797233351043711040),(90,69823694154829168236044379),(91,299616552598978336931411582998),(92,2028471242300489109506482273075206),(93,1139533316036698293),(94,138548934615101),(95,1139516820207960110),(97,864776895597092923),(99,9335183001572271816870),(100,15101321425),(101,11806461178467179749408),(103,76171514199764864320847987),(104,1044962120432017454),(105,4685796232327512740683547532599351),(106,105560230600737),(107,284745856257174233466464870422),(110,138548934844507),(111,9187519003378393940049),(112,5111783787106089102680144208855155),(113,940939013525403961419945697309),(115,64986219916900675764797586),(116,114852565094406982325723196),(118,9187564043226246914162),(121,9187564043225106227375),(123,9187577559523090161840),(125,537320987417808517285672173590),(126,1040449725651321031),(128,64986515114354248252702858),(130,14429511713),(132,14429700129),(133,6715326494594194071686),(134,710606902247952746125117874198),(135,127007553233016),(136,1753257),(142,8523409193480435769459),(148,1126015367980163186),(154,8117553798961654112403),(161,1135043461982560371),(162,299610809352780439751368302624),(163,7626810007714493832351594782195768),(164,1013430876867526689),(165,132503030833198),(166,16107651130),(168,6510092321),(171,299616248301339463385859964953),(172,8191142586083542483083),(173,8302039241449922592882),(174,5050891975526987234980849873772622),(175,1835041),(176,833264898855452814),(177,2040041),(178,29319845736435318991872026),(179,123158188490785),(180,8302021240796919095453),(181,8523359632991196668019),(184,1085497268072366281),(186,136904701509805),(187,80273610948655),(191,837756398619541537),(192,13873000950870357991480),(193,93468018196519),(194,66497856833785376934101137),(195,123709487816849),(197,14228750536),(198,139103322218696),(199,56217264469094571884986390),(204,105563720646689),(207,626473226929615806106961379509),(208,2877984842463509209114),(213,94905288935630121780789279),(214,123155906691105),(215,8523220017003560591474),(218,1040432131384664214),(219,85771571175457),(220,2765553771719079232639334897853959841933156378),(221,1945691385445941304),(225,562081301574764766021884788850),(233,139103053766856),(236,9187564043225642967215),(238,299616249002333765229783277594),(240,123709622509772),(241,11437526309087280939033),(242,37056023646223041410304920798164672537),(244,105563720744993),(245,1013416029835837468),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,4685689757393953241241532473016346),(250,1134992873239355453),(252,92918531571846),(253,95117554827398),(254,99515601338502),(257,27808651527870649867649046),(259,136904298930380),(260,76473782548150619974631605),(261,136903762043084),(264,1121528813467689120),(265,117659959279639),(269,1008928926708514930),(270,1085491220020125856),(271,299616248522722925113529073690),(274,337592013149304149389797483547113285738522),(275,8892344075504718610592),(278,1035927981128999046),(283,1040432131183132718),(285,14832836817),(286,76170259523890683440455713),(287,75264524664630714949877934),(289,121510733349021),(290,1020135437826175645975857856537),(293,299616250035351433357518168090),(294,8892371092701416071283),(298,1884266),(299,1085473625619161248),(300,240186966904300631986192728086),(302,11806208973589176360985),(304,139103053611165),(305,75264524642109966624759990),(306,98968060395688),(308,3914940843157395123115444261830678),(313,76170370253843043344187423),(315,136352328237113),(316,1139543211574140983),(319,36574286156377732552253472),(320,123709286916241),(321,1059735010793124028277760385050),(322,4422040718791956252649551070421024),(325,5387070839943407607825),(326,864776897543249979),(328,123159664336974),(329,37783174906860529969782809),(330,1040455773166362759),(332,37782289463144991374442527),(338,1085495068646342832),(340,132506252378321),(346,299607786041985620508739362830),(347,810744701695393960),(350,1841990940500246534),(351,123158188507169),(352,842273747646120104),(353,554644893416712428833380450318),(354,69823804974937088873193587),(357,7121294495597609738408),(362,98967590625448),(364,828762948831117480),(365,1085494518890602715),(366,1139543211977138336),(367,1121499123901980838),(369,571996609764109550677863374870),(371,8892267494516890919078),(375,230),(378,828762948898177171),(379,100617462112370),(383,102816619585650),(384,9224380963029684707359),(386,6936818041063652671602),(387,123709890977992),(388,819754100241612915),(389,36574286156377732552261664),(393,1013431426757615773),(396,123709890822301),(397,29233222134314316329594321042099601097795785900042),(400,132505379938449),(405,11843647428077900193814),(406,1139544860841803964),(407,7896075761092322623542),(410,75565907470199748631527538),(415,981886983951990811),(416,1824012830304206920),(419,9187347845152077373612),(421,309520072913274905323253260317),(422,3579060206902305873945),(425,9298280541963484373200),(428,14351814606019314769930),(430,105555331112985),(431,47833990750231),(432,1139534415279677585),(433,1013428674085757073),(436,86871284777103),(438,1139543211977146528),(439,1747451636638908488),(444,41875712444584986988392238206501191712),(445,136352328261814),(447,9150454355355323703453),(450,9150449851754554531870),(451,6973711529761297465501),(453,1085494517279367214),(456,1139531664957284466),(479,1139534415279677597),(481,1013432525933666459),(482,1121528813870227632),(485,36272091640008665385730100),(494,98967590600871),(497,72844680538322124993282214),(498,1139527816330846322),(499,626471714886888568383459295347),(500,1013430323353198706),(502,76473450434699150415782092),(504,999917878961627271),(505,1085495068377948360),(507,1085466478256726191),(509,76171514199764863985188979),(511,9187564043223227007144),(512,7121294495597542572193),(513,74962293209700666021634190),(519,2028466290842674116885172300431366),(521,9261233907786281304210),(523,33853944816845430664527916),(524,9187564039927511089312),(526,1139547609687761010),(528,96718677800160054364004384),(529,1139543211977171104),(532,8892371076209278574706),(534,75264524642104469267742834),(535,1859699),(537,16846119026),(539,2398346975798534291481),(540,25577393817150391245278141298661327990851740188678),(542,8892344075503913009312),(544,1040432681274704047),(551,9335137989215363416119),(552,7121280978751346540704),(553,96768432914478),(554,72844901912760159122481309),(556,1900481564899234310134414271896605762189413056962233630751),(557,119857237205085),(559,869298643206905910),(560,7121280978751346442397),(561,576917841703399128648537866269),(563,72846082666528055305175185),(565,2064508),(566,136905640812658),(571,10552181678238582693913),(572,309514329630138465305336471574),(573,849299712404793168039778713625),(574,14899961970),(575,1008921229120831632),(578,1072108970650359255324858507286),(579,9335174030110097776754),(581,15053106169082507141192),(582,132504104607790),(584,53500243579517186164908054),(588,105562780213279),(589,139104664068210),(592,12987052816778052313120),(593,12987016787981637378080),(596,193132550029904561722414415878),(598,16846184635),(601,8191178614880561406016),(602,12482895930),(606,19647110820264355939172366),(612,986406530055766216),(613,1126034061355532402),(614,14966661234),(615,12470512453668838203410),(617,2515308503280075556285756197109812),(619,120410819158130),(620,14315123814493904920648),(622,76170370235879779440672846),(623,9187564043225508806832),(625,963886882650996851),(627,552187150878355134563725918322),(628,869298644482064438),(631,986376289995956359),(632,529893348768457662137108791310),(633,9298280541963484004523),(634,1013406134097363089),(639,76171218835662160486801564),(640,105563586428961),(641,1013432524591038578),(644,8375664084311025746090),(645,1139531664151781490),(646,16980598898),(652,9335178522162302787698),(655,12618009843414642122777),(656,9335151504415446753448),(657,8117522252871595458717),(658,1116993322700849286),(659,623994624923087333194286334091),(660,104576326557677776622018591),(668,67103463639914435134963866),(671,139104933027954),(672,792357796619728951528634794016),(674,209531928449054416897175884165599798392596960473333766),(680,75567051186365409569185906),(681,9187564043223428407471),(683,7626953570371634206016490975977494),(685,72846303964394450945695889),(686,74961702850856957110714528),(687,8597025012095827361942),(694,309512515282083774287235506198),(710,1135045109437907059),(717,72846045561347634715918478),(735,14899699826),(746,139104932995265),(751,458075596825053846703043764246),(753,6863013050369096867955),(758,1121528811319795872),(767,1621353595046060072),(769,1785946),(777,72846525428928117323718822),(782,856730677555863145197710762062),(785,8486322025807343861928),(792,8191178614880561406087),(793,3691241495),(794,10469859356),(796,13282160193960348811304),(802,9334894774494520754291),(805,9150666051479267647654),(807,1080992019110232232),(812,76171514199764864320528555),(821,9224493548622994382962),(832,37781108803955435071840278),(837,76171477090079192420450460),(842,36574175444400737622622240),(844,1008911880251736097),(847,849264650346164774728439889952),(858,13651113095329869389874),(861,842269349062525062),(863,9187564043225575850098),(865,279803768576604373966018437152),(867,66498779238556251163148428),(868,130304208887976),(873,9187564043226247241842),(876,13872496542212319518776),(879,12081004712),(881,66497856869814173953056908),(883,9298289538166750372026),(886,619037123143232547781328076915),(890,616566985868164852638690050230),(891,16980303986),(892,6369280797389296321101713841291323),(894,1135044009322422387),(895,1135041810433212531),(905,13023964301730452537376),(911,1121515066753458290),(917,75564763627949240576204915),(929,104577913270422983351689298),(942,14315123789751604543522),(944,36574286205931623916429337),(946,1072109273214080734491128037431),(948,3514655),(949,3547451),(950,1860050425496748082),(951,3285257),(956,3449113),(957,3514649),(958,3547417),(961,3416349),(963,11807033199941621514272),(967,986388934446801043),(968,3547423),(973,8191142586633432547467),(974,3186983),(975,262473513392659557448776220682),(976,43221496398194943306489878),(978,1135039612752101545),(980,16980361330),(981,2892087),(983,16926990841650492131688462),(985,3547447),(986,3383611),(987,3416379),(990,14020088512500852293692),(996,3547457),(997,9187523502581048852648),(999,8191322730618527309966),(1002,9261387053816064991401),(1005,15827824379233628250182),(1016,3514715),(1017,1013410532143898771),(1022,126453501517840),(1027,1085491220019667089),(1031,9335174030110903509197),(1033,14698143858),(1036,76473782579687361432887411),(1037,80273610948714),(1043,846779546565165170),(1044,96722588789153246367678496),(1049,138554371571884),(1054,968361891486474387),(1056,3416445),(1059,9335169526510470668403),(1061,3383667),(1065,3579060201952221806617),(1066,8191178614880561422481),(1093,1139534415481405600),(1108,309521583664748077784295014425),(1129,132505983983792),(1130,2535600813381616239697596120277017),(1133,16712081641),(1136,8560329705972183736494),(1140,864771402066083904),(1141,8892344075501765394577),(1143,80273610948686),(1148,1008886590141939808),(1150,6863017558368448749683),(1160,12886327360),(1161,986394433817034909),(1162,106690950599804599530684447),(1165,86446239720557494717898774),(1166,1121528813870252205),(1167,1008911882129981473),(1169,623997649045466828586660135068),(1173,123158188392481),(1176,106114483200145),(1194,9187564043226314358960),(1219,1499200),(1237,1121511768487010418),(1247,76472860111864444965453939),(1250,8301904129064261877784),(1251,6369280797389296321104462620360763),(1253,1139540462861721661),(1254,1013416029835198488),(1256,9298276038363923882159),(1259,1040432681274695731),(1263,5866771765802547855384),(1271,3383583),(1273,19647258430245742634549270),(1275,10551947470165694996502),(1276,9187564043225508937843),(1279,3449209),(1280,36574286124867380379582496),(1281,596758433233301089616807788576),(1283,1139535512979595432),(1284,36574286124865180886564896),(1286,1139547609687883890),(1292,9224493557419087405170),(1295,66527567814745),(1297,66527567552569),(1298,74962440720620453369135219),(1299,626472622171535567917967384691),(1301,86441553801713007995387935),(1302,76473265944722270825103475),(1303,74960522106096258303525032),(1304,10588822942266880737311),(1307,10551947470165694996494),(1309,1008911880251637793),(1311,1013406134097330321),(1312,619037123106316508645993562227),(1314,11437526296992653131814),(1315,309521584070549423609117614102),(1320,1139547610493419634),(1322,1121515067424546930),(1323,1139548161054187691),(1325,309514328670813196232205615135),(1328,1044962122311065775),(1332,1121523863517569138),(1334,3514721),(1338,8892344075504450085024),(1339,3449143),(1340,1288108110657085462),(1343,1004418178309595250),(1349,1040432131049119914),(1350,1040455772025577647),(1351,950359589014364275),(1352,29319845722916825407553568),(1354,3383607),(1356,36574286084320138514333728),(1357,11843201539279130247199),(1360,2810167),(1363,3449175),(1365,26599578080260235488083990),(1366,3383639),(1368,47),(1374,9187564043224099520687),(1377,70125962426643834552836167),(1380,8191223659673062449291),(1382,16980361403),(1391,1085473625686343855),(1394,16980361435),(1398,3416411),(1405,1425454),(1406,26599578080260235488075790),(1410,15436333086),(1412,1294366),(1415,9261130318940826394688),(1416,1134992875118403645),(1417,12885426223),(1418,19647110820264355939139598),(1419,15436611648),(1428,113),(1431,132505715417264),(1432,1966254),(1436,1135030266030686301),(1437,132503030800430),(1440,9224371956382669422730),(1441,37783211921949166198521888),(1442,309520072027714081350872203293),(1445,1126002723596443802),(1449,27506087995559712257204238),(1450,9187564043226314383574),(1455,9298275992726473170974),(1457,1116998267818156087),(1458,4464580488031405129753),(1459,837765749099577482),(1460,136343804387383),(1462,1085495065290580110),(1477,309519768837001462063827255318),(1481,837765749099683982),(1482,11585073225236054728730),(1485,131947905556497),(1486,93469629595694),(1487,1693481561116835896),(1493,1396207697464320022),(1499,1121530462198112440),(1510,13872496542762007986201),(1511,113643639274792352479641625),(1517,106115020226720),(1523,999886538987937931),(1525,9150598492536249622688),(1529,1139544861244612796),(1534,11437499272096353927190),(1535,1400655221998616608),(1537,10551929440923711389721),(1539,27808651491856696322809878),(1548,174),(1549,1121528813870252208),(1550,29319698144468883111936022),(1552,132502963167313),(1553,113647919311233919278841905),(1554,1020135437826175646525613670425),(1559,29319698112917294823981078),(1561,9335178535360402260177),(1563,9224218816401005338781),(1565,86445059002895914815307808),(1569,986376289995956366),(1572,1396214294534086678),(1574,16926990841650492131721238),(1575,26599578134303431016497166),(1576,26599578080272879938953242),(1577,1085494518957400233),(1579,9335174030110903435433),(1582,4612122915974116999197),(1585,12987070831177367224352),(1589,1008911880117420065),(1592,10551929453568162258970),(1593,9224457507731615899821),(1601,1044962122311319752),(1602,1121530463808970968),(1611,8302039255196167012536),(1620,1585381974309797920),(1621,1121528814205984976),(1633,8892344075504718160017),(1635,596758433233301074223644999712),(1638,1116998272918601785),(1639,127000640020519),(1640,12618117929806504124441),(1641,981886983818403975),(1643,75264635322574957228515506),(1654,10551929459065653248025),(1658,12618009843415447429145),(1659,792729753094414482),(1666,710650428004830577800832614425),(1668,9187564043226314358984),(1672,1126003273486254131),(1685,1085494518957662409),(1689,1855580357618237472),(1690,1085495067505336465),(1693,1085473625216540847),(1701,127008761258150),(1712,1135039612752502985),(1721,37782916796570231252451357),(1731,11806479192865622130720),(1732,11806479192865622065184),(1734,9335178535359059812533),(1735,1139547609687875765),(1737,3579060207452397232153),(1745,1085494517749383337),(1746,136904768463029),(1748,5050916748228279694518374927654944),(1752,8265118743802790084752),(1753,123159866687693),(1757,9335178535360469106861),(1760,75567051289957547115929773),(1762,10551929453568162258958),(1766,1135039612819472587),(1770,1085481872359006368),(1774,12987052816778589241376),(1776,34760233285634986286137366),(1779,12618090910408166268950),(1781,309521584070535900715876286496),(1806,12214689846),(1807,1490998),(1810,4612122915974116933661),(1812,16107618358),(1813,136351656190009),(1815,14020088505352482938909),(1816,2398324455051618361358),(1818,12986944724889504055321),(1819,1126002723327918234),(1827,29319808829436374502596625),(1831,1085463729074946190),(1835,126035128903319903525101618),(1836,1085463728604979342),(1837,1044962122311000233),(1842,1085494515534741673),(1850,1121528813870399654),(1853,8191327264457341853834),(1854,571996609764109550677930729494),(1859,1040432681274695830),(1860,788210208669253766),(1865,986376289995858059),(1869,11437499272096421175334),(1877,12654984380961251581974),(1880,8191075032089131860107),(1881,284752808613717738307371589654),(1882,284752808613717738307371589657),(1885,837756402579128347),(1887,26296202859679909463449614),(1890,15436824666),(1895,8191142586633432514695),(1904,864790096045736000),(1907,1135039612819210412),(1910,8892118868581690892434),(1911,36574286124867380446691360),(1912,1040455773099180166),(1916,15237447501882203758617),(1917,995415378779332754),(1928,788217355763310608),(1931,1135044011469701289),(1933,7932924198398517723281),(1936,56826413423925238221193367),(1945,76170628670473784838586524),(1950,1040455770549117063),(1951,1130531065322496166),(1961,123159598211216),(1962,9335174027362191507637),(1965,837766299459616934),(1969,1121528814205984944),(1978,1121523315976298665),(1982,1130522268155568263),(1984,136354474958935),(1987,986380138286637190),(1988,136354475982937),(1993,123159664476249),(1995,96768768655499),(1996,15436873824),(2002,963870387023831186),(2018,1067455378080784550),(2021,1035926881885814886),(2032,8191178615430451536019),(2039,8191142586633432572043),(2045,1080962878159519823),(2056,554664240067176916734906155158),(2073,9150404784419448447030),(2085,136903225057464),(2090,1040432681274720431),(2094,1040437628540108969),(2097,8523364137141049614495),(2098,11437499272096421175318),(2104,98967590600810),(2108,98967590600782),(2110,1884334),(2113,15436562490),(2117,75264524642109965081100456),(2119,1085463728873414795),(2122,1523770),(2124,24),(2127,16643792985),(2128,2031736),(2129,1835104),(2144,1085463728873529489),(2151,11806461196059701379097),(2154,6863017558368784269427),(2163,1753174),(2164,1121530463808970936),(2176,1441249191900184608),(2177,1693488165703065656),(2186,65894353213230434428870807),(2191,15385102504420222361626),(2209,6973711533059362496566),(2214,96768164479022),(2216,26296202859679909463449626),(2221,1004388484850630684),(2222,1121528813870096557),(2235,9187577550176570228920),(2241,647192),(2244,1040432130646196270),(2256,1008927826593251472),(2262,86742604520875811462660118),(2263,206716307021912),(2264,981870485908709403),(2266,1121528813870317752),(2275,122601586933790),(2281,6973711525362110013470),(2285,810742502202245148),(2290,1135039612819316912),(2291,1135026959979126877),(2298,1085495066498539680),(2302,869262905857409130),(2327,136345952133198),(2329,12987624799770459734048),(2340,1134992874514653262),(2343,10469367836),(2356,284753715345052498618726211606),(2359,1135039612752240809),(2365,1040455771018895529),(2370,8191178615430451437703),(2373,386275075173875757743683887136),(2395,117655865213017),(2403,74962256293718160435380270),(2404,963868737152409734),(2406,1040432681274703918),(2407,16913318012),(2411,66526426882126),(2413,309521584070553915114385768480),(2425,1572928)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2520702 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1260cd80ab0bed 0xac032d0c115f5 0xae47781ef0d22 0x493a052c10501fe) (w 0x52418989110366 0x29451f8afb0046 0x476a024d0990092 0x7ec0fc81b306c6)) (q (w 0x41401188e903fa 0x2960cd80ab0f9e 0x2ac07f84d50a59 0x2940428afb02ee) (w 0x78484c81050502 0x3c05080490962 0x8c11e92f28093 0x12c40f083611c3e))) (q (q (w 0x2cc40cd80091e36 0x28400784bb0092 0x784031803a8047 0x41405585f70a9a) (w 0x124011819b00fa 0x3e08480a1001e 0x2bea011d08f15f5 0x261c13b403b85a6)) (q (w 0x2f9c015404986ca 0x7140558075107a 0x18e01288908057 0x1d608f80410719) (w 0x1ca44f1805d134d 0x14b203ec757159a 0x2d9a050c4db01fe 0xe0018f7d07e2)))) (q (q (q (w 0xb4407089311dcd 0x22cc04782ef02c6 0x270447f88d7002e 0x2544175872113c6) (w 0x1ca400689350866 0x22442a389e10eae 0x166a00bc5350ba2 0xb4427f80e1045a)) (q (w 0x260c0e5868313ba 0x50456480870f36 0xc00b80a11036 0x1d5c21987210e52) (w 0x14d47c9854713c2 0xe448800d0ba2 0x18ec079804d0865 0x1a344ee89d30eae))) (q (q (w 0x260a00bc9830d06 0xab2026c9dd0d06 0x3b9c8fa84bf013a 0x43c69582630cb2) (w 0x1c0c00682ef02c6 0x1c84217804d05a2 0x5c2e887570866 0x1ecc62484ca802f)) (q (w 0x175c50088010daa 0x278404a847c809b 0x24d44488003002e 0x2bf2001c255001a) (w 0x245471a8493092a 0x3e4c46b8983002f 0xc2e485cb132a 0x3449a80630ba2))))) (q (q (q (q (w 0x1eac0f140039122 0x3d6c22d820d0bae 0xb4401a805b08aa 0x29631788a88143) (w 0xd6c05089e313a2 0x5c46b89a70e06 0x2654001868313ba 0x18c00689351122)) (q (w 0x254422a928a81c3 0x3d8c02e849d0cca 0x3844f091fd021e 0x2774168801711ae) (w 0x1744346868313a6 0x265400189a700c6 0x260c00689351122 0x278431788d481c3))) (q (q (w 0x1bdc35f89e313a2 0x47c2eb8a6d0506 0x3449a88b308b6 0x254416889a71122) (w 0x38405582ef00fa 0x18c4c1868313ba 0x21a207fc5d10006 0x118446b81d11c8e)) (q (w 0x1f44a880ff08aa 0x260c34189dd05a2 0x269c2e880e10156 0x1b2431140e18006) (w 0x236c35f8a550d4a 0x3c5c3ab807d0b1a 0x2ac00682d10baa 0x22442a3808f13c2)))) (q (q (q (w 0xc07085351f26 0x32a001cc190ba2 0x1b543e4874f0756 0x1f62ed8a091002) (w 0x1f044178c23014d 0x386381800300c6 0x8bc16685ff15f5 0x4163918d8c81ff)) (q (w 0x3a6c11a86170c71 0x3fc838810512a2 0xd0402d880d0d52 0x110c24e847513c6) (w 0x176c36a86d70c5e 0x29b4385870d0db2 0x1f143e38a9513fe 0x27742c189c10f82))) (q (q (w 0xc4b280630d2a 0xa5c7e28afa81ff 0x382082c2b3041a 0x1ec454a8a6d1952) (w 0x1db4070410980c6 0x7424e86d50c36 0x31c3ce807d0e9e 0xa5c1188afb0eba)) (q (w 0x23fc1758e9b041a 0x277408482b31382 0xc4b280630d2a 0x38618782050666) (w 0x1274354863d05dd 0x2544391807d0412 0x18c34a89dd01c2 0x386159800312ca)))))) (q (q (q (q (q (w 0x15fc2be85c909c5 0x107c24784830dc6 0x282424e8cc71066 0x150436b81390e52) (w 0x3844f191e71622 0x1a544ee8583040a 0x259406582710756 0x1c0c19980ff014e)) (q (w 0xe9a070c00300c6 0x1a3c01c86c905d2 0x127457d884b198e 0x1c2c5048c73105e) (w 0x1b5c1dd81390e52 0x278c8f38b110a82 0x270447f907100b6 0x29c06582710756))) (q (q (w 0x2774084870301fe 0xc4b280630d2a 0xbba01cc0e10666 0xccc05382b31b46) (w 0x38600180630e06 0x1c8c0828e9b12a1 0x1b5c4f1807d0ea6 0x38424e8a090daa)) (q (w 0x27742c181090072 0x1c0c19980a70d2a 0x18c07f80cb0756 0x344201cc00312ca) (w 0x250c45380270272 0x23b41aa8b8b18ba 0x25ec0d485630eaa 0x2ac4bb80eb0b86)))) (q (q (q (w 0xbbc6b08c82814f 0x38603680ab085e 0x25744d78e25133d 0x2ac87340ff9156) (w 0xdac3648826820b 0x47e12d8afa8213 0x11b42ba8b4b0e35 0x3e4a096c7551356)) (q (w 0x4f605582910d12 0x14f44418689256d 0x50605581052142 0x386047816301c1) (w 0xbba0a0c141027a 0x14f485084cd085a 0x439c04780c90a6a 0x50409e90990156))) (q (q (w 0x50605585ce827b 0x1f243c8877d0635 0x38d461788010246 0x53e24e8cc68293) (w 0xbba0bbc3b11bd5 0x23720bcc1410066 0x6464b58989069a 0x10bc17784271519)) (q (w 0x2ab4558851515f6 0xc84010419d848a 0xeac3a785a10b52 0x200436a87c9219e) (w 0x67424e8e351412 0x250a0d4c3650eaa 0x37ac1d888c3069a 0xd942e581a908d6))))) (q (q (q (q (w 0x44416083a28353 0xeac40c874f0ae2 0x200436a87c9219e 0x67424e8e351412) (w 0x6440d483650eaa 0x676055800d0b96 0x5400c876f0ee9 0x144c28a80b301b2)) (q (w 0x16441fc8113022a 0xeec3e4877d155a 0x20e44178eef1412 0x2f3c36b8deb18ba) (w 0x6441b2819d08d6 0x2c2200ac00d0b96 0x1cc00a801981d6 0x64405583650d2a))) (q (q (w 0x4f408281790b96 0x18bc5614015801a 0x1fa441c85150e1a 0x1a4457d8221090a) (w 0x25ec7cc80eb06ca 0x261c00a88cf1376 0x4f408281790b96 0x2ce7558de6802b)) (q (w 0x24ec46e80171311 0x46412c885281b3 0x117c27488a1124a 0x2bec499824d15be) (w 0x230471486910d1a 0xd441ad82771252 0x5e42e580d90426 0x4f4055801521ce)))) (q (q (q (w 0x249400b8942833b 0x38d421c85d68353 0x48c3bd8a6d0036 0x25f447687b10f5e) (w 0x3ad483282eb02ae 0x84c0d48e1f002e 0x439c0bc85cb01b2 0x67409e80ab002a)) (q (w 0x112c23d851e8363 0xb8c17741b3884e 0x41e41e78a270366 0x2ac13c8111085e) (w 0x37ac1d580a68367 0x1cc49481b308d6 0x3641098695069a 0x5487381790b96))) (q (q (w 0x6c40ce813d0156 0x244c1748026814f 0x256c01a80a902a6 0x29c70f801711da) (w 0x439c09e81b10706 0x5e42b180ab002a 0x5e42e58b09033a 0x948514015a146)) (q (w 0x318a00ac015004f 0x5410d40a78e26 0x5e61b281e48153 0xe040948efb0175) (w 0xbbc57d81af0852 0x1d54088808f1562 0x11aa05dc00d0156 0x2d4301419d816a))))))) (q (q (q (q (q (q (w 0x2a405d846b05de 0x6444cd40b5802a 0x13ac2768a008177 0x6c15e87df099e) (w 0x48c0908cd10a2a 0x914601817b155a 0x26140a4849d1a0a 0x5e44be88ed1286)) (q (w 0x1a5408280eb069a 0x261c58480bb06ca 0x2ac05a85630b96 0x428c0068015027a) (w 0x261c0e090a2816b 0x130c77c40b5816a 0x1d542eb804d0fee 0x160c285845a809b))) (q (q (w 0x2ec077804c8177 0x11ac70f805b066a 0x4440479095014e 0x1d5471590a10c06) (w 0x2d48738015027a 0x4c2a241798156 0x1fdc08a833b0bae 0x2ab4091877d0f66)) (q (w 0x147c6288d930fd2 0xc7422284d28027 0x175c63191af179a 0x1fdc4178113022a) (w 0x30743f48aad0efa 0x11aa0c8c0ef0a3e 0xd6c02680a10b12 0x387c9798afb01de)))) (q (q (q (w 0x180c850808f1562 0x5409e81790152 0x28605580b521ce 0x4bc2358a070609) (w 0x109c22d85891cfa 0x64457d80ef009a 0xbbc0888ab11c3e 0x38ac05486032142)) (q (w 0x2d48738015027a 0x249a054c0a10156 0x17404d412f865e 0x249c49a8e29025e) (w 0x27ac02e89e4825f 0x278401a867f0136 0xd4235405d92d6 0xd6c026858925e6))) (q (q (w 0x4f409780ef00ba 0x2ac05a90e7002a 0x428c30180a90142 0xa40aa85d6806b) (w 0x1e443be87f70226 0x2bf400987e9155a 0x4e1ad851f18a2 0x48c00d80b919e9)) (q (w 0x30946388dc5155a 0x127421d84751a0a 0xada014c35b0292 0x1761688391089e) (w 0x492430f837f1eb5 0x4bcc168805d13a2 0x23c08881a90052 0x2bec21382ef1cfa))))) (q (q (q (q (w 0x4c02685831562 0x5c2b1897d11da 0x387c06c835b1612 0x439c01a85cb0426) (w 0x4f400a80ab016a 0x148424d90788053 0xf44182405d889e 0x17492481390386)) (q (w 0x39f457d85830052 0x4440478ab1009a 0x23b4009842705de 0x387c00b835b12fa) (w 0x5409e8b0901b2 0x172c109856321ce 0x428c05a80ab006a 0x291a00ad0a3004a))) (q (q (w 0x10c57d40178092 0x180c00b846a8053 0x291a00bc0192142 0x387c301846b06b6) (w 0x428400b800d0426 0x171c03685c30156 0x425200bc015020a 0x11ac97984e70ada)) (q (w 0x180c58480ab0222 0x56c2e1806d000a 0x45c22c40358b8e 0x15b46768a95212a) (w 0x4bcc682824515f6 0x180c558846b1612 0x12401a8e1f011e 0x1b43aa85c30192)))) (q (q (q (w 0x56c09e81052142 0x5e00a85c7002e 0x171c00b835d1611 0x171c0828019002a) (w 0x29e41574017802a 0x2d940dd820d0f22 0x2bec16889d10c5e 0x387c1ad808f1562)) (q (w 0x4f408290a100da 0x2ac00b800d0426 0xa200cc0150b8e 0x640cd808f1562) (w 0x171c00b800d1612 0x176a00ac0150192 0x43448a817b092a 0x2a9c2ab8512802f))) (q (q (w 0x460a00cc9ff14ee 0x5600a8883002a 0x1bcc2b88b4b22ed 0x5405587551b1e) (w 0x4b2482a40298b86 0x286417b8cd6806b 0x1d5403382d908da 0x115c0c540438156)) (q (w 0xdac6d9871909ae 0x3f2c38f846d0cd6 0x5405587550086 0x8ec291404d8b86) (w 0x46d401081df1ea6 0x2ac030891d09be 0x36c2010c5c3002a 0x247403091b52096)))))) (q (q (q (q (q (w 0x154202ec0150156 0x2eda030c0ab0eaa 0x13e42ba85591696 0x1d54236812d1356) (w 0x19e2e180150156 0x50201ac0350369 0x2b483e40a182e6 0x2a6100837111fa)) (q (w 0x2b657d82731221 0xd484192691d89 0x1436f836b015a 0x4f405480a100da) (w 0x439c0758173002a 0x5d400a40058156 0x1405080c905de 0x23c07682ee800b))) (q (q (w 0x18401ac3350142 0x2ac3aa8005099a 0x49418d4005802a 0x1e443be83551806) (w 0x24fc472894b0f92 0x379c93487e9124a 0x1f0418d406181d6 0x2a54091877b0ed2)) (q (w 0xbac8328c4d0f62 0x2574496894706aa 0x3ac03088f31342 0x387c1aa833880c3) (w 0x144c26184cb05d2 0x4f43aa8a77154e 0x180a054c01508da 0x4bcc84a846b0bbe)))) (q (q (q (w 0xfd205ac08f21d2 0x2a41aa83b10f8a 0x2d458b92cf2106 0x11b4050806d1c3e) (w 0x1403080eb002a 0xd409e80ab21ce 0x439c0028061099a 0x5409e80ab0eaa)) (q (w 0x5407080a0800b 0x5b41e189aa806b 0x81c24786df1b4a 0x3b4369863b0bce) (w 0x13342168cab06a6 0xbbc047806d0192 0x1401a80a10a06 0x154c0474005802a))) (q (q (w 0x6c2544035802a 0x3ad409181211736 0x38c41aa91510292 0x25f4476895b12f6) (w 0x38a40a6868305d6 0x439c075817300e6 0x1f2c2178b5480c3 0x80401a80610c76)) (q (w 0x142e18015027a 0x58201ac28f0156 0x43540b583510922 0x1ce05589870442) (w 0x9341ff83770041 0xa3c01a807300c2 0x170c0b98015027a 0x2ac87380eb000a))))) (q (q (q (q (w 0x10bc06740219832 0xa401ac08f0156 0x37041ff4029802a 0x23c0558755049a) (w 0x140108029002a 0x11aa010c2ef1832 0x15bc6c38c3b0a16 0xd5409487c50f1a)) (q (w 0x387c38c80a9069a 0x58c97990952146 0x804102846d009a 0x170c0b980150eaa) (w 0x3ac30a8021000a 0x572014c0ab21ce 0x174163837709e6 0x4441a683ff090e))) (q (q (w 0x2ac97990a3011e 0x1362e18173002a 0x2ac87380291832 0x439a014c021000a) (w 0x19c60c80ab009a 0xbbc01080050052 0x140198b08800b 0x2a2c57d402185de)) (q (w 0x26a43618afa8053 0xeac1598dbb1516 0x20043e483f507f2 0x160c8bb85d706a2) (w 0x1d5429f841d14ae 0x267c00a813d0156 0x251c0848f62809b 0x1f241fc8d870566)))) (q (q (q (w 0x12741a88e351002 0x133448e805d22ba 0x1864cf8105002a 0x456c4a382ff186d) (w 0x20a41d583c10762 0x26a425188010f92 0x1d5402689af00c2 0x171c4cf91c7027a)) (q (w 0x294411d8a0c809b 0x24748ae90a3033a 0x10c026808f0c76 0x172c26685c7130e) (w 0x2cba021c0151612 0x1f142ac83f90566 0xd5409480a909f2 0x387c3e5871901de))) (q (q (w 0x11b40b192f3011e 0x171c08280ab0eaa 0x10c00a8b09099a 0x23a026c0050042) (w 0x13436f837700ba 0x2c242e384cd0086 0x161778021000a 0x2c460d4021804e)) (q (w 0x69c46b404392ce 0x1a243488afb0086 0x171c594819900f2 0x1400a80210192) (w 0x2c140d38b168043 0x840128f990b8e 0x29fc64b4005800a 0x67a010ca5506e6)))))))) (q (q (q (q (q (q (q (w 0x54055875506e6 0x10e0b18a68804b 0x2ac4026ce4f15f5 0xb5c8fa84f30312) (w 0x1b7c04785d50c76 0x50401984cd0086 0xd2019c005002a 0x960028015004a)) (q (w 0xd683c83ff1ff5 0x27e202ec0ab0221 0x2ac2ea891d0dfa 0x9402e8035011e) (w 0x11da012c005002a 0x2bec4008b6d0f22 0x428c5588e1f1c6a 0x439c31d891d093a))) (q (q (w 0x17401a808f0156 0x172c0128b090086 0x1400680150066 0x38400a402585de) (w 0x32408782ee8067 0x1400a8703004a 0xcc013c027004b 0x14381810e8067)) (q (w 0x10e00a80270192 0xf5c26e80a30ff9 0x155420384c30c9e 0x295453483730042) (w 0xcc266806d0336 0x10c58281a5002a 0x171c002800d0b86 0x23a00ac025004e)))) (q (q (q (w 0x133400a83351baa 0xcc01385c30192 0x1d5400280250336 0x12a2002d0990156) (w 0x48c1fc8ddd0126 0x1f143fd801b0242 0x13c400c8eb3189a 0x5c4768989199a)) (q (w 0x5617590e701f2 0x2ff200bc11b0405 0x584743401981f2 0x965188dc48043) (w 0x8611081b50041 0x7ca013c0050f51 0x272c384403381ca 0x1a2450f8e468087))) (q (q (w 0x31c13e805480bb 0x26404e82ab1f2e 0x8842ad82d31cb2 0x21a202ac0050eae) (w 0x160c22d805500ba 0x5cc85190a102ca 0x1a4457d8951024e 0xd444eb40558d12)) (q (w 0x1e2c3db856d0356 0x479c0b2405d93ee 0x49c02a8061a146 0x2d4a02ac68912a2) (w 0x14b41ac84c300ee 0x14d42a1840f09b2 0x39407880f521ce 0x161462691510072))))) (q (q (q (q (w 0x387c0b282eb06ae 0x1a2485188ff1382 0x42849798005024e 0x87a01cc055096a) (w 0xafc01c40558762 0x10c4f9403982e6 0x435417a8a2c8087 0x10a033c22120aa)) (q (w 0x1d4a021c4851072 0x6d477883ab144a 0x10c07285e303e6 0x18bc0c6806706a2) (w 0x42845308d4b0c26 0x10e0028221085e 0x49c1d8803300b9 0x49c021858c8067))) (q (q (w 0x1a244c3875712a2 0x1401c869115f6 0x42841258e1e80bb 0x17425a81270d12) (w 0x126425d846680bb 0x2bec01c805d0336 0x11aa01cc0050d22 0x261c3d490950066)) (q (w 0x1f202ec00515f6 0x1ec6d1849d143e 0x2d8c2c180bb20e2 0x428c9798e1f02ca) (w 0x1a2428690a10602 0x1a4401c805d15f6 0x182033c4b5024e 0x49c03380618d12)))) (q (q (q (w 0x18cc4f94067896a 0xa92036c127075e 0x10dc31f83ab07ca 0x1464448907100f6) (w 0x16c03688b30b66 0x1b684a81270a1a 0x1b423586330ad9 0x4bcc84a8e1f16c6)) (q (w 0x2bec344805d00ce 0x26d201cc0390d22 0x140cd80d511d6 0x1a2401c849905a6) (w 0xe6301869115f6 0x127402ecd051105 0x250c0b982c3146e 0x1a8402e89f680cf))) (q (q (w 0x1bc010840301ca 0x26244a1922f00ce 0x884530861312f6 0x256c2178ab115f6) (w 0x17601c8173067e 0xcfc02e80431831 0xe40b9895b1286 0xacc16981b88087)) (q (w 0xcfc5588afb044a 0x10c01c81731286 0xcc10f89288087 0x26244c580ad0762) (w 0x5cc4ad8943067e 0xa640198afa80bb 0xe4021805c8067 0x262a021c0050f52)))))) (q (q (q (q (q (w 0x24a2019c95b0066 0x262c1d880330342 0x5cc4ad8943067e 0xe44bc80430072) (w 0xcc0b980788067 0x1762019c08f0072 0x122a01cc49f0b2a 0x3d42a18607057a)) (q (w 0x2d0c091812103ce 0x296c5c58deb04fe 0x10e1d886d700aa 0x66c24c84bb012d) (w 0x1760028ae480ab 0xd443e491010881 0x1b5c3de8b431092 0x4284558846b15f6))) (q (q (w 0x160c019805d00d6 0x2ac47c0801480bb 0x439c033ce1f2146 0xd5c96d406d82e6) (w 0x1ac70f90a108d6 0x42540368d2b03a6 0x1740198583085e 0x298460c405d811e)) (q (w 0x4252036c42f0c7a 0x34ac03690e700ce 0x2bea033c42f02e6 0x19c047406d951a) (w 0xafc019805d0486 0x132402b405d82e6 0x34ac0028721108e 0x9d420b4067885e)))) (q (q (q (w 0x1ccc01c84a10b22 0x21045368d890f7a 0x20e441888370f92 0x1c2201cc6d70762) (w 0x18bc34480391446 0xe636b842f14c2 0x20c482a82e91cad 0x48bc0bb870706a2)) (q (w 0xec436b80391306 0x2984572862f08d6 0x1a4c84a90a1085e 0x145588afb011e) (w 0x439c29b80148073 0x10c235401582e6 0xbac1ab801500ce 0x425455880391c3e))) (q (q (w 0xcc04790a12146 0x4bcc0b982bf00ba 0xe6002847c802b 0xc2a00ac0150066) (w 0xec436b90990092 0x2b94530846b0c5e 0x428484a8ab115f6 0x4bcc002842f0066)) (q (w 0x12600287568087 0x10e01980430071 0x108c1f38c331115 0x17600287210b3a) (w 0x23c02a8d61060d 0x66c00a803300ba 0x10e01980390086 0x17600a82db0065))))) (q (q (q (q (w 0x1bb2039c32b07e9 0x19c5f9805709fa 0x19e0028721108e 0x19c84a8b8b08d5) (w 0x9dc31980730756 0x10c00a80331c3e 0xcc23e808f00ba 0x23a021d2f3000a)) (q (w 0x5cc0f4859f00aa 0x5601980150086 0x330a019c79d06dd 0x541774043800a) (w 0x1562178a60802b 0x3dc10586ff0a59 0x229a02ec005078a 0x3f2033c98301c6))) (q (q (w 0x14296853109a2 0xcf4357870680ef 0xb9c354820d0c5e 0x29dc3fb8ddd093a) (w 0x313c3c689ef13fe 0x1e629b80f91b8a 0x29b491984390bb5 0x1ec400d803f0ef6)) (q (w 0x63c19e80130756 0x94c1068883006e 0x23b475d82ad055e 0x1e4344806f12fa) (w 0x42840b980030a6e 0xb44134812305d6 0x387c5588afb01f2 0x4e84a808f001a)))) (q (q (q (w 0x6e1a8835b1389 0xfe75984271cf9 0x14f41d589cd0811 0x1edc129803f0712) (w 0x419403787ad055a 0x4c851801b1d7e 0x2bec16882690232 0x387c55882eb01f2)) (q (w 0x42840479095085e 0x2622009c563001a 0x4c873401ba5ae 0x306404a88828027) (w 0x262400689290072 0xa01fd22f000a 0x87201fc03f0d12 0x55c75d811d03aa))) (q (q (w 0x24a44c4897b2132 0x4c01f808f001a 0x7aa03cc1730072 0xb6c319821d0d02) (w 0x387c851846b05d6 0x3403c868915ca 0xe4009803f011e 0x246a009d095000a)) (q (w 0x1a4419f8943235a 0xa741c7403f82e6 0x1f60068e1e80f3 0xc093868903b9) (w 0x4c03e86032142 0xdc0524093a12a 0x11ac34489d11106 0x23c30190a10006))))))) (q (q (q (q (q (q (w 0x2ac457d807d0f52 0x24e00280130126 0x9a201fc633007d 0xfc57d82d10c66) (w 0x1f41758603024e 0xfe84a808f0026 0x19a03ec1d508c1 0x19e4208aed0f6e)) (q (w 0x2aac717853b082d 0x1a2422e84971166 0x301c00384c500ce 0x1edc57688410e86) (w 0x5cc07c8a2b0f16 0x1044344007824e 0x8741db81d7071a 0x210403386891166))) (q (q (w 0x27dc3c587830f6e 0x1c87380010c66 0x164235807d01ba 0x2ac40938afb05a2) (w 0x428430190951c3e 0xfc04786932146 0x1e00680130126 0x82c03b809d0215)) (q (w 0x47d472780cf052a 0xd1c21783c509e6 0x306455e82d101e6 0x18ec2ea8173001a) (w 0x1d5a009c007011e 0x23c2ea80130b1a 0x428a009c005000e 0x180c10980ed08f2)))) (q (q (q (w 0x1afc24e909508d6 0xb44079847d068e 0x23c2ea8c19157a 0x5cc00680070026) (w 0x5fc4a44007800a 0x102c16781ac8027 0x197c3cf403f8336 0x114119831704d6)) (q (w 0x41945ca838f0a52 0x1ecc3b58aed02fa 0x1fa43f186050f22 0x14d407d8de71bc2) (w 0xbac00790e701f2 0x21f2020c1271c3e 0x1e40be4045834a 0x1ec43d687690f6e))) (q (q (w 0x1e604f800680ef 0xf6c31781471171 0xadc02d91f522ba 0xe2408c825320ba) (w 0x1eb441c87b7172a 0xd441d590650eca 0xb4401f840917b6 0x66c0b982eb00f2)) (q (w 0x439c0068e1f01f2 0x4c0478007001e 0x2da009c00702e6 0x262404880370036) (w 0x22ca01fc4230422 0x94c82e82b707b6 0x1edc5ca83890232 0xeac1a890650f5a))))) (q (q (q (q (w 0xb442048bdb0816 0xbac344869115f6 0x439c0cd803e80fb 0xfe0068e1f001e) (w 0x6414d829f015d 0x6617580f900ee 0xa0c18c87f10c39 0xb4453a85f306da)) (q (w 0xcfc00c8afb0082 0x5cc03e803f12f2 0x3470f80f90336 0x23c003800f21ce) (w 0x216200cc0050026 0xb44022843d0976 0x644a1869115f6 0x1c0cd808f0026))) (q (q (w 0x18c4da4013800a 0x640d186348033 0x1e416884612146 0x66003819b011e) (w 0x10248f2863b1245 0x1d5c02c82d108c2 0x4c003819b1832 0x1e002808f0032)) (q (w 0xbba001c0031369 0x2b7c57d4007800e 0x66168868a8027 0xfe4bc80671315) (w 0x2624917803706f1 0xdcc6d284068083 0x17b431d91f507fe 0x1661688450808b)))) (q (q (q (w 0x1c584406395f6 0x115402d801880cf 0x19c04d82d100b2 0x23c00182ef008a) (w 0xfe01f8942808b 0x11600680451c3d 0x17ca02cc0050a65 0x142fa4077800a)) (q (w 0x1f6002819680f3 0x64a048c0050a59 0x140ca4093800a 0x25e0028bea812b) (w 0x2b3202bc00500ad 0x1437c4099800a 0x2860028226813f 0x39ea051c0050b7d))) (q (q (w 0x1479940a5800a 0x2ae0028b408153 0x1572056c0051fc1 0x145f340af800a) (w 0x2d600292848163 0x3ac205bc00510a9 0x1480840b9800a 0x31e0028a408177)) (q (w 0x3fba064c0050c61 0x1420c40d5800a 0x386002843c81b3 0x562071c005138d) (w 0x1425940eb800a 0x236002808c81e3 0x14e2040c0050101 0x1476740f3800a)))))) (q (q (q (q (q (w 0x6ec61085da800b 0x3a6c3d887b314da 0x2b7c1a89095245e 0x83410c83dd07b2) (w 0x1a2404d82d11eb6 0x16c1778003004e 0x118a07ac08f0baa 0x48bc4e890a1006e)) (q (w 0x19946b9403788d6 0x229c01b8f6301be 0x26c168909508d6 0x19c0e581c70d12) (w 0x11400182ef01ea 0x224201bd0a3011e 0x2bea022c9e100be 0x88c57d409b842a))) (q (q (w 0x2260448afa81bf 0x2bea07ac2ab15f5 0x88457d40f784be 0x21e0438afa81f7) (w 0x2bea042c08515f5 0x86457d40fd854e 0x4267448afa820b 0x2bea085c72b15f5)) (q (w 0x3bb457d410d99ee 0x44615b8afa821f 0x2bea089cf1115f5 0x28fc57d41198596) (w 0x4768318afa8237 0x2bea090c28f2115 0x34ec57d41238a12 0x2ee05d8afa824b)))) (q (q (q (w 0x2bea093cf7515f5 0x40457d4129852a 0x4b61a38afa8203 0x2bea097c38715f5) (w 0x396c57d41399cca 0x50682a8afa827b 0x2bea0a4c3e315f5 0xa3c11f414d87ee)) (q (w 0x55e2008afa82ab 0x2bea0accf3d15f5 0x35457d415b858a 0x57627a8afa81ab) (w 0x2bea0b1c28f11c1 0x1aec57d41658852 0x39e0738afa82d7 0x2bea0b6c1d915f5))) (q (q (w 0x34c57d40838106 0x1ee03d8afa81a7 0x2bea0b9c61315f5 0x1fc57d41758cb2) (w 0xc60188afa80ff 0x2bea075c0eb15f5 0x2e4c57d417788aa 0x5ee12b8afa82f3)) (q (w 0x2bea0becf5b15f5 0xa3c046417f890a 0x6260d78afa811b 0x2bea0c6c52715f5) (w 0x58457d418f8aa6 0x160028afa82c3 0x2bea0c8c1b515f5 0x15457d40198032))))) (q (q (q (q (w 0x860108afa80ab 0x24d401bc15f006d 0x3401b8e1d001a 0x57e66781e2806f) (w 0x410e405f80be 0x3b453483fe8003 0x2fc00c41938c76 0x2ac4246806302ee)) (q (w 0xdc03381cf011e 0x2c240e780d88033 0x3584937819307f6 0x23c00c82ef0baa) (w 0x3772003c037000e 0x1aca00cc537029e 0x247a01bc60b0c0a 0xd7c06b4063800e))) (q (q (w 0x572033c357114e 0x3c0db811b222a 0x24c00289de817f 0x24e06a80e501de) (w 0x201c1c585990315 0x66c0db80bf012e 0xb44af4097801e 0x2fe550833a805b)) (q (w 0x22ca06bc5891b51 0x24aa06cc89104ba 0x2eac0bc4085810a 0x21403e809501ca) (w 0x1c3208dc19b000e 0x4adc448804502be 0x1c9794045a1ce 0x211c1f68056829f)))) (q (q (q (w 0x2c2202bc7210b3a 0x87a0aec007002a 0xa1434480c32362 0x6ec6108ddc8187) (w 0x3a6c3d887b314da 0x23c02d817d041a 0x57e0a78357212a 0x110c23a80330039)) (q (w 0x1b642eb8ddd046a 0x29b40dd8a45006e 0x1f2454a884b13fe 0xfe43e087c50f8e) (w 0xbac7c0815f0566 0xbbc85183570c2a 0x1a9a00ec14f212a 0x1b8c03486710912))) (q (q (w 0xac13081fd0256 0xa3406c402b81d6 0x1f041fa83ab0056 0x41474d8111152a) (w 0x16c003817d041a 0x34c0478d2b0252 0x440c3a9402b885e 0x116c0b9862707c2)) (q (w 0x2914919820d0b06 0x1f1c54a89ff14da 0x1ec3c387c10f8a 0x1c8401582b30076) (w 0x428c00e90e70092 0x23c02d833306ae 0x4254175842f029e 0x7685082ef02ba))))))))) (q (q (q (q (q (q (q (w 0x2540628fa502f1 0x66c007808500fa 0xccc003815d003a 0x439c04980b2803b) (w 0x5a416e85350c06 0xae19981c9077e 0xce1ab80070185 0xeac44880ef00e5)) (q (w 0x106c03382090d12 0x15c4df90e70106 0xcc390859d108e 0x23c02d83570056) (w 0x425400e815d085e 0x25a019d0a1029e 0x428417783570056 0x425400e815d0066))) (q (q (w 0x9c047814f0666 0x82c26f401d9562 0x58c3388c570482 0x18ec31381550242) (w 0x3a6c1a890e88057 0x189c1ff820d0de6 0x18ec02d842f024e 0x3bc05f851e8067)) (q (w 0x221a01bc94910fa 0xcc75a87b10fb6 0x19c410590e7006e 0xd4419683f31eaa) (w 0x32148748535089a 0x109c1ff86f31b4a 0xac312813d041a 0x16c199842f0c4e)))) (q (q (q (w 0x9c047801d0c76 0x81c025402b85de 0xac177863b101e 0x740478333000e) (w 0xae5b4811a803b 0xce25d803b01c1 0x2554152854f0de9 0x60431340378c76)) (q (w 0x27fc74d820d2142 0x361c3e087c5152a 0x11ac5b4842f05de 0x12e84a814f003a) (w 0x447a02bc01d08d5 0x21404a87ad022e 0x15c1d88b090056 0x66c0278063005a))) (q (q (w 0x16e00380150096 0x180c36a858301c5 0x427c0538a990bae 0x1f043e387b514da) (w 0x428c85083570842 0x17c38640678762 0xdbc249801e80bf 0x377426184430a22)) (q (w 0x1ed453681bb013e 0x1654301860b0daa 0x1f242c1869f0b22 0x29c54c87c10f8e) (w 0x3e041ab8421028a 0x19c87390a32142 0x53c84a80570762 0x7e177805b0c2a))))) (q (q (q (q (w 0x94c05c802318d5 0x3141c680df03da 0x1f43db811702f2 0xac04287ad012a) (w 0x2c24031802d0762 0x7c0cd804f00ae 0x1c00a808f05de 0x22cc03a8868802b)) (q (w 0x72401f80dd0d12 0x1a4c3738001100e 0x53c1d88049003a 0x1e0c04788130c06) (w 0x17c44140019082 0x439c02286890036 0x1ed455689ff0002 0x1f043e187c5152a))) (q (q (w 0x15c85083570842 0x12c84a815d029e 0x6558801505de 0x6e43481bd1121) (w 0x1a2442e81bd1105 0x23c01992f30036 0x40cd8015000e 0xa4c84c40019562)) (q (w 0x4bcc584801d08d6 0x180c01c9095000e 0x4bcc851909501ae 0x74047800708d6) (w 0x373200ac00105de 0x2ec073813508fe 0x3e1c21880d300ca 0x1894067817501be)))) (q (q (q (w 0x160c409842f1cea 0x425406b8da90c06 0x5423592f32146 0x431d801d000e) (w 0x428a00ac08f05de 0x1c00a92f302a2 0x5b401b40159562 0x6e21780cf0a9e)) (q (w 0x1454276843f0795 0x1de42898733022a 0x1f0c3e28aad1082 0x66c1d88d890f82) (w 0x439c84c835501de 0x14d42a7830f0cca 0x32ac1a9807908de 0x62c159816d00f6))) (q (q (w 0x3b43698ee70552 0x11ac97990950036 0x18ec00a8d611562 0x7417780010e06) (w 0x60038333011e 0x40c04080c919a5 0x23e405888ac802b 0x21c0f8401d9256)) (q (w 0x7e01082370112 0x12010c0071625 0x35429280058206 0x1492011c1c90fe6) (w 0x7343c78e93016a 0x2dc05885248057 0xde0038166805b 0x66200ec1c10039)))))) (q (q (q (q (q (w 0x15470f40398066 0xfe047863b0002 0x1160ae82ef1562 0x2cec70f818f07fd) (w 0x12e04780010296 0x12c70f84f30051 0x2ac40478001004e 0xa6177815d008a)) (q (w 0xe02022c0011c3d 0x56c083811d0322 0x1c022842f18a6 0x2ac404782ef0052) (w 0x149402980f28097 0x1e4050807709de 0x167c098808d1886 0x13e014808f0392))) (q (q (w 0x424474828b0225 0x1400380ad01aa 0x66c01480011c3e 0x13c4954005806e) (w 0x470f80f1000e 0x7484c40378052 0x760a9819b09de 0x2ac4025803f05dd)) (q (w 0xa400a802c807f 0xa401f8812802b 0x425484f80a6805b 0xd4430190a308d6) (w 0xfc0138165130e 0xb4022808f05de 0x2ac4011404b9562 0xa402580450047)))) (q (q (q (w 0x34429e8b9e809f 0x10d484c90e713fe 0xfd408181070f8a 0x6241a8801f2142) (w 0x53c0258d6102ca 0xfc013804f00d6 0xa4022808f05de 0xda00fcab1000e)) (q (w 0x66c3c78007003a 0x140008e1f0052 0x7c0038167003e 0xfa40158500800b) (w 0x387c0148007000a 0x1601f8001003e 0x1400380151255 0x59c00f80011c3e))) (q (q (w 0x8c003c01f000e 0x60008e1f0052 0x66c01981b7029d 0x4047801f000e) (w 0x7601f8026802b 0x2a400784bb015d 0x7c0cd8001003a 0x6dc0478007000a)) (q (w 0x7c00080150042 0xdc408780348003 0xbbc0b2818901f6 0xfc014802d00a2) (w 0x2ac4022808f0002 0x2aa002c3830003 0x38dc1d4810b151e 0x2003c0010e52))))) (q (q (q (q (w 0xf34000400f85f2 0x7609f8000802b 0x200fc1370001 0x4ec0004021873a) (w 0x9e09980008047 0x2014c3a30001 0xea4000402b8e46 0xce1cf8000805b)) (q (w 0x201ac7290001 0x47c0004037872e 0x11607b8000807f 0x2025c39b0001) (w 0xf44000404f8726 0x14e587800080a3 0x202ac0990001 0x104c00040578146))) (q (q (w 0x17e790800080b7 0x2031cf3f0001 0x46400040658582 0x1ae091800080cf) (w 0x2039d1d30001 0x4bc00040758faa 0x1e68a1800080ef 0x203dc2df0001)) (q (w 0x1914000407d8292 0x20e0ab80008103 0x2042c55f0001 0x5ac00040879c6e) (w 0xc601880008113 0x2023c0470001 0x12b4000408d82f6 0x1600280108003)))) (q (q (q (w 0x461b8809b00f5 0x4a049c3570979 0x123478b812d00ce 0x7c01381fc80cf) (w 0xb541b5807a812b 0x25e008803f01fa 0x19a01cc19b0071 0x541ee40678baa)) (q (w 0x21c132409980a2 0x102043c02b0102 0x428c0018e1f0d12 0x12240b740038976) (w 0x1060ed84bf2342 0x387c8508b652131 0x1042f780a521ce 0xda48a6820d0c42))) (q (q (w 0x1a9c0ac80890006 0x18f41938035007a 0x101409280290c5e 0x123416a80831dce) (w 0xbbc02a926f011a 0x10bc022803f011e 0xa654d83f48007 0x31a020cb3b0f49)) (q (w 0x11417780890252 0x3743de409b885e 0x1f0c420860308d6 0x11aa04fd2f30196) (w 0x2104851860301d2 0x28697980cb0f86 0x1b8c198814300d1 0x36c0c3831906f6))))))) (q (q (q (q (q (q (w 0x2860508e1e8147 0x26bc4de80051131 0x161ab890b139e 0x1274851909f1411) (w 0x237a052c6d71406 0x54c1ab80a5000a 0xf40b880a325e6 0x10416a8045006e)) (q (w 0xd40948089007e 0x23c21780550092 0x387c850800305de 0x28e05e809e800b) (w 0xd400280a5a5e6 0x428400180550092 0x6485140059c3e 0xd5c0a3883714da))) (q (q (w 0x1a43634019a5e6 0x4bcc50184af0552 0x9dc021846b0dae 0x6470f40438632) (w 0x387a00cd0e70086 0x428400c92f30146 0x5c40028c830c5e 0x12401a803d006e)) (q (w 0xbbc02a804105aa 0x10bc022803f011e 0x1ad430140058006 0x3e41ab817f104a) (w 0x1b5c9798b091c3e 0x37c174800308d6 0x22409490e72142 0x10416a800f0136)))) (q (q (q (w 0xfc177808f085e 0xe02a80050096 0x66c0468039057d 0xe0478003000b) (w 0x6601580870059 0x2e72015c0830119 0x540c3800b0116 0x387a005c0510132)) (q (w 0xeac050800b013e 0x428421782ef0252 0x2e17781390056 0xacc5ce87a11dc1) (w 0x264039801501f2 0xeac03c805100ee 0x14c2c78016802b 0xd44b688a512ba))) (q (q (w 0xa40378182802f 0x3e400b8357056a 0x2284819834a802f 0x5c493893d125a) (w 0x2d1444d4017806a 0xe1446688df16be 0x5c8504029918a 0x2c87380150052)) (q (w 0xcc01a83ab0056 0x23c09c8019005a 0x28ba005c00305de 0x4e4246802b024a) (w 0x5600182ef011e 0x24404588d30309 0x17c00480c1009a 0xc245478265029a))))) (q (q (q (q (w 0x1eba004c2ef0272 0x634037805b01ca 0x2ffc979401788a6 0x18cc00b83390566) (w 0x7f45848e1f04ee 0x640048205001e 0x4a402782e90272 0xbbc00180150092)) (q (w 0x26047842f0016 0x4bcc70f80a32141 0x4e400c8009001f 0xc0058015000e) (w 0x92004c2ef011e 0x34cc229401786ae 0x1ebc19c806f152a 0x2c2470f80f906ae))) (q (q (w 0x2487390a125e6 0xc00582e9002a 0xe02b808f000a 0x1600180210091) (w 0x2606280cd00b1 0x122005c08b0211 0x27469a4015806a 0x18840528019811a)) (q (w 0x9c22980f50012 0x39f2004c2ef021a 0xd4431082131f12 0xac009801903ae) (w 0x428407a8139011a 0x5c584401388a6 0x24873801325e6 0x1bc85083691c3e)))) (q (q (q (w 0x3d4229810d041a 0x23c002800305de 0x2602a8015085e 0x1bc85080931c3d) (w 0x2c06f8b9d25e6 0x2c240078027003e 0x24159848d0076 0xbbc047801500aa)) (q (w 0x260028003022e 0x432005c0391475 0x2c34c803b004e 0x66c047808d0072) (w 0x15c00280030012 0x192c93d92cc8007 0x122002c0fb258e 0xbbc00180050002))) (q (q (w 0xbc0808ef08003 0x189c0368065010a 0xfc022842f18a6 0xbbc001800101f6) (w 0x1a8434e8a02800b 0x1ac58a862716be 0x50400580e506a2 0xacc01d814b046e)) (q (w 0x3d403e806f2142 0x261c00680052312 0xc000805501f6 0x432000c05705de) (w 0x342402e805f018a 0x24748ae814b0dfa 0x10bc0ba807507fe 0xbbc024805500ae)))))) (q (q (q (w 0xc8c18f90e88007 0x2c2403081f4800b 0x6b459c90a31522 0x25400d92f301fe) (w 0x14d40028033022e 0x19c159816d0076 0xc1028da51dce 0xd4031817501be)) (q (w 0x15c31d8049085e 0xbbc0008055011e 0x23c0a583fe800b 0xdac0b0809701ea) (w 0x1407d801100f6 0x7ea000c2ef0002 0x74177803f00fe 0x4262002c0010046))) (q (q (w 0x11ac30186d70ec2 0x20487380071c3e 0xc4023803f2142 0x11c10280050006) (w 0x23c000803105de 0x1c48c4400380ae 0x40188047007e 0x15c177800301f6)) (w 0x1562 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h76 h95 h97 h103 h117 h123 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520702 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3764,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),Z1646,(R (R Z2537 u97 97) u117 117)⟩,⟨⟨Z331,(R Z3926 u76 76),Z331,Z331⟩,(R u82 Z1109 82),(R u98 Z1936 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z554,(R Z4008 u117 117),Z554,Z554⟩,Z1277,(R u98 Z2154 98),Z3017⟩,⟨⟨Z752,(R Z4108 u103 103),Z752,Z752⟩,(R Z1446 u76 76),Z2328,Z3451⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3837,(R u1 Z104 1),(R u1 Z104 1)⟩,Z961,(R u98 Z1740 98),Z2630⟩,⟨⟨Z401,Z3944,Z401,Z401⟩,Z1156,Z2016,Z2904⟩,⟨⟨Z630,Z4032,Z630,Z630⟩,(R u82 Z1319 82),Z2205,(R u127 Z3153 127)⟩,⟨⟨Z780,Z4125,Z780,Z780⟩,(R Z1495 u95 95),Z2361,Z3525⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z998 82),(R u34 Z1810 34),Z2681⟩,⟨⟨(R u65 Z440 65),Z3964,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1202,(R Z2060 u103 103),Z2947⟩,⟨⟨Z659,Z4051,Z659,Z659⟩,Z1370,Z2236,Z3213⟩,⟨⟨Z796,(R Z4143 u117 117),Z796,Z796⟩,Z1516,Z2380,Z3614⟩⟩,⟨⟨⟨Z276,Z3908,Z276,Z276⟩,(R Z1071 u117 117),Z1866,(R u55 Z2716 55)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z3982,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1228,(R Z2112 u97 97),Z2990⟩,⟨⟨Z707,Z4072,Z707,Z707⟩,Z1411,(R Z2275 u76 76),Z3325⟩,⟨⟨(R Z829 u76 76),(R Z4160 u117 117),(R Z829 u76 76),(R Z829 u76 76)⟩,Z1545,Z2463,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z914 82),(R (R Z1656 u95 95) u128 128),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z343,(R Z3931 u76 76),Z343,Z343⟩,(R u82 Z1119 82),(R u98 Z1944 98),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,Z1285,(R u98 Z2161 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z759,(R Z4112 u103 103),Z759,Z759⟩,(R (R Z1469 u31 31) u61 61),Z2332,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,Z965,Z1751,(R Z2643 u119 119)⟩,⟨⟨Z405,Z3950,Z405,Z405⟩,(R Z1176 u95 95),Z2026,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z643,(R Z4038 u103 103),Z643,Z643⟩,(R u82 Z1329 82),Z2214,(R u127 Z3166 127)⟩,⟨⟨Z784,Z4129,Z784,Z784⟩,(R Z1499 u95 95),Z2365,Z3561⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1008 82),(R u34 Z1815 34),Z2691⟩,⟨⟨(R u65 Z447 65),(R Z3969 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,Z2076,Z2957⟩,⟨⟨Z666,Z4056,Z666,Z666⟩,(R (R Z1389 u95 95) u123 123),Z2250,Z3223⟩,⟨⟨Z807,Z4148,Z807,Z807⟩,Z1529,(R u127 Z2420 127),Z3619⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3913 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),Z1887,Z2762⟩,⟨⟨Z518,Z3988,Z518,Z518⟩,Z1235,Z2117,Z2995⟩,⟨⟨Z719,Z4076,Z719,Z719⟩,Z1421,(R (R Z2299 u47 47) u61 61),Z3337⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4165,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,Z1550,Z2470,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3801,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R Z351 u103 103),(R (R Z3935 u76 76) u117 117),(R Z351 u103 103),(R Z351 u103 103)⟩,Z1130,(R u55 Z1961 55),(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z584,Z4019,Z584,Z584⟩,(R u18 Z1290 18),(R (R Z2191 u47 47) u59 59),Z3112⟩,⟨⟨(R Z771 u95 95),Z4117,(R Z771 u95 95),(R Z771 u95 95)⟩,Z1478,Z2341,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),Z1780,Z2655⟩,⟨⟨(R u1 Z414 1),Z3955,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1181 u95 95) u119 119),Z2052,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z648,Z4043,Z648,Z648⟩,Z1337,(R Z2221 u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z788,Z4134,Z788,Z788⟩,Z1504,Z2370,Z3578⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3897,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1012 82),(R u98 Z1836 98),Z2697⟩,⟨⟨Z455,Z3973,Z455,Z455⟩,Z1217,Z2091,(R Z2962 u123 123)⟩,⟨⟨Z670,(R Z4060 u117 117),Z670,Z670⟩,Z1394,Z2257,(R Z3227 u128 128)⟩,⟨⟨Z817,Z4152,Z817,Z817⟩,Z1534,Z2435,Z3639⟩⟩,⟨⟨⟨Z308,(R Z3918 u76 76),Z308,Z308⟩,(R u18 Z1087 18),(R u34 Z1906 34),Z2793⟩,⟨⟨Z524,Z3996,Z524,Z524⟩,Z1260,(R u34 Z2131 34),Z3003⟩,⟨⟨Z723,Z4083,Z723,Z723⟩,Z1429,Z2306,Z3385⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1627 u31 31),(R Z2482 u128 128),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,Z950,(R u98 Z1735 98),Z2604⟩,⟨⟨Z383,(R Z3939 u76 76),Z383,Z383⟩,(R u55 Z1139 55),(R u55 Z1974 55),(R u55 Z2869 55)⟩,⟨⟨Z621,Z4027,Z621,Z621⟩,(R u18 Z1303 18),Z2197,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z776 u95 95),Z4121,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1490,Z2356,Z3493⟩⟩,⟨⟨⟨Z186,Z3864,Z186,Z186⟩,(R u18 Z982 18),Z1799,Z2670⟩,⟨⟨(R u1 Z424 1),Z3959,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1192,Z2056,Z2943⟩,⟨⟨Z654,Z4047,Z654,Z654⟩,(R (R Z1364 u31 31) u59 59),Z2230,Z3208⟩,⟨⟨Z792,Z4138,Z792,Z792⟩,Z1512,Z2376,Z3593⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3902,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1046,(R u98 Z1840 98),(R u55 Z2704 55)⟩,⟨⟨(R Z484 u2 2),Z3977,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1224,Z2102,Z2968⟩,⟨⟨Z694,Z4064,Z694,Z694⟩,Z1403,(R Z2271 u76 76),Z3317⟩,⟨⟨(R Z824 u76 76),Z4156,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1539,(R (R Z2459 u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨Z320,(R Z3922 u76 76),Z320,Z320⟩,(R u18 Z1095 18),(R u34 Z1918 34),(R Z2801 u117 117)⟩,⟨⟨Z531,Z4000,Z531,Z531⟩,Z1267,(R u98 Z2145 98),Z3012⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R Z4104 u103 103),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1442,Z2324,Z3434⟩,⟨(R u82 Z901 82),(R (R Z1631 u31 31) u64 64),(R Z2487 u128 128),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),Z1649,(R (R Z2539 u97 97) u117 117)⟩,⟨⟨Z332,(R (R Z3928 u76 76) u103 103),Z332,Z332⟩,(R u82 Z1113 82),(R u98 Z1937 98),(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z555,Z4010,Z555,Z555⟩,Z1280,(R u98 Z2157 98),Z3071⟩,⟨⟨Z754,(R (R Z4109 u103 103) u117 117),Z754,Z754⟩,Z1447,Z2329,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,(R u98 Z1742 98),Z2636⟩,⟨⟨Z402,Z3945,Z402,Z402⟩,Z1158,Z2019,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z632,Z4033,Z632,Z632⟩,(R u82 Z1323 82),Z2207,(R u127 Z3154 127)⟩,⟨⟨Z781,Z4126,Z781,Z781⟩,(R Z1496 u95 95),Z2362,Z3553⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3875,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z999 82),(R u34 Z1811 34),Z2682⟩,⟨⟨(R u65 Z441 65),Z3965,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1210,Z2064,Z2948⟩,⟨⟨Z660,(R Z4053 u103 103),Z660,Z660⟩,Z1375,Z2240,Z3220⟩,⟨⟨Z797,(R Z4144 u117 117),Z797,Z797⟩,Z1520,(R u127 Z2411 127),Z3615⟩⟩,⟨⟨⟨Z277,Z3909,Z277,Z277⟩,(R Z1072 u117 117),Z1867,(R Z2725 u61 61)⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z3984,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,Z1229,(R Z2114 u97 97),Z2991⟩,⟨⟨Z709,Z4073,Z709,Z709⟩,Z1412,Z2276,Z3327⟩,⟨⟨Z830,(R Z4161 u117 117),Z830,Z830⟩,Z1546,Z2465,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1657 u95 95) u128 128),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R Z348 u103 103),(R Z3932 u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u82 Z1120 82),(R u98 Z1948 98),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R Z559 u76 76),Z4015,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1286,(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z761,(R Z4113 u103 103),Z761,Z761⟩,(R (R Z1470 u31 31) u61 61),Z2333,Z3462⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,Z966,Z1763,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z406,Z3951,Z406,Z406⟩,(R (R Z1177 u95 95) u119 119),Z2029,(R Z2911 u128 128)⟩,⟨⟨Z645,Z4039,Z645,Z645⟩,(R u82 Z1331 82),(R Z2217 u123 123),(R Z3175 u117 117)⟩,⟨⟨Z785,Z4130,Z785,Z785⟩,Z1500,Z2367,Z3572⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),(R u98 Z1826 98),Z2692⟩,⟨⟨(R u65 Z449 65),Z3970,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,Z2077,(R Z2959 u123 123)⟩,⟨⟨Z667,Z4057,Z667,Z667⟩,(R (R Z1390 u95 95) u123 123),Z2252,(R Z3224 u128 128)⟩,⟨⟨Z811,Z4149,Z811,Z811⟩,Z1530,(R u127 Z2424 127),Z3620⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3914,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R (R (R Z1899 u97 97) u103 103) u117 117),Z2767⟩,⟨⟨Z519,Z3991,Z519,Z519⟩,Z1248,(R u34 Z2122 34),Z2997⟩,⟨⟨Z720,Z4077,Z720,Z720⟩,Z1424,(R (R Z2300 u47 47) u61 61),Z3339⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4167,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1551,Z2472,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,Z940,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z363,(R Z3936 u76 76),Z363,Z363⟩,(R u55 Z1133 55),(R u55 Z1964 55),Z2859⟩,⟨⟨Z588,(R Z4022 u103 103),Z588,Z588⟩,(R u18 Z1296 18),(R (R Z2193 u47 47) u59 59),Z3113⟩,⟨⟨(R Z773 u95 95),Z4118,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1480,Z2342,Z3488⟩⟩,⟨⟨⟨Z158,Z3860,Z158,Z158⟩,(R u18 Z972 18),Z1792,Z2656⟩,⟨⟨(R u1 Z415 1),(R Z3956 u117 117),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1182,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z650,Z4044,Z650,Z650⟩,Z1341,(R Z2222 u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z789,Z4135,Z789,Z789⟩,Z1507,Z2371,Z3579⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3899,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1023,(R u98 Z1837 98),Z2699⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,Z1218,Z2093,(R Z2964 u123 123)⟩,⟨⟨Z671,Z4061,Z671,Z671⟩,Z1399,Z2261,(R Z3229 u128 128)⟩,⟨⟨Z818,(R Z4153 u117 117),Z818,Z818⟩,Z1535,(R (R Z2456 u47 47) u64 64),Z3641⟩⟩,⟨⟨⟨Z309,(R Z3919 u76 76),Z309,Z309⟩,(R u18 Z1088 18),(R u34 Z1911 34),Z2794⟩,⟨⟨Z528,Z3997,Z528,Z528⟩,Z1262,(R u34 Z2132 34),Z3004⟩,⟨⟨Z724,Z4085,Z724,Z724⟩,Z1433,Z2309,Z3412⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1628 u31 31) u64 64),(R Z2484 u128 128),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,Z951,(R u98 Z1736 98),(R u55 Z2607 55)⟩,⟨⟨Z387,Z3940,Z387,Z387⟩,(R u55 Z1142 55),(R u55 Z1977 55),Z2897⟩,⟨⟨Z622,Z4028,Z622,Z622⟩,(R u18 Z1305 18),Z2200,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z777,Z4122,Z777,Z777⟩,Z1491,Z2357,Z3496⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3866,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u18 Z983 18),(R u34 Z1800 34),Z2678⟩,⟨⟨(R u1 Z426 1),Z3960,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1196,Z2057,Z2944⟩,⟨⟨Z656,Z4048,Z656,Z656⟩,(R (R Z1366 u31 31) u59 59),Z2231,Z3209⟩,⟨⟨Z793,Z4139,Z793,Z793⟩,Z1513,Z2377,Z3595⟩⟩,⟨⟨⟨Z244,Z3903,Z244,Z244⟩,Z1051,(R u98 Z1841 98),Z2710⟩,⟨⟨Z491,Z3978,Z491,Z491⟩,Z1225,Z2103,Z2977⟩,⟨⟨Z695,(R Z4067 u103 103),Z695,Z695⟩,Z1404,(R Z2272 u76 76),Z3318⟩,⟨⟨(R Z825 u76 76),Z4157,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1540,(R (R Z2460 u47 47) u64 64),Z3697⟩⟩,⟨⟨⟨Z323,(R Z3923 u76 76),Z323,Z323⟩,(R u82 Z1103 82),(R u34 Z1922 34),(R Z2802 u117 117)⟩,⟨⟨Z532,Z4004,Z532,Z532⟩,Z1268,(R u98 Z2148 98),Z3013⟩,⟨⟨(R (R Z749 u31 31) u47 47),(R Z4105 u103 103),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R Z1443 u76 76),Z2325,Z3437⟩,⟨(R u82 Z902 82),(R Z1632 u64 64),Z2488,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3769,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R (R Z1654 u95 95) u128 128),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z334,(R Z3929 u76 76),Z334,Z334⟩,(R u82 Z1114 82),(R u98 Z1942 98),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,Z1282,(R u98 Z2158 98),Z3087⟩,⟨⟨Z755,(R Z4110 u103 103),Z755,Z755⟩,Z1452,Z2330,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3841,(R u65 Z117 65),(R u65 Z117 65)⟩,Z963,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z403,Z3946,Z403,Z403⟩,Z1161,Z2020,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z633,Z4034,Z633,Z633⟩,(R u82 Z1325 82),Z2209,(R u127 Z3162 127)⟩,⟨⟨Z782,Z4127,Z782,Z782⟩,(R Z1497 u95 95),Z2363,Z3559⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3876,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1000 82),(R u34 Z1812 34),Z2683⟩,⟨⟨(R u65 Z443 65),Z3966,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1211,Z2065,Z2955⟩,⟨⟨Z663,Z4054,Z663,Z663⟩,Z1381,Z2241,Z3221⟩,⟨⟨Z805,Z4146,Z805,Z805⟩,Z1527,(R u127 Z2414 127),Z3616⟩⟩,⟨⟨⟨Z282,Z3911,Z282,Z282⟩,(R Z1074 u117 117),Z1872,Z2753⟩,⟨⟨Z512,Z3985,Z512,Z512⟩,Z1231,(R Z2115 u97 97),Z2992⟩,⟨⟨Z713,(R Z4074 u117 117),Z713,Z713⟩,Z1413,Z2285,Z3328⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4163,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,Z1547,Z2466,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R Z349 u103 103),(R Z3933 u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,Z1126,(R u98 Z1949 98),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R Z560 u76 76),Z4016,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1287,Z2166,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z763,Z4114,Z763,Z763⟩,(R (R Z1471 u31 31) u61 61),Z2337,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1764,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u1 Z408 1),Z3952,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1179 u95 95) u119 119),Z2031,Z2912⟩,⟨⟨Z646,Z4040,Z646,Z646⟩,(R u82 Z1332 82),(R Z2219 u123 123),Z3177⟩,⟨⟨Z786,Z4131,Z786,Z786⟩,Z1501,Z2368,Z3574⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3895 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),(R u98 Z1827 98),Z2693⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1215,Z2088,(R Z2960 u123 123)⟩,⟨⟨Z668,Z4058,Z668,Z668⟩,(R (R Z1392 u95 95) u123 123),Z2254,(R Z3225 u128 128)⟩,⟨⟨Z812,Z4150,Z812,Z812⟩,Z1532,(R u127 Z2427 127),Z3632⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3916,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1082 18),(R (R (R Z1901 u97 97) u103 103) u117 117),Z2768⟩,⟨⟨Z521,(R Z3993 u103 103),Z521,Z521⟩,Z1251,(R u34 Z2125 34),Z2998⟩,⟨⟨Z721,Z4078,Z721,Z721⟩,Z1425,(R (R Z2302 u47 47) u61 61),Z3341⟩,⟨(R u82 (R u65 Z859 65) 82),Z1552,Z2476,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,Z948,(R u34 Z1719 34),Z2594⟩,⟨⟨Z369,(R Z3937 u76 76),Z369,Z369⟩,Z1135,(R u55 Z1968 55),(R u55 Z2865 55)⟩,⟨⟨Z590,Z4024,Z590,Z590⟩,(R u18 Z1297 18),(R (R Z2195 u47 47) u59 59),Z3117⟩,⟨⟨(R Z774 u95 95),(R Z4119 u117 117),(R Z774 u95 95),(R Z774 u95 95)⟩,Z1481,Z2343,Z3489⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,(R u18 Z974 18),(R (R Z1794 u97 97) u103 103),Z2664⟩,⟨⟨(R u1 Z417 1),Z3957,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,Z2054,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z651,(R Z4045 u117 117),Z651,Z651⟩,(R Z1362 u31 31),Z2223,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z790,(R Z4136 u117 117),Z790,Z790⟩,Z1509,Z2374,Z3589⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3900,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1025,(R u98 Z1838 98),(R u55 Z2701 55)⟩,⟨⟨Z460,Z3975,Z460,Z460⟩,Z1222,Z2094,Z2965⟩,⟨⟨Z678,Z4062,Z678,Z678⟩,Z1400,Z2266,(R u127 Z3255 127)⟩,⟨⟨Z819,Z4154,Z819,Z819⟩,Z1536,(R Z2457 u47 47),Z3642⟩⟩,⟨⟨⟨Z310,(R Z3920 u76 76),Z310,Z310⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2795⟩,⟨⟨Z529,Z3998,Z529,Z529⟩,Z1264,(R u34 Z2135 34),Z3007⟩,⟨⟨(R Z746 u47 47),(R Z4093 u117 117),(R Z746 u47 47),(R Z746 u47 47)⟩,Z1438,Z2315,Z3417⟩,⟨(R u18 Z894 18),(R (R Z1629 u31 31) u64 64),(R Z2485 u128 128),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3833,(R u1 Z102 1),(R u1 Z102 1)⟩,Z952,(R u98 Z1737 98),Z2623⟩,⟨⟨Z388,Z3942,Z388,Z388⟩,(R u55 Z1145 55),Z2011,Z2898⟩,⟨⟨Z625,(R Z4029 u117 117),Z625,Z625⟩,(R u18 Z1308 18),Z2201,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z778,Z4123,Z778,Z778⟩,Z1493,Z2358,Z3498⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,(R u18 Z985 18),(R u34 Z1802 34),Z2679⟩,⟨⟨(R u65 Z434 65),Z3962,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1199,(R Z2058 u103 103),Z2945⟩,⟨⟨Z657,Z4049,Z657,Z657⟩,(R (R Z1367 u31 31) u59 59),Z2233,Z3211⟩,⟨⟨Z794,Z4140,Z794,Z794⟩,Z1514,Z2378,Z3596⟩⟩,⟨⟨⟨Z247,(R Z3906 u103 103),Z247,Z247⟩,Z1052,Z1854,(R u55 Z2712 55)⟩,⟨⟨Z504,Z3979,Z504,Z504⟩,Z1226,Z2106,Z2978⟩,⟨⟨Z701,Z4069,Z701,Z701⟩,Z1406,(R Z2273 u76 76),Z3321⟩,⟨⟨(R Z826 u76 76),(R Z4158 u117 117),(R Z826 u76 76),(R Z826 u76 76)⟩,Z1541,(R Z2461 u64 64),Z3703⟩⟩,⟨⟨⟨Z328,(R Z3924 u76 76),Z328,Z328⟩,(R u82 Z1107 82),(R u34 Z1924 34),(R Z2804 u117 117)⟩,⟨⟨Z550,Z4006,Z550,Z550⟩,Z1273,(R u98 Z2151 98),Z3015⟩,⟨⟨(R (R Z750 u31 31) u47 47),(R Z4106 u103 103),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R Z1444 u76 76),Z2326,Z3439⟩,⟨(R u82 Z903 82),Z1643,Z2499,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),(R (R Z1655 u95 95) u128 128),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z340,(R Z3930 u76 76),Z340,Z340⟩,(R u82 Z1115 82),(R u98 Z1943 98),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,Z1283,(R u98 Z2160 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z757,(R Z4111 u103 103),Z757,Z757⟩,Z1453,Z2331,Z3458⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,Z964,Z1746,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z404,(R Z3949 u103 103),Z404,Z404⟩,Z1167,Z2021,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z634,Z4035,Z634,Z634⟩,(R u82 Z1328 82),Z2211,(R u127 Z3163 127)⟩,⟨⟨Z783,(R Z4128 u117 117),Z783,Z783⟩,Z1498,Z2364,Z3560⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),(R u34 Z1813 34),Z2690⟩,⟨⟨(R u65 Z446 65),Z3967,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1212,Z2070,Z2956⟩,⟨⟨Z664,Z4055,Z664,Z664⟩,(R Z1388 u95 95),Z2242,Z3222⟩,⟨⟨Z806,Z4147,Z806,Z806⟩,Z1528,(R u127 Z2418 127),Z3618⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,Z1076,Z1875,Z2755⟩,⟨⟨Z513,Z3986,Z513,Z513⟩,Z1234,(R Z2116 u97 97),Z2994⟩,⟨⟨Z718,Z4075,Z718,Z718⟩,Z1414,(R (R Z2297 u47 47) u61 61),Z3333⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4164,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,Z1549,Z2468,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3800,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z922,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R Z350 u103 103),(R Z3934 u76 76),(R Z350 u103 103),(R Z350 u103 103)⟩,Z1129,(R u98 Z1950 98),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R Z562 u76 76),Z4017,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1288,Z2170,Z3111⟩,⟨⟨Z765,Z4115,Z765,Z765⟩,(R (R Z1473 u31 31) u61 61),Z2339,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1769,Z2647⟩,⟨⟨(R u1 Z411 1),Z3954,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1180 u95 95) u119 119),Z2051,Z2922⟩,⟨⟨Z647,Z4041,Z647,Z647⟩,(R u82 Z1334 82),(R Z2220 u123 123),Z3196⟩,⟨⟨Z787,Z4132,Z787,Z787⟩,Z1503,Z2369,Z3575⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3896,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1011 82),(R u98 Z1828 98),Z2696⟩,⟨⟨(R u65 Z452 65),Z3972,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1216,Z2089,(R Z2961 u123 123)⟩,⟨⟨Z669,Z4059,Z669,Z669⟩,(R (R Z1393 u95 95) u123 123),Z2255,(R Z3226 u128 128)⟩,⟨⟨Z813,Z4151,Z813,Z813⟩,Z1533,(R Z2430 u103 103),Z3637⟩⟩,⟨⟨⟨Z300,Z3917,Z300,Z300⟩,(R u18 Z1083 18),Z1905,Z2776⟩,⟨⟨Z522,(R Z3994 u103 103),Z522,Z522⟩,Z1259,(R u34 Z2126 34),Z3001⟩,⟨⟨Z722,(R Z4079 u103 103),Z722,Z722⟩,Z1427,Z2303,Z3355⟩,⟨(R u82 (R u65 Z862 65) 82),Z1606,Z2479,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,Z949,(R u34 (R Z1729 u2 2) 34),(R u55 Z2601 55)⟩,⟨⟨Z372,(R Z3938 u76 76),Z372,Z372⟩,(R u55 Z1136 55),(R u55 Z1970 55),(R u55 Z2866 55)⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,(R u18 Z1299 18),(R (R Z2196 u47 47) u59 59),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z775 u95 95),Z4120,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1482,Z2345,Z3491⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3863,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z981 18),(R (R Z1795 u97 97) u103 103),Z2665⟩,⟨⟨(R u1 Z423 1),Z3958,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1191,Z2055,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z652,Z4046,Z652,Z652⟩,(R (R Z1363 u31 31) u59 59),Z2229,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z791,Z4137,Z791,Z791⟩,Z1510,Z2375,Z3591⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3901,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1038,(R u98 Z1839 98),(R u55 Z2703 55)⟩,⟨⟨Z472,(R Z3976 u117 117),Z472,Z472⟩,Z1223,Z2096,Z2966⟩,⟨⟨Z692,Z4063,Z692,Z692⟩,Z1401,Z2270,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨Z823,Z4155,Z823,Z823⟩,Z1538,(R (R Z2458 u47 47) u64 64),Z3651⟩⟩,⟨⟨⟨Z315,(R Z3921 u76 76),Z315,Z315⟩,(R u18 Z1094 18),(R u34 Z1917 34),Z2799⟩,⟨⟨Z530,Z3999,Z530,Z530⟩,Z1265,(R u34 Z2137 34),Z3010⟩,⟨⟨(R (R Z747 u31 31) u47 47),(R Z4103 u103 103),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R Z1441 u76 76),Z2323,Z3432⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1630 u31 31) u64 64),(R Z2486 u128 128),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3835,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,(R u98 Z1739 98),Z2624⟩,⟨⟨Z400,Z3943,Z400,Z400⟩,(R u55 Z1148 55),Z2013,Z2901⟩,⟨⟨Z628,Z4030,Z628,Z628⟩,(R u82 Z1316 82),Z2203,(R u127 Z3151 127)⟩,⟨⟨Z779,Z4124,Z779,Z779⟩,(R Z1494 u95 95),Z2359,Z3521⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z997 82),(R u34 Z1803 34),Z2680⟩,⟨⟨(R u65 Z437 65),Z3963,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1200,(R Z2059 u103 103),Z2946⟩,⟨⟨Z658,Z4050,Z658,Z658⟩,Z1369,Z2235,Z3212⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,Z1515,Z2379,Z3613⟩⟩,⟨⟨⟨Z262,Z3907,Z262,Z262⟩,Z1063,Z1860,(R u55 Z2713 55)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z3980,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1227,Z2109,Z2989⟩,⟨⟨Z705,Z4070,Z705,Z705⟩,Z1407,(R Z2274 u76 76),Z3324⟩,⟨⟨(R Z828 u76 76),(R Z4159 u117 117),(R Z828 u76 76),(R Z828 u76 76)⟩,Z1542,Z2462,Z3706⟩⟩,⟨⟨⟨Z329,(R Z3925 u76 76),Z329,Z329⟩,(R u82 Z1108 82),(R u98 Z1932 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨Z551,(R Z4007 u117 117),Z551,Z551⟩,Z1274,(R u98 Z2152 98),Z3016⟩,⟨⟨Z751,(R Z4107 u103 103),Z751,Z751⟩,(R Z1445 u76 76),Z2327,Z3445⟩,⟨(R u82 Z906 82),Z1644,Z2511,Z3763⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
