import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2538730 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1179664) (lf 155655) (lf 155655)) (lf 12685025453) (lf 53331750412305) (lf 130307900154029)) (node (node (lf 936845489248239752) (lf 2064508) (lf 936845489248239752) (lf 936845489248239752)) (lf 3825639475) (lf 9003002018649834406036) (lf 1693419987324829752)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 68725718605853) (lf 3309861)) (node (lf 127005875314855) (lf 14564270217) (lf 57731273482279) (lf 3473761))) (node (node (node (lf 13355786375) (lf 128653330300956) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 123709085524113) (lf 132506789224625)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 118761685926038) (lf 1711436585126035516)) (node (lf 18144022454287) (lf 4228309023) (lf 123709890928797) (lf 3162419)) (node (lf 7046897705) (lf 120410282221707) (lf 66528037642343) (lf 3342697))) (node (node (node (lf 11476770955) (lf 1425454) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 133605092925651) (lf 134156727894194)) (node (node (lf 47830836371463) (lf 133056342933606) (lf 47830836371463) (lf 47830836371463)) (lf 1515577) (lf 8120967257) (lf 2040033)) (node (lf 2214846481) (lf 12027664488512367419398) (lf 6376087631) (lf 3260741)) (node (lf 32438747488267) (lf 7315529805) (lf 1080992019110232232) (lf 3506545))) (node (node (node (lf 43433863553039) (lf 119859250413626) (lf 43433863553039) (lf 43433863553039)) (lf 11289920813158069854226) (lf 7852433491) (lf 139104933028083)) (node (lf 5973155873) (lf 33539064487963) (lf 12765570287405265141786) (lf 3383707)) (node (lf 1482925) (lf 5436416071) (lf 15101304993) (lf 3342675)) (node (lf 837765199746654346) (lf 12322848423588720623686) (lf 1941613) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 126453501706256) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 62128917192721) (lf 1135039063399170220)) (node (node (lf 1204243) (lf 126457662455886) (lf 1204243) (lf 1204243)) (lf 7852204085) (lf 48934106488855) (lf 16712016089)) (node (lf 103914654638229) (lf 103916399665309) (lf 53332555702301) (lf 3326247)) (node (lf 127005338427527) (lf 50033081294923) (lf 1612345848116297766) (lf 3162467))) (node (node (node (lf 891803995751907463) (lf 102265185058846) (lf 891803995751907463) (lf 891803995751907463)) (lf 11745444006) (lf 1728595) (lf 64329148555347)) (node (node (lf 116560313360530) (lf 131956025983066) (lf 116560313360530) (lf 116560313360530)) (lf 11437260579666835947542) (lf 53332287348821) (lf 16980484317)) (node (lf 34636696870927) (lf 1679561) (lf 139103053652125) (lf 3408183)) (node (lf 15637749927) (lf 129206509461643) (lf 66527500754985) (lf 3457387))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 1080961229026295952) (lf 133604958691475) (lf 133605831098546)) (node (node (lf 118208171532435) (lf 136355146301546) (lf 118208171532435) (lf 118208171532435)) (lf 66524279136297) (lf 123709622509769) (lf 3187075)) (node (lf 6509830173) (lf 127007486189767) (lf 6375989279) (lf 3211591)) (node (lf 10994520702001000833034) (lf 15906480331) (lf 59930565173323) (lf 3424627))) (node (node (node (lf 25840603750407) (lf 131953878499386) (lf 25840603750407) (lf 25840603750407)) (lf 133602945179827) (lf 6241820693) (lf 139104664576181)) (node (lf 17044376608779) (lf 11584834534455804051482) (lf 14765744338) (lf 3244315)) (node (lf 56628003282983) (lf 7047094345) (lf 1013430876934635680) (lf 3473751)) (node (lf 1417261) (lf 114912858300615) (lf 68726792478797) (lf 3506557)))) (node (node (node (node (lf 1543626759) (lf 138548129792016) (lf 1543626759) (lf 1543626759)) (lf 26941189316623) (lf 114912858316945) (lf 1657386792527921232)) (node (node (lf 5570224147) (lf 136353267253326) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 12617996333166656897046) (lf 1121530463204868280)) (node (lf 846764701413179532) (lf 139100906021021) (lf 123709890977997) (lf 3326251)) (node (lf 1035927981128999046) (lf 58829174300683) (lf 128108608643239) (lf 3342691))) (node (node (node (lf 109962438189190) (lf 119857371365406) (lf 109962438189190) (lf 109962438189190)) (lf 26941189333009) (lf 63227623530515) (lf 1666395641519816754)) (node (node (lf 2080563207) (lf 126458870415456) (lf 2080563207) (lf 2080563207)) (lf 101717107957911) (lf 6510288983) (lf 139104127525053)) (node (lf 86441664369572614550765582) (lf 1630279) (lf 9298167940976811278492) (lf 3359035)) (node (lf 12416524425) (lf 1053955576194228362) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 63225610018867) (lf 133605361344659) (lf 66528306159669)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297269) (lf 1794139) (lf 3285391)) (node (lf 123705863954577) (lf 127008023109831) (lf 53332555735073) (lf 3342667)) (node (lf 129204361732267) (lf 15906611405) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 81605370723237347941498886) (lf 1753174) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 102816619585683) (lf 16443416787) (lf 1135041812513849524)) (node (lf 50029725442067) (lf 103366643826858) (lf 1810525) (lf 3440927)) (node (lf 56628003266567) (lf 14027399367) (lf 194621209362531) (lf 3391835)) (node (lf 4094042157) (lf 13960339654) (lf 13429734148749316948012) (lf 3441023)))) (node (node (node (node (lf 4764917767) (lf 1277980) (lf 4764917767) (lf 4764917767)) (lf 11142112670088899674126) (lf 132506252353743) (lf 16175177937)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 119311441649815) (lf 68727329235005)) (node (lf 990895282651824268) (lf 4228341815) (lf 121510733455517) (lf 3440943)) (node (lf 3825541159) (lf 120410416455883) (lf 127558852821158) (lf 3506535))) (node (node (node (lf 5033287691) (lf 131951999451166) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 12470404365078758055954) (lf 134706483716275)) (node (node (lf 30238650327059) (lf 136354475212896) (lf 30238650327059) (lf 30238650327059)) (lf 101167352135830) (lf 6510288981) (lf 2072825)) (node (lf 10738720918) (lf 56630687948871) (lf 6510338135) (lf 3547567)) (node (lf 1400875) (lf 5436448843) (lf 136904835915945) (lf 3375473))) (node (node (node (lf 17043571204103) (lf 138550679928886) (lf 17043571204103) (lf 17043571204103)) (lf 63225878470707) (lf 1089990970954113170) (lf 68727597867061)) (node (lf 963870386419851410) (lf 136351858475176) (lf 50033349713947) (lf 3449251)) (node (lf 123156108116112) (lf 963883583378350214) (lf 12986944728738332016672) (lf 3457359)) (node (lf 102816082649227) (lf 44535523139655) (lf 129758144512202) (lf 3424633))) (node (node (node (lf 97317584773261) (lf 1917034) (lf 97317584773261) (lf 97317584773261)) (lf 837769598330101906) (lf 14564368533) (lf 66528306077753)) (node (lf 50029859659795) (lf 103366643826858) (lf 53332555816989) (lf 3178789)) (node (lf 100617059377319) (lf 14564335817) (lf 16242229475) (lf 3318163)) (node (lf 11879686315) (lf 62127843434573) (lf 132507057873101) (lf 85771570872336))))) (node (node (node (node (node (lf 155659) (lf 113259361976336) (lf 155659) (lf 155659)) (lf 11879686285) (lf 62127843434513) (lf 1135039063399416012)) (node (node (lf 936845490254913676) (lf 117661569302606) (lf 936845490254913676) (lf 936845490254913676)) (lf 4094074931) (lf 1761367) (lf 16712114393)) (node (lf 1286173) (lf 33539064438813) (lf 68725987057749) (lf 3326245)) (node (lf 127004935774343) (lf 15638012041) (lf 57731273252903) (lf 3490145))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 132506252353681) (lf 16174948529)) (node (node (lf 14161436819) (lf 123159932829786) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 118761685827734) (lf 16980549869)) (node (lf 18144022421519) (lf 4228243487) (lf 123709890863261) (lf 3277107)) (node (lf 11879653543) (lf 129206375243915) (lf 62129454243913) (lf 3359083))) (node (node (node (lf 13624254603) (lf 123156980039726) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 118211795902611) (lf 134156727763122)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 3825655861) (lf 8120901705) (lf 1974497)) (node (lf 6509830175) (lf 12027736546106405347334) (lf 6376087583) (lf 3293509)) (node (lf 58827831894059) (lf 7315628109) (lf 1117020816129196200) (lf 3539313))) (node (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 11289920815357093109778) (lf 6241853525) (lf 136905641320661)) (node (lf 10330573028833030750228) (lf 33539064422427) (lf 121510733439179) (lf 3162383)) (node (lf 12081004712) (lf 5973286983) (lf 15101272273) (lf 3359063)) (node (lf 1053944579064430763) (lf 12322848423588720623630) (lf 68727060930667) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 128652524994576) (lf 1204363) (lf 1204363)) (lf 15906218125) (lf 101553901350691461298487368) (lf 1974385)) (node (node (lf 1812111379) (lf 128656685744206) (lf 1812111379) (lf 1812111379)) (lf 7852236853) (lf 47834326425623) (lf 16712016057)) (node (lf 121506840682637) (lf 139100906021045) (lf 68725987057693) (lf 3162411)) (node (lf 127005875298439) (lf 58829979623499) (lf 1612345848116068390) (lf 3228003))) (node (node (node (lf 92918464454791) (lf 1294366) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 50033618231379) (lf 64329148424243)) (node (node (lf 116560313417877) (lf 133055537627226) (lf 116560313417877) (lf 116560313417877)) (lf 11437260579666835849238) (lf 66526426882133) (lf 16980484285)) (node (lf 34636696838159) (lf 1745097) (lf 9298167940976811344076) (lf 3424567)) (node (lf 12416589993) (lf 129207314768011) (lf 66528037642281) (lf 3506539))) (node (node (node (lf 95117487743115) (lf 117659958689846) (lf 95117487743115) (lf 95117487743115)) (lf 1080961228892078224) (lf 133605361377491) (lf 2007157)) (node (node (lf 118209782145171) (lf 138554169589866) (lf 118209782145171) (lf 118209782145171)) (lf 8120639543) (lf 136904298930391) (lf 3195139)) (node (lf 6509830161) (lf 113812943986823) (lf 1843297) (lf 3342663)) (node (lf 10994736881380184383498) (lf 13758980237) (lf 59930564976683) (lf 3473779))) (node (node (node (lf 43432789794823) (lf 136351925076026) (lf 43432789794823) (lf 43432789794823)) (lf 102816485367955) (lf 7852433429) (lf 134706483601589)) (node (lf 32437673631771) (lf 11584834534455803985946) (lf 14765744330) (lf 3326235)) (node (lf 56628540153895) (lf 5436416009) (lf 1859683) (lf 3490135)) (node (lf 3288703019) (lf 114363102478534) (lf 68726792478765) (lf 3359103)))) (node (node (node (node (lf 2617368583) (lf 86871887822876) (lf 2617368583) (lf 2617368583)) (lf 25841409253391) (lf 123709085573321) (lf 1657386792527921200)) (node (node (lf 3422773267) (lf 138552290541646) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 12617996333166656798742) (lf 2072701)) (node (lf 990879889489035404) (lf 139100905906333) (lf 139103322218715) (lf 3457325)) (node (lf 1035927981531652230) (lf 58829979607051) (lf 128108608413863) (lf 3359079))) (node (node (node (lf 1138699) (lf 123155906297886) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 3691241495) (lf 128657893703776) (lf 3691241495) (lf 3691241495)) (lf 101717107859607) (lf 66526426882121) (lf 1139544861982818492)) (node (lf 86441664369572064459407374) (lf 47834058006599) (lf 9298154428528259072156) (lf 3391803)) (node (lf 15637881001) (lf 1053962173263995018) (lf 132506789404873) (lf 3309933))) (node (node (node (lf 918828891648401546) (lf 128655075131446) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878454323) (lf 981902380739747986) (lf 68727329415253)) (node (node (lf 118209782145159) (lf 138554706460786) (lf 118209782145159) (lf 118209782145159)) (lf 136901614297257) (lf 51133398278219) (lf 3293443)) (node (lf 123705863938193) (lf 118211393151111) (lf 12986944728738600517712) (lf 3359055)) (node (lf 102815948431499) (lf 14832738445) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 1187857) (lf 1785946) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 14295916693) (lf 1135043461982617780)) (node (lf 32437539397643) (lf 103366643826858) (lf 53332555817045) (lf 3473695)) (node (lf 56628540137479) (lf 14564270279) (lf 194621209395299) (lf 3473755)) (node (lf 7315267629) (lf 13893189830) (lf 13429788191944845393964) (lf 3473791)))) (node (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 11142112670088899641358) (lf 123709085573265) (lf 16175177905)) (node (node (lf 12013707411) (lf 128657222615126) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 118211661586583) (lf 1711436585663037532)) (node (lf 8117414157133615890572) (lf 4228341807) (lf 139103053766861) (lf 3457327)) (node (lf 7046766631) (lf 129206509478091) (lf 127558852591782) (lf 3178857))) (node (node (node (lf 2885902347) (lf 136350046027806) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 12470512451469814947858) (lf 134706483585203)) (node (node (lf 47830836371475) (lf 138553498501216) (lf 47830836371475) (lf 47830836371475)) (lf 828762948696850582) (lf 8120901717) (lf 2072817)) (node (lf 1302678) (lf 47834057990151) (lf 6510338127) (lf 3178821)) (node (lf 32438747504683) (lf 6241755211) (lf 128108608430249) (lf 3441009))) (node (node (node (lf 43431850270727) (lf 1523770) (lf 43431850270727) (lf 43431850270727)) (lf 63225610002451) (lf 1744981) (lf 13724918087124272185396)) (node (lf 963870385950048390) (lf 136351858458792) (lf 12765570287955625001034) (lf 3482023)) (node (lf 160532187676712) (lf 1035941177416278150) (lf 15101305049) (lf 3490127)) (node (lf 129205167055019) (lf 44535523139599) (lf 129758144512170) (lf 3449251))) (node (node (node (lf 114910844690577) (lf 1966192) (lf 114910844690577) (lf 114910844690577)) (lf 1089971177462849682) (lf 16443482325) (lf 1693419988130267224)) (node (lf 32437673615371) (lf 12550815914) (lf 68725718605909) (lf 3195173)) (node (lf 96218610196615) (lf 15638077641) (lf 16242262243) (lf 3375457)) (node (lf 12684992683) (lf 53331750412361) (lf 132507057873069) (lf 86871082516496))))) (node (node (node (node (node (lf 141838208024582) (lf 119856431841296) (lf 141838208024582) (lf 141838208024582)) (lf 15906250925) (lf 62128917192781) (lf 1080994218401956012)) (node (node (lf 936845490254913672) (lf 119860592590926) (lf 936845490254913672) (lf 936845490254913672)) (lf 7852171315) (lf 48934106587207) (lf 16712114361)) (node (lf 33537319477275) (lf 68723570860077) (lf 53332555767837) (lf 3211559)) (node (lf 100617059360903) (lf 8560262142083443769480) (lf 56631493189671) (lf 3514795))) (node (node (node (lf 13355901063) (lf 138548935098396) (lf 13355901063) (lf 13355901063)) (lf 11812593834) (lf 8855446076609906966728) (lf 1085497268139327664)) (node (node (lf 945853788350218387) (lf 126458467762266) (lf 945853788350218387) (lf 945853788350218387)) (lf 30239992635415) (lf 118211594469526) (lf 16980549853)) (node (lf 17044242358287) (lf 630857) (lf 139103322218653) (lf 3309875)) (node (lf 12416524455) (lf 129207314800843) (lf 62129454243881) (lf 3391851))) (node (node (node (lf 13624500363) (lf 102266795671606) (lf 13624500363) (lf 13624500363)) (lf 1080961229026328744) (lf 133605361361107) (lf 1099011914909499570)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 66524279136309) (lf 123709622509781) (lf 138555110064352)) (node (lf 53328528793617) (lf 12027736550504451858438) (lf 6376054863) (lf 3342661)) (node (lf 58827026554891) (lf 14027432139) (lf 1117024664621220008) (lf 3359091))) (node (node (node (lf 43432789794827) (lf 126456320278586) (lf 43432789794827) (lf 43432789794827)) (lf 102816619602099) (lf 7852466261) (lf 136905641320629)) (node (lf 10330573028833030750216) (lf 32439015923739) (lf 120960977617098) (lf 3244303)) (node (lf 1368103) (lf 7047028807) (lf 15101272225) (lf 3408215)) (node (lf 1053937981860438154) (lf 12322848423588720590862) (lf 62129722712141) (lf 3391869)))) (node (node (node (node (lf 9799024774) (lf 131951059927056) (lf 9799024774) (lf 9799024774)) (lf 1433647) (lf 123709085573325) (lf 62129722695761)) (node (node (lf 1812127763) (lf 131955220676686) (lf 1812127763) (lf 1812127763)) (lf 7852171285) (lf 12617996333166656897094) (lf 16711884985)) (node (lf 121508719763613) (lf 103916399599773) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 819750800968704134) (lf 58829979639883) (lf 1612345298024710182) (lf 3260771))) (node (node (node (lf 110510650499207) (lf 113260301500446) (lf 110510650499207) (lf 110510650499207)) (lf 26941189365777) (lf 63227757764691) (lf 63228563054643)) (node (node (lf 1237015) (lf 136354072559706) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 53332287348809) (lf 16980353213)) (node (lf 86441664369572614550798358) (lf 1745101) (lf 8265136760400524181660) (lf 3506487)) (node (lf 11879653513) (lf 1053962173398221003) (lf 13282160193960348811304) (lf 3539307))) (node (node (node (lf 112710479093899) (lf 119858981978166) (lf 112710479093899) (lf 112710479093899)) (lf 1466419) (lf 120410953375891) (lf 68727597867123)) (node (node (lf 100615985488007) (lf 133057014022256) (lf 100615985488007) (lf 100615985488007)) (lf 8120639541) (lf 136903762043081) (lf 3227907)) (node (lf 88521357631633) (lf 127008023060679) (lf 53332555800657) (lf 3162443)) (node (lf 102816082665643) (lf 14832771277) (lf 1630362445917470794) (lf 3506547))) (node (node (node (lf 43433863536647) (lf 138550948364346) (lf 43433863536647) (lf 43433863536647)) (lf 133603213615283) (lf 14564368595) (lf 1135043461982863540)) (node (lf 50029859676187) (lf 11584834533905444192282) (lf 120960977617098) (lf 3359007)) (node (lf 30239724199943) (lf 7047159881) (lf 63229100089443) (lf 3539287)) (node (lf 4094009387) (lf 114363102478534) (lf 68727060930637) (lf 3383707)))) (node (node (node (node (lf 4764852231) (lf 100066027552796) (lf 4764852231) (lf 4764852231)) (lf 34637770711055) (lf 132505178595529) (lf 1657386792527724592)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 12617996332616565440534) (lf 68727329366109)) (node (lf 990895282853224596) (lf 1135011022429913260) (lf 123709890977949) (lf 3359023)) (node (lf 1384489) (lf 12175328513094859710474) (lf 127008828350631) (lf 3424615))) (node (node (node (lf 1812062219) (lf 126454441230366) (lf 1812062219) (lf 1812062219)) (lf 62125695688721) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 5838725143) (lf 131956428636256) (lf 5838725143) (lf 5838725143)) (lf 100617327796375) (lf 8120901719) (lf 778303)) (node (lf 10738720918) (lf 56630151028807) (lf 9298167940976408625308) (lf 3522875)) (node (lf 15637749897) (lf 1053962173398212746) (lf 132506789404841) (lf 3342701))) (node (node (node (lf 918828892453707914) (lf 131953610063926) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225475784723) (lf 1089988771796639890) (lf 68727329415221)) (node (node (lf 819742003734659206) (lf 138555109113976) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717040857256) (lf 51133398278171) (lf 3326211)) (node (lf 123156108132508) (lf 127007486173319) (lf 12986944728738600517664) (lf 3408207)) (node (lf 129205167038635) (lf 15906480269) (lf 130307900137643) (lf 3252619))) (node (node (node (lf 44531361898509) (lf 1835104) (lf 44531361898509) (lf 44531361898509)) (lf 133602945163411) (lf 14832836821) (lf 2039929)) (node (lf 50031738724379) (lf 12617998514) (lf 53332555817037) (lf 3490079)) (node (lf 10847144907794660253702) (lf 15638012103) (lf 133606435250403) (lf 3490139)) (node (lf 7315365933) (lf 1712209) (lf 13429788193594314162220) (lf 3506559)))) (node (node (node (node (lf 10134560903) (lf 119857237147676) (lf 10134560903) (lf 10134560903)) (lf 11142112669538808283150) (lf 132505178595473) (lf 16175145169)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 118761685926086) (lf 1711436585663037500)) (node (lf 1302559) (lf 4228341791) (lf 121510733389981) (lf 3506479)) (node (lf 3825606697) (lf 113813212455051) (lf 127008761233574) (lf 3211625))) (node (node (node (lf 5033385995) (lf 138549069316126) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 12470512453668838203410) (lf 133605898215603)) (node (node (lf 47832446984211) (lf 128658296356966) (lf 47832446984211) (lf 47832446984211)) (lf 101167352037526) (lf 66526963769417) (lf 2072801)) (node (lf 1318945) (lf 56630151012359) (lf 6510338079) (lf 3195205)) (node (lf 58827026571307) (lf 7315497035) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 25840603766799) (lf 113262180548666) (lf 25840603766799) (lf 25840603766799)) (lf 63225878437907) (lf 5973385299) (lf 13724936101522781667380)) (node (lf 963870386419851398) (lf 1531963) (lf 12765570287955625000986) (lf 3514795)) (node (lf 1417385) (lf 1035945575462789254) (lf 15101305041) (lf 3211601)) (node (lf 129204361715851) (lf 44535523106831) (lf 129758144315562) (lf 3539321))) (node (node (node (lf 792721505079361672) (lf 1982578) (lf 792721505079361672) (lf 792721505079361672)) (lf 1089973376486105234) (lf 14832803989) (lf 1693419988130267192)) (node (lf 50029859659787) (lf 1548349) (lf 51133398294557) (lf 3227941)) (node (lf 127005338443943) (lf 14027399305) (lf 1892455) (lf 3408225)) (node (lf 11611234445) (lf 44535523123217) (lf 139104127639757) (lf 100065222246416))))) (node (node (node (node (node (lf 1138823) (lf 123154966773776) (lf 1138823) (lf 1138823)) (lf 12684992653) (lf 62128917192777) (lf 1135037413930401964)) (node (node (lf 7674638256168252833928) (lf 123159127523406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 48934106587159) (lf 136905641107641)) (node (lf 51131384569883) (lf 68723570860061) (lf 68725987057741) (lf 3309863)) (node (lf 127005875364007) (lf 1663051) (lf 1612345848116297798) (lf 3539297))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 11812593830) (lf 8855446076609772716176) (lf 1990771)) (node (node (lf 117108525670547) (lf 128657491050586) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579666835947558) (lf 1777753) (lf 16980549821)) (node (lf 34636696870935) (lf 178126521466952) (lf 139103053717661) (lf 3359031)) (node (lf 11342766217) (lf 120410416439435) (lf 66527500755017) (lf 3441003))) (node (node (node (lf 111062084059275) (lf 1490998) (lf 111062084059275) (lf 111062084059275)) (lf 1080961229026328720) (lf 120410819158163) (lf 1099011914909499570)) (node (node (lf 100615985488019) (lf 131957099724906) (lf 100615985488019) (lf 100615985488019)) (lf 3825655849) (lf 136903762043093) (lf 3162371)) (node (lf 2214830097) (lf 118211393167559) (lf 6376054815) (lf 3162439)) (node (lf 58827831861259) (lf 14832738507) (lf 1925227) (lf 3391859))) (node (node (node (lf 43433863536651) (lf 128655343566906) (lf 43433863536651) (lf 43433863536651)) (lf 100617462112403) (lf 7852499029) (lf 139104664576213)) (node (lf 17044376608787) (lf 11584834534455804051498) (lf 120960977617098) (lf 3522841)) (node (lf 30239724216359) (lf 5973352521) (lf 15101206689) (lf 3424599)) (node (lf 1053944578930204810) (lf 12322848423038629232654) (lf 62129722712109) (lf 3416479)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 26941189349391) (lf 132505178595533) (lf 62129722695729)) (node (node (lf 3422740499) (lf 133054732320846) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 103366625961301253300994070) (lf 136904835801273)) (node (lf 121508719730829) (lf 139100906021037) (lf 123709890978005) (lf 3309867)) (node (lf 1035923583082487942) (lf 50033081278475) (lf 128108608643271) (lf 3309923))) (node (node (node (lf 109960827576454) (lf 117658348077086) (lf 109960827576454) (lf 109960827576454)) (lf 62125695688749) (lf 63228026200147) (lf 1666395641519816786)) (node (node (lf 2080563219) (lf 138553095848026) (lf 2080563219) (lf 2080563219)) (lf 101717107957927) (lf 66526963769431) (lf 139104664395965)) (node (lf 86441664369572614550798350) (lf 14228750536) (lf 9298167940976811344028) (lf 3522871)) (node (lf 15637815465) (lf 981897982156300426) (lf 13282196226605859799080) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 123157516910646) (lf 95118293082253) (lf 95118293082253)) (lf 32439284441139) (lf 133605092909203) (lf 66528306159701)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (lf 8120639529) (lf 1117015867454554312) (lf 3260675)) (node (lf 123705863954589) (lf 118210990497927) (lf 53332555800609) (lf 3244363)) (node (lf 96218878664843) (lf 15906513101) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 43433863667727) (lf 1687630) (lf 43433863667727) (lf 43433863667727)) (lf 133602810945683) (lf 14832804051) (lf 1117027414004367540)) (node (lf 32437539397651) (lf 103916399648939) (lf 14698561738) (lf 3408159)) (node (lf 56628540203047) (lf 7047028745) (lf 194620672491619) (lf 3359067)) (node (lf 7315234859) (lf 13960339658) (lf 68727060930605) (lf 3408255)))) (node (node (node (node (lf 2617434119) (lf 102265050841116) (lf 2617434119) (lf 2617434119)) (lf 11142112670088899674150) (lf 114912858284177) (lf 1657386792259289136)) (node (node (lf 5570453523) (lf 123159664394326) (lf 5570453523) (lf 5570453523)) (lf 12685090997) (lf 119311441748119) (lf 68727329366077)) (node (lf 990895282853224588) (lf 1135011022027194524) (lf 139103053766869) (lf 3408175)) (node (lf 3288670247) (lf 12175328519691929477130) (lf 127558852821190) (lf 3457383))) (node (node (node (lf 2885804043) (lf 128653464518686) (lf 2885804043) (lf 2885804043)) (lf 62125695672337) (lf 63227757748243) (lf 134706483716307)) (node (node (lf 5838921751) (lf 133055940280416) (lf 5838921751) (lf 5838921751)) (lf 101167352135846) (lf 66526963769429) (lf 25636356158)) (node (lf 1310879) (lf 56630687899719) (lf 6510338139) (lf 3350935)) (node (lf 8560118009301034123400) (lf 1679437) (lf 136904835915977) (lf 3285391))) (node (node (node (lf 918828892453732493) (lf 136351656640566) (lf 918828892453732493) (lf 918828892453732493)) (lf 32439284424723) (lf 1089990970819895442) (lf 68727597867093)) (node (lf 963857191810515078) (lf 136351858475188) (lf 51133398212635) (lf 3350935)) (node (lf 123156108132496) (lf 127008023044231) (lf 12986944728738600452128) (lf 3440975)) (node (lf 129204227498123) (lf 1695823) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 44533509398543) (lf 1884262) (lf 44533509398543) (lf 44533509398543)) (lf 133603213598867) (lf 16443449557) (lf 66528306077785)) (node (lf 32437673615379) (lf 12617998506) (lf 68725987057755) (lf 3522847)) (node (lf 10847144912192706764806) (lf 13490512009) (lf 15705358563) (lf 3244381)) (node (lf 90673421238059478307651596) (lf 53331750412365) (lf 139104396091627) (lf 3539327)))) (node (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (lf 97318524510375) (lf 123709085556881) (lf 16175145137)) (node (node (lf 12013723795) (lf 136353804124246) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 972895731106496662) (lf 1711436585662906428)) (node (lf 18144022454295) (lf 4228309039) (lf 139103053766813) (lf 3522863)) (node (lf 7046832169) (lf 129207314784459) (lf 1908841) (lf 3309929))) (node (node (node (lf 5033517067) (lf 100067235512366) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 120410953392339) (lf 134156727894226)) (node (node (lf 30238650327047) (lf 131956831289446) (lf 30238650327047) (lf 30238650327047)) (lf 100617260679318) (lf 6510288969) (lf 2040049)) (node (lf 2214846493) (lf 56630687883271) (lf 6376087639) (lf 3227973)) (node (lf 58827831877675) (lf 6241787981) (lf 136904835670185) (lf 3482023))) (node (node (node (lf 43432789811215) (lf 117660227125306) (lf 43432789811215) (lf 43432789811215)) (lf 11289668611578937106450) (lf 6241820755) (lf 13724936103172250435636)) (node (lf 5973155863) (lf 33539064487979) (lf 12765570287955624935450) (lf 3547567)) (node (lf 1482921) (lf 1646665) (lf 123709890896033) (lf 3162451)) (node (lf 129205167022219) (lf 43435743043599) (lf 129207784521898) (lf 3187075))) (node (node (node (lf 936836693155217544) (lf 2031736) (lf 936836693155217544) (lf 936836693155217544)) (lf 1482805) (lf 16443416725) (lf 1693419988130136120)) (node (lf 50031738740763) (lf 33539064504349) (lf 68725718605901) (lf 3260709)) (node (lf 100616656707719) (lf 15638143177) (lf 57731273482311) (lf 3440993)) (node (lf 15906218155) (lf 62128917192783) (lf 139104127639725) (lf 102264245534736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x210a46bc44b0939 0x2102421c807046a 0x236e40088d9846a 0x23761ff853b07c1) (w 0xfba46fc379065d 0x862470c3f306e2 0x1fb43c948e380ba 0x1bb63f686ec91cb)) (q (w 0x22e238cc7db0e31 0x22d2473c8b10b42 0xfba474c8cf0982 0x130445848eb8822) (w 0x1f6c3ec48ed9186 0x1f643ed87ba91df 0x218a479c61711e3 0x15d42cb48f581fe))) (q (q (w 0x23e61bd83f091ef 0x1dfa38ac7ed0e29 0x15643ec88fb8fb6 0x23fe2d0867a91fb) (w 0x4c4480c6ed0ef5 0x24163fa86b69207 0x242637a89078dba 0x1fac35b490b8262)) (q (w 0x243e3eb890d8dc2 0x1dea488c7ed0fad 0x1fb43f549138fda 0x245e35b89158ef6) (w 0x23943eb49198ab2 0x168447f85871237 0x1cc63f68730923b 0x16343cbc6db0f2d)))) (q (q (q (w 0x24860d282b8923f 0x6940b181d1031d 0x165a491c2bf0572 0x23fa492c34911f2) (w 0x1f5c33e4927921e 0x244439349298dc2 0x24ae1d284e49223 0x1392496c1a90b89)) (q (w 0xf1446f492f8896 0x32499c3f11263 0xd1c1a9832f073a 0x1fac3f687b8926b) (w 0x24e620b832e926f 0x23841ae493b8822 0x1b7c37b493d87e6 0x19241d284528def))) (q (q (w 0xe6c49c493f8bb2 0x1ec249cc3f307e2 0xc9c2f9873f0faa 0x25060ed82288be7) (w 0x5bc10b4943830a 0x23ce47988fe928b 0x17624a3c2730571 0x1a8c1d284e50c6e)) (q (w 0x1c543dc49498d4a 0x252e13982f28e2b 0x1bca487c90f0cfd 0xfca4a6c71b0f7e) (w 0x59415f494f8662 0xc6435b49518b1a 0xbd44a9c84710b6 0x192400480a11246))))) (q (q (q (q (w 0x254a491c5db127e 0x156249fc27504ee 0x20044a9c4090296 0x341a589559272) (w 0x1fac3bf8923127e 0x1f5c3ec86e10db2 0x1a9c325887711fe 0x14dc35d887b0cd2)) (q (w 0xcbc1d4894910e6 0x21e435185d90736 0x21fc25784830cce 0x249435e88750d72) (w 0x1a8c2ec839b065e 0x2552491c66710f2 0x23fc3ec86d90efe 0x23e42cb88770982))) (q (q (w 0xcbc4918871068e 0x1a8c32585d90736 0x21fc35d887b0cce 0x252443985370d72) (w 0x23e635e887510f2 0x2362491c31b1081 0x102430b822b044e 0x16240b289391002)) (q (w 0x1b8436c87930f76 0x24743eb87d90662 0x16842b5864b11fe 0x23e42ba88770982) (w 0x21d443c887b10fe 0x199c35e86bb0d72 0x1eee190882a8f27 0x3fc09747d9908e)))) (q (q (q (w 0x23e649983f291b3 0x6042cd81b3056d 0x24960e18218923b 0x3249cc1890b35) (w 0xd44452493f84ee 0x106c1f84949912a 0x1c863ef872092ab 0x255e0ad82610df2)) (q (w 0x170a4acc0d10275 0x19ca4adc3750b26 0xc0434e495d8536 0x16ac309495f8cb2) (w 0xde425145ab8466 0x2534097496186e2 0x50c059813092c7 0xa3c13c49658642))) (q (q (w 0x21d4289888092cf 0x11b4498496990e6 0x25ae0c385989263 0x210442388770b62) (w 0x22ea4b6c87f10f6 0xc4442d496f8d76 0x1f9c3be49719102 0xc4417a49738fca)) (q (w 0x25de3c2878292eb 0x1d6a3acc7bf0eb1 0x1c7638e875b8f0a 0x155a36cc6d90e55) (w 0x1fb43b749799202 0x1cca4bec77b12f7 0x2606377897f8fce 0x1d124c1c97b0fc5)))))) (q (q (q (q (q (w 0x261638183270dae 0xfaa4c3c413065d 0x14444c3498986a2 0x1fc63f886b6930f) (w 0x13aa4c5c3a710dd 0x263e28d898d8732 0xaaa4c8c6db0e35 0x14e443849938582)) (q (w 0x1034197499590ea 0x21c24ccc86f132f 0x1c9a4cdc82b0a8e 0x1b74396499d8fda) (w 0x1d9a4cfc6f50556 0x268e37889a18fb6 0x1fb43b149a58926 0x1bc24d4c7d7134f))) (q (q (w 0x1b7c3e149ab8db2 0xc7441549ad8c2e 0x1c6c3df87f2935f 0x26c610d871b8d6e) (w 0x1d5a4d9c6df0e3d 0x61c15f47579342 0x146e28d832e936b 0x213c42584af10ad)) (q (w 0x26e64d3877a936f 0x1bd24ddc7e70fc9 0x1b4439146dd8dba 0xc9a368c6ff04c6) (w 0x1b5c38146f58e76 0x1d8c24946d782b6 0x26f61d384ea8e07 0x324dfc49b07e5)))) (q (q (q (w 0x113425049c183b2 0x271618f88409387 0x176a4e3c1db0bb9 0x31c09a49c98aea) (w 0x273628984e89397 0x1dec4e7c7ed0ea5 0x274e3f3877093a3 0x15d432449d58eca)) (q (w 0x2766316858c93af 0x1da24edc7590de5 0x124c2c589dd8f2e 0x1c6638c872a93bf) (w 0xfba395c9a50261 0x34197839d081a 0x27861d384e4934b 0x8a24f1c1870b35))) (q (q (w 0xd7402289e5830e 0x22924f3c3f107de 0x8a24f4c8c10866 0x168443d49eb83b2) (w 0x27b636086c310fe 0x27be41583231081 0x269621f844d1349 0x20da4f8c5a10b15)) (q (w 0x15b445949f38ada 0x27de0ec822493eb 0xc8c10d894d0261 0x27ee22184a093f3) (w 0xae23fac7850fe9 0x1b6c3de49fd84e2 0x22ec28088a28db7 0xf3c30447bd903e))))) (q (q (q (q (w 0xcac196842693ff 0x280e3f687a29403 0x23c43404a058fae 0x281e1aa83f091e3) (w 0x282618381c305d5 0xb5e16c815f05ad 0xeca16cc7db0f91 0x10403e47c9878a)) (q (w 0x1f163f687c49417 0x13a427783c70761 0x283e1a98028941b 0x2846426816f1149) (w 0x1ca2509ca030fc5 0x1a0250ac7c70fce 0x3240064a178fae 0xfc250dc0cf1433))) (q (q (w 0xa5c17a4a1d87ea 0x1c641534a1f851e 0x1ad412c81c3043a 0x28863ef86c68e33) (w 0x288e0ad80050df2 0x19fa512c1bd038a 0x193441d4a278982 0x1f1e3f387c69453)) (q (w 0x1ad43188a150551 0x28ae488867e942b 0x1632516c1c30439 0x28a441e4a2f82ca) (w 0x1b2436380049453 0x1b26063800c8d8f 0x1e8c2e84a31819a 0x941f847a38dc2)))) (q (q (q (w 0x28d632686329467 0x28de15589110d01 0x127a51cc1f903cd 0x10541974a3b8662) (w 0x1b7e36f8734947b 0x4ea39ac2cb144d 0x5bc2c64a27815a 0x1cc639887e2947f)) (q (w 0xfca520c50b0d35 0x16843404a43874a 0x17de2fb85da948b 0x185a523c1b90451) (w 0x1ac42ec48f191e2 0x145e28b851a8d63 0x1c6228dc44d09dd 0x1efc3d4471982de))) (q (q (w 0x7ec10082249493 0x29360d182249497 0x1f9c3d24a4f8322 0x294620a83f08f4b) (w 0xb9a529c56d0ba5 0x1c5410c4a558dbe 0x1cec3ef875e8e2b 0x1d363ef874c8ebf)) (q (w 0x13ba4c3c50f130d 0x5941554a57874a 0x296e2f186a094b3 0x1444197841307dd) (w 0x21ba52ec4eb0a1e 0x29744ca4a5f87e6 0x14fc439854510de 0x2842744a5d90e2))))))) (q (q (q (q (q (q (w 0x298609b813b0ac2 0x159c1f84a63801a 0x298c01180270272 0x29741d3899b132a) (w 0x14fc439854510de 0xb2c43f4a5d90e2 0x2996011813a94c7 0x12841a384c5065d)) (q (w 0x342268a67894a 0x150c43983a70732 0xe9c4394a699056 0x32c415800d0a86) (w 0xdcc1ad4a6b81a2 0x20aa536c4a50942 0x21bc2a48a6f92b2 0x29ac09d4a7194ba))) (q (q (w 0x14ec29e886f1056 0x13241a384a294e7 0x29ac4ac8a6894eb 0x2974539887514e2) (w 0x1294236893294d3 0x8c52e80270946 0x4ec415493394d2 0x21ba538c54914d7)) (q (w 0x29a40118a711266 0x29a601383f31267 0x20ac43a85650271 0x29a443785490a76) (w 0x297401180270946 0x4d42b084ea8acb 0x29ce22584ee94d3 0x29a253bc5e30c29)))) (q (q (q (w 0x20ac29d887501a2 0x24cc2a088730a92 0x1f6c3ca4a6994ba 0x1f6e4ac8a5c8f2b) (w 0xfca490c921031d 0x104c4cc4a7986a2 0x1444275499990de 0x29f64cc83ee94f7)) (q (w 0xcba53fc86f087e 0x278428883ed068e 0x2a06288832e93c3 0x1392541c50f09c9) (w 0x32c5338a858a22 0x278654189e1001a 0x29fc4f08a831331 0x14f42a1887510e6))) (q (q (w 0x29a443787db1056 0x159652e89330aca 0x4da3edc3071031 0x150c41589338ace) (w 0x2664541887313c3 0x9c2524a6987ae 0x11d41974a7f8046 0x2a1e27788729507)) (q (w 0xfbc53488750a6e 0x2a262b6891e94d3 0x29a44378541150d 0x2a1e53a886e94d3) (w 0x21bc4cc834707d5 0x2a362b381389517 0x2a3e1f783f30936 0x20aa548c0270945))))) (q (q (q (q (w 0x15042a1886f151e 0x29a452e843f10e6 0x2a3c53e886e951f 0x2a3e2b0813694fb) (w 0x15244158a9389d6 0x29f653e854110e6 0x4ea54ac6bd1101 0x21bc41583f30936)) (q (w 0x29f443a853b0a7a 0x4ea534ca5d14d2 0x8940228a7d9436 0x13a254bca6914ba) (w 0xe6454cc32f0a1e 0x150c43a8873134a 0x68c54b882b0a7a 0xd441a381930322))) (q (q (w 0x9c534856514ba 0x64e5278192934b 0xe840c9834d1531 0x4ec24d8a1b008a) (w 0x1504415887510e6 0x269443785490a76 0x9c534856514ba 0x293e1b984a0934b)) (q (w 0xcba54bc3c709d1 0x21d443784c50732 0x324415853d0a92 0x297422684a5093a) (w 0x150c43989a514d2 0x2a6e53e8a5c9533 0x3454d8a991055 0x21bc4cc83f09533)))) (q (q (q (w 0x14f42a488751537 0x25841f84a9d934a 0x21d4264849e92c3 0x21bc1d7853b089a) (w 0x2a744158a1b12c2 0x3454c83290656 0x127e4d28a6914ba 0x2204393864d1251)) (q (w 0x21fc16586bd0556 0x64c2cb859f0b6e 0x2b442381650d6a 0x112c2bd887d0276) (w 0xcac54e882b093a 0x13244d28565008a 0xeac52e853b10ea 0x127c534854110e6))) (q (q (w 0x21cc29b88749253 0x21bc1f883a70826 0x127c4d28a691252 0x14ec4c588729253) (w 0x58412549618a6e 0x6a436085c49533 0x1274220857b0b2e 0x266420c84c50326)) (q (w 0x29741eb83f10752 0x24a402289a50aca 0x29a424f896110ea 0x10fc262849c8327) (w 0x150443983a1065e 0x21d449489a514ba 0xe86534849f12c2 0x64e1d0819310dd)))))) (q (q (q (q (q (w 0x29fc1d0c9310945 0x8c4d28a6914ba 0x127e4d283f10326 0x15244158a650325) (w 0xcba0c9c49f10de 0x211a24fc4c50992 0x159616082cb057a 0x21da494c3530949)) (q (w 0xe0450749318b3a 0x24d4197800d0946 0xe641d3843f089a 0x21d429e8a6a926b) (w 0x64c49a8a67134b 0x24d6538886f0732 0x24d649a813b1335 0x24d4439854314d5))) (q (q (w 0x283e0ae82da926b 0xcba52ec1c310b5 0x15245434a6988de 0x2a02535c82b1336) (w 0x1b0443f4a718a1e 0x4d254ec64d150f 0x14441978a6b0ac2 0x21cc27588730a1e)) (q (w 0xfbc4374a6b926a 0x24d649a8a6b0a82 0x91a535c4b50cfd 0x24d2123c24902ba) (w 0x10fc5334249951a 0x21cc4378999081a 0x20ac4cd85430a92 0x9264d289350492)))) (q (q (q (w 0x20ac50d8961137d 0x21d429d886f0a7a 0x286c4b084ef0492 0x92443a853d1056) (w 0x12742718a8a926b 0x143c19783d7068e 0x258649a8511093e 0x269642d824d05f5)) (q (w 0x2a2e43b856d10f1 0x15244158a8f1269 0x13a24b0c96110de 0x2a7e4b08a8d8896) (w 0x2692550c96109d1 0x1842b68a150e32 0x210443b82cb0c9a 0x8a42ce887f1102))) (q (q (w 0x54440086c10d7a 0x20ac0688847026e 0x21bc43c857b0a92 0x13ac1d380450756) (w 0x258449a80ad0326 0x92424d8a9f10fa 0x152454d47199542 0x10fc38c8a1b1056)) (q (w 0x92449a8aa10936 0x24d64ce87b88e33 0x27b40b786130556 0x21dc42088db0bc6) (w 0xd44165822910f2 0x21ec44080450752 0x1af41f783f110fe 0x15a40a886c10d86))))) (q (q (q (q (w 0x21bc05681930d6a 0x150450d853710ea 0x150c41580d1108e 0x14dc43a8a8f0492) (w 0x1c6443985431056 0x127c1ce83ec8327 0x21d443781930932 0x20ac2a08a1b0a6e)) (q (w 0x92438c88730a86 0x21cc29b887513c2 0x1b0443a41938e32 0x25860ee82288e33) (w 0x17424ceca050d01 0x2a3c27449a59492 0x14fc439899513c3 0x28160c9899b10e2))) (q (q (w 0x944ca893307e1 0x28c450280a101b6 0x21cc2a2886f074e 0x64c4cd88710a7e) (w 0x13ac43942498492 0x64c438853f0492 0x64c4cd8995151e 0x92620989968327)) (q (w 0x1c7a38ac7150c29 0x248415f471f935a 0x1b843f186a0932b 0x14510873a8dc3) (w 0xa7c3394997864e 0xafa4d6c6af1337 0x9cc17d4a0584e6 0x26164c2815a942b)))) (q (q (q (w 0xc5a510c151026d 0x36a54dc6af053e 0xcb42984a9f8142 0x10242ac452f8a5e) (w 0x1f063c287c08a63 0x1282550c1a502c5 0x11ec31f4aa38896 0x2a9e22284e9154b)) (q (w 0x1292554c3a507d5 0x1b440ad4a4f949e 0x2aae069800c8da3 0x24042aa4aad8196) (w 0x2a5e54b84ee955f 0x2ac62a380b50259 0xae2559c2730c91 0x1f9c3774ab584ce))) (q (q (w 0x2ae6326890e956f 0x1fba55dc9170aa9 0x1adc26d8abd93a6 0x2b0629b84f7157f) (w 0x2b0e1c4838f132d 0x2b161bd83710b35 0x19be14a863b0cdd 0x2b1e2e982e50c69)) (q (w 0x1b8626d86e10edd 0xc23b7c5e30b99 0x1562010c02106ee 0x4b21bbc4931372) (w 0x1dc2564c0ff063a 0x137c5648771956e 0x10ac4cb4ab781fe 0x3b426f4acb886a)))))))) (q (q (q (q (q (q (q (w 0x1efc3b94acd871a 0xe342e984db0f52 0x340e781628f53 0x2b460c4817d159f) (w 0x2b4e14a829f05e5 0x4b256ac9010ab1 0x1a0256bc31d01d6 0x23f62d084c111fa)) (q (w 0x2b6645d86b91171 0x129256dc14d026d 0x13dc26f4add86a2 0x2936526822895bf) (w 0x1552570c6bd062d 0x1d42571c4dd12fa 0x141ca86d50e6e 0x2b9e2fe85d895cb))) (q (q (w 0x19023e0c7c10f05 0x101c3084ae984e6 0x23ec2aa4aeb8b46 0x268c09847678ece) (w 0x2b5409648fb8922 0x2bb61ff86109347 0x2852577c4f91575 0x16d42cc4af183be)) (q (w 0xfec2ac4af38302 0x2bde260855495eb 0x161a57cc1a3031d 0x1daa57dc78f0ae6) (w 0x124c3fac6b70fea 0x2bfe4848ac895fb 0x2aea580c7ef0d6d 0x1fb43814b038a16)))) (q (q (q (w 0x2c1627b8aba8e07 0x1f963f287e70fdd 0x2c1e34d87ef8d6e 0x1dd23a2c745064d) (w 0x244c3934907920e 0x1fce3f986b68e4f 0x1fae3f589130aa5 0x2bf23b5c7850ed5)) (q (w 0x1a82489c0c30642 0x24fa3f2c6b70fca 0x2c0f04afd83be 0x1b7c3fb4b0984f2) (w 0x4da585c6b705da 0x1ce43974b0d827a 0x1adc15487f70e5f 0x2c4605b82cb161f))) (q (q (w 0x2c4e24e80250941 0x1e0c3c287e90d41 0xba258ac5550fd3 0xd6c24e4b17860e) (w 0x129c24e4b199626 0x9415e4b1b8662 0x63a58fc027163b 0xadc15c8b218046)) (q (w 0xae40af8b209647 0xa2432e4b21856e 0x2c9e061812c964b 0x1cea49bc9370d6d) (w 0x1cee19387890fbe 0xaf2594c5a10b0d 0x26842484b2b8356 0x28415c477f8efe))))) (q (q (q (q (w 0x2cbe0c08598965b 0x9a43204b318b72 0x1cfc1934b338cca 0x166401383588e7f) (w 0x167259bc597166b 0x24b42ce4b3986aa 0x1f9c580492d8b2e 0x1f9e17587338e66)) (q (w 0xae259dc29f05e9 0x3fc17646878d0e 0x2a161cf8a84967b 0x1b4c2d1877915f5) (w 0x10d400880051596 0xf942468493071e 0x1e643a9876311ba 0x1e0c3bd87850fda))) (q (q (w 0xffc19c85390aa6 0x1d8e0d485c08ea7 0xc9a3c1c0ff09bd 0x150c35b47438e86) (w 0x2bee2b5863e8fdb 0x18fc32482950ce5 0x17ce0f985f2967f 0x161c2c6819b0b5d)) (q (w 0x1fae3f586b68b5f 0x17c1f189d10aad 0x10d42158ac29683 0x1d7e3af83269687) (w 0xaa23bac7850ee9 0x131458c47858186 0x176402283ae968b 0x1ccc1744b478bb6)))) (q (q (q (w 0x1fb448a855685d3 0x2af426e473389ee 0x245607a87ed8d6e 0x237255ec33907c1) (w 0x27c0064b498672 0x2d361a8849c9697 0x26b25a7cb4b0941 0x14f44b249ad88f6)) (q (w 0x2b262a18ac892cb 0x2c9a56fc53715bd 0x14e41bb4b278642 0x2c1629b8b0486ef) (w 0x2b8a4d1c53d1345 0x14f43994ae38a6e 0x1b4e36980048e67 0x1236ac6d50009))) (q (q (w 0x1b3400246cb8d96 0x1636780048d9b 0x56a367c6f902b5 0x1bf40ad46f98df6) (w 0x1bf637f815a8df7 0x7da0adc70102b5 0x1cf419341f78e26 0xc9e3a083268dff)) (q (w 0x7da35bc7f70d6d 0x1ce437341f78f7e 0x1c063ef87888dcf 0x1b8a389c7df0e8d) (w 0x1f7c38546e38fbe 0x1b2e3f086ca8e17 0x1bfa37cc7e10df1 0x1f543c546ff8fc2)))))) (q (q (q (q (q (w 0x1b363ea86cc8e73 0x1cfa37dc7d50df5 0x1edc3c6473d8faa 0x163db80048e7f) (w 0xc9a37ec7b70df9 0x1de436943278f6e 0x1d063bc87428da7 0x1c22375c7370dd5)) (q (w 0x1cdc38847098e6e 0x1b5639b86d48e23 0x19ba39bc1a912b5 0x151c593466f88e2) (w 0xc6e18d8a088e87 0x279a3a3c543156d 0x151c4894779800e 0x1e2e34a86108f13))) (q (q (w 0x1e3625984ab0e81 0x138424a812507cd 0x1fcc4e989a10eb2 0x2af23dbcb010fe2) (w 0x274c3aa47bf871a 0x1f5607a8b168eab 0x2afa3efc2b112cd 0xd9c4c247e1871a)) (q (w 0x169c2d489848fef 0x2405089949227 0xbd40fd81e492b7 0x279e005896785f6) (w 0x1c92504c9370c29 0x26a42484ab78da6 0xe641f74abd8cfe 0x2c5e0768742957f)))) (q (q (q (w 0x1922552c46f1549 0x1b52593c64108e2 0x4c45a8c0c10176 0x1a844c184de96a7) (w 0x2d56183850101ea 0x2d5e19d8333132d 0x2bea49bc9370c21 0x241c5664afb8852)) (q (w 0x2d6e050845296b3 0x19225aec0a308a5 0x1b543b04b5f8ad6 0x2d8e214864296c3) (w 0xcc42cf81650b35 0x2426484812c96cb 0xae23f2c5e30fc9 0x28225b3c275018e))) (q (q (w 0x10a42744a098bc6 0x2dae22784a496d3 0x12425b6c98309b9 0x12d405a84dd13aa) (w 0x2dc55e4b6f8866 0x178c1c686e0957b 0x3d45b6869e96e3 0x172434d4b6d860e)) (q (w 0x2dce4dd84db0c5e 0x13725bac75907cd 0x2dde34f87d50c56 0x177c5bcc1ff0c11) (w 0x128a5bec5d916f7 0x2dc2484b7f815a 0x2af61658abc9703 0x2e0e19d83331585))))) (q (q (q (q (w 0x12d405a814111f5 0x2e163e3862e91f7 0x7d42f887410f65 0x2e1e0a08ab08f67) (w 0x2db25c4c0cd0271 0x17b44c24b6d8a02 0x9343184b8b8bde 0x2e3e2f18610971b)) (q (w 0x2e4636a874b0685 0x2dda5c9c4290941 0x256a5bbc50101ea 0x1d7c21d495b8146) (w 0x2e5e00a8344972b 0x16b25ccc3ff0fd5 0x14a41974b9b8342 0x10a426d4b9d8a4e))) (q (q (w 0x2e8619684ce973f 0x1a6a3dac6d70f69 0x10a424e4ba38bc6 0x2e9646e84db0662) (w 0x128c24e80a108ad 0xd342d98596974f 0x2eae1a685969753 0xf825d6c5751751)) (q (w 0x2cfa5cbc3e3172e 0x15d42ec4baf8aea 0x2c9659286809763 0x2ece33384410c7d) (w 0x1902592cb250cf5 0xeec1f04bb58cd2 0x4436a4bb7877e 0x2ee61f283e10072)))) (q (q (q (w 0x123424980910879 0x2ef61e483b09777 0x19fa5dfc3ab09d5 0x325cdc67b1736) (w 0x1ddc2864bc18142 0x1e3c2b7450d8e7a 0x17e41cf85d88eef 0xf8401c83969787)) (q (w 0xf2c03f4bc587ca 0x2f2605786d4978f 0x184430b83c30be5 0xcc425145f38b42) (w 0xf0c1dd85cc9797 0x2f3e1a6849c979b 0x1a7c4b9c9730aa9 0x2e8e3268ba297a3))) (q (q (w 0x2f4e2ce83750b31 0x2f5617d830f03c9 0x2c823bfc77f0aa9 0x2d1a590c67312ba) (w 0x2f5e2ba8bb1078e 0x9ea5ecc3570945 0x2f7617b8bdb8522 0xca45d04bdf85f6)) (q (w 0x25e64bc812c9743 0x19025f0c24d0551 0xbda5f1c66904da 0xe1c5cf4be583be) (w 0x2f9e0608ac2973f 0x279a5f4c3390919 0x2fae22a89e78146 0x18425f6c37b0ad1))))))) (q (q (q (q (q (q (w 0x2fc61fc8bef8bda 0x2fce195834d174d 0x13aa5c9c0ad1725 0xec42754bf5870e) (w 0x2fe613982b697ef 0xcba5fdc30f02c5 0x2de25fec51d0a32 0x2de62ec85df07a2)) (q (w 0x128a5ffc0cf17b1 0x245c2ab4c01819e 0x2f143a686f4922f 0x30161a784a29807) (w 0x142c18387e90aad 0x165c013818c8fd3 0xa3c13e4c078b32 0x62c604c2bf057a))) (q (q (w 0x2ec24a4c0b819a 0x17e42ec4c0d886e 0x1334263832e981f 0x304e2db85969823) (w 0x2f625d5c5b71755 0xdcc59b4c1581a6 0xf3446f4b378b2e 0xe7c57348df88ea)) (q (w 0x1ac36a875095cf 0x30341f28bc500ca 0x1c2c0e44c178672 0xb643174c198d9e) (w 0x167c2cb4c1b8fe2 0x307e13882be983b 0xa7c3384c218196 0x15544be84de9847)))) (q (q (q (w 0x1fd42198be8984b 0x13f627e89968feb 0x1922343c6870c81 0x25ec5d24be988a2) (w 0x2cc0964ba5939e 0x30a61e6832e984f 0xbd2615c0a90231 0xffc5c74c2d84e6)) (q (w 0x19941368642971f 0x18fc5ae8640985f 0x30c61398b2296bb 0x352619c5751755) (w 0xc1c5bb4c35800e 0x30de5bc84ea96ef 0x24aa61cc3510b2d 0xe6c1974c3b88da))) (q (q (w 0x30fe0ff81e0987b 0xe52620c35307e1 0x2e021cac6f50e9a 0xd441f8474d8962) (w 0x30de1d28c369703 0x13aa621c7c10c29 0x641a14c4597fa 0x2e9a1a1c491091a)) (q (w 0xfba623c32b068e 0x11d461d4c498752 0x312e1a483ea9877 0x303a626c66f0d65) (w 0xe942754c0f8736 0x3146326869e989f 0x14b2629c6ff0e91 0x5ac2c44c558656))))) (q (q (q (q (w 0x30c098416b8b52 0x316624b869098af 0x196a62dc38707dd 0x2a0a62ec7410fa2) (w 0x167c2cd4c5f878e 0x318e37b8ac898c3 0x3196145846518b9 0x319e22780cb0941)) (q (w 0x1104634c6630c7d 0x1a84632869a98d7 0x23ae1cd88ea98cb 0x28f2636c39b07d5) (w 0x113c2504a3d881e 0x31c60618ac898df 0xfca639c29104f1 0x9dc17d4c75870e))) (q (q (w 0x29a61e38a6898ef 0x97a63cc3310925 0x1d043e847238e46 0x31ee1988a1c8fa3) (w 0x13a263ec35507e5 0x71c2e94c7f888e 0x320e0c58b389903 0x166a642c45109d1)) (q (w 0x115a643c18b06aa 0x2845a64c8988da 0x24b2645c3510946 0x1f32646c59706fe) (w 0xd2460947cd8ed6 0x323e1e7832e9827 0x102429887c10c2d 0x32461a583f08f83)))) (q (q (q (w 0x1232649c4330921 0x168430b4c958866 0x326649f82f4992f 0x2af632684331579) (w 0x275626d89d50929 0x2c525c2cb850ec9 0x310c2984b158a16 0x142c5e84c438812)) (q (w 0x23ce2d088f29937 0x196632c86571715 0x13725c5c3cb00a5 0x15d44964c9d81ea) (w 0x19cc0b08608993f 0x8c5e046a38d46 0x89c0c485769943 0x33c09d4ca383b6))) (q (q (w 0x31f61d28c7c994b 0xbda653c3530945 0x130442b4ca983b2 0x178c2ee88529957) (w 0x12d442b4cad8bc2 0x32c60ed8852995f 0x2c12659c1db05f5 0x15d42ef4cb58982)) (q (w 0x32e618386a0996f 0xd4c251846d11f1 0x32c46564cbb9252 0x32ea41fc83f0bc6) (w 0x29144284cad819e 0x32c60ef82fa948b 0x58a65ec4c11575 0x33061868cbf8612)))))) (q (q (q (q (q (w 0x330e07b80fb0da9 0x331607c80fd0da5 0x331e2918521065d 0xbdc664c29105f5) (w 0x11dc236863e9997 0x333e35f84ce999b 0xbda668c2410449 0x15d46664cd383b6)) (q (w 0x335e326867a99ab 0x336652681910451 0x9c1144cdb83ba 0x2a0623a8a8099bb) (w 0x337e1138a390451 0x89a395c0b50e55 0x5f42cc4ce18482 0x33960a7813699c7))) (q (q (w 0x136a5adc46d16b5 0x13e4673c55512fa 0x176c1e483ae99d3 0x27441f14ceb8bbe) (w 0x1f463e88b2499db 0x82677c27705e9 0x33c603f8083035a 0x246e340891b0b15)) (q (w 0x2dea679c1a90321 0x19025bdcbb10aea 0x1dba67ac26d0cca 0x5f41114afb95f6) (w 0x33e600580da99ef 0xc6a67dcb0510b1 0x150c097431b81ea 0xd241974cfd81da)))) (q (q (q (w 0x34061a983ec99ff 0x13a2681c1650b39 0x1622682c32f08ea 0x192c3484d078f2a) (w 0x342e1c383ea9a13 0x128a686c3a70019 0x32687c49d1942 0x59451b4d11889a)) (q (w 0x344e2cb859d0b3e 0x86268ac6210449 0x1c7c10d4d179366 0x341654b8d048e3f) (w 0x346625284a106e6 0xc5a68dc0c90275 0xad417d4d1d8522 0x33c0064d1f8452))) (q (q (w 0x13ac2378c289a43 0x348e1b88c2989de 0x192431f829504f1 0xfcc3e483f09a4b) (w 0xe861d083f08f93 0x1a72693c08102b1 0x32409a4d298bd6 0x34b62268a6c9a57)) (q (w 0x1922697c44b0c91 0x34c6225863f052a 0x112c69882790c91 0x34ce0ec8bde9a63) (w 0xaf269ac10b00ad 0x11466c4d37830e 0x34e61f883ef06a2 0x63269dc6bf0495))))) (q (q (q (q (w 0x34f62cb859d0352 0x128a69fc0cf0271 0x35061a9892908da 0x14d26a1c41d100d) (w 0xf44304453587a2 0x177c61f85d89a8b 0x351e1a8859c987f 0x348e1f98d2307dd)) (q (w 0xcba6a4ca490ba5 0xd4469e4d4b869a 0x353e21486349a9b 0x288a6a8c6190bb9) (w 0x1ffa0b4c17102d2 0x17842ee4d53846a 0x314c1a04d55870e 0x355e1e6842698a7))) (q (q (w 0x85a319c7c70c65 0x9641534d599366 0x29e41d08adc9ab7 0xd442cd43a186a2) (w 0x357e08580469abb 0x1822611c6af1845 0x129c5e54d618412 0x358e1268a349797)) (q (w 0x1294250834d1a09 0x128a6b2c44d1a0b 0x28409d4d67869a 0x35ae012859c9ad3) (w 0xbd267cc00719f1 0xfd430a4bd597aa 0x35be1d38d229adb 0x13bc22a846f09d5)))) (q (q (q (w 0x35ce1fa8c5a9ae3 0xaf415b80cd1695 0x35de0b788b09aeb 0x29426bcc0a10c85) (w 0x10541ae4a518696 0x93c18082e69af7 0x1d742054d7d8632 0xdd41ae440b8dfe)) (q (w 0x1b2c38281768ebb 0x36063308ae89aff 0x360e2ed83c90bbd 0x3616030806f0ff5) (w 0x3614416805d1005 0x224c58288849b0b 0xce41f24d87910e 0x362e20186169b13))) (q (q (w 0x242a4e2c9c5108d 0x2c144394d8d80de 0x35de6bb884e9b1f 0x33b61ff8ced0ab1) (w 0x20026c8c0c30921 0x364e43a882b028a 0x155253dc39f14f5 0x17ec2ed4d958a16)) (q (w 0x36661ff83e29b2f 0xbda6cdc3ff10dd 0x35866c185db1ac2 0x36761bc837b0d21) (w 0x20aa52aca550d6d 0x24326cfc86f00de 0x23941f2858b042a 0x1c3a6d0c339139e))))))))) (q (q (q (q (q (q (q (q (w 0x36960e48da38da6 0x58a6d3c7010ae5 0x2c9c4ae4da9839a 0x1b0c43a495d8c82) (w 0x36b6491885a9b57 0x16726d7cbd306b1 0xce44384db18aea 0x15d42cc4db390ee)) (q (w 0x36de14b82f29b6b 0x36e60d581a50445 0x16226ddc3310b39 0xc3c17b4dbd91ca) (w 0x370623784529b7f 0x370e11481d119bd 0x7446e2c5ff0bb5 0x73452582f69b8f))) (q (q (w 0x36de1478db69b93 0x372e20084091119 0x373627b84f91049 0x22026e7c4c11159) (w 0x374e43f8dd18d72 0xafa6eac40911f9 0x36b416d8185051e 0x37560a58dd49baf)) (q (w 0x211a6eccdc302c5 0x376e42d83198632 0x15c26eec9cf07c5 0xf826efc6d70f22) (w 0x113c5364de1871a 0x37964ac8dda9bc7 0x7646dc8db705a9 0x379406780d1001a)))) (q (q (q (w 0x1dca6f2cd1b0276 0x2dd626d833116ea 0x4ea6f3c185057d 0x348409c4a199432) (w 0x37a60c282289a43 0xcba571c4f715c5 0xb4c0b14deb8886 0x37944ac89c49bdb)) (q (w 0x37be50f81629bcb 0x373440e850b115d 0x12d435a8abc9be3 0x37ce19c8848957b) (w 0x21423b3c7671925 0x1ad43bf4df58ada 0x33ae0ed8cea9bef 0x21f26fcc4b5150d))) (q (q (w 0x37e443a4dfb8c92 0x1af443a4df98962 0x177a6ffc8811bfb 0x192c5b14e0183b6) (w 0x3816321887c9c07 0x381e194832b0a65 0x15ac314864710f9 0x3826361887a8c8f)) (q (w 0xbd23decdf10f79 0x20da705c4ef0146 0x4dc3ec4e0d8bc6 0x128458980d49c1f) (w 0x384e0c482269c23 0xcba70ac17b044d 0x89a70bc41f0842 0x7fc0b14e198046))))) (q (q (q (q (w 0x387611d81629c37 0x7446cb4e1f847e 0xa1c1df87f69c43 0x1a6c30881f1033a) (w 0x17623fbc6130d3a 0x155a711c5db008a 0x16843094e2587fe 0x12343ab83e09c4f)) (q (w 0x38a61c688308eaf 0x24da715c38d09bd 0xdfc2e249378bc6 0x173a347c68f0366) (w 0x13dc4184e2d8386 0x38c60a488129c5f 0x38ce1bf837311ed 0x301a71ac5b90b31))) (q (q (w 0x5740e88e378b8a 0x16640d782269c73 0x6cc15e4e3b82fa 0xd6400484529c7b) (w 0x39064ae82b89c7f 0x9e271ece3d0b31 0x16cc1974e43857a 0xe941f74e458bf2)) (q (w 0x392602080549c8f 0x247e2b6891f0fe5 0x21aa725c43313a9 0xdec2e24e4d896a) (w 0x12d425888b89c9f 0x394e26088969ca3 0x4e272ac4530c91 0x28c13e4e5781a2)))) (q (q (q (w 0x170272cc2950c76 0x227a2e0c37b1a2a 0x232a44fce511ca6 0x12c44414d15871a) (w 0x128472c82b89ca7 0x12741ba8b189cb3 0x397625888b29cb7 0x9f272fc5770c91)) (q (w 0x398615e82b7013e 0x61c34883750ec5 0x34425182bd1cb2 0x21fc4388de50d7e) (w 0x129c43a84c10962 0x398e4ac88709cb3 0x3964360887f096a 0xc6418e82dd1056))) (q (q (w 0x20ba72cc2dd1b5a 0x7741124e65895e 0x324c3e686349ccf 0x6a411347cd8866) (w 0xecc4704e69835e 0x4fc6134e6b8652 0x39b619c8376984f 0x10cc2c689dd0929)) (q (w 0x2d2a4eec6b50ada 0x39be17a82f703b2 0x39c627884e90f79 0x39ce42a83ff1091) (w 0x212273ac04300a9 0x2d44254e7780de 0x2a062648a809cf3 0x308a5adc49716b5)))))) (q (q (q (q (q (w 0x10c5c54c2388f6 0x1e0e2a187829717 0x324a6c8c5471b21 0x34c6f34c938a7e) (w 0x2b362a08acc9bcf 0x23623dfc5410f7d 0x151c60648d98a86 0x315e2a38c56981b)) (q (w 0x302a5b7c53f16dd 0x15043fa4c0b8012 0x34e60038d388feb 0x23ea3d4c5410f51) (w 0x14fc4ea48fb8a8e 0x1cae2a3872a93ab 0x2d4a3abc5450ead 0x15243db45478a8e))) (q (q (w 0x2d4e2a48c168f6f 0x36606c800901b9 0x236206ec5390e99 0x14fc64a431d863a) (w 0x1d362668c468a73 0x366246cc32118ad 0x14ec7124c178a76 0x315e29d8cec988f)) (q (w 0x2e6264ac00b1a65 0x15043f04b998a76 0x33b629f8e4a8fc3 0x1812699c5451b41) (w 0x1b940384d9983fe 0x19cc3204da18d9a 0x6146044e25964e 0x39ee27884e89c97)))) (q (q (q (w 0x2cd647b85751669 0x348a73ec56d0b11 0x164c6794e7f874a 0x1ad458a4cf3804e) (w 0x224c2008810962b 0x2c561838b149d03 0x175402281ff03cd 0x2d52741c3ef044a)) (q (w 0x5347244b55871a 0x214040832903fa 0x200411285c30706 0x1cdc1f8886f0802) (w 0x89c1fa818702f2 0x36b44d783191b56 0x31c55a45c385ba 0x6140ee800c8e6f))) (q (q (w 0x2c5255ac227044a 0x2b6c09b8819027a 0x21d443784011002 0x1b0c2f08e831102) (w 0xfd472c86250d76 0x2c564d782dd1b5a 0x170e58a86bf0b85 0x4ea58ac165044d)) (q (w 0xc644d78e49818e 0x3a163c885729d07 0x21d2743c13b135d 0x4f43618e8986ee) (w 0xce474380ad026e 0x61c43b85c31cb2 0xc64113895910e2 0x170e4d782dd1b5a))))) (q (q (q (q (w 0x35ee1f78d7b07e5 0x25646bd85c310dd 0x61c0c2800d008a 0x36b47418227044a) (w 0x170e18c82dd135e 0x3a0e44983391189 0x1d4a64dc6b51935 0x9d415f4753877a)) (q (w 0x392455a4e8b818e 0x89c0c386410aee 0x3a3e0e7800c9d1b 0x2b3e1348275159d) (w 0x1a140b18b671d1d 0x8945678e8d0cca 0x36b41138179030a 0x2d9e18c82dd135e))) (q (q (w 0x3a3644085e30b9d 0x39640568b0d06ed 0x21e2747c871135e 0x124c55a87691512) (w 0xce474380ad018e 0x21f44d78e590d6a 0x61c43b816516ce 0xb746d68319044e)) (q (w 0x2a2618c89af1cc6 0x2ad63e48e6b06b9 0x34400680451279 0x2a244378e87018e) (w 0x6140c38225135e 0xb746d68319044e 0x2d9e2b388749513 0x277a748c1491031)))) (q (q (q (w 0xce452f49df8d6a 0x21dc2d089df0662 0x8940b28187008a 0x31c438800d044e) (w 0x396405680cd01a2 0xb746d689af0632 0x2a242e1887b10fe 0x17122e1c9af0276)) (q (w 0x278a52fc59917a6 0xf92544c59f0662 0xffc7364e9387fe 0x23142d088d49d2b) (w 0x23844ac835c9d2f 0x15e274cc04507e6 0x1140f04e9b8c7a 0x2b2a74ec5db0bb2))) (q (q (w 0x6140064e9f866e 0x13e46124ea19aea 0xe9c43980f5184b 0x4f40a688191d42) (w 0x396435a8737026e 0x58c4d7886f0632 0x170c491823d0472 0xacc1144737870e)) (q (w 0xfbc022813b1d47 0xb740668dd69d4b 0x326ebc9af0632 0x3a946eb8ea79c92) (w 0xfbc0b1873705a2 0x2004437823d0472 0x248c2e18319135e 0x1cde1fa840907fe))))))) (q (q (q (q (q (q (w 0xc64752ca310275 0x5944f689de9d53 0x8a4056887110ee 0x11409d895913ca) (w 0x21bc1f883ef0662 0x4dc0a888010806 0xfd418c8e5910ea 0x1cde75489230e6e)) (q (w 0x277e4038403110d 0x26ba754c0251695 0x99c15b47378e6e 0x3ab61838c509d57) (w 0x3abe2ed8d830c11 0x170c1158e5911e5 0x396447848f38e6e 0x23c639b85c30456))) (q (q (w 0x7e44918ea31d0d 0x6ac18c82d102c6 0x36bc2ce4ea38b86 0x3a8e751887e9b5f) (w 0x3ac600383a91279 0xfbc10286b913fd 0x1c74c83a90bba 0x46435288809d67)) (q (w 0x310c0548d9d0bc6 0x21d40ac8a01084e 0x182c1158e590d6a 0xc6409e8ea50016) (w 0x170c03d8801135e 0x92c0b082010d82 0x10c30585c300f6 0xc644d78ea5073a)))) (q (q (q (w 0xcc41bb87189d6b 0x4f40568eb507e2 0x21c449e81370276 0x2934759887912b2) (w 0x21bc75280071d32 0x248c2e183191cb2 0x3ace4d787370c16 0x273c3dc8a771ba1)) (q (w 0x1cdc2e1822b0f7e 0x26bc4ac83189d6b 0x14e43a986149d6f 0x273c4d386db1692) (w 0x13dc2a9877b0f02 0x1b0435c88751102 0x170c1158e590d6a 0x35d23a9c3390e6e))) (q (q (w 0x1d4a5a4c21f03ba 0x3acc75b88711d6a 0x278a3a9c8730afa 0x1e9c0d789a118f2) (w 0x15ac2bd85d3159e 0x1ad41eb838d1b5e 0xc640c385c31cb2 0x6e443c88711246)) (q (w 0xcc4747871898f3 0x11463c886f07e6 0x334068896113ca 0x34dc15b8d75015a) (w 0x21cc3a98877030e 0x26bc39b89230632 0x21bc6b78ea48ea7 0x15ec31e84ee98f3))))) (q (q (q (q (w 0x21dc73687189d67 0x21c409e8eb31b5e 0x1c4ac8137015a 0x28e402282bd056e) (w 0x1cdc72c82dd043e 0x26bc3a98c7907ae 0x28e618c85c31246 0x18541f085c90b19)) (q (w 0x1da436d87590f2e 0x4ec0b280ad0926 0x8ac72c86b50452 0x26bc39b89230b86) (w 0x247504eb38672 0x3acc43b4eb59d4e 0x21c463c8a3913ca 0x248c18c875312b2))) (q (q (w 0x34d251cc879135e 0x13ac101807907a6 0x28e41d58b49008e 0x21fc3a98eb5026e) (w 0x26bc49185c30632 0x324c44b40799d46 0x13823a9c8b71146 0x44440c4a39871a)) (q (w 0xcc41bb813d0292 0x21dc51089e310ea 0x167c2d0824b0082 0x58414b82990452) (w 0x6ac16d82b311e2 0x182c2e18e590582 0x1e433a80ad0e6e 0x31c066800d1246)))) (q (q (q (w 0xc6474380d110e2 0x15ec52f4149935e 0x254c6ff48f1959e 0x269c36d877b14ee) (w 0x278c19884930ed2 0x23c411e81af1002 0x170c1158e590d6a 0x21c405687370c16)) (q (w 0x8a40a482b701a2 0x258443c80790cea 0x3a1c06380cd001a 0x5264918319135e) (w 0x185c19c87030f71 0x21dc74c85a110de 0x396435a82290292 0x2b439b85c30456))) (q (q (w 0x334006892300f2 0x3a1c0688871018e 0x191a0a4c9af0632 0x239424885890852) (w 0x192c30b87b9134e 0xad443b88f30b42 0x21c40a48165030e 0x170c1158e590d6a)) (q (w 0x2b403c87371246 0x26bc18c8e8701a2 0xafc6eb86c880f3 0xc646ba828f05a2) (w 0x21ec11f823b02c6 0x5262e1892300f2 0x16646d7862107dd 0xcc474788748c8f)))))) (q (q (q (q (q (w 0xfbc1f983f50832 0x8a44ac804510f6 0xc640c380790292 0x4f46fb47039246) (w 0x4dc21484f110ea 0x21cc27784eb0d86 0x1da452485d3071a 0x396435a83310926)) (q (w 0x2564438807910f6 0x174a39bc86f0632 0x187c4f148e5871a 0x6e44b088790e6e) (w 0x2b402286470ad6 0x58c14782bf0e06 0x8a44ac823f0476 0x21ec0c38149000e))) (q (q (w 0xc642e1892300f2 0x191c2bd8269056e 0x2584114804512b2 0x8fc0b18149000e) (w 0xc640c3887b0476 0x191e03c89230b86 0x21d409e84011cd9 0x200472c86c3026e)) (q (w 0x248c03c887b0482 0xc644ac88710b86 0x289c32388770e07 0x21ec6bd886f0e6f) (w 0xc644ac864700f2 0xea4381886e91e3 0x191c43b813b015a 0xfd420c8e888e07)))) (q (q (q (w 0x23ce03c887b1cb2 0x23cc3bc832b1ca9 0x248c18c89dd10fa 0x19123bcc87310e2) (w 0x324c214887d0cd6 0x15643bd89a70922 0xfd420c8a3d10ea 0x4f43bc833107e2)) (q (w 0x21bc1d3813710e6 0x8a40b282b50e6e 0x1c0c02288790aee 0x4ec05680c71462) (w 0x1ad44ac887111e2 0x191c43b83191cb2 0x21ec11f823b02c6 0x1e62e1892300f2))) (q (q (w 0xae22e1c6b51849 0x1aec44046459bca 0x1ad627b88808c8f 0x1e400381850291) (w 0x1e64d789230632 0x26120a4c3c90c0d 0x9cc4ae4319859e 0x38940c085768e07)) (q (w 0x127a39bc27317f2 0x9406b47798a46 0x30c40d18bf891e3 0x248e132816291e7) (w 0x215a4a9c4710ce1 0x32bc42549858c9a 0x26be2d0867c9097 0x2c4a4eec44b0c7d))))) (q (q (q (q (w 0x39c36a4b498896 0x2c436a4c2581d2 0x31e61d584ee9863 0xbec17b830d1245) (w 0xc2413282f0995f 0x2fe401182b89a6b 0x248c15c4dd784e6 0x2a0a6f2c02302fe)) (q (w 0x2a0e25084a506e6 0x324a6ffc40314ed 0xd5c2cd4e55896a 0x19c2736c5771cb3) (w 0xbca338c27304ca 0xc2c5fd4e879496 0x3a3e132831697f7 0x3a6675782050bb5))) (q (q (w 0x13ba751c2350ff5 0x32c15c4eb3870e 0x3ade0c382b69d6b 0xfba75cc4291cf5) (w 0x6044914ebb808a 0x36ba75ec2b9057a 0x1fbc6284ebf8302 0x1374701869e9d83)) (q (w 0x241448687750fc6 0x3b0e06982bc9c07 0x28da762c3391059 0x28de16584b5016e) (w 0x58a763c2590551 0x37b26dbcdb71b72 0x3aa415b4ded85a2 0x3b2618582f49d53)))) (q (q (q (w 0xf9a59dcb3b15d1 0x29ca765c9050eb6 0x5bc4244ecd808a 0x3ac40e4ecf9112) (w 0x3b46097831d103b 0x3b4e443838d1145 0x128240ec0ff1039 0x32f44314ed5815a)) (q (w 0x1e46ad4ed78326 0x3d407f88129ab7 0x39e60598e789db3 0x27e276dc4c10aa5) (w 0x2cc02e8edd82de 0x3b7e3ff88651052 0x1c7610c871d07c5 0x1ada770c3870ba1))) (q (q (w 0x112c68c4d599ab2 0xdd41bf88d69a33 0x341d38e5a9dc7 0x235c321858f013e) (w 0x317c23d8aa51692 0x34645398ee3065e 0x2d2622584e9152e 0x396e623806f1205)) (q (w 0xaaa772c0790fe5 0x1e41744ee78186 0x177c74d82fa85d3 0x371274dc4ef03be) (w 0x1a145744dc583aa 0x186c74c4ee98e06 0x379415e461b8bb6 0x3bb612b82ac9dd7)))))))) (q (q (q (q (q (q (q (w 0x3bbe13a8d790571 0x18226bccb4b1af1 0xa240ad43d587aa 0x14429542898332) (w 0x1d4a778c1150222 0xc8c41547538ed6 0x3bd646d887a9de7 0x38b277bc1ab0489)) (q (w 0x6b41224ef98bc6 0x190a122c08300fe 0x27c2504efb84e6 0x283a77fc0a31dfb) (w 0x100c5044a0f82c2 0x3c0e27881169e03 0x3c1607f805d025d 0x2fba783c5030e81))) (q (q (w 0x186c1124bef880a 0x2fa2785c1db1e13 0x7a47574f0d84ee 0x141c281874483d3) (w 0x3c461d585de9e1f 0x389465081df15a5 0x9cc559894717f2 0x2bd2569c70315d2)) (q (w 0x141c7834af5897a 0x3c4e3c785709e0f 0x338a59cc1891671 0x9ac17a4f158b6a) (w 0x3c6600b81749e2f 0x297a78dc1bb0dad 0x3c7e2cc8f1d9cd2 0x1b5a790ce79105d)))) (q (q (q (w 0x3a1a791c2c9058a 0x61c78e4e8783b2 0x2f4c1974f1d92d6 0x3c9e27c89169e4b) (w 0x173a794ca0f03cd 0x13dc2ab4f2b9492 0x3cbe3a583449e5b 0x3cc625b84bd18a5)) (q (w 0x89a74dc3ab1d35 0xe9c6504f33830a 0x3cde1d383ee9e6b 0x36de50781d91b6d) (w 0x1b1a79cc5d709dd 0x5f471a4f3b81f6 0x178c7958ee49c6b 0x192459384529e7b))) (q (q (w 0x3d0620089169e7f 0x3d0e35085cb09bd 0x4ca7a2c40d157d 0x3d1e03c82eb1302) (w 0x1b1a796c4091e59 0x13dc4bc4f49817e 0x3d2e29e807901fe 0x197a566c7711599)) (q (w 0xc0c367465f88c2 0x23846ab83ee9e9b 0x3c9e03c8f269aaf 0x3d3e1648167054d) (w 0x3d4610e81250559 0x184a79dc0f71e75 0x3cec3674f538bc6 0xc140b681671eab))))) (q (q (q (q (w 0x2c2c1738d7d1ea2 0x1adc36f872f1366 0xb245114f5780f2 0x3d2605c8f489eb3) (w 0x154a7adc5730b11 0x70c52a4f5d897a 0x197c31a4a5580f2 0x197e3e9856f0c62)) (q (w 0x1f4e03480630da5 0x3c9232fc7910cbd 0x862792c5750cce 0x15d46d74f5f929a) (w 0x3d8e1c687829ec3 0xf827b2c1c305cd 0x1d141cb833507f6 0x13c04143358ea2))) (q (q (w 0x3da60c382269ecf 0x2cba7b5c56d0c69 0x9a45da4b2f8366 0x3c927b7c5751edb) (w 0x1ed42fa4f258bfa 0x2c043d285d28f6b 0xa5c15b4f718ada 0x1bc18e4f738522)) (q (w 0x3dde03c890c9eeb 0x39825f4c27517d1 0x316c2e84f7982f2 0x13dc5578f049ef7) (w 0x363c4404aaf80f2 0x98e55b82629b1f 0x2ade46a84f71159 0xc5a481c9030ab1)))) (q (q (q (w 0x3df617a82fb03f6 0x1ba636686e90201 0x3dfe098894d0439 0x10f408086eb0ec1) (w 0x89c4204f81812a 0x8ac0b282111f07 0x98e04982629f0b 0x1ada7c3c33107d9)) (q (w 0x10408c4f899a2e 0x3e3627b869e9f17 0x28fa300c6010bb9 0x5944a04f8f8672) (w 0x18060ea86009f23 0x20ac4208d9f1215 0x200c1ff880c9f27 0x16e42cd48039b96))) (q (q (w 0x3e5623d86709b97 0x22127cbc05f1215 0x15542ac84f70802 0x73411c82249f33) (w 0x39de73b88269f37 0x2d47cec06f0261 0x3e860bc82269f3f 0x121c26e4fa3847a)) (q (w 0x30f42ec4fa58eea 0x2b961dd8ae49f4f 0x1dea4d8c16f1361 0x3e944844dbd9b7a) (w 0x12427d2cabb120a 0x2aec484876b09aa 0x17545de4fa9920a 0x1844004bbd808a)))))) (q (q (q (q (q (w 0x1ccc4394fab90de 0x13dc4024fad9056 0x38bc41e4faf9022 0x142428287449c5f) (w 0x3e9607f8fa48a13 0x39827d8c24d05d1 0x1aec43d4fb38302 0x2254061884c9f6b)) (q (w 0x3ee607c89969f6f 0x1a6c34f83c10f65 0x90e1218f669f77 0x245c4e983b909bd) (w 0x45a7b3c4f51602 0x248c7644fbd809e 0xa540b14fbf82c6 0x3f060288112852b))) (q (q (w 0x3d6a189c3131f79 0x9c417a4f5b8e02 0x3f0e0d285989f7b 0x2c3a174c25905d1) (w 0xfec7ae4fc5815a 0x3f1e27b88c49ebb 0x3f2644585e31119 0x229a7e5c4f30e89)) (q (w 0x44a7e6c8cb09ee 0x2bb27e7c315040e 0x206260ec331183a 0x17f47d34fd192e2) (w 0x13c42764fa7865e 0x3f4e216899689db 0x3a7e2488e9f0925 0x206259ec1c31679)))) (q (q (q (w 0x47c26e4fd589f2 0x13827ebc4331926 0x58a7ecc0fd0726 0x5bc73e4fdb83f2) (w 0x3f7e26c86349fbb 0x22f446389af1191 0x21a44d7886a9fc3 0x63452f486590ca)) (q (w 0x3a8e75188389fc7 0x3f96436831d1079 0x1c526a9cd5310d1 0x296a38ac1b90bc2) (w 0x5145574fe78fc6 0x12c405a8fa8955f 0x38c60a18e309f53 0x2b567cf83ff15a9))) (q (q (w 0x1cac7cfc339117d 0x2242395c06f15aa 0x13044074ad58982 0x15542ab8ad50802) (w 0x32dc0ff8bb09fd3 0x3fae26088d483ff 0x15642aa84f71d01 0x3fa427b8fea9d03)) (q (w 0x228625888a09fd7 0x33f2740cfeb1d01 0x3fae412889300de 0x155c56a83ff11d1) (w 0x224a56ac54b0aaa 0x3f243504fed9f92 0x11f40544fef9126 0x30fa23ec111022e))))) (q (q (q (q (w 0x50c3954ff1874a 0x119c3e8472b8962 0x249c20383bf11de 0x246455d87f10b42) (w 0x2b4e2ba8ad291df 0xaf4252802714d9 0x3fd66668b3e9fe7 0x3e627fbc3ff1231)) (q (w 0x3a047d788af1b9e 0x3f944574e819fd2 0x21b407f88ae9f33 0x3fa664684a29fcb) (w 0x3fa262bc06f18ad 0xea41f94fe986a2 0x3fee72783f09ff3 0x2d345f98f351311))) (q (q (w 0x30e4646892d1c9e 0x3eca4c4ca5f06a2 0xffc4814f3582be 0x1dec2008ddc9207) (w 0x3ece1a884a29bbb 0x285a7fec1df0bbd 0x3ffe2d08a17921a 0x56a800c35111f1)) (q (w 0x34cc3bd5003845e 0x2182699c3ff0ab2 0x63a802c81701da 0x178c7135007804e) (w 0x402e11a87c0a013 0x2c1a806c1c314a5 0x10dc374500f8bc6 0x6040d78598a023)))) (q (q (q (w 0x258e4b18218a027 0x200a44ec4b11139 0x226a80ac3f507e2 0x12c440d50179cba) (w 0x406676b886a9037 0x1f4041837d0061 0x406e03c8b0486fb 0x1912105c20b07a9)) (q (w 0x83477a43d581a2 0x3bd61848f168c8b 0xbb2175c07905d5 0x1e417342ed80f2) (w 0x1f5603c87d485cf 0x3622492c0791249 0x15046f045458a8a 0x37862a18fd89b13))) (q (q (w 0x309a78bc09f05e9 0x99459d4c278642 0x2bd629d8af49677 0x3cb26bcc0091af1) (w 0x1e47684f2d8a6e 0x3c161918f049da3 0x26c2557c537155d 0x1e458549b1863e)) (q (w 0x14f629e89789617 0x36324bcc53b1cb5 0x1e43f345498a92 0x14de29b87668fcf) (w 0x1cda3b3c07916ed 0x1504765473782be 0x363629f8fd696ef 0x3a7a72dc3231ea1))))))) (q (q (q (q (q (q (w 0x15d431f4e9f8a7e 0x3b9e1908ee69d97 0x3d3a763c0791d8d 0x14ec7ae4f4f863e) (w 0x1e1619087849ea3 0x3d922a0c5411c55 0x150c7824e2b80f2 0x2cf603c8b3c8a87)) (q (w 0x25e229fc53f0f99 0xc8c2a447cd8646 0xcd629d83348a93 0x1154237832d17ed) (w 0x16843e0453b941a 0x200c3f547c1846a 0x25e62f188b28fd7 0x2dca5c2cb850919))) (q (q (w 0x20d25b9c9d30f8e 0x5043fc4bf79d8a 0x22ec3de8ec08ff3 0x1fe2762c8b9116e) (w 0xce445247f9827e 0x377a782c4931926 0x178c77c85ab12be 0x3d7620185449bbf)) (q (w 0x327b2c2091d5d 0x61c52f4fd784e2 0x217c25788629fb3 0x16002872290bf) (w 0x314a391c4b51131 0x2dfa629c5890036 0x15b44654b7f8662 0x2a1424f8b18a03b)))) (q (q (q (w 0x57c7bc4a858896 0x3fa40d489889ef3 0xcba4c4cc391a8e 0x14047564bcf979e) (w 0x1c1400081769d5b 0x65c000c6f912ae 0xbac10e81f10506 0x1be60e18925167a)) (q (w 0x1bbc379897f1322 0x51c3fd470581fe 0x21aa0a3c7f91026 0x5944f847f990be) (w 0x59466f48138662 0x1e43828f7490bf 0x9c475a495780de 0x407e0a28530967b))) (q (q (w 0x3ad2810c3311651 0x32c4e1502384ea 0x40960a1882a9387 0x21dc43d87c11001) (w 0x1240aa47c19082 0x63a042c0850102 0x52c400418f834e 0x40a65869024a04f)) (q (w 0x15dc815cb3b1c49 0x2812816c27315e2 0x1b12817c2731242 0xfd47c350318a96) (w 0x9c406589949f0f 0xfbc10289fea067 0x7741d482250bba 0x13dc4b98f8ca06b))))) (q (q (q (q (w 0xafc0518c0892e7 0x14dc56d8fd4a06f 0x40e605680d110e2 0x24861388921183d) (w 0x35c281dc13b13dd 0x344398e951316 0x344063903910e2 0x21dc3e0903b015a)) (q (w 0x27bc58689ef10fa 0x1abc27547c18982 0x15dc0228ae91e7e 0x1abe57882f505f6) (w 0x40bc1ea80c7001a 0x40c44f787c104e6 0xc3c526892287ab 0x1f060ec8e6f05f6))) (q (q (w 0x5e415b81ab044d 0x2d2c76482fb1b52 0xc3c7df47c18f82 0x7645268e9585ee) (w 0xffc1f8886ea077 0x246c47e833107ea 0x307c15c81650582 0x1f0481d800d04e2)) (q (w 0x14da3e0d0290b42 0x3b246d4491b89f2 0x1f0443b503b85f6 0x3ef67de800c8f83) (w 0x40fe188903d9952 0x2fe23e0c4c10f81 0xc3c0b181791b72 0x36e60ec894b0616)))) (q (q (q (w 0x216c81887c107a9 0x21ba1eac87b00f2 0x35c41d387c19fee 0x21c443e891b10e6) (w 0x1abe13986aea083 0x3456d88192082 0x410605680c701a2 0x126c28b841707d9)) (q (w 0xfb61d384ef09d6 0x3ee2821c0ad1f26 0x193c27a840700d2 0x2aec48c890b1212) (w 0x20048218873124e 0x2b442085a12016 0x1a4c47780331056 0x410e260800d01ae))) (q (q (w 0x3ea44378a5710e5 0x2845ea88710e56 0x410c00582710196 0x402c40090411056) (w 0x210426088770b42 0x2be40c780848e57 0x3ffc48c856507ea 0x168480588010a96)) (q (w 0x4ec42084c110ee 0x13aa042c72b001a 0x2f5417a83a50d62 0x4ec4158fa910e6) (w 0x40cc4388d3310de 0x15e4042800b04e2 0x1684420872b205e 0x21681484c110ee)))))) (q (q (q (q (q (w 0x159674a81d31f7d 0x2161ea80852061 0xcba357c00b0d5d 0x21ea358c347131e) (w 0x40e44774085810a 0x21dc2d0900b1002 0x13c44de472b9082 0x34cc55d89bd90de)) (q (w 0x21dc2d0872b10e6 0x34443888410d26 0x40c42a580d1113e 0x367c481472b87aa) (w 0x2bfc43983ed10de 0x1684260900b1002 0x2b443b885b1056 0x2104818872b01ae))) (q (q (w 0xfb6005808507aa 0x13ac21484f10efd 0x101c7e5472b89de 0x2bc2ac85550daa) (w 0xc74034877f8982 0x24147b3877b0dba 0x21cc07f8aff121a 0xcc420885b1056)) (q (w 0x2141f683d50276 0x2aec7fb89bc9207 0x21bc3ad8e92937b 0xcc435889051b3e) (w 0x21c425084a3087e 0x240c4de84a7095e 0x210481883ed0276 0x1dfa1f6d02907aa)))) (q (q (q (w 0x1b7418e806900c6 0x24344828f670ef6 0x21e2358c0ff15fe 0x13ac1c383a5201a) (w 0x1dec2aa88ef09e2 0x1f0458087a5121a 0x20ac35888730982 0x216c42086931d4e)) (q (w 0x4f44e590248d63 0x40c443b800d0d62 0x2161f6808507aa 0x153430885c90be5) (w 0x12dc2d084e109ba 0x128443843ed897a 0x21ea2e4c4a7095e 0xfc44444085810a))) (q (q (w 0x124c649833111de 0x24647fb876b07ea 0x2da424846b1920a 0x1ac43b584f110e6) (w 0x21c434989051576 0x4ec4ac80ad113e 0x1ac61ea90310a96 0x7643bfca4d02c5)) (q (w 0x76417b830b061e 0x13cc37186f48f83 0x2aec2988071080e 0x24343bd8ff71232) (w 0x128c1f690208dc7 0x12bc2e488710852 0x447b386e3094e 0x2bfc18e80ff015a))))) (q (q (q (q (w 0x1b7448687b910b6 0x1fc43ca89050eea 0x21cc26089bc87db 0x1a4c43b882b07da) (w 0xfb63e0820d0066 0xfb2371c1dd1e21 0x2141ea90310d62 0x1ac6220864287db)) (q (w 0x1f062578c2110e1 0x1f042988fa31001 0x34138903b02f2 0x58a3e0c90d0ef6) (w 0x27c40b28dc31d56 0x20047d183f10662 0x14c416083f510de 0x1dec7ff89191fee))) (q (q (w 0x240e3f88795121a 0x17242518813206d 0x12bc43880cb18ce 0x1e540068903094e) (w 0x40c43e088770fe2 0x2161f6808507aa 0x76c1eac27105f5 0x1f067ea887287db)) (q (w 0x3ef2409c51f09d1 0x40a404249038622 0x21cc51c886e810b 0x21443d49bd90f2) (w 0x272e01c8394810b 0x46251cc49b09cd 0x2445ca4af98526 0x34ce357902c97ab)))) (q (q (q (w 0x21fa749c4a71da9 0x289c48d4085810a 0xbc274ac87310fa 0x14dc12684f712e2) (w 0x4ec02280ad0a7e 0x1d5a76ac2dd127a 0x21bc6d98401071a 0x10cc43b856d1daa)) (q (w 0x1d5e56d880110e2 0x25c41c384f70dc1 0x2f942ef85e105fa 0x1b8616e81df0bb6) (w 0x2064370875710f1 0x21c421984af1d2a 0x1b862bc887d10e6 0x4623abc6bb1be1))) (q (q (w 0x11468f4e9588fe 0xce44474d1f8276 0x20ac69986e09dab 0x365c74746e194de) (w 0x77c2fb82fb05ee 0x20642578aee94df 0x1d5c65e4aef90e2 0x15a3abc11d13de)) (q (w 0x11c668823b081e 0xe3443789f707de 0x170a02bc1d9070e 0x21e407680570982) (w 0x15e2bc8a6f1032 0x1d5c02b8fd51979 0x191a02bc6e1010a 0x130408e89ef160a)))))))))) (q (q (q (q (q (q (w 0xbc2207c6e1010a 0x1dec17e87c5171a 0x130427b855512e6 0x40fc2b688810c9a) (w 0x76443b887d10f2 0x363a02bc057081e 0x186c11289ef0982 0x15c2bc81df0bee)) (q (w 0x15e370811d010a 0x21402b86bb2059 0x2dcc3be405790e6 0x1304219864d0aaa) (w 0x21f443888791102 0x20642198ce8881f 0x24822e1c87d10e2 0x17de4f7800d018e))) (q (q (w 0x220230dd0330019 0x10cc7b546e1996a 0x2bbc48186e08eaf 0x17de02b85f70c36) (w 0x103e44084f7081d 0xe1c1c68d7b10dd 0x103c43c903f0b86 0x103e26080850bee)) (q (w 0x2cf40bc8a0f1bdd 0x103c00680cb183e 0x32207c5f700ae 0x15c20785c387da) (w 0x247c43c440f8bee 0x27ba2fbc87710fa 0x40aa364d02f0d92 0xbec0ed85770d76)))) (q (q (q (w 0x3ea441e46e184e6 0x31c32584af12e6 0x1aec0068d7910e2 0x1b84817861b0d92) (w 0x103c13982f505fa 0x15e4398057010a 0x2302207c07910b5 0x1b2664984931daa)) (q (w 0x216c260901b1101 0x15e02b80850d76 0x3c223e2c23f1f41 0x5e411148c183ba) (w 0x15c4394903847e 0x283e0058d7080af 0xbdc7de8a6f808a 0x3419c898a95df))) (q (q (w 0x13ac21489e7170a 0xbf45e884f109d2 0x21f443c856d15de 0x6e46a4498b90e2) (w 0xe1c31789030f96 0xc24275842902c6 0x206427884e9061a 0x40f417e8c9b17a2)) (q (w 0x21f443c856d1316 0x2aec75c8c1a8f97 0x2dce4ac89ee9317 0xc3418487c502c5) (w 0x40f417e8c9b1032 0x15b44c587cb16e6 0x21f443b808510f2 0x2efc6b4800c8f97))))) (q (q (q (q (w 0xbf45e884f109d2 0x35c25b9c9ef15de 0xfb42e18b858756 0x10a42bf848c971b) (w 0x1f5c3b584e90cf6 0x2434482898b09e2 0x21c45c68b731576 0x186a4c5c87d0c9a)) (q (w 0x1f2c4c58e9b0b86 0x21f4326887700ae 0x35c230dc8810982 0x2e123e5c00b1a3e) (w 0x19345e8498b8016 0x21435d861a96e7 0xeac68888708c37 0x15b42bf8879091a))) (q (q (w 0x13a427584291836 0x193455d867b09e2 0x1dac42d8f770fae 0x216c03c8877120a) (w 0x15fe43e84c11102 0x15fa596c0a31659 0x21435d80570c36 0x186e816800c8aff)) (q (w 0x12346d98d0d10dd 0x21ba5c2c9050ed6 0x103c5c24b8d9b66 0x21c4257861b10e2) (w 0x13ac21484510896 0x2e1602b857f09d2 0xbd422889ad1df5 0x32f264dc2730c36)))) (q (q (q (w 0x103a65ecb8509e2 0x2e1465e80571936 0x15e04286bb0afe 0x20622bfca3d07d5) (w 0x15a5c2c8810a16 0x204c4404057a052 0x32f62b688e49937 0xfc2668caa50a55)) (q (w 0x15c43f4ce9883a 0x347e21b8fd29a23 0x375a674c33119d1 0x61466f47038e06) (w 0x8a40d58da89a67 0x3af413e4d49844e 0x1a3c0af815d0576 0x115c49442bb8b8a))) (q (q (w 0xbea347c0091a82 0x8a44204d4183b2 0x199e33386b09af7 0x1034124844114cd) (w 0x9d422786488d63 0x29d46f58a669d1f 0x34b60658d2c94cf 0x2daa645cc8b0019)) (q (w 0x2dae2bd800d155a 0x9226f5c44d09d1 0x2cbc79a4e9b887e 0x1e8e0dc87a29d7b) (w 0x3c8276ac3a7141d 0x2b456e4f09816e 0x3c8665988409e23 0x2a9459f8a6916f1)))))) (q (q (q (q (q (w 0x3dae22284e89e6b 0x4ea637c0c918dd 0x281c0064fa399f2 0x235e6a588d69f7b) (w 0x3362600c3531801 0xdc424e4d4b83b2 0x27604e80a886e3 0x211a7dfc1931219)) (q (w 0xf1c1d64fcb94c6 0x21dc76e8846875b 0x3b760c9882b1b3e 0x21bc44085e316a9) (w 0x21ec40c887310f2 0x3fc26e4b558326 0x10a43f04fd38326 0x21fc65a88749fab))) (q (q (w 0x21d42608a16996b 0x402e0c98fcb10fe 0x241a806c1431071 0x20aa483c5410326) (w 0x3f9a09fc819027e 0xb8c52d4fe785fa 0x1dd43f185d10a82 0x3b94482890d1492)) (q (w 0xe340c985e300f2 0x1c76030871ca037 0x3d8e4548f631071 0x380a810c0cf1695) (w 0x380e0c980791f62 0x15d41e88aa50a65 0xcac2954fb197ae 0x37742ab502b8652)))) (q (q (q (w 0x37760c9840100c2 0x40b643980791969 0x2002818c14b10e9 0x40b4818903795b6) (w 0x40b6361852f0d7e 0x2202818c1931db5 0x3d04400502da05a 0x3d060c9886f10ea)) (q (w 0x64c0b7871b0439 0x15d41e88cd08e37 0xf6c3c14cd197ae 0x1ccc37b89d3063a) (w 0x64c03c86b71602 0x1b0c43a886f09e2 0x21d4812902d1056 0x1cce43986c3205a))) (q (q (w 0x22026e7cdcf1575 0x406c43c47338e66 0x13c4399886f10f6 0x2dc60c98b70a05b) (w 0x362281cd02d10e5 0x1f8c24e89cf0662 0xffc5b88a5b0852 0xc1c07a8e0296e3)) (q (w 0x40fe399887a9c07 0x41062788e031031 0x1bd46d3cda702d5 0x21dc663835f0cb2) (w 0x17b432b8bd7108e 0x13c4350869f0bc2 0x2c044dd85c70c4e 0x64c03c87f10f2a))))) (q (q (w 0x2ebc5cf8b7aa087 0x369c36b4b9f8326 0x19f423287450dea 0x16845f88fcb1ffe) (w 0x331c1af8b9f10ee 0x410c1808305108e 0x21bc2e3862709e2 0x1ee458089d32072)) (w 0x1fc43ca890d0fae 0x148481f80790e66 0x395c0c990410a46 0x486d041029e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(2,17531416866987303042629638),(16,13356040329),(43,74961887142613322434355294),(60,516155),(66,74962256289190918019096670),(78,116562393989269),(108,117659959279767),(110,1540284404713799735),(159,10604478497),(163,86871888756769),(164,1135037413930393772),(173,222104838832168),(180,31131758528153741401669642),(181,13208413748962376736809),(199,1035923583015133318),(201,95),(244,9298240006267967193133),(251,128452353101016640017219596),(255,1094503917571096749),(261,138554573168781),(289,8892267487368991449233),(290,72543223806133317556904076),(291,131953275027600),(292,123709286916303),(305,34456525915544701768908806),(324,1819518574713471015),(330,134702188298408),(349,337600322000798704219003710184697560744082),(363,16644513974),(364,3449203),(371,1414163272303001642),(372,4243174508307478405146),(373,1414163272302936090),(374,1414162721943142426),(393,9335043388333549133969),(396,36573105438660073663922220),(397,94905289007702009469853725),(398,10551947470165694996494),(403,220457719136328),(410,67797402372312750923445173886997069834),(417,6937391252185562137352696987500616),(440,972895731106586825),(443,29319698144468883111936022),(446,6494010606653822566534),(458,32039633624114613744893962),(464,127008023109782),(470,1053963823470985419),(490,102816619511955),(502,1058448729051619475),(517,33853465102418673280843848),(519,1523775),(574,6936786507619185606796),(591,123709622509772),(630,120410617757789),(638,230284353173706338266110836742),(644,1837521980522823709),(646,37480131907821365445066780),(651,139103053766856),(653,120410953302163),(663,1135030266232520860),(664,106389641527148872540094481),(666,9298226489421435928732),(667,284755528881373903497283764246),(668,12618090910408166268998),(669,73148646149317541103812746),(670,240188175866973202366140203030),(671,34760233285634986286137366),(672,12765628834750780792858),(673,86441553675605619815735313),(674,12322888959833724805134),(675,1012721393541556220450100592650),(676,355810211233259542),(690,1139513522344231051),(703,1085484072322023622),(725,13577348635934796931113),(727,891425031574052344718489616454),(736,8597218681173656813736),(737,8670811988390866665606),(740,945838393240854617),(761,61147003124512628533347499552801423432),(763,73148646198791157179727910),(768,1058458625931436205),(781,623996742166801316111747006598),(793,1878064824006098994),(802,131951059410991),(803,1974396),(812,37783396502006285545832488),(815,8276139231400080858977336694308914),(819,1139544310817661106),(823,136355885244595),(824,9298262511619103187123),(835,75264598406563314047271062),(839,8929206034605582499975),(849,9150688574425945243852),(855,76473524244190692732493963),(856,8966131047950527881366),(858,138544975421531),(859,28991799358),(867,213856219643910),(868,6937183316948720518830955654995990),(869,216055242899462),(870,218254266155014),(871,213308745809960),(872,34456525915544702910005266),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(877,3481969),(878,3514655),(879,3547451),(880,74962367019220798258208943),(881,1058470171944280203),(883,3547417),(884,27202970889757340920266758),(885,3350811),(886,3383583),(890,213310893555784),(891,3547423),(892,28685337200330487703264352724762619071974321897486),(893,218256548134952),(894,220455571390504),(895,216059672625224),(896,3187043),(897,76171477315281164759916679),(898,390663100894647685971235939760735902752782),(900,3350823),(901,3186987),(904,3350827),(905,3187015),(906,586835264369383258416033947662),(908,2039904),(909,3800308532600788828174),(910,1906744597028558015456429025345553),(911,279805883901564223847603159054),(912,3186995),(913,1035945570160394329),(915,2892087),(917,542278791539978836228115267606),(919,3547447),(920,3121467),(921,9298244502170476593211),(922,1693419988130209847),(923,623996742166819330510323900585),(924,3252579),(925,195168951697480),(926,218258695880776),(927,3285347),(928,222656742391880),(929,10551929453568162258970),(930,224306009833544),(931,27808651491856696322809878),(934,9187568539678377894089),(937,1062225701984066208323351543830),(938,2842959),(939,111829881547431942942285874),(940,3481935),(941,3514703),(942,1049465171377447046),(943,186372858675272),(945,1080992019110232231),(947,7708172398800109287982643586490397),(949,3514711),(951,13356005721448725102666),(952,2842911),(954,3514715),(955,222108463186019),(956,1013431426757615773),(959,98967791960234),(961,12765561280205473407007),(962,11437373169657520209951),(964,396364600662482975),(965,111225787617547597250273360),(966,1824024375511933004),(969,1139545412208287850),(970,3449191),(971,3481959),(977,1860080661596823626),(978,3416427),(980,32342381650910976496230442),(985,33853944816845430664527933),(986,37480832969660159670714408),(987,225331384312137681361747558431),(989,10603716663),(990,1135030266030686301),(991,100949254004974105169363023),(992,119857237205085),(994,132503433502889),(995,3416435),(996,1053962173465280650),(997,599229175598796691293556957323),(998,279803768724178316658479456278),(1000,7626493056676983223126425174900808),(1001,1823983689688825871),(1002,11585118278274758623261),(1004,12215107647),(1005,85770296074299),(1007,837771247530205330),(1008,3948017612972844769342),(1010,37783101309054663417905212),(1011,423371354281426970),(1012,309517654397566396361548759069),(1013,594273483849791879429504041022),(1014,3468402267056396288026),(1015,25569247294),(1016,28186492990),(1017,28454928446),(1018,34760417753075723381891134),(1019,63145794036037720617211347521329856569),(1020,9150593984536695742522),(1025,1080977169931051089),(1033,139102919475357),(1037,963856088674541596),(1038,981870484633411611),(1055,500184299868538469886584078382),(1057,8264925050529462878257),(1061,1117010367546597430),(1071,1053944579131260967),(1074,931005871798895159290219675704),(1102,1080981565830078553),(1103,136354475982937),(1104,1135024762163830873),(1120,1135036313881665675),(1131,73450766923757856256327884),(1132,10551929453568162258958),(1133,95667176218673),(1134,12322934001327489499206),(1135,14832836817),(1136,13893189833),(1137,91276186993368266130579473),(1138,13355924648408021327914),(1139,9150621011627119288416),(1140,1117024664016519257),(1141,129206509478033),(1142,1117019166458298457),(1143,20605488388512722794067303033911885856),(1144,963879732268687506),(1145,73450729886136926427553966),(1146,8264979067335235330075),(1147,1094503917638443206),(1148,119311240388806),(1149,36573216146140614382198798),(1150,299615645461932319830211756064),(1151,13872496542763753201752),(1152,2892063),(1153,1085468127255675049),(1154,28723363902),(1155,3948017612972643303450),(1156,3468267126628559306774),(1157,3468267126628559273998),(1158,23021416411158188426463553041183972431610143006779),(1159,4464634535077439062072),(1160,3088695),(1161,36573880323514957748928556),(1162,28413151371725998391779357),(1163,3579091739247529934880),(1164,3579091737048506679328),(1165,284755528844466903997535723542),(1166,1040440377856114857),(1167,34760565381074805980643366),(1168,69520134534379144305860742),(1169,842273747646120104),(1170,11142315338119512449038),(1171,36574286196931022201487422),(1172,968389382498336903),(1173,1058466873409683663),(1174,9150666051479267770566),(1175,1094495670428688586),(1176,124258102853734),(1177,15101206687),(1178,3023159),(1179,37783101309060161110409278),(1180,1044962120431952007),(1181,116562259992721),(1182,1035945575932575878),(1183,1094477525801844870),(1184,129205167055014),(1185,1058448729051619463),(1186,91277699689437103546294314),(1187,1094477526137757846),(1188,8043712770668483002454),(1189,1094478076094898346),(1190,2482463),(1191,13893189703),(1192,108205613165563492789141574),(1193,1135041812513841332),(1194,123708951281809),(1195,18943669410329915909079727572120764447),(1196,14429905055),(1197,1035943925054292115),(1198,9298276039463032791218),(1199,14020088512500382261301),(1200,129204361674891),(1201,1906700021816972425492386522808334),(1202,1288082823433150478),(1203,1053945129088696458),(1204,121504357154906),(1205,1044962122311065775),(1206,8338468814851498491950),(1207,132506184548448),(1208,103914385932346),(1209,309520072249205631669158510624),(1210,139100771729565),(1211,3514721),(1212,8634085101539662078048),(1213,3383643),(1214,2892123),(1215,3416379),(1216,2580767),(1217,3121499),(1218,9150404784419448447030),(1219,1013431426891784399),(1220,74962330121229603585056975),(1221,1090000317138518155),(1222,120960977592525),(1223,139102919450829),(1224,3481903),(1225,11437814525719537303574),(1226,8486326530506415587462),(1227,3099395317538511470598),(1228,123709286916174),(1229,1135043461982617789),(1230,1634873192169013304),(1231,10588710352276196474902),(1232,3449175),(1233,240186966941153587736965496854),(1234,1914089222441615402),(1235,3383639),(1236,3088727),(1237,2547999),(1238,136355885326525),(1239,13872496542763753201720),(1240,3800452647788931833870),(1241,3547439),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,3416445),(1246,104580717454789894455574554),(1247,968389932254576791),(1248,842269349062525062),(1249,986407080079843475),(1250,12215238719),(1251,1062978718233223343),(1252,1094504467595583658),(1253,32039633624114613744893967),(1254,139103322202322),(1255,3383631),(1256,2892111),(1257,3416411),(1258,27808651550416138681237526),(1259,1094503917571162290),(1260,108203104070562660382826534),(1261,2744607),(1262,1099011914909573335),(1263,8265069165717538734161),(1264,123709756686495),(1265,1044962120432017583),(1266,127005875364010),(1267,1053958323832209555),(1268,8929260079443331440723),(1269,102816082608267),(1270,15100354663),(1271,11678236735),(1272,13208413754460270542886),(1273,8633787858466026315806),(1274,8634085096041432768608),(1275,102816149790859),(1276,232747236229651964539936358414),(1277,972895731307430035),(1278,842274297670189203),(1279,1135039063399211180),(1280,1080987070167130256),(1281,3383659),(1282,1094477526070509718),(1283,127007553347719),(1284,37783101309054662612598832),(1285,6494024117452704669832),(1286,1053962723422486666),(1287,1089991520709853323),(1288,8486484158686758821927),(1289,3121515),(1290,133603213631658),(1291,4464580491881910616120),(1292,118208171425926),(1293,118208171532426),(1294,13893156945),(1295,12550873269),(1296,15100797073),(1297,1918659564040838266886),(1298,32340684347767820887670790),(1299,1302551),(1300,9298275992726473170974),(1301,1400686012351053880),(1302,91277847263391892178780174),(1303,1612380482732572742),(1304,100615985488010),(1305,114363102060679),(1306,13651153631026661179442),(1307,4464580488031875031078),(1308,8117553798961654456471),(1309,972895731106103367),(1310,132505379938511),(1311,13208332681418425950255),(1312,14020088509751603503133),(1313,129207314800838),(1314,931000429492393648415188647990),(1315,11745411115),(1316,3481963),(1317,12685009069),(1318,11745444009),(1319,118211594494102),(1320,132505044328583),(1321,13355960682153647882282),(1322,3948026603128125538351),(1323,129207314825423),(1324,11437733460926311882774),(1325,14020088508102268911676),(1326,102261762416683),(1327,9150666051479267508390),(1328,123709756268691),(1329,16643465271),(1330,11208482951),(1331,8302003220902327795859),(1332,121510196502728),(1333,1693419988130127928),(1334,8486470663288824971398),(1335,1089991520709599371),(1336,123709890977992),(1337,133605361377482),(1338,1013428127551529110),(1339,13577366650333239574576),(1340,127008023109834),(1341,129207717552333),(1342,14429708426),(1343,118211594215559),(1344,1013431426891849943),(1345,995413729243398294),(1346,601709891971112877298493800648),(1347,1843320),(1348,1040432130981437511),(1349,128658296430691),(1350,133605428519127),(1351,15101304991),(1352,972895728220422279),(1353,123709756620959),(1354,1843324),(1355,14698561741),(1356,1080963428250878096),(1357,1103503417425625244),(1358,123703447691379),(1359,963886330949066886),(1360,101716906573991),(1361,1094495120471548054),(1362,133605831188693),(1363,133605831172309),(1364,1058466322915647686),(1365,968374535333232778),(1366,118209782145162),(1367,309514329630174494103362068497),(1368,10551929457416452956186),(1369,1094498968359362743),(1370,70730646931632093517660294),(1371,9298276025712023183453),(1372,37783396492988639521259576),(1373,3579091739248066805792),(1374,37783396492986990186717239),(1375,120410483581133),(1376,4612122917624525439038),(1377,27506161805062804009533446),(1378,127007620407462),(1379,7505387856700126030729720984199195),(1380,10551947470165694996502),(1381,27506272503542194532073478),(1382,86744375574962615928217629),(1383,73448995856160252103032966),(1384,8523206506205483950226),(1385,76171477315286115515064503),(1386,871584749913088770774261268512),(1387,86441664356061815668711446),(1388,123153624793184),(1389,10671595665),(1390,1040449725517127830),(1391,12765709902292852490266),(1392,1013413832088191132),(1393,37782510941183411468107802),(1394,32039965665507386935296006),(1395,1139539913509396685),(1396,1099011914909311159),(1397,13577312604388663763017),(1398,13577312604388730871887),(1399,73148092724463036754485382),(1400,1094503914618151051),(1401,1085494518957400233),(1402,12987052816778052313120),(1403,12987052816779059101728),(1404,8117414168679964450956),(1405,896342341883292443312474710090),(1406,8966176068551625236614),(1407,28413114347620815381717014),(1408,27918057534),(1409,37782510954694209008042013),(1410,4612122917624927993888),(1411,4612208495364099768382),(1412,56221766037669437796352171),(1413,423370803921633306),(1414,1302561),(1415,3468267139824309649430),(1416,4464535452035601326130),(1417,118761685926023),(1418,11812593703),(1419,86441553801710807428620317),(1420,8486475169637500305608),(1421,118211593576519),(1422,896317493198766215),(1423,109413756493959),(1424,623996742240588306150480822446),(1425,8486331036855090659496),(1426,931043344219167655751412547668),(1427,133605831123122),(1428,13208413754460270772294),(1429,824256049930616982),(1430,116010826260627),(1431,1040455771153162409),(1432,1121523315976364201),(1433,1121529913046130869),(1434,73450914556265487358607560),(1435,8560329705974532849870),(1436,1040455772629491847),(1437,1094498966815826101),(1438,968376736571383955),(1439,9298276039463033012434),(1440,1967626492089843368627883596832785),(1441,27506272503543844001349638),(1442,69521536631065378811396296),(1443,8707921672962785788108),(1444,133606300934359),(1445,98416425255046),(1446,1040450275608510671),(1447,7969961829223145488518),(1448,1842020078430904330),(1449,465561775549407417097021457150760446427167),(1450,76171182126839191989092411),(1451,26297235985448724523532298),(1452,264947581558443103177536692253),(1453,119861331779735),(1454,9003105606939157643476),(1455,133604757094499),(1456,186368428949510),(1457,134156727500883),(1458,127000640020519),(1459,14027071584),(1460,14765744211),(1461,70730536237648054674604166),(1462,37783211930970660580843549),(1463,36574249208860685067608090),(1464,35893516913776679601333252806903717948),(1465,2535600816706162270679768838406176),(1466,492728548786953075409384194062),(1467,3357663246472329019406),(1468,9298240006267967611082),(1469,76171292834334579537576138),(1470,9298240006267967471818),(1471,118761684787223),(1472,127008023118031),(1473,27506272508047443628711954),(1474,138548934877277),(1475,10551929457416385806353),(1476,100616052662407),(1477,111611974123661),(1478,126458200178759),(1479,111225787599529900205940815),(1480,30830486416546749686562822),(1481,118761684885527),(1482,34457559077345613054541842),(1483,6775131975356348764950071230414920),(1484,4169401060405654708286),(1485,931039717331005828323848421448),(1486,139103053611165),(1487,470992671531085351392234073600955146535003),(1488,136354476007629),(1489,114852565094406983399596124),(1490,68625776815219043325679982822327705674),(1491,8929206035155875692742),(1492,1085494518957662409),(1493,1121523315976626377),(1494,8966203116541158547657),(1495,76171477315286115515269330),(1496,1094504467595583690),(1497,1139544311555875029),(1498,1139544311555596466),(1499,12322848430735546228806),(1500,1012735900909727103666564030482),(1501,6937420966373282454330931436748870),(1502,130305953980587),(1503,129207382007947),(1504,116008611299462),(1505,1085496717980950733),(1506,6775141880085588885621298107613254),(1507,7674768884197953249416),(1508,1841989291568349190),(1509,118207567044679),(1510,1630361895557636173),(1511,8523368657785053659340),(1512,309520072249205632218914324512),(1513,127008761258150),(1514,34457559077345613054541847),(1515,73450951463264434129682638),(1516,1040450275608019079),(1517,1089975025887764626),(1518,8929066404873313271954),(1519,1089973926376063122),(1520,11437787504121840328726),(1521,1139544311555645621),(1522,129205234262155),(1523,1845914700889494800027447644577810),(1524,1094498968963309715),(1525,73148646126798443791212718),(1526,8597196169225585631392),(1527,13577366650333038387277),(1528,13577366650333038239821),(1529,8929264583050610270409),(1530,14765744203),(1531,8486430102296889712670),(1532,1094477526137757862),(1533,139100906021032),(1534,121510733349021),(1535,1040450275608092807),(1536,972895730904850567),(1537,55497418992198156086805039802011418694),(1538,972895730502123655),(1539,8560329705972183711912),(1540,8929061901822569136274),(1541,8929264565456209174663),(1542,12618090908207934595091),(1543,1085496717980852429),(1544,136903762043084),(1545,1121523315976560841),(1546,1040450275608289415),(1547,12322934001327489499150),(1548,17531343052985563827470346),(1549,4280162592940142247998),(1550,911193692718559914615343013959),(1551,842273746773524627),(1552,968376736504135827),(1553,134706416558269),(1554,1841989291971141638),(1555,10551960978765486727194),(1556,120410550649032),(1557,66498742345067553988165772),(1558,133603280773303),(1559,1121529911972421813),(1560,1841989291568414730),(1561,9187573052624927908041),(1562,819742003734659211),(1563,9298240006267967594703),(1564,1044962122311327951),(1565,1058466323519676623),(1566,1058462474557808840),(1567,8670987639222433071242),(1568,118211460325511),(1569,279807093454717274161278091281),(1570,120410080870557),(1571,12987016787981905813536),(1572,129206576603275),(1573,1040445877025063113),(1574,76473708738656327737770163),(1575,129207382008015),(1576,14020088512500852293692),(1577,59485062437019035034756677438475403335),(1578,8265136760399987286172),(1579,279803768576604378913216659487),(1580,75264635327071961598066839),(1581,13960339531),(1582,36272091640008665385730100),(1583,121510599155912),(1584,127006881923177),(1585,15975290227836303171606),(1586,7707625170669437038695704552898632),(1587,1094493471136735379),(1588,1121529913046376658),(1589,1121529913046393045),(1590,1058460275534569670),(1591,1094493471136538771),(1592,86441553801713007995387935),(1593,851282596369686674),(1594,13893156939),(1595,133603213525139),(1596,129207314825355),(1597,13892198471),(1598,1058472920723611783),(1599,120960977641619),(1600,13355924648406880313355),(1601,1040455772629557383),(1602,133605428519059),(1603,1044962121035997319),(1604,1089990971155439762),(1605,8523368657784717525126),(1606,9150666051479267909830),(1607,130306356682952),(1608,114363102470279),(1609,12618090910408166268950),(1610,1089973926376104075),(1611,13577348635934461657136),(1612,1094478076094529670),(1613,120410617389180),(1614,104575551798932480008347677),(1615,74962367014719950362837190),(1616,116009685147786),(1617,8375664079363223412871),(1618,14429708423),(1619,972895730904776839),(1620,103366643802251),(1621,1116992769656299574),(1622,118211392823431),(1623,842273747042107549),(1624,129205167079563),(1625,129205167079599),(1626,9150593935602052743200),(1627,1094503917571096746),(1628,14020088505352482938909),(1629,118211392749703),(1630,109412029908202684592807978),(1631,851283145454321821),(1632,103916399558813),(1633,1842004685268148230),(1634,1824007878944710662),(1635,123709890822301),(1636,103916399665322),(1637,12550840490),(1638,133605831155925),(1639,1085490670062960840),(1640,623995230714383416589069009102),(1641,129205234262191),(1642,1094503917571219669),(1643,13872514559911175979096),(1644,1035927981598785670),(1645,8671005642625087791238),(1646,109413152407687),(1647,1053944579131490442),(1648,132502896558225),(1649,1044962122311000233),(1650,15100797085),(1651,240188780772735502628699062304),(1652,132505043869767),(1653,71032730812578761746538634),(1654,34760011924705551143452694),(1655,133603280773267),(1656,936858134638633100),(1657,128106460790951),(1658,1121529913046163637),(1659,1040428282691272873),(1660,117659959222411),(1661,623976789503702350425024282656),(1662,86441553689108172293513230),(1663,1040448076048335047),(1664,968388282987135111),(1665,127008761233447),(1666,1040451924875952278),(1667,1896072624640639014),(1668,1121523865061097589),(1669,114363102445643),(1670,986402131471908998),(1671,972895730300936330),(1672,9150620989088540139614),(1673,4685796227187585439156907138277398),(1674,9298212923638247186507),(1675,15975159617400802197518),(1676,133605361377430),(1677,14429708435),(1678,1135011021960085660),(1679,34759827421229969580310534),(1680,968361891486384266),(1681,14698537162),(1682,8966135548799832473746),(1683,67707520536675952530391176),(1684,14020088509751536091181),(1685,118208238706835),(1686,69521315270132644193656966),(1687,1094498968963571890),(1688,73450582456316567458594962),(1689,8633913996643820191879),(1690,842273747780321437),(1691,1040432681274695830),(1692,7933036814229268979851),(1693,1121493625538412688),(1694,8523413684433464967302),(1695,118208238706823),(1696,102816284008587),(1697,8892339564757392293904),(1698,1135039063399309484),(1699,1040455773166624934),(1700,842274847224881318),(1701,8486344547104015343750),(1702,69823804979453883109982342),(1703,1666447868322136114),(1704,1085496716839960746),(1705,8855274904080005603375),(1706,129204025663563),(1707,8855446083207043825808),(1708,3468267135425726201894),(1709,11437499272096421175334),(1710,1044962121573064870),(1711,8154370701173644828811),(1712,9298240006267967332522),(1713,13651396827605965365330),(1714,1040451924875460755),(1715,1040450275608436886),(1716,14161272979),(1717,1040455769877831815),(1718,1657439569421631536),(1719,14698537099),(1720,1089991520709853330),(1721,13892198475),(1722,828762947891486858),(1723,8486511180284925698087),(1724,1099011909875818634),(1725,11409866798),(1726,11585118260682304167978),(1727,30829600828698431366184966),(1728,9335174031210079281335),(1729,129207784546474),(1730,927828394320977935),(1731,623989487689438283827291602976),(1732,12322906976431257542726),(1733,13577312602188029493265),(1734,7018560508610361091499881717309471),(1735,9298140851200600817696),(1736,12617969311018801094687),(1737,123155906691105),(1738,106390084249006641569333277),(1739,1085496717980573866),(1740,1080994218401956011),(1741,113257281757265),(1742,1121530461661241528),(1743,113260301246479),(1744,23575750664013640577925126),(1745,164378196393990),(1746,17531121683048928624328710),(1748,842272098110234792),(1749,1974368),(1750,12483674175),(1751,8523413693231168536710),(1752,1094503917571063974),(1753,126458199138375),(1754,1094503917638443174),(1755,1116995524341653643),(1756,9335146978823103701131),(1757,127008760971335),(1758,1589827849979445286),(1759,139100771688618),(1760,995415378779332754),(1761,837765749569536138),(1762,1139539913509134509),(1763,1139539913509036205),(1764,12550791341),(1765,1121523314097201318),(1766,1134992874514653275),(1767,614084149521809352888188125216),(1768,2039932),(1769,1015928),(1770,36574175471427285135327249),(1771,1094477526137757831),(1772,6862999539571422969994),(1773,12483739711),(1774,29319845682389375690997777),(1775,4237642543515028428393852329292736487647207468),(1776,12765628834200420605963),(1777,73450730012249808406995078),(1778,6899911046515666509959),(1779,968374537145409671),(1780,100617059385479),(1781,120960977658003),(1782,136901614297260),(1783,102816753746088),(1784,1135026963334570077),(1785,7600878270131204579382),(1786,8486321992267675230262),(1787,240188176162233725026115518486),(1788,729175),(1789,124258908258418),(1790,2072672),(1791,111225787599529898527817745),(1792,1058470170803527855),(1793,8965680620359905665053),(1794,134154512908402),(1795,1135028616763613340),(1796,1843312),(1797,986399381686542483),(1798,8633787863964255625246),(1799,12215124031),(1800,7969961829223346978962),(1801,127005405601927),(1802,96768768680071),(1803,123709286916241),(1804,96768768532615),(1805,130304208887976),(1806,1085466478122492072),(1807,132503232192687),(1808,1085496717980590253),(1809,129758144512139),(1810,9298276039463032750258),(1811,13577348635934797389872),(1812,8043492043707663343646),(1813,11585037196439035723823),(1814,13355929156955920621615),(1815,9298140884736309698590),(1816,86871888371745),(1817,1094503917571219657),(1818,1121523315976298665),(1819,614090803558139179633424580776),(1820,5030631863957386563715866889134251),(1821,127008761045161),(1822,8523413676186255278230),(1823,65894353330339971014918343),(1824,76171477315281164491440278),(1825,56221839824645732097507474),(1826,8892398125847945208020),(1827,129207314809039),(1828,12282224787),(1829,73146875099735434166681735),(1830,1116994968142667834),(1831,1117024664621293736),(1832,136354474958935),(1833,963883576465236046),(1834,12618117945200271351830),(1836,1044962121572728967),(1837,6288294709540321106910483858055195),(1838,1053965465221275735),(1839,1094503367748239538),(1840,8929061902373466046630),(1841,12282224726),(1842,7895918098815776399390),(1843,129204428857483),(1844,15637799081),(1845,1053962173465305226),(1846,8634121186418619629703),(1847,846779546028138630),(1848,1135030265493815389),(1849,8855364996965891448886),(1850,918845935957803149),(1851,7600878300365559554063),(1852,117659958239255),(1853,14698561629),(1854,13208386729564038815782),(1855,15772377295),(1856,7140032177226632345231822393425952),(1857,9298194954321929101383),(1858,224308023345251),(1859,842270998598623371),(1860,67703092917233359408857110),(1861,1094475325906346131),(1862,13356577678601401155626),(1863,1094498968694874259),(1864,10469777441),(1865,118211593576471),(1866,9039895505146307911820),(1867,9298276032309361516649),(1868,9298240006267967250602),(1869,8302021239699354034383),(1870,8707921672960638042284),(1871,6936839127603273488371326264623110),(1872,6789226074074862731402),(1873,8855148803289835233310),(1874,12282224778),(1875,100615985381510),(1876,7342632904284292964490),(1877,828762948898177171),(1878,114852565094406981922807837),(1879,9298240006267967209642),(1880,1058472370632253579),(1881,14698561611),(1882,968375087236792467),(1883,1040432681274720431),(1884,14697603155),(1885,114363102224523),(1886,8929264587446643253417),(1887,69823804974949733793865862),(1888,37783396492988639789695036),(1889,968375087236694151),(1890,41875712504037242514240564064210632764),(1891,11437499272096421175318),(1892,139100771754162),(1893,1099011915513651410),(1894,1094495120404078731),(1895,8486430115490425069607),(1896,708167594684214036332414230542),(1897,8265123242997524987979),(1898,1089991520709894283),(1899,67706708632200790344679456),(1900,711654509138894875),(1901,12987052816779059101776),(1902,569514684466311517818929283094),(1903,38219077798235187768618725565786349600),(1904,1630414672786972714),(1905,1094502817254269129),(1906,28454928443),(1907,11437373169657520111647),(1908,9298253512116429856951),(1909,6899911046515666370695),(1910,93694038682141518159069203),(1911,1099011912090706067),(1912,5111721883152100232447106416279697),(1913,10603716655),(1914,102816485187731),(1915,1080965627274182828),(1916,109412398870107956040917039),(1917,1099011913835569335),(1918,972895731106341011),(1919,118761685672083),(1920,309519165923775795572653817873),(1921,846764701413113949),(1922,6937153602757642903437406078885910),(1923,1824026575072108616),(1924,963870386419064855),(1925,1135036313881764015),(1926,1094498968963342483),(1927,1837537373954220104),(1928,1040449725517127703),(1929,222109000056931),(1930,1085494518957334697),(1931,103366643605651),(1932,10847144907794660253719),(1933,15089702393262884872232),(1934,9150666051479267631279),(1935,9150666051479267565734),(1936,129205167079470),(1937,1842038771873669164),(1938,76473598089726430331855014),(1939,29319919523412165397839901),(1940,9150639005139740221578),(1941,1914089222441812010),(1942,106390084321065885076029457),(1943,15053002578592818323462),(1944,299610809242095478857383075846),(1945,100617126535303),(1946,623996742166846378499186073800),(1947,120410483581067),(1948,1058470721700380843),(1949,1751932692720738310),(1950,37783101309056862575353898),(1951,8966135553199758000274),(1952,8265069165716129169440),(1953,63145347823023719496319548222385512474),(1954,123709756661965),(1955,232750863449850680044907839502),(1956,1751930493697449994),(1957,309514329630138465305336471574),(1958,14314948153214964662301),(1959,11437526291494759424041),(1960,12987052816778924777545),(1961,13577366650333239771184),(1962,17833574498879822037737478),(1963,309513421755069538678564274207),(1964,299598718729367594470465421318),(1965,117581244339748101895807014),(1966,100949475365900790123339790),(1967,10588710347877613125646),(1968,73450914551752541345202310),(1969,7018307999974621793804271076630587),(1970,76171182140359338062487722),(1971,29319919523410516331724826),(1972,127005875372207),(1973,133605428519125),(1974,1139544311555612853),(1975,9335147005214604058805),(1976,34760565381074806249078826),(1977,103916131229862),(1978,86441553765684210439553055),(1979,27716730939),(1980,8929061902373466005673),(1981,13356379571894910541866),(1982,1135009922515615900),(1983,1906700021514556485133593624100878),(1984,282277532887434866873424109578),(1985,11812519982),(1986,3288653839),(1987,113813010128967),(1988,3468267135425726201870),(1989,8117414163180929843339),(1990,14020088509750865256508),(1991,108202661326189092844003375),(1992,129205167054887),(1993,62266099888711475753386006),(1994,9298262516566905512115),(1995,28412671625748202878320657),(1996,708177872841491411418101317646),(1997,102816082665617),(1998,708130115142863273691581767702),(1999,8855473044873370263623),(2000,100617126535337),(2001,117659959287947),(2002,1967626492090249233019706968113183),(2003,9335110971468507898056),(2004,29319919523416013889863711),(2005,113259361722383),(2006,65892286903127867344273440),(2007,9298140877039728304144),(2008,623995230714383414939600142492),(2009,1040450275608486038),(2010,2072688),(2011,8043744286519219970071),(2012,225330477396380492665574211590),(2013,7707625169460437423097580949741640),(2014,1040445877024604298),(2015,3383358),(2016,8117490718327281189009),(2017,1044962122311082153),(2018,5571340082713876422706),(2019,9298194897145512566875),(2020,8855491110951476633678),(2021,16644489273),(2022,9298212975316300472413),(2023,623988277693617491513454076052),(2024,103912170799132),(2025,12765561280206010277919),(2026,7785007934849201856574),(2027,842273747645841542),(2028,74962256293718160435437736),(2029,98967926169768),(2030,108203104088588605979025455),(2031,111829881506892948152139803),(2032,931005871798913197877985361976),(2033,614090803558139169737283010694),(2034,9298140900131283918875),(2035,15200968365793304469596),(2036,74962256293718162583183510),(2037,47525012526609311545001972842673471519),(2038,9298240005716868702286),(2039,940910601039015841510602686524),(2040,71032730817082911062605962),(2041,69521167673662056447795350),(2042,9298276039463033053394),(2043,34155733495850322625019936),(2044,129206509420683),(2045,9150666052577504313512),(2046,1058470170803527819),(2047,36574175471425635465281592),(2048,1040450825364340943),(2049,14905478146905801613352),(2050,8043618171433854951451),(2051,1035937327380496551),(2052,111225787635561995961163824),(2053,1117015865104859198),(2054,1080950779504500769),(2055,37783212016547850399481918),(2056,2332699959924212464562009437978630),(2057,1040455771018895529),(2058,1080972771884539985),(2059,1053965472469172313),(2060,74961665795172143097921568),(2061,37783101309053563839307835),(2062,9298212923639857995875),(2063,106389641527148872540086289),(2064,968372336846889098),(2065,1094492919300546707),(2066,10603995169),(2067,9664471073),(2068,794657),(2069,1135030266232520905),(2070,623992510114721892912354517051),(2071,73450729886136376067539078),(2072,1585333595798208592),(2073,69521167570066619963170950),(2074,9298240006266692165771),(2075,10671595536),(2076,76170960707363512318402619),(2077,1139513522008744104),(2078,846779546565206150),(2079,9298154428527855665211),(2080,8966113001110787285051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538730,get4 s2538730 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538730 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca26d3c0ff1055 0x127459f83310ad6 0x2e7c7e988770852 0x1484291890d1056) (w 0x40e4278903f2082 0x1fc43ca8b0113a6 0x21fc0c980790e66 0x21d41ff9030921b)) (q (w 0x24144bb887b10de 0x243443f819300f2 0x2436439873309e2 0x30cc7d88cc719a1) (w 0x20025cfc90d205a 0x21ec43a8c339e5a 0x25dc09b813d029a 0x14bc0c98079120a))) (q (q (w 0x1cce399890d0d82 0x13c42148fd31055 0x1b0481587331632 0x1e45cf8b0113a6) (w 0x1f7a399c193121a 0x260c2a047df813e 0x383441c490d94b6 0x1cce39988729307)) (q (w 0x22025cfc1931749 0x64c48b47338e66 0x38362ad8732974b 0x1ccc23a902b099d) (w 0x25e445a4e579c1a 0x1afc5cc887a92f3 0x21d4253807909e2 0x1ccc7068e5710de)))) (q (q (q (w 0x22141ff88a88e67 0x2aec5cc900c9c1b 0x3d8c4634e578326 0x3f4e1c6876e9ec7) (w 0x232c2bb8fd5167d 0x1f8464e88209fab 0x3492410c19300f2 0x327663784a101a2)) (q (w 0x1e458089d31041 0x1af439948218326 0x3f2c5878846a05b 0x2bdc46450318326) (w 0x24143f089771166 0x373c4514af78326 0x1f8443c4dcf8326 0x40fe27888732073))) (q (q (w 0x207a820c6bb0e65 0x3d4198882311ba 0x1d6c2148541093a 0x2c04482882113a6) (w 0x21e40c9838d00f2 0x40b4278886f10e6 0x13c481c4821a082 0x311c5cf877a9047)) (q (w 0x2f3c2148822a087 0x1e443785290a4e 0x2086399882110e6 0x21ba411c19315a9) (w 0x10a403c903fa07e 0xb744108577193a 0x327671888749043 0x22cc76987831065))))) (q (q (q (q (w 0x349404f86489c63 0x2b5471850458942 0x2c0448289d312ee 0x38c6278819300f2) (w 0x38c4823d02510e9 0x21cc8208821205a 0x38c63548bd69043 0x21d2816d02d10e9)) (q (w 0x2ecc29650498a4a 0x2f5e5eb857507a2 0x3152825c6bd1145 0x1aec56a4c558652) (w 0x64c278890512ee 0x2b56399902d00f2 0x40b641683ff1071 0x207a602c0d31809))) (q (q (w 0x1af40c98079122a 0x207e2788b190852 0x38c440f86bd18a9 0x1ccc82488210e66) (w 0x402a40fc7332096 0x21dc43f887b0b42 0x1aec71889590a96 0x1e43998821103e)) (q (w 0x207e56a881f204a 0x207a410d02710e9 0x34f240fc7330d72 0xd345e984a30046) (w 0x133a56ac575122b 0x207c23a855b18aa 0x21ba718c7332092 0x13c4253887b1732)))) (q (q (q (w 0x38c4820881f00f2 0x1f82399c7330d72 0x9cc590481f9b5a 0x2d644154b2195d2) (w 0x64c43788791032 0x36b6361852e96b3 0x220443d87e510f1 0x2b347f547e58326)) (q (w 0x224c41288cb107a 0x20ac076890c904b 0x21bc43d88791032 0x383c5ac4825904a) (w 0x3dcc570490d89e2 0x2b3617a81871d0e 0x2b3442089ef1049 0x9cc00682f505fa))) (q (q (w 0x4dc4868c67182a 0x13c43998dad10b6 0x2096297855b0ac2 0x4dc48687030c35) (w 0x20942bb8b19089e 0x1584399885b1c0e 0x1f92412c52f0ab6 0x4dc09f47e585fa)) (q (w 0x20962978561104a 0x1fbe0c987ef1fdd 0x1f843d2864b15f5 0x24361c68b01201e) (w 0x216a566c5610a5d 0x11bc5a24afb8e66 0x2814548902e968b 0x17740ef8d209523)))))) (q (q (q (q (q (w 0x14cc1e883c71a56 0x36143228f8896b3 0x177430081b9048a 0x21041e983cd0d86) (w 0x2bec4e389ef159a 0x2d1429983d1078e 0x2094703852f1f62 0x2d1457d8b590326)) (q (w 0x381c29788251f62 0x2432299c873159a 0x100c38e48258326 0x21e443d8801071a) (w 0x1ff238ec1930c8a 0x211a486c80902de 0x3bcc6cf88770e36 0x14bc3608532959b))) (q (q (w 0x14ce023800c8a5f 0x25644358ddb1dad 0x1afc299800d03b2 0x218c1c68ddc8a67) (w 0x217443388410ffe 0x298c7e2813a8fff 0xbd442389c5049a 0x14cc3ff89590d7e)) (q (w 0x14ce0c98c6f17fe 0x1ffe8158475199d 0x5343ff853310e5 0x4f41d6873309e2) (w 0x14bc361810b021a 0x14ce1368da88217 0x38425a0c4011681 0x103c80c4b459dfa)))) (q (q (q (w 0x2d6670c8bd8881f 0x103c64ccca91931 0x13c40ab824116b2 0x1b0c086813d0e66) (w 0x103e35f810b0a5e 0x2d14437842915ed 0x13c442d82f504e6 0x1afc086813d0e66)) (q (w 0x42c4f7852f0d86 0x103c4f78dcf081e 0x1b0c09e84f10d7e 0x42e36187ff0216) (w 0x2d02207c0b30a91 0x1f647a047ff8326 0xbdc29982f495ef 0x4dc2788af68a67))) (q (q (w 0x3257bc6c30216 0xafc5fc80cb1b6e 0x2d0613981871bce 0x2bde35f8afb15ee) (w 0xc240b1817d044d 0x9047098c99061a 0x14bc57d8af716b3 0x2bdc5ac8d9295ef)) (q (w 0x1b0c0858afb026e 0x10a451d4af78a5e 0x2d6625b8b949477 0x13e024804f03c9) (w 0x1284251842916e9 0x1b0c65a4b758326 0x2bdc085813713de 0x12f41fb8b94996b))))) (q (q (q (q (w 0x245c2a4845d0122 0x22ec46a87e11576 0x32d444988cb107a 0x1b0c31384f10906) (w 0x42c09b89ef1082 0x281248bc19315ee 0x245a57bc18b01a6 0x4da48bc8730d7e)) (q (w 0x245c6d590250216 0x14cc11f8e148217 0x245e09b810d1932 0x21bc65ac7d92071) (w 0x13c442d89170dc2 0x2cfc214852f0e66 0x1b860858577154a 0x207e42e881f10cd))) (q (q (w 0x2c844e28429207d 0x2cfc21486e1103e 0x15dc552873309e2 0x2d6c343410b8216) (w 0x21cc35f810a8d0f 0x148c3bc8bce8217 0xbf417a46e18a42 0x13c431e90390fde)) (q (w 0x3304654481f8852 0xd345e98d0f02fa 0x2f3c40f855b198e 0x2d042b0855b1c1e) (w 0x207a2adc5230a42 0x1c747f7481f938a 0x361410c87171376 0x3bdc0d88a0b0c8a)))) (q (q (q (w 0xbec0b181b90e6e 0xc24186810d1082 0x2dac61689ef05fa 0x128c40f8af701a2) (w 0x331c370834d0c7a 0x1b862ad84f10ef2 0x156c3bc8915198d 0x26b4616455b8dc2)) (q (w 0x156e370855b15d2 0x21e4370c82510f5 0x11d426747179102 0x216c2ad86c48e6f) (w 0x156e399852f0216 0x2ffc09b810d1931 0x3f4c5098a5a903f 0x209645d88b3116a))) (q (q (w 0x1ffc406823d044d 0x1a4242ed0431072 0x26ec7c6864b1a92 0x232c4638c470efa) (w 0x2094812885d071a 0x163c17e830d02c6 0x2c4c24e8c990b2a 0x15ac36084f1185e)) (q (w 0x18f417a481f903e 0x16e4736800c90bb 0xbec0b181d915a2 0x18f442e8309061a) (w 0x207c4374915889e 0x24e240fc85b122a 0xbbc023491786ae 0x245c64c800d1427))))))) (q (q (q (q (q (q (w 0x1a241e9864304ee 0x245440f8c110d06 0x3f242e7481f90b6 0x372a48ac8931116) (w 0x6242ce491782fa 0x38d40b14ad186ae 0x33d45688c99061a 0xeb4399885b103e)) (q (w 0x207e297855b0216 0x3c5c7088adb0e39 0x6e44e288410942 0x216c4378c2d05ee) (w 0x1ccc085852f103e 0x280c472887895ef 0x4f443a85550ef6 0x15ac17b847d0372))) (q (q (w 0x21bc6778193094e 0xf4c61786c109e2 0x156c42d8af71822 0x22ea57bc7330a5e) (w 0x217457b497992f2 0x21ea42ec73310b6 0x2bde440887916e2 0x13c4437856b104a)) (q (w 0x37b40c082b69643 0x2b6c3f54b4184e6 0x2f4446547eb8326 0x190c0dc864b11ca) (w 0x15543bd8a0305f6 0x284c49f4b5b8326 0x21e2509c2fd16b6 0x284c2148ce7071a)))) (q (q (q (w 0x64c2b587eb204a 0x2c84253886f104a 0x271408782fd075a 0xc3418481631682) (w 0x1b042b5885b10ba 0x13c4399810b0a5e 0x166a3f5c81f0ab6 0x16e43f583570306)) (q (w 0x2174184830d02c6 0x14bc2ad873310b6 0x1c760dc871c8fd7 0x210409b814d05ee) (w 0x18ec7e18690904b 0x74c0b185b91c22 0x33bc17a82f7127e 0x216c437882519ea))) (q (q (w 0x343c2ce463b938a 0x30b431d800706ae 0x2bdc43a463b90b6 0x1b04437863b05fa) (w 0x2cc7ce463b89e2 0x21760c988551072 0x27144378e5710e9 0x21bc4128c2d094e)) (q (w 0x1b042788c2d138a 0x217452d8878904b 0x1df437b89bb1102 0x21d481285550f0e) (w 0x129c4e28841026e 0x2aca42ec19310de 0x2174343c2730d0e 0x18ec41282fd021a))))) (q (q (q (q (w 0x1b0440f87eb10b6 0x14bc39984f10ab6 0x1ffa2adc8730216 0x1f6438b463b828a) (w 0x3264381886f19ca 0x156c2bb885b09e2 0x1fae399852f0216 0x1a7c4648659118d)) (q (w 0x1f841af81950d42 0x3f5466381631376 0x2ba47078b010fde 0xc24186810d135a) (w 0x2cfc21484f105fa 0x1fbe0c98577154a 0x1fac4f7871710dd 0x216c3f78ce509e2))) (q (q (w 0x14bc399810b0ab6 0x1c5c08586c48e2f 0x1fae360871790e6 0x323f7c1d9008d) (w 0x32643f7810d1a56 0x1e8c17b47ef994a 0x178c1c6869b0fc6 0x1b863ec86e08f47)) (q (w 0x22ea3ffce571165 0x1ffc37088d11732 0x32d2370c7d9094e 0x1fbc3708b190852) (w 0x21bc1e9902b075a 0x1fac2bb8aa50a56 0x42c2ad873310b6 0x40e21d6c4f10a5e)))) (q (q (q (w 0x1fbe58c86e18852 0x1fbc34186e10c7d 0x21bc1d689c50aee 0x1fac815871709e2) (w 0x270417d43ad8ab6 0x21ba370c2731bce 0x43404382fb0e3a 0x2fe44798c2d031e)) (q (w 0x9cc5488ee901a6 0x3a3c37089ef1082 0xeb44ac86870aee 0x14bc085871710b6) (w 0x14ac1e983cd0e66 0x156c2bb8aa50fd6 0x18f4675408790e6 0x326465482f31626))) (q (q (w 0x18f45a2410b83b6 0x358463b82fb0dc2 0x1b0c24f8561026e 0x21c0ed852f0a46) (w 0xf441e389c6831f 0x11bc23a8b18875b 0x33441d6852b079b 0x2bec043818f2056)) (q (w 0x3cd43bc8ad4831f 0x15ac6b043d38aea 0x27b40dc816f0b12 0x4dc5668877108e) (w 0x2bec3f887950ac2 0x14bc04386c307a6 0x64c0c789c51082 0x319c602861a87a7)))))) (q (q (q (q (q (w 0xf4c5698779198e 0xf4e57d80870a5e 0x113c0068ca51599 0xf3426784759632) (w 0xf1c2ee81b903be 0x2bec1e6852b07a2 0x33440c788412056 0x20d2297c08707a6)) (q (w 0x2a422adc16f0166 0x17740ef8aad099e 0xf3429583d1078e 0x14bc0438cd12056) (w 0x63e57d818f07a6 0x5bc42a43d38d82 0x2e6443a452f917e 0x129c4e284f110f6))) (q (q (w 0x6e423a88408c37 0x186c437447583be 0xeb435f85dd08ea 0xf1c1e8818f15f6) (w 0x21c66883cd0a56 0x251a23ac3d32056 0x18040ef8ded155a 0xf441e385dd15f6)) (q (w 0x40ac0c783cd0a56 0x11d404383d319a2 0x2b520c7c6bd010f 0x267c7ce43d19c66) (w 0x2b45f043d38326 0x1adc54186490e5e 0x64c27887e10852 0x180635d808688eb)))) (q (q (q (w 0x21d443d84c11731 0x63c43784f110fe 0x1cdc5cf46018c02 0x21ec1c68c470ef6) (w 0x21d427886bb10de 0x21e44398e0f027a 0x21c0c78c550c02 0x21c35e8bd68c03)) (q (w 0x100c030871e8c37 0x1a1e43d88010c8a 0x3b6a370c7390f61 0xffc2c4879912ee) (w 0x21d443d816f0b42 0x21bc43b887f108e 0xeb42ec88410ad6 0x1aa41e6852d078e))) (q (q (w 0x2bec04384f10d76 0x63c62a86010c36 0x129c5e7418f8326 0x21e43f084291576) (w 0xf421d6c19310de 0x21cc1d68e330216 0x21e453184748217 0x271a1d6c86f0aee)) (q (w 0x14a465486a9075e 0x15ac6de43cd8622 0x21ec5a38c470b42 0x21040b786bb0d52) (w 0x42c43b83ad079a 0xc44293852909e2 0x21fc437887315f6 0x2e742928875108e))))) (q (q (q (q (w 0x21d48148087031e 0x42e043818f0a4a 0x27143ec8ca51931 0x21c0c783110216) (w 0x64c3f6410b95f6 0xeb67148836831f 0x42e04386b90215 0x2bec13986ad05e9)) (q (w 0x1f52043c10b010e 0x2fca085cead0e62 0x321e6ccc70ef2 0xf4615f8de70196) (w 0x4c2096c1930259 0x64c24641318326 0x12360c9855888eb 0x4ba293c1930aa9))) (q (q (w 0x64c099412f8326 0x137e0c984de8267 0x136a26ec19309b9 0x64c2ab44db8326) (w 0x14b60c985528a53 0x1252249c1930925 0x64c24844958326 0x13860c984e08923)) (q (w 0xf8a247c193091d 0x64c1f243e38326 0xf860c983e087cb 0x242a1f3c19307cd) (w 0x64c4fc45538326 0x155e0c98aba8aab 0x2ae2298c1930a61 0x64c56b45598326)))) (q (q (q (w 0x186e0c988fc8c03 0x2c42354c193161d 0x64c5b647178326 0x1c7e0c9890e8e3b) (w 0x1fc235bc1930d6d 0x64c58047318326 0x1cde0c989048e67 0x2f1239cc1930fe5)) (q (w 0x64c5cb47998326 0x1fb60c98bb88fd7 0x2eea3f7c1931615 0x64c48447f18326) (w 0x1d9e0c987668fe7 0x1fa23ffc193176d 0x64c60147e98326 0x20960c98f76903f))) (q (q (w 0xd0a42ec1931885 0x64c48c43438326 0x23f60c9893691e7 0x306a482c193123d) (w 0x64c6ea49098326 0x243e0c989269217 0x2c1a48cc193184d 0x64c768491f8326)) (q (w 0x24de0c98ede924f 0x3c024a3c1931d81 0x64c772499f8326 0x27e60c98f3c938f) (w 0x2952509c1931e85 0x64c5044a558326 0x2a460c98f569413 0x3c9a552c1931e8d)))))))) (q (q (q (q (q (q (q (w 0x64c7b84ab98326 0x2b4e0c98d589577 0x26c256ac1931f49 0x64c7c949b18326) (w 0x2bde0c98f6695af 0x3e5a3f3c1930fcd 0x64c7d44afb8326 0xba60c982e89603)) (q (w 0x258a477c19311dd 0x64c7ff49638326 0x2c2e0c9900e960f 0x3dfa587c1931d89) (w 0x64c7824b118326 0x2d160c98d949643 0x285a5adc1931d01 0x64c5814a178326))) (q (q (w 0x2dae0c98b729607 0x17da02bc19300ad 0x64c4de45f78326 0x25ce0c98972937b) (w 0x212364c1930d91 0x64c7fb40858326 0x2bfe0c98afe96db 0x1caa5b8c1931f39)) (q (w 0x64c80f472b8326 0x2e5e0c98ce696e7 0x15520c9c1931a21 0x1dac2494b9f82de) (w 0x39e47848826976f 0x2eee0a788189773 0x2002422c9371089 0xc1c71549378282)))) (q (q (q (w 0x220443c881910b6 0x2f3e19c8494978b 0x1bbe37789d309b9 0xf925e8c05f0261) (w 0x1240894b7f96fe 0xf3628a83cc97af 0x12e625c84bf0e89 0xe9c53c44bf9986)) (q (w 0x2fce1338eb497c3 0x18524fdc0cb13f5 0x1dec3dc85290786 0x34c6534c03880a) (w 0x309e03783e49837 0x30be1fb84f50a51 0x4ba52dc4f114b5 0x6ac7bc4c4381d6))) (q (q (w 0x329e7af813098ab 0x32a6003800b01ad 0x1bb465ac77b0919 0x33465b883ff199f) (w 0x339e22f8095132d 0x11a6234808b132d 0x14a2688c44d15b9 0x256c5364d2193a2)) (q (w 0x53409a4d598012 0x38c045812c9b2b 0x25dc296408b815e 0x124a6d6c4af0e6e) (w 0x1bdc35b4db78662 0x1cca6e5c1331b7b 0x82408d4dcf9376 0x293208dc6090416))))) (q (q (q (q (w 0x57c2e24dd583b6 0x381e0e187ee9bbb 0xffc24689d107c9 0xde41b98aa893a3) (w 0x2aa67798b0086f3 0x474779823511c5 0x34448d887091c7 0x206443a813b015a)) (q (w 0x13e443a4b019de6 0x12c423a4e299032 0x26f43aa83e69c57 0x49e1eb81270256) (w 0x274c1f381291379 0x12543b487650eb2 0x38a2093c3d7024e 0x20ac09b8151029a))) (q (q (w 0xce41c689d5024e 0x13f2094c5c709a2 0x21d4672881901e2 0x200420083fd00b6) (w 0x1ffc4de80350252 0x1d644e98d8907ce 0x12544ea87690eca 0xe34093882b07ae)) (q (w 0x16e19c84d10b8e 0x49c02d8a271055 0x134419c85c7071a 0x21f4126853e80b7) (w 0x15ac6fc8af11962 0x262c4398871015a 0x334063800d15e2 0x37e443840f181a2)))) (q (q (q (w 0x1af46b0412981a2 0x33400681df0d86 0x136a095c0f1018e 0x1aac1c3888109ee) (w 0x4ac43a8e230bbe 0x4a4649876513a6 0x262c439843301e2 0x2bc40ef887d05ee)) (q (w 0x31c0668871001a 0x3522078c0ad01a2 0x216c4f78129943e 0x324c439412b80f2) (w 0x1e450f885a87fb 0xcc44f18db289fb 0x14fc0d78f688a7f 0xe34093453f9b66))) (q (q (w 0x20ac29f894110f2 0x21f4438843309a2 0x1f644f7817917f2 0x27ba093c07910b6) (w 0x2c741ae453f949a 0x39a473587c912d6 0x14fc0ec81db0af6 0x2fe4268812710de)) (q (w 0x216c3ec89ef02f2 0x5e415e412780f2 0x3aa229fc9ef0fb2 0x14fc3ec89ef02f2) (w 0x27bc03c885b03b2 0x29dc2d08dd28a7f 0x174c50187b90c2e 0x348c1fa887b070e)))))) (q (q (q (q (q (w 0x3ccc519822b047e 0xadc15e809f001a 0x21f42b681d90372 0x1f644f7817917f2) (w 0x167443b807910b6 0x21e409388730a7e 0x1f640bc8bf90af6 0x14fe4f7807910b6)) (q (w 0x28323aac2710a75 0x1d5415b49d58142 0x5e45fc81d90a7e 0x1e442d87d913de) (w 0x8a2093c12710e6 0x1f64093853f82f2 0x1e442d894113de 0x49e3ec89ef02f2))) (q (q (w 0x1e442d81d90a7d 0x34c00687d913de 0x5e40938b3d057a 0x1f644f7807910b6) (w 0x14fe5fd82f2824f 0x289e0ec82b50451 0x216c0ec87d905f6 0x21fa58ec9ef00f2)) (q (w 0x292c81e4dd38d7e 0x2c7415c8923000e 0x216c09387d913de 0xfb42bb4b1d80f2) (w 0x340c38ca11566 0x16a1f6cdd717f2 0x2cf45554e298866 0x24c2718c07910b6)))) (q (q (q (w 0x1f62498c57b1c52 0x27f40064e57857a 0x2c7472b89fd830a 0x21d258ec07910b6) (w 0x248c15b4e57891a 0x49c0c28229039a 0x1e442d89ef0fb2 0x1f6410f8eaa9cdb)) (q (w 0x1e442d89ef1b52 0x15c6d54e79824e 0x3da4740cdd30cea 0x296a743c7d913de) (w 0x2bbc2748a5b85fa 0x18d419f80049d1f 0x21cc2198de1092a 0xb643ba87e31d1e))) (q (q (w 0x1e9c3d58a031342 0x3a1c43d85e30b9e 0x39e47b488770ada 0x1f640dc8da904fe) (w 0x21c443e882b0642 0x2204006808910f2 0x49c03c885b2076 0x2d2c05083d513de)) (q (w 0xfb40568e6d001a 0x38c403c885b13de 0x37a400641278fb2 0x216c09381db07aa) (w 0x49e3ec89ef00f2 0x1e442d8d4113dd 0x49c0ec8229056a 0x1f644f7807910b6))))) (q (q (q (q (w 0xfb60428874824f 0x1f644f781271639 0x1e9e4fe82bc824f 0x216c6d484fd024d) (w 0x1f644f7817900f2 0x1e442d82bf05f6 0x26a453544fd8fb2 0x27ba4d4c4930f57)) (q (w 0x13f415782651a92 0x49c03c885b0fb2 0x16c6758878855f 0x1e442d84d10866) (w 0x193444044fd90de 0x395432687aa93df 0xabc159812a8f57 0x3362093c1270fb2))) (q (q (w 0x21dc27e8ab503b6 0x2714241807910b6 0x3d4c43d412b90e6 0x1664115859f0b62) (w 0x14045dd42af844e 0x145c44044fd90ea 0x18a41f8869f082e 0x26ec24985d30662)) (q (w 0x1dec3be89a71406 0x56425885271bee 0x4f443e856110ea 0x190c17e810d09e2) (w 0x73443c89d51536 0x4341c381b903b6 0x13a427782fb05ea 0x28404f800b015a)))) (q (q (q (w 0x216c0638e0f138a 0x246a2d8c12700f2 0x1b0440c88750962 0x4ac71a81631dea) (w 0x2c004887d0af6 0x216c707813d138a 0x25ca3bec87300f2 0x220436088750962)) (q (w 0x1df4321864b0cc2 0x32cc4398e0f027a 0x216c4e282fb039a 0x2d7c472477d80f2) (w 0x124c19887c910de 0x19fc3eb89a71406 0x21e443986430c96 0x38ec81d491b90fe))) (q (q (w 0x15ec3d5812b1102 0x3f2c25a891b10fa 0xbec0dc877d10fe 0x32cc439800b0012) (w 0xbf403c885b138a 0x13f627b84fc8257 0x2842d8812b05e9 0x1e442d80c7013e)) (q (w 0xaba095c0ad024e 0x21dc43f87730db6 0x38a455e857b09b6 0x21e41c686270866) (w 0x6e42b587a8855f 0x16c43b82290b3a 0x14cc7f3887a8b63 0x2394734861f1406))))))) (q (q (q (q (q (q (w 0x386411481b90b36 0x8c43c856b0aee 0x1dce03c885b004a 0xbbc11f87a310f5) (w 0x372470c822902c6 0x383c27e8023138a 0x192c093807910b6 0x10a4324863f04da)) (q (w 0x216c70784fd0b62 0x8c012812700f2 0xabc43e8773138a 0x21e4707884709fa) (w 0x1f24437802310e6 0x49c095800d004a 0x12d44d442af938a 0x192c330887f1f96))) (q (q (w 0x120c2ce8db30c7e 0x1f244378023015a 0x2204095800d004a 0x24c443e45b1855e) (w 0x10a402d466190f2 0x21e42ce85b110ee 0x943e4886f0cc2 0x4ac439800d0046)) (q (w 0x3f2c728899c80b7 0x1af42e9859f10fe 0x8a40dc859b0d72 0x220402d856b0aee) (w 0x1f24437838d055e 0x27140068023004a 0x33e443988790256 0x2944506405b8906)))) (q (q (q (w 0xa4c08c84e317fa 0x58c125830905ea 0xabe5c5807910b6 0xbd442e85e312e1) (w 0x57c11f827b10f6 0x372470c822b055e 0x32540068879027a 0x271403c885b1c1e)) (q (w 0x21d470781591002 0xec419684548b63 0x16c403d83f1141a 0x21d4258872b1c32) (w 0x9409e80ad0906 0x383c02d8c95001a 0x4ac4e2807910b6 0x342b38a328763))) (q (q (w 0x1e442d8e0f192a 0x32541d8853b138a 0x16c4e2812b0906 0x26621d8c07910b6) (w 0x326a2afc55f1ed6 0x21ec06e8a770852 0x1e0411f89a70db6 0x12c424682af0ef6)) (q (w 0x8ac2af887502b2 0x372470c83f500f6 0x211c1eb8a331a46 0x21e4707813d138a) (w 0xec403c885b00b6 0x21ea157c12b001a 0xffc40083b18482 0x38643bd848d0802))))) (q (q (q (q (w 0x211c25880dd134e 0x157e707813d138a 0x16c643a8a771529 0x269c24a89391719) (w 0x100c73485b10f72 0x8ac361887b0496 0x2b42418dc91c32 0x20040128879138a)) (q (w 0x10a42af887502a2 0xabc437805b141a 0x216c707812b001a 0x1dfa02dc12700f2) (w 0x16a157c1d91b92 0x58a02dc48319f2 0x37245268bdb04da 0x16c0ed8cd31966))) (q (q (w 0x4ac03c885b138a 0xc5c08684ea80b7 0x9cc2bb86af1e7e 0x17bc2d6455f985a) (w 0x1f3c3ce815b0cba 0x11ac19386ff0e82 0x19fc146836f077a 0x3942e985cf0d02)) (q (w 0x1b9c52487d701c6 0x124c3b68769134e 0x2cbc43f856b096a 0xcc45fc82c105a6) (w 0x157c2be891d0302 0x2b42418163032a 0x189c09e80f110f2 0x3402281b904e6)))) (q (q (q (w 0x30b450a81fb0256 0x1e442d8127019a 0x2a4c43a428d80b6 0x1dec4728b4510e6) (w 0x12443b489a71492 0x16c0788879015a 0x49c09e807910b6 0x12d4348887e864f)) (q (w 0x10a44378327094e 0x206477d888107e6 0x2c8c2b585910b2a 0x2cec184829f0616) (w 0xa340af8f73143e 0x30b40dc81d9008a 0x1e442d8273142a 0x16c09580cd001a))) (q (q (w 0x283c439428d824e 0x33400684831c52 0x16c07888790256 0x21f4093807910b6) (w 0x1d944e984da8617 0x324c27e8433071a 0x16c0788879015a 0xc9e093807910b6)) (q (w 0x21dc4408ebf0ac9 0x21f4437830b064e 0x21cc6fc80f10af6 0x334006828d141e) (w 0x120c095812700b6 0x2d9a185c07910b6 0xfbc19883f506ee 0x2b46fc830b07e6)))))) (q (q (q (q (q (w 0x1af4580430b827a 0xbdc52689711082 0x136c27e88810aca 0x2b4649876513a6) (w 0xe1c09e807910b6 0x334006830b008a 0x10cc095812700b6 0xc9e6fc828d10fa)) (q (w 0x1e5c1f382150b19 0x37e424987690eb2 0x36bc43b8b8d0ada 0xbec420886f056a) (w 0xc9c43987cb074e 0x15ec1858387008a 0x2b4241828d10fa 0x21e409580cd001a))) (q (q (w 0x1e442d805b01e2 0x4dc093405b824e 0x61c2ce405b80b6 0x4ae09d812681e3) (w 0xa5c550405b80b6 0x285461682b903f6 0x109a10ac273140a 0x16c731428d80f6)) (q (w 0x17ec6b04297824e 0x286c093430b8bb6 0x4ac6a0805b10e2 0x1e442d8297138a) (w 0x39bc14882ae8257 0x4ac09d80cf2042 0x16c4388297138a 0x16e03c885b024e)))) (q (q (q (w 0x3f42093c433031d 0xf82095c0ff01da 0x10cc270429787ea 0xdbe2b688c8864f) (w 0xeba235c77109c1 0x86c42043c7878e 0x16361c383268abf 0x211a2c8ca6f03c9)) (q (w 0x7bc17545ad816e 0x260417545b183ea 0x197621984948bf7 0x2d1a330c4b111e5) (w 0x1cc2357c5d9078a 0x1cae31886ff85b2 0x1d9630b8fbf0f71 0x124219bc3370b0d))) (q (q (w 0x380a3b4c4b5016a 0x5042a947738a02 0x1dfe3b587368efb 0xf9a3c0cdcf0d39) (w 0x1e763ad81330916 0x3ee2319c6330e65 0x13fc27d84e11bc2 0x1f8419d833313a6)) (q (w 0x10cc1c687b70e66 0x1e8e03781328667 0x138409983df0929 0x1eae07689188f53) (w 0x3f023e5c9a50e71 0x13dc29345238a46 0x18ee1c6863a9233 0x1e0248dca490e71))))) (q (q (q (q (w 0xe6467f47818bc6 0x24c649d83ef07e2 0x14a24b8c0a304f5 0xffc24649818812) (w 0x267631684e09333 0x1cda4d2c1890451 0xe343e549a98eb6 0x4c405f8c248f97)) (q (w 0x13dc5d249c5825e 0x280e1c684e093fb 0x21da535c0eb1549 0x33409d4a6f9652) (w 0x27fa54dc00d1527 0xea45d881ff0c32 0x3340068eb11892 0x18664ac813b018e))) (q (q (w 0x27fe25484ad0e89 0x1efa522ca4510ad 0x12c424647bf9352 0x2a962858ba49543) (w 0x1cda38ec64d0e39 0x2c0619c8abd976e 0x247a58ec07911e5 0xdcc62f4b238c9a)) (q (w 0x24221b9c3ef07e2 0x15dc5594b5f8ada 0x76c5fc81871942 0x16c3994b6783b2) (w 0x246e48d85d29717 0x14e42498fb71061 0x2f6e67688729777 0x21a2676c0c3108d)))) (q (q (q (w 0x21d267fc8a901fe 0x77c5ee4db38286 0x19343184bdd9962 0x8640988ea29bef) (w 0x10f2701c9b30dee 0x383e249849508ba 0x38a61d481dd0bbd 0x28325e3c3c5178d)) (q (w 0x2bfa718c00b13ce 0x123271dc0790166 0x39b62488e639372 0x238273cc51f09d5) (w 0xffc30d4e87874a 0x3a3e78b813a8c37 0x1552751c06f07cd 0x341c398455580ba))) (q (q (w 0x240c70e82229a0f 0x15b4395490384ca 0x38761ff8a088e57 0x3aa641c8d8b0ff5) (w 0x222c44487571105 0x22c2441c885111e 0x22c2447c8350286 0x404424849f593ea)) (q (w 0x154c3f989a100c6 0x228c2588b030e62 0x3ab67798831112a 0x20f275ac9d31715) (w 0x20dc4168839171e 0x23cc50e882c9d7f 0x3bcc41c84b116da 0x155c75c84909d83))))))))) (q (q (q (q (q (q (q (q (w 0x12c475cc7311342 0x2b443890251d8b 0x3f5c0668ef301a6 0x29dc72e4ed190ea) (w 0x25e48128eb91142 0x28cc36d83f50c2a 0x21ec11587550e72 0x1afc79986b910e2)) (q (w 0x3b4402d88411282 0x33415a80ad04e6 0x22823aacfd701a6 0x23cc30a8fcd0bc6) (w 0x1b6c81283ff188e 0x16c39b89770e72 0x22cc1998ad89cbb 0x397441988b71146))) (q (q (w 0x167439882d91106 0x3ccc43d857b0456 0x21c402d89410f92 0x2aa475688aa95b3) (w 0x228464948aba04a 0x268445588d3115e 0x4094760805b0e62 0x21c456c884110ea)) (q (w 0x93433a86bf0d72 0x3c15a80ad05ba 0x9cc3aa802501a6 0x19723aacfd7019a) (w 0xf2c73a465d8672 0xff61fe88708797 0x3aa441648ab90fa 0x1d56360875491a7)))) (q (q (q (w 0x19c256ccc1101ad 0x124272ecf951d2a 0x1cda4f4cb0113d2 0x227445a4e7580b6) (w 0x3a565db8e74913b 0xb6444189e910e1 0x16c73a87310ed6 0x1dac6fc88aa93d3)) (q (w 0x2b413988711cea 0x37e45b64ea981a2 0x3ab602d886f10ea 0x22fc44e8b011119) (w 0x1b044388daf1d5a 0x15ec15a80ad00b6 0x3b5409b813d000e 0x9cc754898b0d7e))) (q (q (w 0x115a4c5c75501a2 0x125c2774ea988e2 0x21d2577c00715de 0x1f344374ead99a2) (w 0x3b062a4888c8f9b 0x21ba768ce2f1065 0x2b476bc82b0a92 0x2f5c6c94edb9316)) (q (w 0x1d5276fc13d193a 0x6dc0b14a27944e 0x3ab67568ec09dcb 0x2a423f84c70d21) (w 0xac4132827101ae 0x3bce4c58755000e 0x3b7c0878c5f008d 0x3ab44434ef7993a))))) (q (q (q (q (w 0x16c4158ec10f9a 0x221c27b88848f9b 0x13a47688ead1126 0xbdc77b87cd09e2) (w 0x131c05484a700b6 0x1b040568497099a 0x210400380d70d72 0x3b6c23f8ede8f9b)) (q (w 0x1b043aa8f950ce2 0x262c51388410d72 0x6d40d7807c8ce3 0x32746c98caf0092) (w 0x16c56b4ead827a 0x3b063608ead15af 0x200e40189df1169 0x262c51380ad1d81))) (q (q (w 0x1f3434849df8eaa 0xac4132827113be 0x289c4c586bf0eaa 0xbc77247cd8ce2) (w 0x15246c3402f848e 0x32724efc05b1056 0xbc4ef813d1de2 0x27a426684c70152)) (q (w 0x1a442cc84a715de 0x15ec4208007015a 0x4f403e8d92805f 0xcb45d380d680fb) (w 0x1040408c29084a 0xd6e003835b008a 0x380c65387c311a5 0x1f41ad86451b0a)))) (q (q (q (w 0x16fc2dc81b5035e 0xbc2cf868902c6 0x74c0ef8041008a 0x19c43e681b905de) (w 0x1ae402d8a271082 0x9c4139824d0d82 0xad415880ad04ca 0xbe4c586bf0eaa)) (q (w 0xd6e02d8ba510e9 0x8442b686171199 0x2522212c58b0b0e 0x21d47e684251f8e) (w 0x1cc42a987b90f2a 0x16c1ad83311f7e 0x13367688ba4884b 0x1d7424184251066))) (q (q (w 0x58c1f983f50b72 0x77c0228ebb1a46 0x2b4132827303a6 0xbc35f8755000e) (w 0x289c42086b90d82 0x74e2cf898b00b6 0x109602d87e505ed 0x13c44398d0d09d5)) (q (w 0x1094440887509ee 0x109635c86c1000e 0x3ff42bc858f07e5 0x9cc0e984250752) (w 0xbc35f875504e2 0x166c1a880d683a7 0x9cc1d48ffd0af2 0x1d5400382b504e2)))))) (q (q (q (q (q (w 0x10960e9898b005e 0x11c0268049084d 0x13636088e107de 0x13468e8207008d) (w 0x1ae435f802f0eaa 0x283c4a98c58808f 0x22a2026c6b909de 0x25e47e684f70bc6)) (q (w 0x192c6e7869f0d3a 0xe9c1ce8ad90d22 0xac413882fd008e 0x74c3608755000e) (w 0x1ae402d84251102 0x11e35f898b005e 0x1a4472e87bd06b5 0x24f402683f50932))) (q (q (w 0x1040228ebb07e6 0x1c158826505ee 0x10940e9857b0b32 0x1d5401786c10d72) (w 0x11a017c273056a 0x1a42017c02f05de 0x3bcc76f8c2311be 0xbbc1868ead048a)) (q (w 0x289c35f82b104e6 0x32746c98049027a 0x1d544c586c1005e 0x32746c9804908fa) (w 0x9c4360802f027a 0xbe4c5875504ca 0x351c53c83a90af5 0x1c025837c808f)))) (q (q (q (w 0x1360ed85da8097 0x394a0e9c9010a4d 0xc72103c89d07fe 0x1e457f42459b7a) (w 0x109627b863a863b 0x201c4218d930aa9 0x178c43c447d823a 0x2b5224cc6111102)) (q (w 0x100c1f2458f89ee 0x18ee0d28dee8b7f 0x1842338c3870edd 0x372a34fc36106ca) (w 0x124a3aac11d0f76 0x1eee258875d816e 0x28c475881dd13c9 0xa3c0b147cd81a2))) (q (q (w 0x89c6e182bf0356 0x210e7d081628fcb 0xf161f983c507e1 0x1d8a44ed00707e1) (w 0xbc15e48cd8b26 0x2526214847491a7 0x2d342208a3d07e1 0x32c252495386a2)) (q (w 0xbea4c5c351089e 0x11b477d49df9d76 0x277c4a98a3d08ee 0x254e139898b001a) (w 0x35e4777863b057d 0x30b450a81fb04e6 0x283e0a588f293d3 0x277c1fa841d1002))))) (q (q (q (q (w 0x31c8128972944f 0x11fc64280a510e6 0xa7c33989ad08e2 0x30b44f482fd0c96) (w 0x227c4408a27001a 0x1afc13986bb12a6 0x1afc43a819310ea 0x166c30e8a0688ff)) (q (w 0x409230ec18b06aa 0x28124a9c13d1712 0x3eb24b9c027004a 0x227430c8a4307ea) (w 0x289e440817f030a 0x34c44f8a431b1d 0x1c0c2bb8a27140a 0x1afc30e895312e6))) (q (q (w 0x21bc43a847f0d76 0x171223fc05b0d86 0x24742cd8ac50d16 0x3ba43538c2c8c3b) (w 0x9cc2bb89538c82 0x175c17d4a279bae 0x289c5218f3f15ab 0x34c1f883f30c3a)) (q (w 0x375c00482730046 0x9cc56a461d92e6 0x19043c98ee895ab 0xfcc51385c715aa) (w 0x9cc30e82bf0316 0x254a30ec9731bae 0x12d450b495384e6 0x11fc30e886e92e7)))) (q (q (q (w 0xf540fd8f168c3b 0x269c3bd8e56944f 0x1a9c77d8429091e 0x2b8256ace510d8a) (w 0x21c46548ad519ca 0x2b44a9857714f2 0x2fe46f68c2d1ee6 0x2b545868ca895ab)) (q (w 0xcc44a9857714f2 0x7ec0ef804507e6 0x2fe413989df07ea 0x254e13982fb185a) (w 0x2aca4efc41b1001 0xfcc49e85770936 0x165459d816295ab 0x1141f98ad50302))) (q (q (w 0x254c50a8af103f6 0x7ec31d4595985a 0x1a9c77441fb942a 0xae24a9c2730c82) (w 0x30b42ca82bf03f6 0x1a1416d41fb84e6 0x7ec00689e90536 0x9cc15f82b9034a)) (q (w 0x1a1678b800c8b2b 0x2acc4a98ca117f1 0x2b562eb893c92a7 0x2fe45b3818103ca) (w 0x289c0b183d5155a 0x254c00689e9053e 0x2b660fd85950d0a 0x35240f2857515a9))))))) (q (q (q (q (q (q (w 0x289c14f8ad90566 0x2ab400689e907aa 0x7ec2ca868512a6 0x7ee23f861d10de) (w 0x21c443e875710e5 0x21f223fc87910ee 0x165643c88770e56 0x18766cc8dbf0c09)) (q (w 0x149a342c18917a5 0x234c15b472b895e 0x252619c894891a7 0x19bc35983c90c09) (w 0xbd427484eb039a 0x181635c86bb05ee 0x254e0bf82d311a5 0x27a6228844b01ad))) (q (q (w 0x35e2513c8131939 0x7546cb4ad58016 0x2bbe004903295b3 0x34b2578c32316e1) (w 0x5345eb4aff8012 0x251618f894496cf 0x310a291c1530a45 0x244904b7180f2)) (q (w 0x275600589d49243 0x258a025c15d0095 0xc8c58849638646 0x17de02d85f69623) (w 0x180a5ebc323194d 0xc841e946038c3a 0x187608e8aa887a7 0x2eea190c3211389)))) (q (q (q (w 0x2c5ee49c58906 0x165602d85949553 0x1a1a382c0790e09 0x1e437c468780b6) (w 0x2eee20d83ee8df3 0x1c6a02bc67500ad 0xc8c668431f863e 0x1c6e0658d588647)) (q (w 0x40c20a1c1430c39 0x76c185461d80b6 0xaee1bf82ba8617 0x124237cc0ff0df1) (w 0x3fea5b1c64b16c6 0xd5449c8e13035e 0x308e165882697bb 0xf8a5e7c0c3179d))) (q (q (w 0xd5c6464c2997ea 0x24ec6204c4397fe 0x238464783ee98b3 0x323e1828d2891c3) (w 0x17ea14bc387052d 0x136a653cb7101d6 0xdd44664cd19e06 0x1fa62f187e886eb)) (q (w 0x23cc4508aa51035 0x22864d48f5c9037 0x341a466cfbf0ef5 0x22de45888b713ea) (w 0x4ba683c6dd1ce9 0x4fa26ec4dd0ee2 0x21623b8c13d022a 0x3f3c08a4d0d8166))))) (q (q (q (q (w 0x34a6165871e9a3b 0x33da696c3111931 0x280a67bcce3035e 0x17ec4934a0381fe) (w 0x38ec43145fb903a 0x352641988a3109e 0x249e4939005025d 0x192622782770c91)) (q (w 0x4ba595c1a31655 0x1f642664d599b7a 0x1f6668a88ae899b 0x221c45989790f95) (w 0x10045d24d159146 0x98e14082629af3 0x20ac42d8ac910e5 0x361e02d87370dba))) (q (q (w 0x366609e81171939 0x21ea611cc231075 0x21bc43b887f0c36 0xb2c4854dcf90ea) (w 0x209c41d88390ff6 0x233a3fdc833106a 0x19144b1490b96da 0x318c3d649639b0a)) (q (w 0x318e667812e8f5b 0x224a266c4cd1065 0xb2c30d4ccf89ee 0x37be0c48cde8c37) (w 0x11d2667cccf1109 0x1c9c2944e038672 0x184c1ff8fec8e4f 0xee41ca4e3b8c2e)))) (q (q (q (w 0x176470d85de872b 0x130c16683189caf 0xb362f685ef0976 0x15a471183c70bb1) (w 0x2c8c27d87f68633 0x193448789af059a 0x1f8c3eb87b910e6 0x21fc2d0805b1f7e)) (q (w 0x64c43a43c7952a 0x130e20c8eba8977 0x341d38a3907e5 0x12c44388ca51a36) (w 0x2e9427884fd10e6 0x4ec09e805b11e6 0x28cc09d45ed87ea 0x56418886048bdf))) (q (q (w 0x22041f9807b09c6 0x17b40128e1919be 0x17bc43a813b14ca 0x326a302cd69001a) (w 0x261c43a81590bda 0x28cc70c807b09d2 0x2eda2f6c13b026e 0x3b1443a47f78662)) (q (w 0x2b409e887113c2 0x3409d81371a36 0x22022f6c05b0bda 0x159c30249e19412) (w 0x17bc09d80251486 0x35bc2f68d69001a 0x13dc3234567826e 0x1774102824a8bdb)))))) (q (q (q (q (q (w 0x2cac12545ef949a 0x4e403d85ef03a2 0x18167cf888c8bdf 0x28e642880c31069) (w 0x2102532cd9b10f5 0xeec40f4a9599b2 0x37cc51c481f87c2 0x2fdc24884751b22)) (q (w 0xfec7874bb788ea 0x58a5fbc527091a 0x411a64dc239047a 0x262c72f4d9b8d7a) (w 0x42a4c5c275089e 0x212c522410b84b2 0x37ce00387c8948b 0x21ec43b8c9710fd))) (q (q (w 0x39761c683e2992f 0x2ca619c856d1651 0x21840768ed9102d 0x1bbc0964817903a) (w 0x1e7636e879c8ddf 0x2e3240ec1c30fcd 0x229272fc331193e 0x22b445388951652)) (q (w 0x314e62985869d5b 0x21ec40086451bfd 0x224448588b89bff 0x3b0653980869217) (w 0xc7a6f1c0091bc5 0x3bb20e0c1c100ce 0xf042e640bd817a 0x6642c44ec58772)))) (q (q (q (w 0x36f45b84ed98342 0x38f671e8a5e9b7b 0xd347198d0f17a5 0x33345a74edb8aea) (w 0x214a5a7c441164e 0x12bc4794df59bea 0x33640138df29dbf 0x70c4a24df38452)) (q (w 0x30ec1bc832e9dcb 0x3bbe7c8885a9ddb 0x1bdc3978ac90556 0x3f2c02d86b700b6) (w 0x211c059854b1b66 0x4c01a86e89de3 0x4b404582ab1d8e 0x1bdc373872f12ca))) (q (q (w 0x19345a2867f0fba 0x130402d86bb1102 0x22e059854b1b66 0x1cbc1558ec71ddd) (w 0x29923eec0b300b6 0x12341fa808b1c8e 0x3bc443987dd0f0e 0x3f2c423887f0982)) (q (w 0x1ada045c54b1b66 0xdac23447dd80b6 0x38c155801300c6 0x1cbc4b2812d01ca) (w 0xefc3ee86f70dce 0x130402d848d0a4e 0x2334059854b1b66 0x21fc02d808b1082))))) (q (q (q (q (w 0x3efa045cfcb108e 0x1d6c1f340e380b6 0xdae38781ca81cb 0x373a234c77f0929) (w 0x145409f46e79f96 0x391e49f8cb2919b 0x19126dec05b1b79 0x3f72777c41b0832)) (q (w 0x1c542ef4ef18b42 0xd447fc47158bb2 0x39fc4394c8b9916 0x165c3448c8c9de7) (w 0x3354719832e9def 0x32d60718cb499ab 0x38ce2238bfd09d1 0x21d277ec6c3208d))) (q (q (w 0xfd43618f01996a 0x21fc36188750982 0x13044794f038d7e 0x3c2643f8f0580b6) (w 0x4f43618137208d 0xa7408b4f039e06 0x2c02480a91e2f 0x283e2008a0e9e4f)) (q (w 0x21d402d8db30cc1 0x3cd61f883f50836 0x1dac05a8df90925 0x16c79a83310e6e) (w 0x2a4c4154f3590e2 0x3cd60068f351e7b 0x29da4b9c97310fd 0x19827a0c87b0c8a)))) (q (q (q (w 0x16c20c88751042 0x34cc420466187ea 0x26444718f3c9e87 0x21e40e1805b0e72) (w 0x1df6056877c9e8f 0x295470383011ea9 0xafc35d824d1102 0x2494118877d045a)) (q (w 0x21ec549882b00ba 0x1ce44c8800f1e8e 0x8b643c805b10b6 0x2b4c44e86610c89) (w 0x8b40b2818b02fe 0x200402d820d0386 0x347a1887910b6 0x8b607f8f3c82ff))) (q (q (w 0x8c635b86f7170d 0x21cc1168a9b1056 0x216c400805b074a 0x8c2180c17f001a) (w 0x17ba118c80100b6 0x89c06683ef1e06 0x20aa2f7c00d030a 0xc040bf85ef0462)) (q (w 0x8c41168ef28463 0x8c60bf885b001a 0x1ae447186191055 0x17742bc8c970372) (w 0x18542cf85e1190e 0x1ce43dc89910c2e 0x3c0c43d86451f7e 0x3fc41d283ef07ea)))))))) (q (q (q (q (q (q (q (w 0xc0602d88411002 0x208430c85431055 0x185c64b89ed0d72 0x1914439885b1002) (w 0x243a2a1c87710f6 0x220430984b50d2a 0x1af44f684df10fe 0xfbc43a83870d82)) (q (w 0x21dc2a183f50812 0x21cc116880100b6 0x150e43d864510b6 0x150c0c583551b61) (w 0x9c0128c088a87 0x10cc270838707e6 0x1b743ba854310fa 0x16c7df87370f72))) (q (q (w 0x150e42d8873045a 0x13841c3866107dd 0x8b402d87370eea 0x8b643e843310b6) (w 0x2aba2f7cf03140d 0x21fc43a882b095e 0x1afc32386c30c32 0x20042a1822d0d76)) (q (w 0xc04439884110b6 0x5fe006817f0462 0xfd443d86450ec9 0x321c50385ef0b3e) (w 0x1b041e3422d80b6 0x2202118c40910ea 0x1ae443a882113fa 0x20041188c970d82)))) (q (q (q (w 0x3efc3dc887710e6 0x21f4322887b00b6 0x102a118c3d703f6 0x14e456084ff06ce) (w 0xe1c198888109b6 0xfd41f783f10d76 0x1cdc3ba876b0866 0xc0630583d700b6)) (q (w 0x152c41085ed1749 0xcbc22d83011b56 0x15e41188a51181e 0x21040fd887d045a) (w 0x5fc00683d700b6 0x8b643988711e6a 0x8b41d281fb1ae1 0x5fc00683d71286))) (q (q (w 0x25a2116c8711e6a 0x241429381690caa 0x1dec2a9848b090e 0x5a627884371f7e) (w 0x5a44108515028d 0x174268805b1056 0x7142748a931056 0x165455d8429037a)) (q (w 0x35c412683870c6a 0x1ccc3e3880112ce 0x15ec64188770ada 0x21040fd887d001a) (w 0x21c479a817f00b6 0x5a6116887907ae 0x4ca118c05d1e79 0x378400280930176))))) (q (q (q (q (w 0xa141188a931056 0x11fc43984331212 0x320c43b856d02d2 0x1ccc36e87750f8e) (w 0x7ec43e857b1cea 0xa8c1eb805b1082 0xb74400800d001e 0x21e44388f3502fe)) (q (w 0x253c24a4169845a 0xe4c3b58005011e 0x21dc55d8737070e 0x16c43e857b1906) (w 0xb7400788710546 0x7ec142887310f2 0x61411481b907ae 0xc061eb81fa8463))) (q (q (w 0x15ec64186ff08fd 0x8c602d82310602 0x15ec6418b5f10ed 0x8c443c805b10fa) (w 0x21cc180887d0866 0xe1c6b8423190e2 0x15ec64188771576 0x6e411881fb10fa)) (q (w 0x21e40b481850452 0x3479a817f045a 0x5a61eb805b10e2 0x20e20bfc68b11a5) (w 0x1d4a116c80d00ba 0x248a118c73711e6 0xc0615e82bf0366 0xe4e003800902d1)))) (q (q (q (w 0x392a1e3c76b0921 0x34c65d440b8012 0x1c23fc169086f 0x14c443d448b8012) (w 0x34ca298c8751002 0x34c4944543800e 0x3cfc05082148bdb 0x322f7c2731566)) (q (w 0x28452b43d587aa 0x198622f843a8cab 0x88a345c0071a95 0x88e0c281cd0476) (w 0x1a36811868d18cd 0x1bfe27884eb1be1 0xbda3a9c15f1531 0x16623bec9c90d56))) (q (q (w 0x22760c482270c3e 0x18fc27486a5167d 0x2c4a494c451154e 0x8c6b549439fea) (w 0x2a660c48f1e929f 0x297a54dc18b1c79 0x17125afc5990366 0x176a1c1c383036a)) (q (w 0x1f4c7894b879eca 0x319e0e18925128a 0x1c043e9831f0ae1 0x8bc11986cf02b6) (w 0x319e0e18ef918ce 0x321e69e849b1a49 0x39bc15781d91991 0x1a0e3418eca9993)))))) (q (q (q (q (q (w 0x351c6a680231975 0x352e1e2832e9a67 0x2b221b8c3711631 0x31cc57c4b198166) (w 0xd446a54af984f2 0x25f64be84da98e7 0x352e5a6844118e5 0x4ea6b5c4b11161)) (q (w 0x3c46d78df1804a 0xa3c7ed4e3d830e 0x392e75082bf1656 0x3cfa77cc4b1172d) (w 0x87c7254f1384d2 0x4b402c8f3a9c97 0x2d1202cc0790262 0x29247bd4079895e))) (q (q (w 0x2cc5784b458e72 0x36de6db859a9e7b 0x3e43f9809109c1 0xf8a7a1c7370eea) (w 0x13a41c384f11a42 0x8c4a04d2189de 0x3d5616582aa9e8f 0x1ea23aec4b50eb9)) (q (w 0xf923d4c4350176 0x3d5e5b683ff0912 0x1f227afc28f1369 0x39aa7b2c3f3008a) (w 0xd761ae893d008a 0x307a5e4cbc90971 0x61c02b4f67830e 0x33cc1f84f71830a)))) (q (q (q (w 0x68c2cd4cf3844e 0x10346364f77835e 0x3de60c4894098db 0x36ba7bdc1871281) (w 0x61c1e88a571e72 0x27940ee800d0142 0x1dc45644f39936a 0x1db45b786f709e2)) (q (w 0x20ac43988ab01fe 0x3ce443e8871096a 0xa6c7b9887f1d96 0x89c0d5816305a2) (w 0x3451880a10132 0x27940e881dd07a2 0x2b47bd885b030e 0x25ca455ceb7136a))) (q (q (w 0x166c438859f1bda 0x1c0128de71b86 0x26d475b82c11156 0x22ae7bd818700b6) (w 0x1b3a4b9c05b142d 0x3cec30982e703ea 0x1adc3f787b90dbe 0xb3c30f887b104a)) (q (w 0x166c0dc859f12e6 0x38640128de90456 0x3024006827f001e 0x216c0c3805b04fa) (w 0x7d67bd88ab049a 0xb3e16d8b2b044d 0x61c133809f1cc2 0x7d216dc8ab1ef6))))) (q (q (q (q (w 0x47416d8c091952 0x7d633a8f7b030e 0xb3a16dc9a90b7d 0x25845a58d75051e) (w 0x19d40fa882b1816 0x7d67bd88ab030e 0x99c73082d31bb1 0x3dec45581870016)) (q (w 0x18c2147c1f510fe 0x197c30982e70d2e 0x330c3dc86df0f8e 0x1fbc41286b70e66) (w 0x16740dc859f0ad6 0x946f4882b0b36 0x8ac0068ea1001e 0x1afc7b4887b12c2))) (q (q (w 0x9f4604827f05a2 0x16c0fa887f051e 0x216c2e381870afa 0x3dec43e88ab049a) (w 0x7d642088711bf2 0x3f6c0b182051391 0x36d41348f69035e 0x3022102c8ab030e)) (q (w 0x7747ed82671556 0x3dec0c38c5513ca 0x7d47b482051156 0x21ca0fac841040a) (w 0x411c27783ff1e96 0x20ac360888110ea 0x36bc4ac849b0d72 0x2b4078818710de)))) (q (q (q (w 0x185c1fa83ee840b 0x25b41028fbf0f72 0x15f402d82a30cea 0x7d42bd896b0b3e) (w 0x21040c382270456 0x5045e84205800e 0x1adc4ac86f71056 0x20041f7886f1b5e)) (q (w 0x297c133c2410c42 0x11460480ad040a 0x89c66f80070016 0x61c02d885b1d7a) (w 0x21040fa857b12d6 0x39bc8098e18840b 0x73417789230602 0x15ec4b58187040a))) (q (q (w 0x39ba102c84103ea 0x99a13ecda91ee6 0x2d7c7948227008a 0x9f4056896b00b6) (w 0x26d475b8025165e 0x7d42bd80f1040a 0x89a133c841030e 0x2cbc0c382d11fb6)) (q (w 0x7d42bd82051d6e 0x21044f282671082 0x99e5448492840b 0x3adc7b482691c3d) (w 0xcc402d82da84fb 0x129c2f1885c851f 0x21fc35c86911102 0x21d420488211dbe))))))) (q (q (w 0x2782167c80100b6 0xb3c75d86bd07ea 0xa3c437835110e2 0x3adc58f8b4b0c72) (w 0x2cac0d781ab13c6 0x16c43d824b2026 0x200410281f510f2 0x89c11589e503f2)) (w 0x147c841030e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(2,17531416866987303042629638),(16,13356040329),(23,1121499123834839191),(35,8929264581400738447499),(37,792728652911616139),(38,1062978719843836079),(39,8633859946850014077069),(43,1035928528602734689),(44,117578587760862821385158673),(45,63),(60,106390084357094681826557981),(62,8264934065427111280673),(66,9150666050926625734753),(67,1094496220117393614),(69,9150643506535646109727),(78,116562393989269),(94,93694961032858202682998803),(108,117659959279767),(110,1540284404713799735),(113,413),(114,1932087675817869326),(120,1040455772025577647),(133,37783396492986988307603485),(141,623994324093756131316914692244),(147,4243165518152533000218),(148,102816753770662),(149,851248505401106459),(150,10551816850933027127318),(151,10551816850933027127310),(152,10551816850933027094542),(153,10551816850382935736334),(159,10604478497),(161,436899197472858143),(163,86871888756769),(164,1135037413930393772),(173,222104838832168),(180,963884131992879242),(181,13208413748962376736809),(191,1121524412870746278),(199,414381199000584218),(201,1117019163707097185),(224,3800385095994014294027),(233,1292586425544015904),(244,9298240006267967193133),(250,129208119910446),(251,128452353101016640017219596),(253,133603213631566),(255,1094503917571096749),(258,133056410607662),(259,72543814282106348826730577),(261,138554573168781),(266,133603213631638),(273,8892172917275381571719),(278,8855148803294063091727),(280,4908897787115656864779979163172886),(289,8892267487368991449233),(290,3357586677029776121870),(291,131953275027600),(292,123709286916303),(305,34456525938062699905761286),(307,846820809089579371508592730134),(318,8966203114338980913327),(324,1819518574713471015),(326,72543814259587258091184289),(327,8855477587509485355022),(330,134702188298408),(331,1504317188130594886),(343,102816418226315),(349,41210976806738123073608841993915646098),(358,4612231016112022298681),(359,4949482415175870948709517335650352),(363,16644513974),(364,3449203),(371,1414163272303001642),(372,517946946456313882),(373,1414163272302936090),(374,1414162721943142426),(389,9298217483319410811053),(393,9335043388333549133969),(396,4787230566592869173743951543910560),(397,94905289007702009469853725),(398,409860003831472150),(399,463901001343385614),(400,123623216840921568749264910),(401,279803768576604364068803043350),(403,12765664862997775466522),(409,309519770386672096487546535967),(410,67797402372312750923445173886997069834),(411,13208337187768711700553),(417,846849518089030855946956030024),(429,123151476981792),(430,579425459663930110100767072390),(437,14905446625006609326090),(439,9150638968851158327395),(440,8486475169637500330190),(441,121510599196879),(442,131957033328807),(443,29319698144468883111936022),(444,1058466323519627465),(446,6494010606653822566534),(449,136355549880457),(457,117661637206151),(458,32039633637626512138633226),(464,127008023109782),(470,8634058098081557733406),(472,97318524297328),(482,13893214406),(483,1932092624492707862),(485,111611974221965),(486,8929264586899236511901),(488,7932924208295196278922),(489,195611453197918226425913270294),(490,842273747041861766),(496,1504246261309063238),(497,1504246261309063182),(498,1504246261309030414),(499,1504245711217672206),(502,9150666050929377599622),(510,12618554848791562485782),(517,8929061901823173116039),(519,355814610286411807),(530,37782879903088132489469969),(539,118211393020039),(564,391858252256100374),(565,1292583126337929242),(570,1540279456911474758),(574,4543690597877144389958563132596246),(575,932345737978658951),(581,13893034119),(582,1585320401054597152),(583,12617969311018801217558),(584,1540279456911474710),(585,1540279456911376406),(586,1540278906820018198),(588,13577938674006771957840),(591,123709622509772),(604,224306882355276),(605,1117019166458962054),(607,29319734988405887140585478),(609,1085491219147350155),(614,623989487689330235919275655198),(621,1558296054712647754),(622,227808473316451472254693490702),(623,1558296054712582170),(624,1558295504352788506),(630,120410617757789),(638,725166959570427995),(644,1837521980522823709),(646,37480131907821365445066780),(651,139103053766856),(653,120410953302163),(657,1013422626637512849),(659,1585320401323098144),(660,1585320401323032608),(662,1585320401323098192),(663,8855473083357954695207),(664,12987588814957059964960),(665,1094478076094832808),(666,9298226489421435928732),(667,284755528881373903497283764246),(668,12618090910408166268998),(669,73148646149317541103812746),(670,240188175866973202366140203030),(671,1139513522008703144),(672,12765628834750780792858),(673,1053944579668435079),(674,12322888959833724805134),(675,1012721393541556220450100592650),(676,355810211233259542),(681,279240771163570190),(682,14508844000472858901004305),(683,436899747295903776),(684,4612231017210124419128),(685,8486213872887242481687),(687,11142617080943813640206),(690,1139513522344231051),(691,120410416210079),(703,1085484072322023622),(710,12766061192959392145434),(711,309514329630169992153807454239),(712,73148646149317538956542123),(714,1089999768120098866),(725,13577348635934796931113),(726,12214525975),(727,891425031574052344718489616454),(728,1414190210337841178),(735,12322933991431280402446),(736,8597218681173656813736),(737,8670811988390866665606),(740,945838393240854617),(758,968389382498607239),(759,8966135553199758074039),(761,61147003124512628533347499552801423432),(763,1089999768119722022),(765,539789007449265794708884676622),(768,10551803340134145040406),(769,1080994218401956027),(770,8855473096552094556231),(780,9298253517065574342815),(781,36574175471427284128686112),(782,136351656067094),(793,522480784197009458),(797,102816753746087),(802,131951059410991),(803,1974396),(804,1094498968694907027),(810,1058466322848080019),(812,37783396502006285545832488),(814,103367400792108542871592982),(816,12470512455318239862802),(819,1139544310817661106),(823,136355885244595),(824,13356357008817132494946),(833,9187573052624927924434),(834,1040455772226838663),(835,8855085730906832756774),(837,1035930730847658123),(838,1121529912307933331),(839,8929206034605582499975),(847,1657386792527667271),(849,9150688574425945243852),(852,279253966913945622),(855,8707921672962785812686),(856,8966131047950527881366),(858,138544975421531),(859,3539006),(867,213856219643910),(868,846824135369716858559388114966),(869,216055242899462),(870,218254266155014),(871,213308745809960),(872,34456525915544702910005266),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(877,3481969),(878,3514655),(879,3547451),(880,2990435),(881,1058470171944280203),(883,74962256289213462840000544),(884,27202970889757340920266758),(885,3350811),(886,3383583),(887,227808473316451472254693490710),(890,213310893555784),(891,3547423),(892,427444833521999235499864098696168592367630),(893,218256548134952),(894,220455571390504),(895,1135018167241547869),(896,3187043),(897,76171477315281164759916679),(898,47688366808428672603897123629693132814),(900,3350823),(901,3186987),(904,3350827),(905,3187015),(906,4766925866810822756533348409401358),(907,544983387828838450),(908,2039904),(909,8486470661088258408595),(910,37783396492986989851140125),(911,544999332492329016),(912,3186995),(913,1035945570160394329),(915,1400672816600842272),(917,12987052816778924843040),(919,3547447),(920,3440702),(921,3407934),(922,1693419988130209847),(923,3506238),(924,3473470),(925,195168951697480),(926,218258695880776),(927,3285347),(928,222656742391880),(929,10551929453568162258970),(930,224306009833544),(931,27808651491856696322809878),(934,9187568539678377894089),(937,131953543487632),(938,247715023680618510),(939,111829881547431942942285874),(940,3481935),(941,3514703),(942,1540297598853234743),(943,186372858675272),(945,1080992019110232231),(946,508963937866727472),(947,940939013525403965817992208413),(948,1540297598853333023),(949,3514711),(951,13356005721448725102666),(952,990895282718933025),(953,1094443435035156509),(954,3514715),(955,222108463186019),(956,1013431426757615773),(958,9335147005214604091562),(959,2809918),(960,4612208498113751007292),(961,12765561280205473407007),(962,11437373169657520209951),(964,396364600662482975),(965,111225787617547597250273360),(966,1824024375511933004),(969,1139545412208287850),(970,3449191),(971,3481959),(972,827043686533867342118183862342),(974,8701369146621527943908864100089870),(977,86441110967258649601458198),(978,3416427),(979,6899911046515867697290),(980,57496048109911269118097682656053641235),(981,1288079524898267165),(982,13392746057516965945366),(985,33853944816845430664527933),(986,37480832969660159670714408),(987,225331384312137681361747558431),(989,1540284404713701431),(990,1135030266030686301),(991,32342566113845914806902846),(992,119857237205085),(994,132503433502889),(995,3416435),(996,1053962173465280650),(997,3984978655114472964138),(998,8670902060383414247575),(1000,7626493056676983223126425174900808),(1001,1823983689688825871),(1002,11585118278274758623261),(1004,9298212975317508284491),(1005,85770296074299),(1006,432),(1007,102266997989527),(1008,3948017612972844769342),(1010,56221876731642479375466634),(1011,32989308600346),(1012,309519165923789306921090285597),(1013,827042477460455760500823244872),(1014,123624987840968476690931730),(1015,32438948806682),(1016,846853145309220565352855535686),(1017,279240771163602966),(1018,34760417753075723381891134),(1019,1932153647455199254),(1020,9150593984536695742522),(1021,614090803521236674389535227934),(1023,1504253408134668358),(1025,1080987069696835665),(1033,139102919475357),(1035,8043618172539943247899),(1037,76170222544800059247542304),(1038,481918149437284378),(1039,6774587279018832520536411041497158),(1040,15033565217),(1041,106394622792125094088638496),(1042,3383355),(1055,500184299868538469886584078382),(1057,824257699667894444),(1058,4665414777546452971113285337604128),(1061,1117010367546597430),(1071,1053944579131260967),(1074,931005871798895159290219675704),(1089,7505090787060779112545627602010162),(1095,1035951070201561121),(1102,1085494518957334663),(1103,136354475982937),(1104,34155954825249060804501518),(1115,599233709661082646261868773414),(1120,1135036313881665675),(1126,1013431426891366433),(1129,1121499123901980838),(1131,73450766923757856256327884),(1132,10551929453568162258958),(1133,95667176218673),(1134,12322934001327489499206),(1135,14832836817),(1136,130306356666570),(1137,11142342353119804121105),(1138,13355924648408021327914),(1139,9150621011627119288416),(1140,1117024664016519257),(1141,129206509478033),(1142,1117019166458298457),(1143,2515318406800869481697668424515616),(1144,963879732268687506),(1145,436897547735777312),(1146,8264979067335235330075),(1147,1094503917638443206),(1148,119311240388806),(1149,36573216146140614382198798),(1150,4612194984016132833342),(1151,13872496542763753201752),(1152,2892063),(1153,72844680538322124993282214),(1154,4243233078742872473638),(1155,3948017612972643303450),(1156,522480785270915134),(1157,614090803299794646622169186336),(1158,8486322008206566809616),(1159,4464634545523806371902),(1160,3088695),(1161,36573880323514957748928556),(1162,896344759624742151614636867626),(1163,1121523314097250473),(1164,12987070831177367224352),(1165,481939041164967978),(1166,1040440377856114857),(1167,563013732344234046),(1168,8486344547653704138899),(1169,842273747646120104),(1170,11142315338119512449038),(1171,708167595791297905581151739918),(1172,1117026313419055251),(1173,1058466873409683663),(1174,9150666051479267770566),(1175,1094495670428688586),(1176,1040451924674601105),(1177,15101206687),(1178,3023159),(1179,9663946783),(1180,1044962120431952007),(1181,116562259992721),(1182,1035945575932575878),(1183,1094477525801844870),(1184,129205167055014),(1185,76171477315281166639186055),(1186,11142297321521979711530),(1187,4612231017210392854588),(1188,12618523262569463603279),(1189,1094478076094898346),(1190,2482463),(1191,127008760848519),(1192,108205613165563492789141574),(1193,1121499123834757255),(1194,123708951281809),(1195,18943669410329915909079727572120764447),(1196,14429905055),(1197,1035943925054292115),(1198,9298276039463032791218),(1199,14020088512500382261301),(1200,129204361674891),(1201,4868288383930469227183953877917722),(1202,1288082823433150478),(1203,1053945129088696458),(1204,121504357154906),(1207,132506184548448),(1208,1089987120515678387),(1209,66527433523256),(1210,139100771729565),(1211,3514721),(1212,9298240005718076661856),(1213,3383643),(1214,1589821252104241226),(1215,3416379),(1216,12987016787981905428497),(1217,8855491084563197567006),(1218,9150404784419448447030),(1219,1013431426891784399),(1220,74962330121229603585056975),(1221,8966171580347039801491),(1222,120960977592525),(1223,139102919450829),(1224,3481903),(1225,11437814525719537303574),(1226,8486326530506415587462),(1227,3099395317538511470598),(1228,12987016787981637378080),(1229,1135043461982617789),(1230,104576326593708772664172570),(1231,37783101309046415067316241),(1232,3449175),(1233,240186966941153587736965496854),(1234,127005338452103),(1235,3383639),(1236,2744382),(1237,2547999),(1238,136355885326525),(1239,13872496542763753201720),(1240,463901001410535438),(1241,3547439),(1242,1040432131183337622),(1243,9150593984536427307062),(1244,2892119),(1245,3416445),(1246,12766200861180406939674),(1247,968389932254576791),(1248,842269349062525062),(1249,986407080079843475),(1250,846816880043695580120248672326),(1251,3473467),(1252,1094504467595583658),(1253,32039633624114613744893967),(1254,139103322202322),(1255,3383631),(1256,34155733468823776454246414),(1257,3416411),(1258,1053962723153600659),(1259,1094503917571162290),(1260,108203104070562660382826534),(1261,2744607),(1262,1099011914909573335),(1263,123709085573136),(1265,1044962120432017583),(1266,127005875364010),(1267,1053958323832209555),(1268,8966104024150317392006),(1269,102816082608267),(1270,15100354663),(1271,138546586230899),(1272,13208413754460270542886),(1273,8633787858466026315806),(1274,8634112177563386011744),(1275,102816149790859),(1276,4612194984015730008106),(1277,972895731307700371),(1278,4612122917624391122976),(1279,1837521980254511180),(1280,1080987070167130256),(1281,104576031409769848825667615),(1282,1094477526070509718),(1283,127007553347719),(1284,4612194984014522073136),(1285,6494024117452704669832),(1286,1053962723422486666),(1287,436897547668668433),(1288,8486484158686758821927),(1289,7708172341677700124820318760296474),(1290,133603213631658),(1291,544992735422562360),(1292,118208171425926),(1293,118208171532426),(1294,13893156945),(1295,12550873269),(1296,15100797073),(1297,1918659564040838266886),(1298,32340684347767820887670790),(1299,9335061428024181506081),(1300,9298275992726473170974),(1301,1400686012351053880),(1302,91277847263391892178780174),(1303,1612380482732572742),(1304,100615985488010),(1305,114363102060679),(1306,13651153631026661179442),(1307,4464580488031875031078),(1308,8486322015906839584791),(1309,972895727079022663),(1310,132505379938511),(1311,13208332681418425950255),(1312,14020088509751603503133),(1313,129207314800838),(1314,931005871429888218022766116918),(1315,11745411115),(1316,3481963),(1317,12685009069),(1318,11745444009),(1319,118211594494102),(1320,132505044328583),(1321,13355960682153647882282),(1322,481918149437308975),(1323,129207314825423),(1324,11437733460926311882774),(1325,14020520895449146466411),(1326,102261762416683),(1327,9150666051479267508390),(1328,123709756268691),(1329,16643465271),(1330,131955220553809),(1331,8302003220902327795859),(1332,121510196502728),(1333,18136064199188364073811982),(1334,8486470663288824971398),(1335,13208904651218371756102),(1336,123709890977992),(1337,133605361377482),(1338,1013428127551529110),(1339,13577366650333239574576),(1340,127008023109834),(1341,129207717552333),(1342,14429708426),(1343,118211594215559),(1344,1013431426891849943),(1345,995413729243398294),(1346,601709891971112877298493800648),(1347,1843320),(1349,128658296430691),(1350,133605428519127),(1351,15101304991),(1352,37781108826483329887191071),(1353,12282224775),(1354,1035927981262946350),(1355,14698561741),(1356,9150666051479267565703),(1357,74962256293718160435232903),(1358,123703447691379),(1359,963886330949066886),(1360,1585320400987488288),(1361,1094495120471548054),(1362,4612122911575868964893),(1363,133605831172309),(1364,1090000314990772363),(1365,968374535333232778),(1366,118209782145162),(1367,309514329630174494103362068497),(1368,10551929457416452956186),(1369,1094498968359362743),(1370,70730646931632093517660294),(1371,9298276025712023183453),(1372,3579078221850168524829),(1373,4243233078743140909098),(1374,396364600662540310),(1375,120410483581133),(1376,4612122917624525439038),(1377,27506161805062804009533446),(1378,127007620407462),(1379,7505387856700126030729720984199195),(1380,10551947470165694996502),(1381,27506272503542194532073478),(1382,8486430115495793778730),(1383,73448995856160252103032966),(1384,1040455773166362759),(1385,279249568330498086),(1386,134156727279763),(1387,927837191353401366),(1388,1085496717980688557),(1389,10671595665),(1390,1040449725517127830),(1391,12765709902292852490266),(1392,1013413832088191132),(1393,37782510941183411468107802),(1394,32039965665507386935296006),(1395,1139539913509396685),(1396,1099011914909311159),(1397,13577312604388663763017),(1398,13577312604388730871887),(1399,8486470650642897944723),(1400,10551893420373096783894),(1401,1085494518957400233),(1402,12987052816778052313120),(1403,3579078220201102409754),(1404,66497783087353573571444876),(1405,2914864804417272725521),(1406,8966176068551625236614),(1407,8486488680436113793171),(1408,3800425643785434152982),(1409,4612122915973915475997),(1410,4612122917624927993888),(1411,4464621029226359275576),(1412,56221766037669437796352171),(1413,4612208498113751253054),(1414,1302561),(1415,5111781311527983705351631355232316),(1416,14206428078128464511811598),(1417,118761685926023),(1418,11812593703),(1419,86441553801710807428620317),(1420,10551947470167238508575),(1421,118211593576519),(1422,436897547735752736),(1424,846820508149126327687409426454),(1425,4612231017211466842174),(1426,931043344219167655751412547668),(1427,133605831123122),(1428,886401642377635721902182555727),(1429,100617193595030),(1430,116010826260627),(1432,1121523315976364201),(1433,1121529913046130869),(1434,73450914556265487358607560),(1435,8560329705974532849870),(1436,1040455772629491847),(1437,1094498966815826101),(1438,968376736571383955),(1439,9298276039463033012434),(1440,75264598429064819509657769),(1441,27506272503543844001349638),(1442,7674777839166848221226),(1443,8707921672962785788108),(1444,133606300934359),(1445,98416425255046),(1446,1040450275608510671),(1447,8966135551550423122054),(1448,1842020078430904330),(1449,465561775549407417097021457150760446427167),(1450,76171182126839191989092411),(1451,26297235985448724523532298),(1452,2454453841690544221455374980022290),(1453,871585959134110393705056444448),(1454,9003105606939157643476),(1455,9150666051479267647654),(1456,186368428949510),(1457,103372123496375678287929366),(1458,127000640020519),(1459,8117283551094550700171),(1460,14765744211),(1461,309521584070576447957808676896),(1462,4169401058206027333664),(1464,10551803340134145040398),(1465,12987016787981636984849),(1466,534855082268526168386226962446),(1467,3357663246472329019406),(1468,9298240006267967611082),(1469,76171292834334579537576138),(1470,9298240006267967471818),(1471,100953275899579284265820174),(1472,127008023118031),(1473,27506272508047443628711954),(1474,138548934877277),(1475,9298240006267967348906),(1476,100616052662407),(1477,416),(1478,126458200178759),(1479,111225787599529900205940815),(1480,30830486416546749686562822),(1481,118761684885527),(1482,34457559077345613054541842),(1483,29319845736440270149992480),(1484,4169401060405654708286),(1485,931039717331005828323848421448),(1486,139103053611165),(1487,255032272593907155633241767950),(1488,136354476007629),(1489,114852565094406983399596124),(1490,436899746759032864),(1491,8929206035155875692742),(1492,1085494518957662409),(1493,1121523315976626377),(1494,8966203116541158547657),(1495,76171477315286115515269330),(1496,1094504467595583690),(1497,1139544311555875029),(1498,1139544311555596466),(1499,846820507706706249576388157522),(1500,117659959279639),(1501,123708951314577),(1502,130305953980587),(1503,129207382007947),(1504,116008611299462),(1505,1085496717980950733),(1506,94909975052706117683920943),(1507,923349534779777160),(1508,29319734988390493440786438),(1509,118207567044679),(1510,1630361895557636173),(1511,103366957998188231465033759),(1512,86441110967250403264217105),(1513,127008761258150),(1514,34457559077345613054541847),(1515,14508844018487257410486286),(1516,1040450275608019079),(1517,65890700334513242658881558),(1518,9150666051477992497287),(1519,1089973926376063122),(1520,1040451924875927691),(1521,1139544311555645621),(1522,129205234262155),(1523,1845914700889494800027447644577810),(1524,1094498968963309715),(1525,73148646126798443791212718),(1526,8597196169225585631392),(1527,13577366650333038387277),(1528,13577366650333038239821),(1529,968375087236817043),(1530,14765744203),(1531,123323420671523352985853984),(1532,1094477526137757862),(1533,139100906021032),(1534,121510733349021),(1535,1040450275608092807),(1536,972895730904850567),(1537,15200626076826045120544),(1538,972895730502393991),(1539,8560329705972183711912),(1541,8929264565456209174663),(1542,12618090908207934595091),(1543,1085496717980852429),(1544,136903762043084),(1545,1121523315976560841),(1546,1040450275608289415),(1547,12322934001327489499150),(1548,17531343052985563827470346),(1549,972895730905047175),(1550,911193692718559914615343013959),(1551,842273746773524627),(1552,968376736504135827),(1553,1116992773749678110),(1554,1841989291971141638),(1555,12322785372643577421855),(1556,12323415953557894586382),(1557,66498742345067553988165772),(1558,133603280773303),(1559,12986944727088460570656),(1560,1841989291568414730),(1561,106390785351392678063595552),(1562,819742003734659211),(1563,9298240006267967594703),(1564,1044962122311327951),(1565,1058466323519676623),(1566,1058462474557808840),(1567,8670987639222433071242),(1568,118211460325511),(1569,74962256293718162582790279),(1570,120410080870557),(1571,12987016787981905813536),(1572,129206576603275),(1573,1040445877025063113),(1574,76473708738656327737770163),(1575,129207382008015),(1576,14020088512500852293692),(1577,7261360160768925175141195976376392),(1579,279803768576604378913216659487),(1580,968390482009923719),(1581,13960339531),(1582,36272091640008665385730100),(1583,121510599155912),(1584,127006881923177),(1585,240186966941153587736965496846),(1586,7707625170669437038695704552898632),(1587,4036845962804783190922745389559607037423509522),(1588,1121529913046376658),(1589,1121529913046393045),(1590,1058469621383405766),(1591,1094493471136538771),(1592,86441553801713007995387935),(1593,1040449725651345608),(1594,13893156939),(1595,133603213525139),(1596,129207314825355),(1597,13892198471),(1598,1058472920723611783),(1599,120960977641619),(1600,13355924648406880313355),(1601,1040455772629557383),(1602,133605428519059),(1603,40379986168199147558125788063388024966),(1604,1089990971155439762),(1605,8671010164919097745542),(1606,9150666051479267909830),(1607,14020088509751536082989),(1608,114363102470279),(1609,12618090910408166268950),(1610,1089973926376104075),(1611,13577920662914648899632),(1612,1094478076094832774),(1613,98967926202513),(1614,123155906789409),(1615,74962367014719950362837190),(1616,116009685147786),(1617,8375664079363223412871),(1618,14429708423),(1619,18136064199188913963900942),(1620,117658348609675),(1621,1116992769656299574),(1622,118211392823431),(1623,842273747042107549),(1624,129205167079563),(1625,129205167079599),(1626,53332220182560),(1627,1094503917571096746),(1628,14020088505352482938909),(1629,118211392749703),(1630,109412029908202684592807978),(1631,851283145454321821),(1632,103916399558813),(1633,1842004685268148230),(1634,1824007878944710662),(1635,123709890822301),(1636,842269347720290438),(1637,12550840490),(1638,133605831155925),(1639,9298140911124588765262),(1640,856711332602670283501880361034),(1641,129205234262191),(1642,1094503917571219660),(1643,13872514559911175979096),(1644,1035927981598785670),(1645,8671005642625087791238),(1646,109413152407687),(1647,1053944579131490442),(1648,132502896558225),(1649,1044962122311000233),(1650,15100797085),(1651,28110587807869520008265734),(1652,132505043869767),(1653,71032730812578761746538634),(1654,100061396852759),(1655,133603280773267),(1656,936858134638633100),(1657,8597119600882812846255),(1658,1121529913046163637),(1659,1040455770481967273),(1660,117659959222411),(1661,623976789503702350425024282656),(1662,86441553689108172293513230),(1663,8855419042361449373723),(1664,968388282987135111),(1665,127008761233447),(1666,1040451924875952278),(1667,287),(1668,1121523865061097589),(1669,114363102445643),(1670,1135007169977245719),(1671,972895730300936330),(1672,8523382168583599734931),(1673,4685796227187585439156907138277398),(1674,5111761502069503500065462410526762),(1675,15975159617400802197518),(1676,133605361377430),(1677,14429708435),(1678,76170444040882567685316756),(1679,34759827421229969580310534),(1680,66196436693305054948753422),(1681,14698537162),(1682,8966135548799832473746),(1683,67707520536675952530391176),(1684,544999332492329015),(1685,118208238706835),(1686,9335146978822566682758),(1687,1094498968963571890),(1688,73450582456316567458594962),(1689,8523413693780991590574),(1690,842273747780321437),(1691,1040432681274695830),(1692,7933036814229268979851),(1693,1121493625538412688),(1694,8523413684433464967302),(1695,118208238706823),(1696,102816284008587),(1697,8892339564757392293904),(1698,1135039063399309484),(1699,1040455773166624934),(1700,67707889516604968001077280),(1701,8966158070098450571464),(1702,69823804979453883109982342),(1703,1666447868322136114),(1704,1085496716839960746),(1705,8855274904080005603375),(1706,129204025663563),(1707,8855446083207043825808),(1708,279240771163602958),(1709,11437499272096421175334),(1710,1044962121573064870),(1711,8154370701173644828811),(1712,9298240006267967332522),(1713,13651396827605965365330),(1714,1040451924875460755),(1715,1040450275608436886),(1716,14161272979),(1717,1035951066443358295),(1718,1657439569421631536),(1719,14698537099),(1720,1089991520709853330),(1721,13892198475),(1722,828762947891486858),(1723,8486511180284925698087),(1724,3579082724900241408017),(1725,11409866798),(1726,11585118260682304167978),(1727,30829600828698431366184966),(1728,9335174031210079281335),(1729,129207784546474),(1730,927828394320977935),(1731,981886983951613974),(1732,12322906976431257542726),(1733,13577312602188029493265),(1734,7018560508610361091499881717309471),(1735,9298140851200600817696),(1736,12617969311018801094687),(1737,123155906691105),(1738,87421711728785),(1739,1085496717980573866),(1740,8265132240304597991457),(1741,16979836961),(1742,1121530461661241528),(1743,113260301246479),(1744,23575750664013640577925126),(1745,164378196393990),(1746,17531121683048928624328710),(1747,86867525984283),(1749,1974368),(1750,4464548965584940433470),(1751,8523413693231168536710),(1752,1094503917571063974),(1753,15032655903),(1754,1094503917638443174),(1755,103371717906723774963310614),(1756,9335146978823103701131),(1757,127008760971335),(1758,265729972281516046),(1759,139100771688618),(1760,995415378779332754),(1762,1139539913509134509),(1763,1139539913509036205),(1764,12550791341),(1765,279240221072211982),(1766,1134992874514653275),(1767,74962256289213462838968352),(1768,2039932),(1769,1974392),(1770,129205167055017),(1771,1094477526137757831),(1773,12483739711),(1774,1117024664621220021),(1775,4237642543515028428393852329292736487647207468),(1776,12765628834200420605963),(1777,8966153565948462940307),(1778,6899911046515666509959),(1779,968374537145409671),(1781,120960977658003),(1783,8634116660276319305863),(1784,13355966599),(1785,70730646931628243549544618),(1786,8634112154473641828406),(1787,13651153631026661310514),(1788,729175),(1789,124258908258418),(1790,2072672),(1791,111230030490288337657126959),(1792,1058470170803527855),(1793,12618036865563303231567),(1794,134154512908402),(1795,481917599077490714),(1796,1843312),(1797,986399381686542483),(1798,8855419053355559501905),(1799,846853145309220564801958363154),(1800,7969961829223346978962),(1801,127005405601927),(1802,96768768680071),(1803,123709286916241),(1804,96768768532615),(1805,130304208887976),(1806,37783101309056311812931632),(1808,1085496717980590253),(1809,129758144512139),(1810,9298276039463032750258),(1811,13577348635934797389872),(1812,1058470171138973835),(1813,1540284404713799750),(1814,13355929156955920621615),(1815,9298140884736309698590),(1816,8634062628076712738963),(1817,986405429805555859),(1818,1121523315976298665),(1819,614090803558139179633424580776),(1820,5030631863957386563715866889134251),(1821,7464550728467797728579036809797680),(1822,69823804974949733793915039),(1823,65894353330339971014918343),(1824,76171477315281164491440278),(1825,56221839824645732097507474),(1826,8892398125847945208020),(1827,8966176068551356530822),(1828,12282224787),(1829,453139555803097756709925568650),(1830,1116994968142667834),(1831,1117024664621293736),(1832,136354474958935),(1833,963883576465236046),(1834,12618117945200271351830),(1835,1058470170803470504),(1836,1044962121572728967),(1837,6288294709540321106910483858055195),(1838,12322906976431257542670),(1839,614091710584585824026916094023),(1841,1544788004408262688),(1842,7895918098815776399390),(1843,129204428857483),(1844,15637799081),(1845,1053962173465305226),(1846,29319698144469983294652438),(1848,1135030265493815389),(1849,8855364996965891448886),(1850,428),(1851,7600878300365559554063),(1852,139102919409821),(1853,14698561629),(1854,13208386729564038815782),(1855,15772377295),(1856,132506587684998),(1857,9298194954321929101383),(1858,224308023345251),(1859,129207314800841),(1860,67703092917233359408857110),(1861,1094475325906346131),(1862,13356577678601401155626),(1863,103366643671187),(1864,10469777441),(1865,118211593576471),(1866,48384350666774),(1867,9298276032309361516649),(1868,9298240006267967250602),(1869,8302021239699354034383),(1870,8707921672960638042284),(1871,6936839127603273488371326264623110),(1873,12322780866295170981919),(1874,12282224778),(1875,100615985381510),(1876,1103514964244193426),(1877,828762948898177171),(1878,59487983428382150590640564383324520527),(1879,9298240006267967209642),(1880,1058472370632253579),(1881,14698561611),(1882,347),(1883,1040432681274720431),(1884,66192267688615847093600278),(1886,8929264587446643253417),(1887,7464550728467797728603775821422622),(1888,1094496219915993290),(1889,968375087236694151),(1890,1630361895557537869),(1891,11437499272096421175318),(1892,139100771754162),(1893,1099011915513651410),(1894,1094495120404078731),(1895,8486430115490425069607),(1896,9298167939323516395550),(1897,8265123242997524987979),(1898,1089991520709894283),(1899,927828387811295254),(1900,1612345298024603689),(1901,8966176092743297212554),(1902,569514684466311517818929283094),(1903,4464548962835691454496),(1904,1630414672786972714),(1905,1094502817254269129),(1906,91277847448039477437923375),(1907,11437373169657520111647),(1908,9298253512116429856951),(1909,6899911046515666370695),(1910,1058466323519627468),(1911,1013424829015400495),(1912,886401642377635721902182293551),(1913,15772278874),(1914,102816485187731),(1915,1080990919330308294),(1916,29319845736439720394178592),(1917,1099011913835569335),(1918,16174530593),(1919,118761685672083),(1920,123151208546336),(1921,1974481),(1922,66526963695648),(1923,1824026575072108616),(1924,136345952059424),(1925,1135036313881764015),(1926,1094498968963342483),(1927,1837537373954220104),(1928,1040449725517127703),(1929,73450582451812417874075794),(1930,1085494518957334697),(1931,8117382631936224305292),(1932,10847144907794660253719),(1933,15089702393262884872232),(1934,9150666051479267631279),(1935,9150666051479267565734),(1936,129205167079470),(1937,1842038771873669164),(1938,76473598089726430331855014),(1939,66498742218954119501193355),(1941,1914089222441812010),(1942,106390084321065885076029457),(1943,15053002578592818323462),(1944,299610809242095478857383075846),(1945,100617126535303),(1946,7896138809285666807946),(1947,120410483581067),(1949,1751932692720738310),(1950,10551893424772149936159),(1951,8966135553199758000274),(1952,111230030490288337657135151),(1953,3357640721874572009491),(1954,123709756661965),(1955,1058448728514551943),(1956,1751930493697449994),(1957,309514329630138465305336471574),(1958,14314948153214964662301),(1959,11437526291494759424041),(1960,12987052816778924777545),(1961,13577366650333239771184),(1962,11437526295343385591830),(1963,6774604611388197632482549650612238),(1964,299598718729367594470465421318),(1965,117581244339748101895807014),(1966,100949475365900790123339790),(1967,8523229028602338467990),(1968,73450914551752541345202310),(1969,7018308004812538888719964559761467),(1970,1053962173465280683),(1971,8523238035801190350995),(1972,127005875372207),(1973,133605428519125),(1974,1139544311555612853),(1975,9335147005214604058805),(1976,824254950284402785),(1977,103916131229862),(1978,86441553765684210439553055),(1979,127006882013353),(1980,1058472918575865991),(1982,1135009922515615900),(1984,282277532887434866873424109578),(1985,11812519982),(1986,3288653839),(1987,113813010128967),(1989,8117414163180929843339),(1990,14020088509750865256508),(1991,108202661326189092844003375),(1996,708177872841491411418101317646),(1997,102816082665617),(2001,117659959287947),(2003,9335110971468507898056),(2005,113259361722383),(2007,9298140877039728304144),(2009,1040450275608486038),(2010,2072688),(2011,8043744286519219970071),(2013,7707625169460437423097580949741640),(2014,1040445877024604298),(2015,3383358),(2021,16644489273),(2022,9298212975316300472413),(2025,109412398870107956041179215),(2027,842273747645841542),(2028,74962256293718160435437736),(2029,98967926169768),(2030,108203104088588605979025455),(2031,111829881506892948152139803),(2032,931005871798913197877985361976),(2033,614090803558139169737283010694),(2034,9298140900131283918875),(2036,74962256293718162583183510),(2038,9298240005716868702286),(2039,940910601039015841510602686524),(2041,69521167673662056447795350),(2044,129206509420683),(2046,1058470170803527819),(2048,1040450825364340943),(2049,14905478146905801613352),(2052,111225787635561995961163824),(2054,1080950779504500769),(2057,1040455771018895529),(2058,1080972771884539985),(2059,1053965472469172313),(2061,37783101309053563839307835),(2062,9298212923639857995875),(2066,10603995169),(2070,8855364983771751915550),(2074,9298240006266692165771),(2075,10671595536),(2078,846779546565206150),(2082,73450582442805770187129014),(2083,15033679905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538730 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f41fa83311d11 0x4dc1f783f30986 0x29e443880d7096a 0x1140058007015a) (w 0x2564098882a85b7 0x3b7c3c388710dee 0x1004260814b091a 0x21bc6d5814b80b6)) (q (w 0x1afc43f880105b6 0x58c13489b5015a 0x27940fc828f047e 0x21041028187044e) (w 0x21c421488fa8603 0x28c41e88efb1056 0x26d443f830119be 0x58c13486bf0536))) (q (q (w 0x7e4147827d047e 0x61c02d89e5044e 0x200410281f51082 0xa6e02f886e851f) (w 0x4a666f812917f1 0x6bc4f187f70e6d 0x81402d8eb7159e 0x21040c3822713ca)) (q (w 0x246c1ef84928603 0x36bc39b856b0ed6 0x6ac12582db10de 0x16c05684b50602) (w 0x89c0fc81b910f2 0x61c1028129000e 0x7d4420828f13ca 0x2cac567430190e2)))) (q (q (q (w 0x89c4f28205136a 0xb3a261c841030e 0x21ec75b86390d82 0x404c3e281af0356) (w 0x130c180887f1a76 0x21e44388129000e 0x27940fc820503ea 0x21040c382270456)) (q (w 0x20ac1a8829a8253 0x2cac0d780d113c6 0x20aa14dc187044e 0xb6c068886f00be) (w 0x9a443f89b507a2 0xa6c0b1824b1a76 0x279411381f90252 0x21040c38801051e))) (q (q (w 0x1eb44724129840a 0x3b04439886f0ee2 0x6e40228ecd14f2 0x30b4415885b13ca) (w 0x7d443c80d1155a 0xa644da80ad1ee6 0xb440c38b5f0ad6 0x58c10282691d6e)) (q (w 0x21041208239047a 0x1dac13341f98252 0x21c425a8737142e 0xb04168887f03f2) (w 0x9a44da8eb7015a 0x16c11c823d02c6 0x3da409482051082 0x288443a41299082))))) (q (q (q (q (w 0x21c406b8edf03f3 0x35e005800700b6 0x21cc57889db1cb9 0x29e40fd882b1b3e) (w 0xfd406b80d11d9a 0x2b45058081027a 0x8e602280410252 0x2f5c43a86c30c89)) (q (w 0x20ac6cf814b0282 0x2b40688a7903f6 0x2d8a0a5c8010252 0x12d473a871f0ed6) (w 0x11411c814b10e2 0x16c0dc81e303ca 0xb040ae80ad041a 0x36d443c82b10362))) (q (q (w 0x52e09481810366 0x12d473a876b1b6d 0x78e50a885a8363 0x190c23d86a50ce5) (w 0x8e600389e909d2 0x1c14133c0ff0265 0x16c15181e3051f 0x20ac31381290afa)) (q (w 0x367c006823910e6 0x3446ae80d30196 0x21e40a581b110e2 0x4a415881b31b6a) (w 0x21fc0c0815f015a 0x20641838a6a8297 0x6c628b8bfd1102 0xca4195838111ad)))) (q (q (q (w 0x21cc4f484e90362 0x6dc43c81c3051e 0x15f402d82a31b6a 0x2fe442d8627015a) (w 0x34c094882b0302 0x82c04041b190e2 0x3b2c40083f51e4a 0x1d6443785bf184e)) (q (w 0x3a746a383310936 0x4cc2ba8db10de6 0x21cc14780ff10f2 0x16d41c1887b1692) (w 0x16c15188710362 0x2b4094820d0afa 0x2fe442d815d0c4e 0x6c641581810296))) (q (q (w 0x16c43980ff1b95 0x14545b441b390b6 0x1dac6d9813f0922 0x12d40d98e750aa6) (w 0x21fc056805b0362 0x20ac0c0814b17f2 0x6ce5558f348363 0x9d4321847b09d1)) (q (w 0x2f8465441e3888a 0x78e49881e30366 0x21d482384a71345 0x16ec1fa841b1a96) (w 0x32a41a88d5d07e2 0x8e641580ad00b6 0x8e40d98275056d 0x20040f1887301fe)))))) (q (q (q (q (q (w 0x20ac0d88d9f00ba 0x52c5fc885b0252 0x4f406b41b18302 0x34462483f5026e) (w 0x2884395887481af 0x4140d9c10712ee 0x21e47038a551cea 0x21c442d812901ae)) (q (w 0x35e56d881901a2 0x381c52a81b31ce9 0x29520d9c85b10f2 0x21e40d98e07020a) (w 0x2b6c40c80d71ec2 0x33442d81810252 0x35fa06bc0d110e2 0x124410e801b012a))) (q (q (w 0x1adc3b589b30926 0x21e40e18e071cea 0x16c1518f611f56 0x6040ca81290afa) (w 0x246a082c87110b6 0xfcc2ce83870ad6 0x39d43b584930662 0x1af421341b38386)) (q (w 0x3c0c2dd8e9d079e 0x36d42ba8c490c32 0x35c08281b310f2 0x2b4094820d00b6) (w 0x33442d818102ba 0x34443884b50066 0x6c46ba82b7049a 0x60443f814b17f2)))) (q (q (q (w 0x1afc4fc887a81af 0x70c35c88810ad6 0x216c598857510f2 0x4a40ae80d71682) (w 0x41625a8e9481af 0x2b1a0a5c0f51031 0x296c17b41b1870e 0x173c1c381b909d6)) (q (w 0x18d20d9c5e30ede 0x1b1c39e82550862 0x17d43da87af0f62 0x540f9819f0c1e) (w 0x87456983650072 0x1e5c35b89b31cfa 0xef439987c70e72 0x21f20f1c56d1236))) (q (q (w 0xc1c4a34239951a 0xa3e326878084ab 0x362214cc4191701 0x115c708429b9352) (w 0xb6e2b68fd2859f 0x251c17484d50c65 0x21f2180c64d04b2 0x13d437a43659b62)) (q (w 0x4f469f438389e6 0x2d9c23c8f26877b 0x13d41fb852c884f 0xf140288cf08863) (w 0xd1c1f844c38822 0x2a4226ac93b065e 0x95c63345b58386 0x26cc5248259049e))))) (q (q (q (q (w 0x16ee35b87390b6a 0x22b22facd2f10f9 0x124c24a8433096a 0x231411a8b9e8c33) (w 0x342a31cc05d11a2 0x18b46fd46438662 0x2112316c4290ad6 0x3b8c538465f9aa6)) (q (w 0x1bc1334673810e 0x1a5e251887084cf 0x266a379c05f1eb9 0x29fc114447788ee) (w 0x1f8434a89088e0b 0x16c39c8a490b9a 0x37240b1473d871a 0x1dc60ed8ccb1baa))) (q (q (w 0x21f23d6cc7710f9 0x1a9c4cd47af9bc6 0x9dc3208b2719de 0x21e4147887a8f63) (w 0x2d443847b59102 0x21160378d588fef 0x80e1018201022d 0x2176219864d1211)) (q (w 0x22ae07e838f09c1 0x21ea3d4c0f90f51 0x2e0c1f148fb94de 0x2ebc3358eca92d7) (w 0x24340308ece92db 0x27264e4887c80c3 0x21f24edc4c11075 0x9a443e444b8896)))) (q (q (q (w 0x9b6136887c84d3 0x21f2137c26f10f9 0x19ac43e46658cca 0x19a6334887c8cd7) (w 0x21f2320c64110f9 0x15d443e463f8c7e 0x24fe49f887c8aeb 0x21f22bdc6270af5)) (q (w 0x18dc43e463d8c7a 0x9ee313827a8c6f 0x21f222bc62708ad 0x110443e47938f26) (w 0x1116222887c8883 0x1152224c44910f9 0x189c22c44558c4e 0x1146228887c88b3))) (q (q (w 0x21f2227c44f10f9 0x189c336427384e6 0x198e331887c8cdb 0x21f213bc27710f9) (w 0x29cc43e427584ea 0x15e6313857893c3 0x21f24f1cab310f9 0x2cfc43e49e9954e)) (q (w 0x285e57e887c9417 0x21f2502ca0510f9 0x189c5d34a5b975e 0x29be5d9887c94d7) (w 0x21f2539cbad10f9 0x2c9c43e48f791ee 0x2a36635887c9513 0x302a548cbb110f9))))))) (q (q (q (q (q (q (w 0x2d7443e4aa78c4e 0x2ace64f887c9557 0x1d32567cccd10f9 0x321443e474d8c4e) (w 0x2c7e698887c95fb 0x21f2593cd8110f9 0x33d443e4b2b96f6 0x2cfe3138c94965f)) (q (w 0x21f25a0ccef10f9 0x389443e495d92ba 0x2cd659a887c96bb 0x21f24eec9dd10f9) (w 0x2ba443e4b639bae 0x252e4a5887c95d3 0x21f25b3cbf910f9 0x349443e4b6f976a))) (q (q (w 0x2e0e766887c96f7 0x21f259dcb3b10f9 0x2d2443e4aa39546 0x2e7e68c887c9693) (w 0x21f25d3cbe310f9 0x3c3443e4bad9dd2 0x2b5656a887c975f 0x21f2599cb3310f9)) (q (w 0x3db443e4bb19ede 0x2ed679f887c9767 0x21f25ebccb710f9 0x7fc43e4be19c82) (w 0x2626313898883ff 0x21f2587c627161d 0x2a1443e4be39d96 0x17de31385f6950b)))) (q (q (q (w 0x21f2364c6270d91 0x199c43e4be997d2 0x1a3e313868e8ccf 0xaea358c6b110f9) (w 0x1c0c43e42bb8c4e 0x2fe66dc887c8e07 0x3b52604c6271d79 0x21c43e4c0b8c4e)) (q (w 0x315664c887c810f 0x21f2633d04510f9 0x24bc43e4c6b9ed6 0x30b6616887c925f) (w 0x21f2299c53310f9 0x31bc43e48d791ae 0x1dce3b9887c98df 0x21f25f5c62717d5))) (q (q (w 0x189c2c84a15942a 0x14ee313853a8b23 0x21f24ebc9d710f9 0x189c5544c779b6a) (w 0x7ee0fd887c9553 0x1652441c6271105 0x85443e45958c4e 0x2f7e3138bde842b)) (q (w 0x22da642c6271911 0x189c02348b78c4e 0x32263138ea8808f 0x35c2634cc6910f9) (w 0x34b443e4c958c4e 0x327e760887c9933 0x21f24c5c98b10f9 0x397c43e46498c92))))) (q (q (q (q (w 0x1df63be887c996f 0x21f2666cedb10f9 0x335443e4cef9e26 0x321e643887c99ab) (w 0x21f2205c6270815 0x391c43e4cf59a96 0x2d3e5a7887c9a17 0x21f24b8c62712e1)) (q (w 0x250c43e468d8d1a 0x17be2f7887c9287 0x21f2118c6270461 0x1a0c43e49299252) (w 0x3466745887c8d07 0x8121e6c6270799 0x9f443e42058c4e 0x34967b0887c84fb))) (q (q (w 0xb3a06bc0d710f9 0x19cc43e42cf8c4e 0x19ce3d8887c8c4f 0x157a3d8c96d10f9) (w 0x32f4437455f91b6 0x29fa43ec87710e6 0x140448348db990a 0x112c506490780b6)) (q (w 0x42414e80aa92db 0x113c25080a508f2 0x32469582771682 0x4ec6528cc88157) (w 0x1dec298410994fa 0x2e045aa44799f7e 0x92c5048adb07ea 0x42442d888110f6)))) (q (q (q (w 0x5840af822b10f2 0xc1c50982ea94ff 0x21ba07ac0f50a02 0x14a41fa84011a72) (w 0x4dc0a784fd10ea 0x1dd44bf80f51032 0x1cdc399877b0fc6 0x42442d8ddb1f7e)) (q (w 0x29fc120880105d7 0x22040848ddb10e6 0x1afc30e430790f2 0x2962509c0ad04b2) (w 0x2e0c35f82291f96 0x1b64056885b1426 0x284e0848ddb0e62 0x21ec1258e1d03f1))) (q (q (w 0xc1c2b3886f1426 0x22046ed815f02c2 0x7e611588790212 0x21bc4cf8a1310f5) (w 0x21e40848ddb0ace 0xbac43943078456 0x7e464d8801060e 0x1f2a0fcc8791102)) (q (w 0x1afc439887b0bc6 0xaac12c8fcb13c2 0x21bc39886d9055a 0x6e4022816514f2) (w 0x2b40fc8225044e 0x42442d88811bb6 0x320fcc13b10f2 0x4240fc8d1b1bde)))))) (q (q (q (q (q (w 0x11bc2b0853483f3 0xeac27584ef0bba 0x220440c87d510e6 0xbae0ee810910b6) (w 0xc1e1d58d5f09d5 0x129c2008c8b10dd 0x21cc27e89190a52 0x53c4008875060e)) (q (w 0x1c44082eb15b6 0x25dc4bf813703ba 0x2b4156872d0e52 0x42442d82590276) (w 0xbae53e896102ca 0x29f417585751181 0x7e60848ddb03f2 0x21ba175c00719b5))) (q (q (w 0x113450643079af2 0x34022822489fb 0x1ae47e5453594f2 0x1cb63e588488e53) (w 0x1f5639c856d1e55 0x267e02d88891116 0x284e45184af1159 0x3eda396c72d10a5)) (q (w 0x39f24dac0ad136a 0x9642ca4a598b42 0x3f744234a7f908e 0x381a5a0c87710f2) (w 0x142c12a4b5584b2 0x1dfe3bf8c929707 0x3812642c2010629 0x11041244c8b849a)))) (q (q (q (w 0x1a5a66dc49d07e2 0x3c2c60346978662 0x34be1cf84ea9a5b 0x2e92698c5751e15) (w 0x52431246958d2a 0x52620e83ef19e6 0x892679c05d1361 0x73411241cf839e)) (q (w 0x52e0a588729a77 0xa9a6a5c4050a59 0x411a6a9c2a91e32 0x14962928d59961a) (w 0x1fc67883810939 0x357e74888748703 0x21da292c5250d7a 0x157c2df85830b36))) (q (q (w 0x1d944d9875b0b3e 0x191402d86b70e6e 0x200420188410c16 0x160e4e68a268abf) (w 0x2c7c2fa809f173d 0x2c7e02d812c944f 0x12e2645c64b1915 0x1e7c5cd4d718daa)) (q (w 0xcde1b483368f3f 0x16fa6bac4330685 0x39a40b14d798662 0xa4c04d827a9b03) (w 0x3452149c2f5022a 0x81c2ab4da980b6 0xb2c2ac4db1974a 0x2dc3bf88af115a))))) (q (q (q (q (w 0x36de4a0857a9b6b 0x32403c4b1100d 0x36c468a4db99ef2 0x37443a4d158f7a) (w 0x22e26d8c8730866 0x36dc78e4ab7956e 0x370e35d81870d72 0x326e5c9a50019)) (q (w 0x36e66dc857b1532 0x32cc6ebcb4b0275 0x36e40048f1f0af6 0x1ae435d8dc3167e) (w 0x2fec7474db99082 0x36e40be8189001a 0x36e64208dc3167e 0xe1c2b387bd17b5))) (q (q (w 0x54456d807b07de 0x4ec056861f0496 0x16740d78331026e 0x5462bd82270b32) (w 0x1541f4821f1a4d 0xbec17a8a8f021a 0x2c2748a9709de 0x2840be8021026e)) (q (w 0x10cc23440218276 0x2b45a5802110e6 0x2ce402d800b0276 0x32010c3310af6) (w 0x2ce401080559f46 0x1d4a010c1510af6 0x27dc09b862100f6 0x206c43a410d87e2)))) (q (q (q (w 0x13a42878e33027a 0x343e481371ad2 0xdec1fa832f021a 0x165c1f883c51b02) (w 0x16c2bd8b390042 0x375466581628043 0x86010810d83b6 0x27ac5188f671381)) (q (w 0x5460c3839313ca 0x860a8802110e1 0x251a0a8c4330c65 0x220443988190a02) (w 0x32cc6b4853a835f 0x14044398d4109d2 0x21fc40c894709e2 0xbf418482911102))) (q (q (w 0x11e2148c02100b6 0x227c6ea857b1e2a 0xc5c672814d02c6 0x16c09b813d0522) (w 0x11e63da887e8523 0x17c62b786e10be1 0x76c5f28e8f1b95 0x1b86747800c8c43)) (q (w 0x2af23dacfa30312 0x93417a49eb9b76 0x3f2c4f5884b0d52 0x18842bd805b10e2) (w 0xa443da813b015a 0x37c42ce42919b72 0x18862bd80211b5e 0x6e436083091a29)))))))) (q (q (q (q (q (q (q (w 0x4f402d8ccb0dc2 0x328409b8a0d0d7e 0x18840c4813b19f2 0x842bd8e3502c6) (w 0x4366dc8291021a 0x4340c38db71c79 0x864208db90042 0x18ca086c7db1101)) (q (w 0x10cc17481270d32 0x178c3ea462184b2 0x1b8628a84e88d33 0x1a3a3dac0d30815) (w 0x8d4679468f81a6 0x7ec60584588fb7 0x25f4294484b87ae 0x27ae02d855292fb))) (q (q (w 0x51e09e8113028d 0x11aa4fbc05d0aa5 0x27dc400446b81fe 0x2b4415893700b6) (w 0x11c5628cf4951f 0x11ae2358ac8808f 0x4640ab84730491 0x136c40b84f119a2)) (q (w 0x21cc75a842909c2 0x361a0abc2fd05e2 0x1b0c5874ac5926e 0x58c12581931a6a) (w 0x15946448a4b0d22 0x55c56281fb05e2 0xfc452685c10086 0x89411482b50566)))) (q (q (q (w 0x341d3804513ca 0x210405084971836 0xfcc1c3805b151e 0x55e1eb80ad1056) (w 0xace24b8c1b1781 0xbec42d846b10e5 0x106c82382b1015a 0xe1c415842907e2)) (q (w 0xfcc15983a702ae 0xac61f982b3008a 0x1a4467f859f0931 0x27d4042802f0d72) (w 0x1fcc3dc82d90c6a 0xadc1268fbf0e62 0x10a4056805b008e 0x11041fa84971836))) (q (q (w 0x168445b42b388e2 0x64c45c88b51162 0xade0b287630d22 0x136c7f284f710c5) (w 0x25ec439812d08d6 0xbc63e187b90dee 0x1264454846b10d1 0x167c35c82fb05e2)) (q (w 0xad415b89891872 0x10a4056805b0566 0x11c41fa84971836 0x105c82384410af6) (w 0xfc420d893b083a 0x55c15883871056 0xfcc02283a9074e 0x28424b8c1b001a))))) (q (q (q (q (w 0xac61d983f282af 0x55c159c0a102d1 0x228c2358862856f 0x55c65482b685e3) (w 0x55c24d88f082af 0x3f7440541578142 0x204215bc7fd1012 0x3b7c43f44178c72)) (q (w 0x43442d446b90ea 0x8d611a8554821b 0x25f220bc41710b1 0x28cc1f983f5070e) (w 0x55c06c4471804a 0x28462c80d481b3 0x126606c844102ae 0x22a450881450469))) (q (q (w 0xc7411ac831100a 0x1fec6c9865f1a92 0x6dc6e281628aab 0x15545d3824705ae) (w 0x35dc23e45658d72 0x13dc238447d916a 0x11f411a84170b83 0x21046c980ad099a)) (q (w 0xb5c0db853e846b 0x15542eb863d048e 0x210411a86b90aca 0x7424c8429015a) (w 0xfd41f9802306ca 0xf14197837b147a 0x35462084410936 0x7606c80a102ae)))) (q (q (q (w 0x19020dbc5d70451 0x171c3a982790f26 0x310451e81b7044e 0x16437a41b78882) (w 0x3f9427b850710c2 0x23cc2318faf0dba 0x13345d287370fe6 0x2b402d8d49036e)) (q (w 0xfcc01184991b26 0xf14197835f07ea 0x36462084410936 0x55c06a801d1e8e) (w 0x38bc238401d8142 0x21d202cc8331062 0x1aec43988810b82 0x3546c98c411402))) (q (q (w 0x29ac05081570852 0x36424b849b003a 0xbe408c8816836f 0x82c0b0827b0fe6) (w 0x15e42ed8eaf170e 0x141c25f88608417 0x2e944798fe50b82 0x3c056805b0fe6)) (q (w 0x35c211ac0ad05e2 0x56a123c8f309ea 0x396c119822f04a2 0x22d46bb8945198a) (w 0x3d0c26d8247109e 0x26cc397803510e6 0x1adc2a987f30eea 0x8d47a388410e6e)))))) (q (q (q (q (q (w 0x8d600780ad00b6 0x229446285c11161 0x16c10581b9046a 0x29ac2378473015a) (w 0x310420e83f5092e 0x126c1f98387036e 0x2840ab80d500b2 0x82e21480d9003a)) (q (w 0x1fcc7a18035048d 0x3c02d84710aa6 0x8d61fa8875015a 0x24243dc86950c21) (w 0x22a445188af1f7e 0x166c2b5859f046a 0x16c02c820b1a8e 0xfd4650801d0852))) (q (q (w 0xe1c0db8c41083a 0x2840ab80d507e6 0x20aa02cc0d90936 0x22c4ed41b78116) (w 0x1ae443a805b11e6 0x35462083f500b2 0x36400e80a102ae 0x36424d8ff9208e)) (q (w 0x7606c849b1486 0x203a02cc9bf01b1 0x29642cf89091a12 0x1f6c40582b70ada) (w 0x22e0b787310f2a 0x22d411681450261 0x264c045420b901a 0x22e35b872f02de)))) (q (q (q (w 0x2024458814513ed 0x5140458846828b 0x10a405688410416 0x22e39b86dd092e) (w 0x26020a2ca470ba5 0x22cc37486d50a12 0x9640a2880b118e 0x3efc3bd863504b6)) (q (w 0x1ccc3d2873105b2 0x154c3f980351516 0x351c056800f1b26 0x211c006805b0af6) (w 0x284214805b0116 0xcbc1af838709a2 0x32846a3843f0732 0x742bd8059074e))) (q (q (w 0x22e06c844b02ae 0x22c51e8a330019 0x1641d3843f0142 0x24ec1f8408b81b2) (w 0x36421f849b0116 0x6e45ef88288117 0x1e9431a85d304b2 0x1cc439989f305b2)) (q (w 0x22c4138837106a 0xe1c1d38ca11a8e 0x16c225857b00b2 0x3640ab80a10852) (w 0x126c3e44059803a 0x30d400e80d900b2 0xfc200ec0a102ae 0x103415840599d36))))) (q (q (q (q (w 0x36424d805907e2 0x51c6c34059803a 0x106c11481d100a6 0x924239841314d2) (w 0xf141f98a431282 0x1d9443d405387e2 0x10641fa805b1dde 0x325a045c59b0b3e)) (q (w 0x1ee420c83f51dde 0x210404586c11f7e 0x328402c83f100a6 0x36424d80ad00b6) (w 0x2840ab8c35003a 0x72029c933003b 0xcc42344059826e 0xfc424d80da8117))) (q (q (w 0x14e02980a11466 0xcc406cc10510fd 0x2b4360887107e2 0x14e00e805301a2) (w 0x41600e80d110e1 0x14e00e893300a5 0x22020a2cd6f08a5 0x21e443d885b0fd2)) (q (w 0x51e6af83f510ea 0x20640a386b908d5 0x212c1fa805b020a 0x2b6c6af80a101a2) (w 0x386a0a3c01d00a6 0x2cac5488bb101ae 0xea4758845917ae 0x4dc03d81471cfe)))) (q (q (q (w 0x7420880a101a2 0x1ec500814480f7 0x7406880530142 0x7406882b280f7) (w 0x123a03dc07b01af 0xfc20a2c48d1372 0x41421480ad0116 0x39b203dc07b00b6)) (q (w 0xfd420e8821100e 0x2b6c7d7408b8852 0x269c3bd85270f7a 0x4f435f8e51091e) (w 0xfc409b83310d76 0x10a4056808b1e6e 0x35c03d810500a6 0x1ad477c408b803a))) (q (q (w 0xe1c1d388730d76 0xcc40a241478852 0x51c1f783f307ea 0x22c03988210962) (w 0x14c21480ad01ae 0x14c43a807b020a 0x22e2718dc080f7 0x398a06bc05310e9)) (q (w 0x1afc784410587ea 0x35c24d83f107ea 0x3740828a32828b 0x51443880db0962) (w 0x1ec0508429108e 0x33c5e0410581ae 0x2b046e84145803a 0x2b415588731f96))))))) (q (q (q (q (q (q (w 0x5bc43b41478852 0x1cc436c8847028e 0x33c03d805b152a 0xa3409b4147803a) (w 0x30e46a6837b0a6a 0x13c439382aa82af 0x292c6ce811914c6 0x56442382d5013a)) (q (w 0x293409b87530496 0x11041fa805b0a6a 0x6946ce8f08813b 0x33d426a809d031a) (w 0x55c2bd86370882 0x2e0402383f502ca 0x14c05080ad028e 0x51424b80cf00f6))) (q (q (w 0xe740218045003a 0xe1c0a283a70752 0x210200ec10501ae 0x269c06e40478ace) (w 0xfd455088470ef6 0x21c406d802507e2 0x28421480d7003a 0x126c54f401d80f6)) (q (w 0x741f9807b004a 0x7409e8058803b 0x14e22b8086803b 0x2b4c35b80611a2d) (w 0x16c6da884680b3 0x1b1c17f8f4c80c3 0x96407980ef14aa 0x1ee0b3816d16aa)))) (q (q (q (w 0x283204ec0b71ea9 0x15ac4fc40cf88a2 0x3ce650813a81af 0x4162e7856b0c81) (w 0x117404a8b610879 0x1ac19c8b0108d2 0x5162a987f3006a 0x234a0a3c96b07c9)) (q (w 0x55e0b082d11bca 0x5b65a6801d1f65 0x188c503418d9822 0x26b470241a59c26) (w 0x82e61d857e83a3 0x2774197847b0471 0x8b62ba8a731786 0xe940b683510415))) (q (q (w 0x8d6265816c8417 0x58a123c35311f1 0x76c5d38dc519ee 0x275a125c5751a62) (w 0x38a409d801d1696 0x127a146c5751672 0x92c51342b198da 0x26e439542b38aea)) (q (w 0xb5611f8226856f 0x2ab434082c11a6d 0x35742538ff90b3e 0xb5e0c3835102da) (w 0x5b4178c4c511f1 0x1b8c2e142f986a2 0x254c0b1437b830a 0x114c52d415782ae))))) (q (q (q (q (w 0x3bdc5598d0f0656 0xd942ba86c30d82 0x103635e8009000e 0xca459583f1075d) (w 0x1af446085c51c9e 0x23dc0d486c30d82 0x10342ba8d3d06ca 0x2acc1958a5a8823)) (q (w 0xa546cb85ff0d82 0x6a42ba863f1bf6 0xa564e4836511ee 0x58c3608d971565) (w 0x15d4195844119de 0xa541b288f70352 0x1a8c32044138822 0x391425185b7056a))) (q (q (w 0xa542098453065e 0x15d44e48d8319aa 0x2c20888f706ca 0x17141948b2a852b) (w 0x2ccc5d98a891c8a 0x1145488e5704d2 0x23dc0d48575052a 0x2d720d4c41106ca)) (q (w 0x78413a81610d7a 0x323468785ef001a 0x10440c3840d0aea 0x1b0436181a906ca) (w 0x2a2413a800c83c3 0x336c3518aaa852b 0x360c1d78cd51c8a 0x1b040f089c917ae)))) (q (q (q (w 0x103420881a9052a 0x296a0d4c57511ee 0x2c22986bd0d82 0xcbc1a4834d075e) (w 0x6a42ba8d8317ae 0x341d48b3483c3 0x57452f85c5004e 0x1b0c14ac5750c12)) (q (w 0x2f5c4e484490882 0x78419581a91b06 0x2dea1a6c6c10aea 0x297c2e282b51a5a) (w 0x182414a815d0942 0x33545eb89c90d86 0x2a2419581a91b06 0xd34360857503c2))) (q (q (w 0x8940ae8e36869b 0x9d436186091d32 0xcac6c189c9069a 0x1b042ba81e11512) (w 0xd2461e41e18d7a 0xd36227800c844b 0x1b0452d8e3f06ae 0x15d41128b470652)) (q (w 0x2a4402286bd0352 0x3604671422583c2 0x9bc71c8b0902c6 0x285c00686c104ea) (w 0x2a245a386c306aa 0x114112832b065a 0x7840d485751522 0x9be3618b2a844b)))))) (q (q (q (q (q (w 0x8942ea86bd065a 0x9a460343af83c2 0x9e2206c57502be 0x31dc2068e570302) (w 0x57c721440d8aea 0x10341ba85c516be 0x57c71b43758aea 0x77c1ba8b5d17c2)) (q (w 0xd5c227800d1182 0x1b0452d8e3f0936 0x6a42ba832f0bf2 0x78411285d50d7a) (w 0xca413741a9875e 0x78411285d50d7a 0x9bc47081a884df 0xebc0f082250baa))) (q (q (w 0x19407e812e8353 0x8960578c3083c3 0x14ca137c17d05a9 0x2a2c48d42d5997e) (w 0x18d21bac5c700b6 0x15a21d7c5871476 0x379400644118a2a 0x3412209c1df03aa)) (q (w 0x105e38d844d0196 0x2a0a21ece170ad1 0xe944f0444989c6 0x115e673849088a7) (w 0xab4773803504c5 0x1bdc397874311b2 0x11be2dc8c7688b3 0x50640081411055)))) (q (q (q (w 0x21c2238ccfb109d 0x11ee19883510f12 0xdfe0b6837f1871 0x2d7223ec0cb1a21) (w 0x2b9c66a448d8aea 0x359a247c5751546 0xd3224cc32f19aa 0x2e841a6c4a117b2)) (q (w 0x2a4435c8d83008a 0x126424781a90bfa 0x2e5a247c57514de 0x12fe43a88730d6a) (w 0x4f45e381391b25 0x17e45488387097e 0x2acc35d81a91566 0x7c214844b0d12))) (q (q (w 0x335447b8365094a 0x2f641ab8ccd094e 0x13e4706401f800e 0x296a25fc55711e6) (w 0x15d4005844f169e 0x9e46ee840c8997 0x2d740af8fe289ab 0x360c1e481dd09aa)) (q (w 0x2dec22084990652 0x7c265800d0aea 0x126422084a08653 0x3ff4194449999aa) (w 0x15d42fc800d0792 0xca600f84cb0932 0x258c6c2871519fd 0x2041e4c8030c8a))))) (q (q (q (q (w 0x103480981b51b32 0x6a45ae8163062a 0x20ac420805b0aea 0x8744a68926836b) (w 0x36647c5886f00de 0x19040b2899b0542 0x6d40af826914be 0x17e419489591056)) (q (w 0x10464f884100b6 0x77c54883cf1892 0x3402281dd03ae 0x6e4196801f0996) (w 0x6a42ba84991b06 0x2cc45998162836b 0xf2441542a18aea 0x69c09d808100fa))) (q (q (w 0x6a40b1846f0346 0x1374430407d8aea 0x43440b8d9f0bf6 0x2be441587bd027e) (w 0x1f433286410276 0xf3c1508b7b0852 0x1764420805b0bf2 0x75c0ef83a1193e)) (q (w 0x2c02083a303ba 0x15d424c8d830372 0x1f624781b50352 0x341a6844f0d05) (w 0x123c00f81b500fa 0x2b8c439407d973e 0x18f4252408190ea 0x68e5ec83571dee)))) (q (q (q (w 0x19e03680670d8d 0x2e420d3c0ad0741 0x12b401a80f9002a 0x1dfc2a987f308d2) (w 0xd8c33d41b58866 0x2f8a0ebc5a70b0e 0x26a2150c7b10cd2 0x192c320432980b6)) (q (w 0x1ffc4cb432d849a 0x2ddc26d84e1006a 0x10cc25984ab1586 0x35ac44c434d80b6) (w 0xf262008aa08747 0x7841e7cf490705 0x23cc2ab86dd07f6 0xa6a206c05b0e6e))) (q (q (w 0x16c2a6838306c6 0x189435d860688df 0x4b2247c15d047e 0x4b602d82a91356) (w 0x7c011835706c9 0x8e1a88c8c803f 0x3582194c329184d 0x358224cc1df0aea)) (q (w 0x8344ca44a583be 0x1376480872a89ab 0x23ca271ca2b0f09 0x13d602d8abd07ba) (w 0xab414481730da5 0x14d602d80c30f0a 0x51a29fc56d118d 0x153602d87370eb6))))))))) (q (q (q (q (q (q (q (q (w 0x1f22a9c1871a31 0x5bc04e45558192 0x16c38f456580b6 0x86e02d821a8acf) (w 0x85a10cc05b0431 0x16c10e421780b6 0x4c602d8130843b 0x4ca097c05b025d)) (q (w 0x16c154413380b6 0xaae02d82aa8553 0xab2153c05b054d 0x16c55842ad80b6) (w 0x155e02d85568aff 0x15622cdc05b1581 0x16c582455980b6 0x170602d86a88b4f))) (q (q (w 0x268a2e1c05b0e2d 0x16c3db45c580b6 0x175602d8b988ba7 0x1ce22fcc05b0e61) (w 0x16c3f045fb80b6 0x151e02d85468bfb 0x1fd22ffc05b0fe5 0x16c67e460780b6)) (q (w 0x188e02d8d128c13 0x2412312c05b11f9 0x16c484463780b6 0x18fe02d8ba48c73) (w 0x243a29ec05b0a79 0x16c51b465f80b6 0x19a602d891e8ccb 0x2dda341c05b128d)))) (q (q (q (w 0x16c504468980b6 0x1a8e02d8aba8d2b 0x2bda354c05b15a5 0x16c57d46b580b6) (w 0x1c5602d88ee8d6f 0x2c2a38bc05b160d 0x16c581471b80b6 0x1c9e02d8b6c8e3f)) (q (w 0x63a398c05b1b1d 0x16c093418f80b6 0x1cce02d8bd0824f 0x2c8a39bc05b1b59) (w 0x16c580473980b6 0xcce02d83328ec7 0x246a3b2c05b0f01 0x16c3e5478180b6))) (q (q (w 0x1e4e02d8aa48f0b 0x3ae23d8c05b0f7d 0x16c2c747b780b6 0x1efe02d881a8b1f) (w 0x18ca3e1c05b116d 0x16c450463380b6 0x1f8602d8c628f97 0x34a23f4c05b1215)) (q (w 0x16c37747f380b6 0x2f602d80bc8ddf 0x1e72122c05b0489 0x16c507479d80b6) (w 0x8c602d82308feb 0x3d0a3fdc05b1689 0x16c13347fd80b6 0x16ee02d85ba84cf))))) (q (q (q (q (w 0xc02404c05b1c39 0x16c0f1430180b6 0x203602d884483c7 0x217214dc05b0535) (w 0x16c7ab480f80b6 0x205e02d8ede9023 0xa3a3d4c05b0f51 0x16c0d7428f80b6)) (q (w 0x11ae02d846a835f 0x2e0a02cc05b00b1 0x16c183481b80b6 0x1a6602d8698860f) (w 0x11a212ac05b04a9 0x16c4fe446980b6 0x1e8e02d87a29053 0x28b23eac05b0fa9))) (q (q (w 0x16c396484580b6 0x11e602d84788e5b 0x1882425c05b1aa5 0x16c04e462180b6) (w 0x51602d8144813b 0x11620f0c05b03c1 0x16c238445980b6 0x1dfe02d877e88e3)) (q (w 0x54225fc05b097d 0x16c0da415180b6 0x6d612682a880b7 0x1702154c0d3057d) (w 0x370242ec5671916 0x77c3be405380a6 0xc2e6e3830a8efb 0x7e2430c0071991)))) (q (q (q (w 0x42414841f98546 0x102e20588408523 0x21a642d8dbd1031 0x18fa0c8c15d0321) (w 0x30c4f5489987ea 0x22de5dc85fe9143 0x1dea470c25b0559 0x19436a48ef81c6)) (q (w 0x1c5c5e589f091e3 0x17340f78da491e7 0x21020f7c38d11ca 0x18ac1e348e599be) (w 0x2dc3f985c11cea 0xefc67343c78596 0x1604309462b86c2 0x1fce07186a90f72))) (q (q (w 0x1c5a47cc38d0f01 0x1bcc40048fd896a 0x1bce43b887b1056 0x1f92480c0b513d5) (w 0x250415e8185000e 0x37e43b147e5830a 0x5a4437812910ee 0x8344388009000e)) (q (w 0x1f963f280d3015a 0x2542482c76b1ce9 0x28bc11449098ad6 0x7760ee88c10ad6) (w 0x3413a890917c1 0xe4464041dd83ba 0x242652e88788723 0x49a485c57516f5)))))) (q (q (q (q (q (w 0xffc690490f89e2 0x247e05682ac9237 0x1f52493c5e30f09 0x153c09341e383c6) (w 0x153e09181211926 0x6460f3819119bd 0x39619c80e51ce9 0x3bb20f3c72f0fb9)) (q (w 0x3592499c16d1742 0x1604318493b8192 0xb2c059812c8b03 0x251e7af8d36825b) (w 0xf3a096c2590259 0x1b744bb81e115ea 0xf8c1dd863e879f 0xeee73a875b07ee))) (q (q (w 0xf9a057c0af0da5 0x216a4a6c06b067a 0xe0a4a8c87301fe 0x541b189538d8e) (w 0x3e426b83e107c6 0x13dc39c496383c2 0x103425b86f492d7 0x39d436e81e11e92)) (q (w 0x62c1ab859c881b 0x25f627b868292f7 0x21024c9c16f0555 0x140440c499597ba) (w 0x42c40c49a38d06 0x26a66bb82aa8217 0x3b1a365c6cb0e91 0xaaa3a4c5591d26)))) (q (q (q (w 0x5bc47989ab815a 0x26b60b282ac91e7 0x13824dccf0702b5 0xef482349bf87be) (w 0x1fa466c3bd119a 0x27260a0849f00a2 0x4f44668569027e 0x3c5c29149db877a)) (q (w 0x20c101816300a2 0x1444ed802b8056 0x15a424f813f0282 0x411c46683bd027a) (w 0xb3c3134203877a 0xd3c01683851882 0x15a42908cc7180a 0x2409e90470282))) (q (q (w 0xef409f8203077a 0x4f482389c9005b 0x14401583bd027e 0x4fc0a0849f0ef2) (w 0xef409e802d208e 0xeb409089bc8057 0x1d6c3ba83e107ca 0x15e41988b471cea)) (q (w 0xfd41de8bd90946 0xb658984290056 0x21cc43c8a8b0e79 0x21fa090c57b129e) (w 0x1abc2b586390c9a 0x11cc08d802d0242 0x2c4c214843f0882 0x131435e886f1102))))) (q (q (q (q (w 0x107c20d8423198e 0x50436084211c2e 0xac1de813d027e 0x8a40d58fda8057) (w 0xac823402d844e 0x46e006802b877a 0x44c793847309d1 0x145408d81410092)) (q (w 0x46e09f9047027a 0x46c22686e1027d 0x5b208dcb0d208e 0x2b6c6af4121894e) (w 0x20c0d680308357 0x6ac410403180fe 0x21fc4d1888080ff 0x954440420390e6))) (q (q (w 0x89e42d881910fe 0xa7418a8c850095 0x12409e81170226 0x1af42908b0d027e) (w 0x12e70b8b0d027e 0x3212acb0d027d 0xac70b849f13f6 0x19ac68e42cf883e)) (q (w 0x2d2c0068e05014e 0x127c35e84410942 0xac09e80871c2e 0x12c12a841f0236) (w 0x29c17e8114862b 0x3470b8cc705d2 0x4f4415885b12a2 0xb3c42384210236)))) (q (q (q (w 0x95418a802b161a 0x12e58681410096 0x411a053c2211081 0x502025cb0d0096) (w 0x2c340258d590836 0xd1c00e849c8097 0x15a4663811594ea 0x411c09f84c3093e)) (q (w 0x12c586813d0282 0x19ec4f688768443 0x406c7b142558c9a 0x21947f084f110e6) (w 0x95425380e10ad2 0x39d407187750fae 0x386361813d0c9a 0x127c167c0510061))) (q (q (w 0x21c2b482e98992 0x46c01580e1062b 0x12c35e888110de 0x411c0a0813f027a) (w 0x386586887f0442 0xc521a3cf270225 0x12c110811b0056 0x411c0a0813f027a)) (q (w 0x178439c4315961a 0x129c2b4831909e2 0x15e407187d704aa 0x220443f80e1062a) (w 0x46c09e90470d7a 0x386110804b161a 0x411a110c96b10e9 0x38658680e10d82))))))) (q (q (q (q (q (q (w 0x15a404383cd027d 0x12c586811b027a 0x2102043c0e102da 0x90442040e19936) (w 0x50417480868237 0x2c340259047027e 0x1a0a025c02b027a 0x385c2b4808789e2)) (q (w 0x956250844f0886 0x12742b4810f19e1 0xbd417e82550142 0x1af4440804b1dfe) (w 0x411c09e86c110fe 0x21e2087c13f0282 0x192c336876513ae 0x15741b88e170902))) (q (q (w 0x264050810f0836 0x3bfc17a82fd04aa 0x1b0c0258ef510f6 0x220409e86c110fe) (w 0x411c09f81410d7a 0x127c2b182ce8097 0x504006804b0992 0x411c015813d027e)) (q (w 0x13143bc83468057 0x11cc70b404b8092 0x14a04cc5690226 0x331c28a8521022a) (w 0x157467840538132 0x1240258053093a 0xac0a0813d0016 0x4a204cd047027e)))) (q (q (q (w 0x106c1b8886f0652 0xcc404c856907ea 0x12c0298e11093a 0x4f409f81410092) (w 0x20ac015800b208e 0x19c367402b961a 0xc61c080308097 0xc40a688df084d)) (q (w 0x124003814d092e 0x7c435040319b2a 0x1844309815b0aa2 0x195c5f786590e82) (w 0x101c3c5873680a7 0xb24162867b00a6 0x25cc4dd87b90fae 0x14e2578b8b01c6))) (q (q (w 0x19e2ff8b93031d 0x266366874f072d 0xab2050c40d0bfd 0x324250410f8026) (w 0x1ac6614113889a 0x1cbc42f82ac822b 0x6d470242558fba 0xb3e2258942836b)) (q (w 0x18da174c0f90bfd 0x1e0218ac013002a 0xab218cc03b007a 0x66410b434784b2) (w 0x12243f6419d833a 0x8ec420434f8176 0x7360e6884086e3 0xe8a111c2231081))))) (q (q (q (q (w 0x372442043818672 0xe5e48b8840870b 0x3e3c156824d0c59 0x13d44f543ad82de) (w 0x6de0db8874877b 0x21021f0c3f50b89 0x1dc442043e59532 0xb541868532883f)) (q (w 0x1b54742833685ab 0x92c42043379686 0xd41df84568497 0x155c3b58361002a) (w 0x39d474a85ff13d6 0x8c63bf82311146 0x542ab862b1969 0x12442ff89eb006a))) (q (q (w 0x31a2210ce750ed6 0x10842494423888a 0x39d43b1876b110e 0x22241de88b08843) (w 0x1c4c1c144218842 0x1dac29c83611aea 0x109e73a8557196a 0x20d441686071061)) (q (w 0x13c42ab4443905e 0xfec3af87f088af 0x26843ac87ff0a06 0x17e42fd8557196a) (w 0x4bc01e80e488e7 0xfec7018d1f00ca 0x1bdc4d087590ffe 0x17ec2ab8cb50182)))) (q (q (q (w 0xce43b187dd0bf2 0x125e70088408903 0x5d60ba86d30e0d 0xff224ec8f51145) (w 0x30247ec44c39342 0x1a044888d5a8993 0x30c1a344f58b3e 0xce43ff8b52868f)) (q (w 0x27fa290cc4707fe 0x109c02d86b516a2 0x8ee11d8d3a8a47 0x20d44528a3900b5) (w 0x222439388be8aa3 0xa263a082888abb 0x32d22b1cc031a3d 0x35e42af45c5880e))) (q (q (w 0x39d43ad887b1002 0x2104322821b02ca 0x21322afc7dd1366 0x15a2313c8530666) (w 0x11a4253811f121e 0x39d43b5813d0a72 0xb469b45398866 0x18b625787148c57)) (q (w 0x137627b84dd18e1 0x1966428871510ad 0x1e42335c3ff0f61 0x18aa336c5730daa) (w 0x137a315c187128e 0x18aa1edc63f07b6 0x812315c5ff015a 0x3d2423746af841a)))))) (q (q (q (q (q (w 0x13dc1e788588e6f 0x4bc2ff83db156e 0xf3e43a8e750dba 0x2e2c4e986bb12a2) (w 0x17c239ec8730d5e 0x2204110880f0b62 0x280c27083890d76 0x216c43f843301fe)) (q (w 0x1cf4015887110e6 0x274c4bf860b0afa 0x254440642219716 0x191a2d8c2211082) (w 0x1b543c8856f101e 0x99c50188ab0182 0x216c43f84330f52 0x15f42d8802b10e2))) (q (q (w 0x1dac36e8b8b13a6 0x21cc11088411cea 0x1f43ef895c8443 0x22741ac42678aea) (w 0x9f40788bd304ce 0x32078c575030e 0x230444e87f90996 0x127407f8fe51232)) (q (w 0x1aec2ba8e7512ee 0xf5c07883cf0442 0x1aec5c589d30442 0x3d445ac85fc81e3) (w 0x246443588670e56 0x3e47f28c2f09ee 0xf3a133c49d01fe 0x88407882670c56)))) (q (q (q (w 0x39d44bb8b8b13a6 0x1f43fc40f18d76 0x127413380ad0b4e 0x20342a48f751f32) (w 0x25dc078884100de 0x47435d8e750dba 0x6e43f340f18442 0x21cc6d980f08443)) (q (w 0x99e059884681e3 0x211a078c6c301e1 0x1f4438412d825a 0xc9a13ec0ad0186) (w 0x21c409380bb15ca 0x2b403180690742 0x39d418e82450eea 0x350c1f7435981fe))) (q (q (w 0x21c419383870a46 0x2b4031805d0742 0x2e2c18e824513a6 0x21ba1e7c0ff0afa) (w 0xb5c3fc44cb81e2 0x3f9424e886b0b4e 0x38c3eb862b01fe 0xf0425b87b285af)) (q (w 0x169c4b58f8d06ce 0x21b4431864d1052 0xb5c42083cf10d6 0x3c43058b8b1376) (w 0xb5e2e386bb0996 0x39d43b5876910d5 0x10cc357884106b2 0x171c16b829910e2))))) (q (q (q (q (w 0x169a14cc4cb01e2 0x3fc7f2849d0ff2 0xb5e0c3862b1a8e 0x216a090c12110e1) (w 0x3c416b8841079e 0xa642bd86bb0996 0x69c18e42998d86 0x31c472641a790b6)) (q (w 0x21c421988471b22 0x1b743b5886f034e 0x3c607882991cea 0x69e13087d30e49) (w 0xea467781ff02c5 0x23da0ffc5750016 0x2a2419783490b66 0x5b40ff800d04ea))) (q (q (w 0x2bcc6418c0f19aa 0x3d944f241ff8aea 0x2004557887484c3 0x1b0c5c0841d1102) (w 0xd4425382611082 0x1aec26581ff02da 0xc72078c85b01e2 0x3c40ffc871016a)) (q (w 0x3c4429e40f190b6 0x2e0427b842907ea 0x5b425388750102 0x216c361888101fe) (w 0x21d2040c4cb0d76 0x211c440887f09ba 0x3c443886bb0d86 0x13d2040c08110b6)))) (q (q (q (w 0x351c61c84a702ca 0x20443940f182da 0x20408e8efc8103 0x90412181488103) (w 0x18ac4204149883a 0x148c4384241901a 0x210405680630742 0x29e41d48aac8487)) (q (w 0x18ac12142618742 0xf5c2be8245063a 0x5b4438424381fe 0xa6625384af04eb) (w 0xac60b683510561 0xbe41f7858d10e1 0x3fe07f8e750eea 0x90437b8b19108d))) (q (q (w 0x2544439886f0fba 0x90c09642d790b6 0x216c4a8887310ea 0x1744ef412d85ae) (w 0x216c102824501fe 0x30c17c887081ff 0x4b407f8847063a 0x3fe42d887305ae)) (q (w 0xffc2a784f3028d 0x1da2096c02b10e2 0x21c42198e750ed6 0x21fc07f88730056) (w 0xb5e2ba8f1c81ff 0x5b21a4c0b310a5 0x13044cc40238046 0x1bb40d4877b10ea)))))))) (q (q (q (q (q (q (q (w 0x4a44ab8f7510f2 0x216c439857d0546 0x15043b0866086b3 0x30c1a486d5137a) (w 0x1ac032827d0172 0x39d4122831d0eea 0x3fc4378359108e 0x21fc42d895110e6)) (q (w 0xf821a4c08110f6 0xe841f88875015a 0x5b41a884a705f2 0x216c4a8887303fe) (w 0x6a482341ff8692 0xbe60ff80ff023a 0x48c0328b570925 0x10c429684f30a9a))) (q (q (w 0x38c3bd83ff095e 0x39d43b587750f52 0xac43887dd0dee 0x22042b88fd28693) (w 0x19436a86bd0f22 0x26f41c6879d00d6 0xd2443a81a910f2 0x1dac3ba87a50f52)) (q (w 0x1f7473a8b8b0dee 0x21cc07f857d10de 0x21fc040887b12a2 0x2060ff802b10e2) (w 0xa0c2488435034d 0x1be4703881d0246 0x21c42be82a30252 0x1f7436f89b30056)))) (q (q (q (w 0x21c425a8e750ed6 0xcc43ae43498056 0xd24423814112aa 0x21e473a876b1b66) (w 0x216c43f808105f2 0xac438887312a2 0x20608e80ff03fe 0x3fe1fb85070a51)) (q (w 0x1e7a0ffc4b917ed 0x3fc4ff42f99e0e 0x17fc035877b1986 0xd264f583bd01c6) (w 0x17d415a8b4918ed 0x3eea1acc57500fa 0x18fc44084b70c9a 0x2bd4278851f0aae))) (q (q (w 0x20943bd87e309d6 0x171c08e8d9f10d2 0xf06437887f10b6 0xf041e7c205036d) (w 0x182c43a8081023a 0x193c21686388783 0x1d2c3a2856f068a 0x3a8c00c8cc30f22)) (q (w 0x39d43bd875b15ea 0x20342a483bb104a 0xf3c437811d1b3e 0x15f408e83c1070e) (w 0x21d443f885b0b8e 0x3dc2818b568783 0xeec2ab847301f6 0x21bc08e8d9f101a))))) (q (q (q (q (w 0x4a467683bc879f 0x220443884af079e 0x13441e086bb045a 0x21d443f885b0102) (w 0x1304393422d90de 0x21ec43a887f0783 0x313a116c86f045a 0x24cc43884af08ae)) (q (w 0x204116887510fe 0x2de40458a5a845b 0x3a72045c5750a1e 0x2f4c52f829502ba) (w 0x341cf818b06ca 0x15d45f48359187e 0x15d44f4415d85ae 0x29c44c38c4a852b))) (q (q (w 0xf861d28c4f05af 0x330c3a580b50689 0xf8c75183610032 0x14543ad84eb070e) (w 0x152440688691cea 0x2042be811d1b3e 0xd16437885b045a 0x144c4b4810d18a1)) (q (w 0x152c26884f10a2a 0xfde5b48a3486c3 0xb641b086bd1102 0x8b441285f90fc6) (w 0x211c12c887f0102 0x96430e442d90b6 0x10b2218c8470186 0x15221a2c345040a)))) (q (q (q (w 0x21c4094842d816a 0xd14437808106b2 0x1b8c342800c86b3 0x11442348ad7196e) (w 0x21c435e8a5b0852 0x289c14a86c304fa 0xd142ba8359108e 0xf8408e8081045a)) (q (w 0x2d5a116c081045a 0x10a423484910956 0x1e8c07d80f709d2 0xd1673a876b0dba) (w 0x1d6c1a283f91851 0x411c11643459cea 0x1af40ae4359823a 0x367c05a834482bb))) (q (q (w 0x21ec437885b040a 0xd6409f85150d86 0x21c443f811d0102 0x216c218822d0056) (w 0x313c116802b10e2 0xd6408e813f0a2a 0x2fb21fcc081045a 0xcc465b88f7191a)) (q (w 0x33b4485842908d2 0xac438813d02ba 0x2bf42ba86c3177e 0x4fc1ac851507f2) (w 0x31f4040811d045a 0x2efc1fc8afd001a 0x8b409f83590a2a 0x35fa0aec081023a)))))) (q (q (q (q (q (w 0x1ffa116c197002e 0x21121acc3c3183a 0x3ec07b8925045a 0x8141208d9f0a92) (w 0x21bc2be811d0546 0x2202116c7dd1366 0x2ff428b88191036 0x13c439588711752)) (q (w 0x12dc5fb43f990b6 0x10c607f8af50e8a 0x19f46ad819b1095 0x16d421887091e46) (w 0x66e12c864d191e 0x1b6411688470c8e 0x1dec3eb87e30bf2 0x21fc43c886f01c6))) (q (q (w 0x115e2be815d10b6 0x2dc430080651e91 0xd6424ec50d0dea 0x21ec3938c47096e) (w 0x8b4423819b08ae 0x204268857d15ea 0x21e443f885b0af6 0x1ee43bd886f10ea)) (q (w 0x1b7407187e30fae 0x17e436c8e750eb6 0x66e08e904702ba 0x320bbc70702ed) (w 0xd666418d6f08fa 0x115e498845b0a19 0xfc41988b6908e9 0x1dec3b583f507f2)))) (q (q (q (w 0x38c73a8817095e 0xfe62bd835910e2 0x211c43f8fcb01e1 0x19347e584e281e3) (w 0x21c425786bb1102 0xfe4423825901e2 0x216c040819b0af6 0x411c43a815d10fe)) (q (w 0x3ec09740f1823a 0x11d40608d1f00c6 0x10141f883310926 0x12bc23583f5080e) (w 0x39d43b5887f10ea 0x1bdc08e9047040a 0xd1a102c87b0fba 0x814423847b1a06))) (q (q (w 0x21c43ee84af0e5e 0x21fc43a80f11312 0x5742bd819b10b6 0x112c5568adc81e3) (w 0x13c411c419b9ade 0x129c1fcc557040b 0x14144cb445b82da 0x39c07480c107f6)) (q (w 0x152440b85570776 0x2bc2073c06f0482 0x235c05684a703a6 0x2ff428c851d149e) (w 0x3a622584e909e2 0x4120e9c0bf0261 0x6fc64785eb0c96 0x2b432581b4820b))))) (q (q (q (q (w 0x112c2538add0cfe 0x12bc3db41b582da 0x2062255c0c308fb 0x1aec074810d194e) (w 0x70c43a808101e2 0x21bc0ae887910b6 0x3a6094811d1b3e 0x14343cd84671735)) (q (w 0x155c06087d71e76 0xeec40683fb079e 0x12bc07383bd01c6 0x182c074887108d6) (w 0x3c404084d10afa 0x21bc43a887f10b6 0x39e094811d1b3e 0x11ac690844b10e1))) (q (q (w 0x20407880e714ca 0x4746cf886f10ea 0xcec6bf40e78252 0x1e8c24980fb01ee) (w 0x7c4141800081d3 0x3a408f881d1c0e 0x26cc10c821d032e 0x39d43ee86dd0ed6)) (q (w 0x39c0158871095e 0x15f408e886f1b3e 0xa8c43a887f01e2 0x21e442d81290386) (w 0x3acc3c0400182ba 0x11445f4856b01cf 0x46b7819b02d2 0x20407881290386)))) (q (q (q (w 0x60ae887910b6 0x3a64f581150bfd 0x3a405f80b90da9 0x12dc5e6849c822b) (w 0x1aec43d8727188e 0xe4408a84311102 0x216c2688a270ad6 0x39d436e884710f2)) (q (w 0x21bc57a8b8b0f4a 0xef20f8c0e30ef6 0x7c443884af0186 0x4812886f108e) (w 0x2040ae80f1023a 0x21c20f8c87f10ea 0x21fc078845b0956 0x7c4000884710ea))) (q (q (w 0x15ac3c043918102 0x21041c38d3d0386 0x10740a483eb140e 0xeee09e88790d76) (w 0x364421485830101 0x21c42578e750ed6 0x211c43f88750056 0xef608e80010722)) (q (w 0x19e464789b90d35 0x22042f180530d3e 0xb141dd887b077a 0x3644214885d0592) (w 0x1e243dc87e30ed6 0x3c40718e7508f6 0x7c40ae887910b6 0x12bc08e8d93193a))))))) (q (q (w 0x21c4061887f10ea 0x442383910056 0x2029c6c30003 0x8b443c40f18d7a) (w 0x235a0f8c15d10b6 0x8e428785111502 0x1b4c0cb8176845b 0x3dc06088450432)) (q (w 0x9042a489b301f6 0x367c11688710fba 0x21e4094886f0386 0x15f408e81f110b6) (w 0xa8c000815d0102 0x2ef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117019716214800415),(2,17531416866987303042629638),(14,14161666199),(15,1058472920454586482),(16,69823362131476081516896302),(17,9150666051479267893455),(21,1761313),(22,101716906598566),(23,1121499123834839191),(24,8006855289331541745803),(35,120410416078894),(37,23878203610465966420541455),(38,1062978719843836079),(39,8633859946850014077069),(41,1117025214242701343),(42,963870386486919302),(43,1035928528602734689),(44,69520835506133846121111594),(45,2332729673507765141262236626706454),(48,76171477202666979987226711),(51,65289926773522866186215450),(60,106390084357094681826557981),(61,34760565182894980355907613),(62,1058472920454709362),(63,15033688097),(64,1117019715812147231),(66,9150666050926625734753),(67,995364245246730300),(69,343045836792535510081774765780566616981618),(76,32039854976035745423245318),(78,1396182410777255974),(80,20106541055307373028807192243696033818),(83,96768433111086),(85,968376734893367410),(87,1823974893058867206),(94,11437373171306787553299),(103,8634062628074028089458),(107,8375384821547145846826),(108,136345280888854),(110,1540284404713799735),(112,98967925956654),(113,413),(114,463918595677175822),(115,986403774296506410),(116,15089792469102716248086),(120,1139547060670251039),(121,116009685213322),(122,940939013525403961419945697309),(127,12987070831176561827872),(130,940943844211168035737010921517),(132,118210050777247),(133,47152719195987748139262007),(134,138550948626493),(135,11437229051168694591495),(137,986407080079646867),(138,123615579906902095955222538),(141,132503030603822),(144,127007485272150),(147,517964540790104090),(148,15503646766),(149,851248505401106459),(150,465561775549424746444293421530953195708434),(151,1288047087694594062),(152,1288047087694561294),(153,1288046537603203086),(159,10604478497),(160,10604380193),(161,436899197472858143),(162,282281462117727569246406565910),(163,826971452515142071626267508750),(164,5111763977948954719380881364197521),(165,119857236893723),(168,522480784801194034),(171,1121499123834781831),(173,222104838832168),(174,1117021915707818015),(180,963884131992879242),(181,13208413748962376736809),(182,127008090284239),(186,30829305680793252013359110),(187,74961924139712852745519135),(191,1121524412870746278),(198,1121523315238363340),(199,50583642456090),(200,579425458483194356601214550150),(201,1117019163707097185),(205,8523382168583600005234),(206,1360118426701742121),(209,72544072541012140537995378),(210,1085494517682266247),(211,282266651374322593258251894799),(212,1058472921126355058),(213,123155973808161),(215,9298140883638408863804),(216,7505387883296789250697935456788507),(217,940943845724080279005808124002),(218,62480003920862672815812206777862651959),(219,9150643529629887086707),(224,3800385095994014294027),(230,102815948431406),(231,96768768712843),(232,9150580471538992431218),(233,10551785325735635435527),(235,113652235457531251960594505),(238,487326225143270573368440585041513938739270),(240,10551947481160811274251),(241,307043890308155370335036063782),(243,311),(244,9298240006267967193133),(247,60149737269758787654810196241998233606),(250,129208119910446),(251,128452353101016640017219596),(252,76170849999853829642182688),(253,102816619053134),(255,123323420671523352381849632),(257,9298276025714439249980),(258,120410952581213),(259,72543814282106348826730577),(261,8892389116448727556303),(266,102816619348082),(267,1360113478899417126),(268,1360113478899417102),(269,1360113478899384334),(270,1360112928808026126),(272,94012271190042),(273,8892172917275247042606),(274,224852208443402),(275,9298276008122253205596),(280,4543799557756877097648252462030870),(282,1121523315909517519),(284,120960977657970),(285,132503701938349),(288,8523219964218478682138),(289,4685749180932399450771056817864735),(290,409860003831472142),(291,977399330868158599),(292,123709286916303),(293,1058472918575366190),(298,70729023424457031457062934),(304,1058472920455176375),(305,34456525938062699905761286),(307,12214067223),(308,100617462112370),(310,102816485367922),(311,132506654728361),(313,102816619585650),(314,127008090218582),(315,102816350888050),(317,819754100241612915),(318,8671010108833265868823),(324,35364179619045444489150503),(326,8671010159968610672754),(327,4612231017211802509372),(328,5030609566527761580877169369702446),(329,66497856896849516015362163),(330,1058472920723660914),(331,1504317188130594886),(332,1040445321497026649),(333,481935193277063238),(336,9150643533480057020530),(339,1396146674501828646),(340,968374537145335943),(341,1396146674501730326),(342,1396146124410372118),(343,102816418226315),(344,1058472921126330575),(345,71032915284528045936205938),(347,12655011423452152913952),(349,41210936224587150240700897138117329011),(358,4612231016112022298681),(359,76171477238716124682575986),(362,842269348861288562),(363,8523409193480704614602),(364,3449203),(365,896306371617738378730550288463),(371,1414163272303001642),(372,409845160357314579),(373,1058472368484507787),(374,1414162721943142426),(376,1013429227600076998),(380,62476251402708054973642869016728633416),(384,37783396492986988374745143),(387,927794855726546961),(389,1058470169796796589),(393,9335043388333549133969),(394,517972787932028935),(396,58830448975883),(397,94905289007702009469853725),(398,409860003831472150),(399,463901001343385614),(400,123623216840921568749264910),(401,279803768576604364068803043350),(403,12765664862997775466522),(404,360331405596942367),(406,124252666609715),(409,37783175096029308653264927),(410,67797402372312750923445173886997069834),(411,32702370422052108271164855555639993704510256136198),(417,846849518089030855946956030024),(418,299484872961261822707572441418025085878286),(419,93695994163116321102151711),(420,309514329482560009116032688150),(422,471006293541859169428238257925715126272006),(423,1012735900725291188677219966999),(428,8523413695980551921847),(429,123151476981792),(430,579425459663930110100767072390),(432,114856254893638867550675059),(434,1058472919313989746),(437,14905446625006609326090),(439,9150638968851158327395),(440,132503030833198),(441,121510599196879),(442,1035891143395065898),(443,29319698144468883111936022),(444,1058466323519627465),(445,71032730817071915745009831),(446,6494010606653822566534),(447,1040455773166624969),(448,69521499733005453788569671),(449,1747449987975569480),(450,12550774830),(457,117661637206151),(458,32039633637626512138633226),(459,1121523314097201198),(464,127008023109782),(465,1035951073959657561),(470,7261870192064704909931283600498710),(471,61484056442545548688442607980019204146),(472,97318524297328),(480,544997683829006368),(482,13893214406),(483,544998782736719927),(484,12986944724889436946449),(485,111611974221965),(486,8523409193480435769459),(488,7932924208295196278922),(489,195611453197918226425913270294),(490,842273747041861766),(493,856683827031219585549185794063),(496,1058472921126363343),(497,1504246261309063182),(498,9150666051479267237934),(499,1504245711217672206),(502,9150666050929377599622),(507,111833755868102676855021618),(508,8080642240883341328416),(510,12618554848791562485782),(517,6863013036624194723886),(518,20106541055307373028807192243696033815),(519,355814610286411807),(520,8302021240248908120221),(521,71031291813405979613388946),(523,8080642291466648273043),(527,15772114990),(528,569520125517628268653828104214),(529,1121520566727778418),(530,37782879903088132489469969),(531,284757040223115862520848039968),(534,391856601444909087),(536,123323420671536547729367072),(539,118211393020039),(542,8302025743848803926161),(544,118211795902578),(545,569518312424578215683681878046),(546,120410819158130),(548,8154447287109207810198),(549,120410953375858),(551,118211661160562),(552,120410684416114),(553,1058466323385409650),(554,963886882650996851),(555,38385900738543649946240151957885485084),(556,71946777681972486200700469567958466566),(557,69823546725036846612226080),(564,47834259308566),(565,1117015858729320480),(567,117269752542751101043810383),(568,76170591596771825752129568),(569,2535583480105187805648709883576352),(570,1540279456911474758),(571,1135043461982658749),(572,9298276037814301646908),(573,8523328116583991533599),(574,8080218893171848118294),(575,932345737978658951),(576,284757342454557254828966543391),(581,13893034119),(582,76171477279255116050219122),(583,72846414752957380297089193),(584,1540279456911474710),(585,1540279456911376406),(586,1540278906820018198),(587,1058470170803527726),(588,76171182131349937166835826),(590,3189175358897972970579266908749580106322935839),(591,123709622509772),(594,9298240006267967332491),(605,1117019166458962054),(607,72543592885088743304986653),(609,15533140412437671641110),(612,614090803558139171936910303347),(614,623989487689330235919275655198),(618,8486326530504804843567),(621,1558296054712647754),(623,1558296054712582170),(624,1558295504352788506),(630,120410617757789),(638,8634062633025789911178),(644,1837521980522823709),(651,139103053766856),(653,120410953302163),(656,32156849903345165088026223914710504380701331423263),(657,19109721485375612037220242445979303946),(658,16980353057),(659,1585320401323098144),(660,1585320401323032608),(663,8855473083357954695207),(664,12987588814957059964960),(665,846779546028277874),(666,51509958133631061579194132508788801546),(667,284755528881373903497283764246),(668,557135886064202096774431907871),(669,70730241085243671257890931),(671,8855491060922825105507),(672,12765628834750780792858),(673,1053944579668435079),(674,12322888959833724805134),(675,123623216985036756824997898),(676,355810211233259542),(680,38219726894767858523100628846864089120),(681,8523220017003560591474),(682,8671010164365583343730),(683,53332488683552),(684,563016481593032760),(685,8486213872887242481687),(686,72544035606949261717733408),(687,1080959577744859150),(689,560804450630298467830773527373399300587526),(690,11437526317885521584175),(691,66528238829624),(698,129208120270962),(700,15436898419),(701,15705333875),(703,1288077324331507738),(704,111829918476949987696984103),(710,12766061192959392145434),(711,37782510941182860168790047),(712,70730241085226080816947315),(714,1053968764427460658),(717,563003285842837578),(723,563003285842886688),(725,13577348635934796931113),(726,12214525975),(727,891425031574052344718489616454),(733,37783101309035419481268255),(735,12322933991431280402446),(736,30790016974870),(737,66526292402226),(738,508960090112991264),(740,945838393240854617),(745,27506272499040244306853919),(746,508960090381549647),(758,968389382498607239),(759,8338910223695779127410),(761,61147003124512628533347499552801423432),(762,1017933926738837618),(763,1053968764359983142),(764,420),(765,424),(766,481935743771099215),(767,17594266632214),(769,1080994218401956027),(770,8855473096552094556231),(771,4243215057748501389391),(772,10551947455322220896270),(780,103372308143959300899389462),(781,36574175471427284128686112),(782,136351656067094),(784,37783175023969513712836634),(785,571996609764109550677930729494),(786,563012083009781840),(787,4746623644122356301449358861582367),(790,307045703955184262902547406880),(793,63779392602162),(795,517972787932479526),(796,63779392733266),(797,102816753746087),(798,124808731189362),(799,53332488618016),(800,134155586650226),(801,114363101438023),(802,131951059410991),(803,1974396),(804,1017931725836279922),(810,1058466322848080019),(812,41210733274188887150868609200074178592),(814,103367400792108542871592982),(815,544999334170386520),(817,136905641074802),(818,544992735355396134),(819,1139528917520367730),(820,68727262249052),(821,34156102471269142070222927),(822,4206335084793312657414),(823,136355885244595),(824,13356357008817132494946),(825,1117016964952383602),(833,563016481593065532),(835,8855085730906832756774),(836,409871001766641678),(837,1035930730847658123),(838,1121514516997365874),(839,8043748803868984664179),(842,563012083009585200),(843,118757322833991),(844,4612203994514123972650),(847,1657386792527667271),(849,517972787932512298),(852,26391433527334),(856,8302003222002040750194),(858,436899196801646618),(859,355801964828868625),(867,213856219643910),(868,846820507706404471567714803734),(869,179771359182854),(870,218254266155014),(871,213308745809960),(872,34456525915544702910005266),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(877,3481969),(878,3514655),(879,3547451),(880,123709756686493),(881,1058470171944280203),(883,74962256289213462840000544),(884,27202970889757340920266758),(885,3350811),(886,3383583),(887,27808651527870649867649046),(889,100954161410891702050938959),(890,213310893555784),(891,3547423),(893,218256548134952),(894,220455571390504),(895,1135018167241547869),(896,3187043),(897,76171477238698530349047922),(898,968389380351017095),(901,3186987),(904,3350827),(905,3187015),(906,307045703955184262902547415072),(907,544997684231733304),(908,2039904),(909,563013732679901276),(910,37783396492986989851140125),(911,563003285641101341),(912,3186995),(913,1035945570160394329),(915,508960090113040416),(916,16980033593),(917,12987052816778924843040),(918,70729761325728686972256298),(919,3547447),(920,1135026959375073312),(921,10551893412126692392977),(922,1693419988130209847),(923,17780392067639157665472765989098807306),(924,563016481593196636),(925,195168951697480),(927,3285347),(929,10551929453568162258970),(930,224306009833544),(931,27808651491856696322809878),(932,6288079354822128305727094372368439),(934,9187460451637516640371),(937,131953543487632),(938,247715023680618510),(939,111829881547431942942285874),(940,3481935),(941,3514703),(942,1540297598853234743),(945,463919145969901590),(946,563013732679901244),(947,940939013525403965817992208413),(948,1540297598853333023),(949,3514711),(951,13356005721448725102666),(953,563012631691485213),(954,3514715),(955,222108463186019),(958,9335110974215608688754),(959,517963990832963606),(960,58830449360938),(961,12765561280205473407007),(962,486447589735653418),(964,396364600662482975),(966,1824024375511933004),(969,563003285104230429),(970,3449191),(971,3481959),(972,827043686533867342118183862342),(977,10551893420373029634070),(978,3416427),(979,6899911046515867697290),(980,856757880895007686586643243027),(981,1288079524898267165),(982,102815746908274),(983,8486470661086043594866),(986,7932937721842857205875),(987,8080110801832988901398),(989,1540284404713701431),(990,1135030266030686301),(991,9298122869238288482336),(992,119857237205085),(993,70730646958599258543751206),(994,132503433502889),(995,3416435),(996,1053962173465280650),(997,4169428079254035374094),(998,8670902060383414247575),(1000,7626493056676983223126425174900808),(1001,1823983689688825871),(1002,517973337956999210),(1004,9298212975317508284491),(1005,4169428061659701960721),(1006,432),(1008,29319698112917294823981070),(1010,129204898619527),(1011,32989308600346),(1012,74962256262181963698995232),(1013,827042477460455760500823244872),(1014,123624987840968476690931730),(1015,32438948806682),(1017,34156139364758386114945066),(1018,53332220174353),(1019,14361550871),(1021,936862529195171882),(1022,409868250168680467),(1023,1504253408134668358),(1025,1080987069696835665),(1027,1008885487341592592),(1028,4612194984015663063088),(1030,355810211233259546),(1031,4612231017210795745367),(1032,826978101976098343806891646990),(1033,139102919475357),(1035,544988887064903712),(1038,481918149437284378),(1039,6774587279018832520536411041497158),(1040,15033565217),(1041,106394622792125094088638496),(1042,3383355),(1044,563003285842821152),(1055,500184299868538469886584078382),(1057,824257699667894444),(1058,11142315338119445266446),(1070,63473070155292609173970966),(1072,102816082485387),(1086,109416273159295822887477290),(1089,7505070978810781986970028349177906),(1095,1035951070201561121),(1100,114905475416096),(1102,1085494518957334663),(1103,136354475982937),(1104,391843406298734606),(1115,7896026205543435853850),(1120,1135036313881665675),(1129,1121499123901980838),(1132,10551929453568162258958),(1133,65894464024291018871464051),(1134,12322934001327489499206),(1136,11437499269896189689875),(1137,11142342353119804121105),(1138,1053944578527281198),(1139,9150621011627119288416),(1140,1117024664016519257),(1141,129206509478033),(1142,1117019166458298457),(1143,353),(1144,15089792453708613804038),(1145,7261870225915882372859095769604143),(1147,1058473471284658290),(1148,481939042305957930),(1149,13208949747138566045766),(1150,544997684231725112),(1151,13872496542763753201752),(1152,47830903545870),(1153,72844680538322124993282214),(1154,343),(1155,4612167953620597448730),(1156,128655343083563),(1157,71032915243979706371031154),(1158,8486322008206566809616),(1161,36573880323514957748928556),(1162,896344759624742151614636867626),(1165,66196436765371994835517454),(1166,1040440377856114857),(1167,1396198901304148006),(1168,8486344547653704138899),(1169,842273747646120104),(1170,11142315338119512449038),(1171,4612194984015260409898),(1172,1117016967099867250),(1173,1058466873409683663),(1174,9150666051479267770566),(1175,990912328974811250),(1176,1040451924674601105),(1178,3023159),(1179,9663946783),(1180,1044962120431952007),(1181,1040451924875534483),(1182,1035945575932575878),(1183,842271545871089778),(1184,129205167055014),(1185,76171477238713925323776114),(1186,11142297321521979711530),(1188,12618523262569463603279),(1189,846779546565165170),(1190,12322888955435275247623),(1191,127008760848519),(1192,119859249930267),(1193,29319882629919617180581894),(1194,123708951281809),(1196,14429905055),(1197,1035943925054292115),(1199,14020088512500382261301),(1200,129204361674891),(1201,454664764074847113837390175494599036100635),(1202,1288082823433150478),(1203,1053945129088696458),(1204,121504357154906),(1206,8634062633025789837426),(1207,132506184548448),(1208,950359589014364275),(1209,66527433523256),(1210,139100771729565),(1211,3514721),(1212,9298240005718076661856),(1213,1040455773166428295),(1214,4612231017210728636476),(1215,3416379),(1216,12987016787981905428497),(1217,8855491084563197567006),(1218,9150404784419448447030),(1220,74962256293718162583183475),(1221,8634044614227690414194),(1222,120960977592525),(1223,139102919450829),(1224,3481903),(1225,11437445227251558113302),(1226,9150666051477992169518),(1228,12987016787981637378080),(1229,1135043461982617789),(1230,104576326593708772664172570),(1231,70730646877534465519370282),(1234,127005338452103),(1235,3383639),(1236,6288116497256650051988519800659990),(1237,1396198901371297830),(1238,1396207697397170198),(1239,13872496542763753201720),(1240,463901001410535438),(1241,3547439),(1242,571994192503022884788084400151),(1243,9150593984536427307062),(1245,3416445),(1246,12766200861180406939674),(1247,104575441073425443669098511),(1248,842269349062525062),(1249,986407080079843475),(1250,846816880043695580120248672326),(1251,3473467),(1253,32039633624114613744893967),(1254,139103322202322),(1255,3383631),(1256,34155733468823776454246414),(1258,1053962723153600659),(1259,1058472920119394418),(1260,108203104070562660382826534),(1262,1099002568590942322),(1265,1017928977057505394),(1267,1053958323832209555),(1268,124259512524914),(1269,17594266599438),(1271,138546586230899),(1272,13208413754460270542886),(1273,8633787858466026315806),(1274,8634112177563386011744),(1276,4612194984015730008106),(1279,1837521980254511180),(1280,1080987070167130256),(1282,842273746773524594),(1283,127007553347719),(1285,9298276030116244635762),(1286,1053962723422486666),(1289,9150593986729276547159),(1290,102816619511922),(1292,118208171425926),(1293,118208171532426),(1294,13893156945),(1295,12550873269),(1296,15100797073),(1297,1918659564040838266886),(1298,32340684347767820887670790),(1299,8338914727845095194738),(1300,9298275992726473170974),(1304,100615985488010),(1305,114363102060679),(1306,13651153631026661179442),(1310,132505379938511),(1311,13208332681418425950255),(1312,14020088509751603503133),(1314,931005871429888218022766116918),(1316,3481963),(1318,11745444009),(1319,118211594494102),(1320,132505044328583),(1321,13355960682153647882282),(1322,481918149437308975),(1323,129207314825423),(1324,108203325485551235583762470),(1325,76171477279255118197964914),(1327,9150666051479267508390),(1328,123709756268691),(1330,131955220553809),(1331,8302003220902327795859),(1334,8486470663288824971398),(1339,13577366650333239574576),(1341,129207717552333),(1342,14429708426),(1343,8634112154473709068347),(1344,1013431426891849943),(1346,581901340000777810079152406642),(1347,1843320),(1348,124259109585010),(1349,128658296430691),(1350,1121520566459342962),(1353,12282224775),(1354,1035927981262946350),(1355,14698561741),(1357,74962256293718160435232903),(1358,123703447691379),(1360,1585320400987488288),(1361,986407080079573106),(1363,8523233532200489115763),(1364,1058448728984215667),(1370,70730646931632093517660294),(1372,3579078221850168524829),(1375,120410483581133),(1379,7505387856700126030729720984199195),(1381,27506272503542194532073478),(1382,8486430115495793778730),(1383,124259378307186),(1384,1040455773166362759),(1386,134150553231474),(1388,1085496717980688557),(1389,10671595665),(1390,1040449725517127830),(1391,12765709902292852490266),(1392,1013413832088191132),(1396,1099002566443196530),(1397,13577312604388663763017),(1398,13577312604388730871887),(1399,8486470650642897944723),(1400,10551893420373096783894),(1402,12987052816778052313120),(1406,120960977100914),(1407,8486488680436113793171),(1414,1302561),(1416,14206428078128464511811598),(1417,118761685926023),(1418,11812593703),(1419,86441553801710807428620317),(1421,118211593576519),(1422,436897547735752736),(1423,1288047087694594070),(1424,846820508149126327687409426454),(1426,931043344219167655751412547668),(1427,9335174021861613166706),(1428,886401642377635721902182555727),(1430,116010826260627),(1431,1121520564580032626),(1433,1121520564311597170),(1435,8560329705974532849870),(1436,1040455772629491847),(1437,1017916332405334130),(1438,968376736571383955),(1439,842273197621600371),(1440,108207494967663784778072111),(1445,98416425255046),(1450,4243233054552609906714),(1453,871585959134110393705056444448),(1454,9298276030114096889970),(1457,842274297670066290),(1458,127000640020519),(1459,842274297670320242),(1460,14765744211),(1461,309521584070576447957808676896),(1463,1139534962686836850),(1465,12987016787981636984849),(1466,534855082268526168386226962446),(1468,9298240006267967611082),(1470,9298240006267967471818),(1471,100953275899579284265820174),(1472,127008023118031),(1474,138548934877277),(1475,9298240006267967348906),(1476,100616052662407),(1477,416),(1478,126458200178759),(1479,111225787599529900205940815),(1480,30830486416546749686562822),(1482,34457559077345613054541842),(1485,931039717331005828323848421448),(1486,139103053611165),(1487,120410952876146),(1489,114852565094406983399596124),(1491,1139534963089514610),(1493,1121523315976626377),(1494,9298176929482153582706),(1495,1017933924859535474),(1498,8338910223695174844530),(1499,846820507706706249576388157522),(1500,117659959279639),(1501,123708951314577),(1502,130305953980587),(1503,129207382007947),(1505,1085496717980950733),(1506,94909975052706117683920943),(1508,29319734988390493440786438),(1509,118207567044679),(1510,1630361895557636173),(1511,103366957998188231465033759),(1513,127008761258150),(1514,34457559077345613054541847),(1518,9150666051477992497287),(1519,842273197286113395),(1521,1099007517198532722),(1522,129205234262155),(1523,1845914700889494800027447644577810),(1524,1017933924591100018),(1525,70730056608798486438461555),(1528,13577366650333038239821),(1529,968375087236817043),(1530,14765744203),(1531,123323420671523352985853984),(1532,9334894775044410531954),(1533,139100906021032),(1534,121510733349021),(1535,1040450275608092807),(1536,972895730904850567),(1539,8560329705972183711912),(1540,8523413677836462268531),(1542,12618090908207934595091),(1544,136903762043084),(1545,1121523315976560841),(1546,1040450275608289415),(1547,12322934001327489499150),(1548,17531343052985563827470346),(1549,972895730905047175),(1551,842273746773524627),(1552,968376736504135827),(1553,1116992773749678110),(1554,1841989291971141638),(1557,66498742345067553988165772),(1558,103366643867762),(1559,12986944727088460570656),(1561,106390785351392678063595552),(1563,9298240006267967594703),(1564,1044962122311327951),(1567,8670987639222433071242),(1568,118211460325511),(1569,74962256293718162582790279),(1570,120410080870557),(1571,12987016787981905813536),(1572,129206576603275),(1574,76473708738656327737770163),(1575,129207382008015),(1577,7261360160768925175141195976376392),(1578,846779546027999346),(1579,279803768576604378913216659487),(1581,13960339531),(1582,36272091640008665385730100),(1583,121510599155912),(1584,127006881923177),(1586,7707625170669437038695704552898632),(1587,68312278770055771986509938),(1589,120960977641586),(1591,972895727683526770),(1593,1040449725651345608),(1594,13893156939),(1595,1058473471284396146),(1596,129207314825355),(1597,13892198471),(1599,120960977641619),(1601,1040455772629557383),(1602,1135011022429913265),(1603,38386042735230309766337391595998986354),(1606,9150666051479267909830),(1607,14020088509751536082989),(1608,114363102470279),(1610,986405979695497331),(1611,13577920662914648899632),(1612,9334894770645156020338),(1614,123155906789409),(1617,8375664079363223412871),(1618,14429708423),(1620,117658348609675),(1621,1116992769656299574),(1622,118211392823431),(1623,842273747042107549),(1624,129205167079563),(1626,53332220182560),(1628,14020088505352482938909),(1629,118211392749703),(1630,109412029908202684592807978),(1632,103916399558813),(1634,1824007878944710662),(1637,12550840490),(1639,9298140911124588765262),(1641,129205234262191),(1642,1058472920589369458),(1643,13872514559911175979096),(1644,1035927981598785670),(1646,109413152407687),(1648,132502896558225),(1650,15100797085),(1651,28110587807869520008265734),(1652,132505043869767),(1653,71032730812578761746538634),(1654,100061396852759),(1655,68312352552513623454531698),(1664,968388282987135111),(1666,1040451924875952278),(1667,287),(1668,1121523865061097589),(1669,8670811983990337093746),(1670,1135007169977245719),(1671,972895730300936330),(1672,8523382168583599734931),(1677,14429708435),(1681,14698537162),(1682,71032915262005098922950770),(1685,118208238706835),(1687,129207382008013),(1689,8523413693780991590574),(1692,7933036814229268979851),(1694,8523413684433464967302),(1695,118208238706823),(1696,102816284008587),(1698,1135039063399309484),(1701,12987016787981905887309),(1702,69823804979453883109982342),(1703,1666447868322136114),(1704,1085496716839960746),(1706,129204025663563),(1707,8855446083207043825808),(1708,1835041),(1709,11437499272096421175334),(1711,15033663521),(1713,13651396827605965365330),(1718,1657439569421631536),(1719,14698537099),(1721,13892198475),(1725,11409866798),(1726,11585118260682304167978),(1732,12322906976431257542726),(1733,13577312602188029493265),(1734,7018560508610361091499881717309471),(1736,12617969311018801094687),(1737,123155906691105),(1739,1085496717980573866),(1741,16979836961),(1743,113260301246479),(1744,23575750664013640577925126),(1745,164378196393990),(1746,17531121683048928624328710),(1747,86867525984283),(1748,623994323983093688972834766890),(1749,1974368),(1751,8523413693231168536710),(1752,12618581872588349956151),(1753,15032655903),(1759,139100771688618),(1762,1139539913509134509),(1763,1139539913509036205),(1766,1134992874514653275),(1767,74962256289213462838968352),(1768,2039932),(1769,1974392),(1771,98416962125958),(1775,4237642543515028428393852329292736487647207468),(1776,12765628834200420605963),(1779,968374537145409671),(1781,120960977658003),(1784,13355966599),(1785,70730646931628243549544618),(1786,8634112154473641828406),(1787,13651153631026661310514),(1788,729175),(1789,124258908258418),(1790,2072672),(1791,111230030490288337657126959),(1793,12618036865563303231567),(1794,134154512908402),(1795,481917599077490714),(1796,1843312),(1797,986399381686542483),(1798,8855419053355559501905),(1799,846853145309220564801958363154),(1801,127005405601927),(1802,96768768680071),(1803,123709286916241),(1804,96768768532615),(1808,1085496717980590253),(1809,129758144512139),(1811,13577348635934797389872),(1813,1540284404713799750),(1814,13355929156955920621615),(1815,9298140884736309698590),(1816,8634062628076712738963),(1818,1121523315976298665),(1821,7464550728467797728579036809797680),(1828,12282224787),(1829,453139555803097756709925568650),(1832,136354474958935),(1833,963883576465236046),(1834,12618117945200271351830),(1836,1044962121572728967),(1838,12322906976431257542670),(1842,7895918098815776399390),(1843,129204428857483),(1844,15637799081),(1845,1053962173465305226),(1848,1135030265493815389),(1849,8855364996965891448886),(1850,428),(1851,7600878300365559554063),(1852,139102919409821),(1853,14698561629),(1855,15772377295),(1856,132506587684998),(1857,9298194954321929101383),(1859,129207314800841),(1862,13356577678601401155626),(1863,103366643671187),(1867,9298276032309361516649),(1871,6936839127603273488371326264623110),(1873,12322780866295170981919),(1874,12282224778),(1875,100615985381510),(1877,828762948898177171),(1878,59487983428382150590640564383324520527),(1880,1058472370632253579),(1887,7464550728467797728603775821422622),(1889,968375087236694151),(1890,1630361895557537869),(1891,11437499272096421175318),(1892,139100771754162),(1896,9298167939323516395550),(1897,8265123242997524987979),(1899,927828387811295254),(1900,1612345298024603689),(1902,569514684466311517818929283094),(1904,1630414672786972714),(1906,91277847448039477437923375),(1907,11437373169657520111647),(1909,6899911046515666370695),(1912,886401642377635721902182293551),(1913,15772278874),(1914,102816485187731),(1918,16174530593),(1919,118761685672083),(1920,123151208546336),(1922,66526963695648),(1923,1824026575072108616),(1925,1135036313881764015),(1927,1837537373954220104),(1930,1085494518957334697),(1933,15089702393262884872232),(1935,9150666051479267565734),(1936,129205167079470),(1937,1842038771873669164),(1942,106390084321065885076029457),(1943,15053002578592818323462),(1944,299610809242095478857383075846),(1945,100617126535303),(1949,1751932692720738310),(1950,10551893424772149936159),(1952,111230030490288337657135151),(1954,123709756661965),(1956,1751930493697449994),(1957,309514329630138465305336471574),(1959,11437526291494759424041),(1961,13577366650333239771184),(1964,299598718729367594470465421318),(1965,117581244339748101895807014),(1970,1053962173465280683),(1976,824254950284402785),(1979,127006882013353),(1982,1135009922515615900),(1984,282277532887434866873424109578),(1985,11812519982),(1986,3288653839),(1987,113813010128967),(1990,14020088509750865256508),(1991,108202661326189092844003375),(1997,102816082665617),(2003,9335110971468507898056),(2005,113259361722383),(2007,9298140877039728304144),(2010,2072688),(2011,8043744286519219970071),(2013,7707625169460437423097580949741640),(2014,1040445877024604298),(2021,16644489273),(2022,9298212975316300472413),(2025,109412398870107956041179215),(2027,842273747645841542),(2029,98967926169768),(2030,108203104088588605979025455),(2031,111829881506892948152139803),(2036,74962256293718162583183510),(2038,9298240005716868702286),(2039,940910601039015841510602686524),(2041,69521167673662056447795350),(2044,129206509420683),(2046,1058470170803527819),(2048,1040450825364340943),(2049,14905478146905801613352),(2052,111225787635561995961163824),(2054,1080950779504500769),(2058,1080972771884539985),(2059,1053965472469172313),(2062,9298212923639857995875),(2070,8855364983771751915550),(2074,9298240006266692165771),(2075,10671595536),(2078,846779546565206150),(2083,15033679905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538730 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21140b28c0914bd 0x26cc6cf885b10f2 0x1b0c26487dd1082 0x40ae811d0af6) (w 0x1f9c1828dde832f 0x47c36d8a490fc6 0x367c1a289c701c6 0x21bc43d88810386)) (q (w 0x216c43f88790252 0x4fc28a86c30d7a 0x5dc0158871032e 0x574040857d023a) (w 0x2fd42e8411f8002 0x22041b081c30bc6 0x1e9442d887f10f2 0x21040718b8b0fc6))) (q (q (w 0x3c402984c910f6 0x5742bd80810002 0x70c06b8be882ef 0x4a40b4887b1102) (w 0x14c078885b10f2 0x47c0cd8d6f02ba 0x187206bc08102ee 0x216c12c80f18166)) (q (w 0x211a08fc0d7108e 0x8e4438417781e2 0x3ac65c874309e2 0x22042f1885b1032) (w 0x1e442b889f8832f 0x5dc2ff80e905ca 0x1af444088470166 0x21bc029887b023e)))) (q (q (q (w 0x5742be885b10f2 0x2ce2029c0d70002 0xe1c006876f0ad6 0x65c691851515fa) (w 0x210452486dd0fc6 0x16ec4e38e7501c6 0x1af444086c310f6 0x216c43c8847023e)) (q (w 0x57404080531ade 0x3cea029c0d70002 0x16fc36787550676 0x20040cf823700be) (w 0xfd470b862514ee 0x271c3ac86db0186 0x13942b5867080bf 0x36441988429191a))) (q (q (w 0x21ba0bbc4a70f12 0x17e43c8c6b00be 0x17c6b78bdd0019 0x1f8c4af81770ad2) (w 0x21040718a490ed6 0x16ec2f189c71cea 0x21fc43c888110f6 0x2bf436186bd10b6)) (q (w 0x211c08f813f0a2a 0x14c09e802b10e2 0x2040ae800101ae 0x10dc02b4001823a) (w 0x17e21481b080a7 0x17ca040c7b500ad 0x1c9c6238af5096e 0x1ff46d040d787fe))))) (q (q (q (q (w 0x1f241f98033070e 0x8a208fc3d7041a 0x3eea0bbc8411eca 0x20a42d384b7097a) (w 0x65e07187e309ee 0x18420cdcaeb1e1d 0x25420cfcec50bca 0x2c405741b189d6)) (q (w 0xb8c0f685ff02b6 0x3b642e687d5007e 0xfe14385f90f2a 0x32d430883c31e61) (w 0xfc41fa846b0c7e 0x23ec2c483310036 0x21dc43f887b0b42 0x17e43ca80e30f72))) (q (q (w 0x2542057c86f10ea 0x26743f740b19cfe 0xe940dc887312a2 0x216c2ec85db070e) (w 0x4ba0f8ce750eea 0xcc405889f11f0a 0x389c30883f507e2 0x21bc05781f10bc2)) (q (w 0x16842bc887501ae 0x1dec43b887f10f6 0x39d436e80e30f72 0x432385f90f2a) (w 0x2c644086bd0b8e 0x147c409805f0361 0x216c4a880eb1032 0x2e2c3d285f905b2)))) (q (q (q (w 0x2104040884680bf 0x367c5c68af5081a 0x38c3bd811d10de 0x368425e8b728363) (w 0x70c0e386c70706 0x1dec1ba87fd0f06 0x31d473a877501c6 0x67c42d81b107ae)) (q (w 0x1ee45c587a510f2 0x162400d833101c6 0x1e5443b85a11516 0x1274423401b8bf2) (w 0x2bd44208081096e 0x367c5c68727188e 0x20642d811d10de 0x23920d8cc7506e9))) (q (q (w 0x2046b781b10386 0x1dec42d801b10e6 0x1ee45c587a5033e 0x59447d833101c6) (w 0x21dc43d85a10b12 0x4bc2ff85f90f2a 0x2204545887900be 0x2c46fe8e750dba)) (q (w 0x443f88810c8e 0xb8404384e88037 0x193431c86310852 0xfda040c5f905b2) (w 0x1ce434e84f105c2 0x64c42340878c9a 0x10c436a8115001e 0x21c2f081f110de)))))) (q (q (q (q (q (w 0x15e407d80f70102 0x1dec00d887f10b6 0x17e416c80e30fc6 0x23c45fb40818002) (w 0x24473f85c910de 0x1dec32686390852 0x2c600880ad01c6 0xc1448984c10cf5)) (q (w 0x1a744af85070a06 0x1f5c326885b0e72 0x1b520d8c0e30fc6 0x1fbc218806504ba) (w 0x176c0f881b910de 0x4405881b10bc2 0x21cc04085ff025e 0x21dc42d8579032e))) (q (q (w 0x1dec43f801b0c9a 0x473a86dd01c6 0x2066d5860b0b8e 0x216c4a882cd010d) (w 0x17e416c80e30fc6 0x21c06f85fe810f 0x20443d865f135e 0x21fc00d864d10ee)) (q (w 0x20600080e30fae 0x3ec1708ce70d05 0x19ec2818912810f 0x17fc05685c90a4e) (w 0x15c2f4800f010e 0x1f5c3bd88770362 0x38c3f1864d191e 0x36ac214885b04a6)))) (q (q (q (w 0x1f5c0eb887914fe 0x18e443b85f90f2a 0x193404085951516 0x216c43f801b01c6) (w 0x178c01f40878002 0x21c43d8479135e 0x1e940408a8b10f2 0x216c0718b8b0fae)) (q (w 0x1934349800110ee 0x311a00dc87f0036 0x2061ff803f92c6 0xaf2043cc1b00ad) (w 0x4940a240b19ee2 0x34c02b41b181ca 0xaf4134802c838f 0x7c606981851bce))) (q (q (w 0x2c60588f710059 0x3dc40588269057d 0x77421489be8163 0x39d43ba81f114da) (w 0x1c5a0f8c5f90f2a 0x2a8c7f984a70582 0x17b400642298896 0x8b65f48d6f0896)) (q (w 0x311a11bc5431081 0x13c46274253840a 0x3c36a425d8e56 0x2102134c0570862) (w 0x1f940ee42879e66 0x1e5440683391082 0x7762ff80ad0bf2 0x13dc2d384a700cd))))) (q (q (q (q (w 0xee401e8098857b 0x266060854507ce 0x91473a877507b5 0x12f45ea42c990de) (w 0x169c35a818f0cae 0x13dc18e858f032e 0x3d2c6b98746859b 0xb3442d42e189ee)) (q (w 0x182c2e3895110e6 0x6c43f86471b56 0x19c3808382859b 0x21c425384bd0ae6) (w 0x35c3168715015e 0x21cc43b887f0036 0x1dec43d85c712a2 0x416680e30f72))) (q (q (w 0x12dc4e540af90ea 0x169c56f8c47097a 0x21d435a80af09ee 0x21ec2e3895110fe) (w 0x1dec42d8873048a 0xb3473a877501c6 0x7740f88870815f 0x21bc6cf884104ce)) (q (w 0x9144a88877023a 0x216c439831d015a 0x6c00080af0d7a 0xea4533800c83e3) (w 0x32ec35883ef0736 0x2bc0f880ad0fee 0x21cc42d801b063a 0x2bd40488952815f)))) (q (q (q (w 0x21bc4de82c900ca 0x21cc18e82450022 0x39d43ba80e30ef6 0x12dc5ea818e83e3) (w 0x1cc427b858f097a 0x21cc35a831d1102 0x10a46f08f4884cf 0x21c63386f5108e)) (q (w 0x21c425384bd096e 0x1aec43d862d0e2a 0x1ad40f882670d26 0x254443b887f0036) (w 0x21cc18e88790aee 0x2bc73a877510b6 0x2d421d40878002 0x24422f86d50ec2))) (q (q (w 0x21bc4de854100ca 0x914008887912a2 0x1dd442d8873063a 0x340400641f19cea) (w 0x211c1d988711316 0x2cc02880490afe 0x1dc40081530106 0x206471383f50456)) (q (w 0x220407a85e30c4a 0x1b0c43d85a10d7a 0x1b7c043887503e2 0x1ee43f186dd0eea) (w 0x9140718e750fba 0x25440578879063a 0x21fc42d801b10e6 0x211a024c00110ee))))))) (q (q (q (q (q (q (w 0x22042188269022a 0x3ec07b86bb00a3 0x20e071877b10b6 0x1aec08a84311101) (w 0x210403280b1108e 0x17fc406812f015a 0x39d43bd86dd0106 0x443f885b01c6)) (q (w 0x20e43788750036 0x2c72043c8ef04a5 0x21c43840af895e 0x20c43d8a65015e) (w 0x21fc42d801b10de 0x12473f88750092 0x21c41c381b08107 0x206428a823909d6))) (q (q (w 0x21e268885b01d6 0x2be2258a4f1509 0x2bc43881dd19d9 0x1af404385ff015a) (w 0x443b801b10de 0x12473f80830092 0x21c42578e028107 0x147c40982390852)) (q (w 0x3ec07b881900a2 0x1dec43b885b01d6 0x14673a876b01c6 0x129c35d871510f5) (w 0x3ed2043c6931546 0x1a4c04388710c5a 0x64c1678870810f 0x45436a88470176)))) (q (q (q (w 0x19404388810862 0x17fc09780ad00d6 0x21dc43f885b00a2 0x1dec2bb801b0092) (w 0x20c73a86dd01c6 0x8b451340518002 0x211c5f48168810f 0x12bc3db80c3015f)) (q (w 0x21bc6b7808710e2 0x6c024887f00a2 0x14604180010aee 0x3ac27485151031) (w 0x1b0c114887a8163 0x289c05885ff015a 0x6c643b885b0896 0x6c443880b50289))) (q (q (w 0x516268887710de 0x2c40d8c4290ed1 0x1d0c05740b190ea 0x35bc04388710162) (w 0x1dac0288875028a 0x20c2bb8e750dba 0x6c42d887f0092 0x3041a6401b8002)) (q (w 0x181c19c87a90cba 0x1dd43b5875b0dba 0x36cc00d40499cea 0x230c32e88ac80a3) (w 0x137c6aa86a08107 0x1d8c2598aca810f 0x394091806b00ca 0x2be015887109c2))))) (q (q (q (q (w 0x380c23484b317cd 0x13fc27d80af09a6 0x1dd436e876b0f52 0xac43883391cea) (w 0xe243c68b248163 0x1f5c0c784df0856 0x1e3c73a877501c6 0x380a0a2c73f0f9e)) (q (w 0x1ffc057878d09a6 0x1dac3ad878f028a 0x21c419c8e750eea 0x1ffc05741458056) (w 0x21c419c8541071a 0xcc41f840af8056 0xc941df85f283bb 0x2b2c00989f083e3))) (q (q (w 0x121c25984850266 0x30419b85448267 0x2bc3b1838f0246 0x1e5473a87750eb6) (w 0xac43884350bf2 0x2bc0a285728453 0x2be73a87750eb6 0x2fc41c781330451)) (q (w 0x38c3dc802b10e2 0x17e43ca85a10dba 0x39d43ba84df031e 0x104414b84e48267) (w 0x124c24a84a70852 0x129c4a441458a2a 0xfd41c3841109ca 0x514091854501ca)))) (q (q (q (w 0xac438813d0672 0x145473a876b0eb6 0x2bc05881328247 0x1e5443d88fb0b42) (w 0x254402485f90d86 0x21dc43f887110e6 0xac5c6886f00a2 0x21da057c0010036)) (q (w 0x443780af0246 0x14408e801b027e 0x2c62198768815f 0x1dac439887f10e2) (w 0x6c01581239cea 0x51649b801a8267 0x15a42b58acf1415 0x10a40ee84f111f6))) (q (q (w 0xfbc1c384e109be 0x4f40a286bd0836 0x1e5473a8775015e 0x21fc09986c30bf2) (w 0x6c439805112a2 0xb7c4fc41338002 0x193454588790b2a 0x21fc2bc8c3708f2)) (q (w 0x23f20a2c88110f6 0x51457e81691f96 0x35bc361887b0d7a 0x14405781330a2a) (w 0x21fc42d802b10e2 0x21dc08e801b027e 0x14635f801b8002 0x2fca057c06b03a5)))))) (q (q (q (q (q (w 0x32c3d7413385a2 0x1bdc5bf81308197 0x5163bd89cf0f0e 0x12020c7c18b1cb1) (w 0x20444f541d393fe 0x3a2114ce750eb6 0x6640ba4225844a 0x96476380f7055a)) (q (w 0x6661fa8cb482eb 0x11ec116ca1d1969 0x5b42638c72848b 0x594630897284cf) (w 0xa5e214834284d3 0xb266b78d110019 0x15ba166c4b51121 0x2d942df42cf8e76))) (q (q (w 0xcba16fc21b1b16 0xc962ba82951786 0x336219bc42909d9 0x10e21a1c3f319ba) (w 0xd1631a863108c2 0x13c431f840518c9 0x1f8c2e8838709d6 0x178c5c587a501c6)) (q (w 0x6fc29a8764869b 0x1b641a682e505c6 0x11f407b80fb0bf2 0x6fe06187b7095a) (w 0xb8e45282bd1189 0x1c21b0c0b30bfd 0x1b947878c471302 0x314a038c6cd0daa)))) (q (q (q (w 0x544f84389896e 0x1e5405f817313d6 0x7c431f438f8bf2 0x26dc32c41f1880a) (w 0x175c3828a6c8723 0x155c278892f1256 0x289c2258aa3094e 0xee625e85c48737)) (q (w 0x23c14181a7025d 0x381c40e85ff0dba 0x1b2c1a041a79cea 0xd0606180bf0172) (w 0x1a412d82511449 0x17e436c89eb055a 0xab413182aa8777 0x98e01a816f00d2))) (q (q (w 0xec0f586d306d5 0x2fc092831f1362 0x1ee40f8436b8172 0xf460b41f181c6) (w 0x4c2032c065025e 0x1bdc3978b1f04c6 0xef658a884084c7 0x4821e7c4f10c7d)) (q (w 0x39d44bb85570e56 0xf6e3db88708243 0x70c7728077063d 0x65e326819680ef) (w 0x2494182807503ed 0x2bf47de40759bbe 0x207a0fbc3f509e2 0x12a41ff8c470672))))) (q (q (q (q (w 0x227c39343e7895a 0xfee257872687ef 0x10366958c430019 0x107600583ab1929) (w 0x10ae8168ed10c7d 0x15bc3c88f230e91 0x18c4182842910e2 0x19341808a3502a2)) (q (w 0x1f7439782590afa 0x1faa0a8c5f905b2 0x2112180c46f0e26 0xbfc18180ef0096) (w 0x96452a8b5500f6 0x21c2025c7dd1366 0x1bd203dc25307ce 0xee438a84b703e2))) (q (q (w 0x1db4397856481df 0x3141d6846883e3 0x3e3c0e080bd0cda 0x1cbc2e3816f0672) (w 0x3162fc87950fba 0x112c27484f11045 0xc0e2de832e85ff 0xce43c785710f01)) (q (w 0x1cac2398f0707b2 0x25dc57a8817095e 0x20a442643ad9cea 0x10d62d3847287b3) (w 0x10e6253816d11d9 0x32e221dc74d04cd 0x21c2233c5e30a16 0x39a239caa1144e)))) (q (q (q (w 0x17e416c86350852 0x10e621c889e81cf 0x19346ad85810cf9 0x1e54479447b84b2) (w 0x12063ee85f90e5e 0x19921e3c4b5078d 0x5e442044858b42 0x76e0ed884082f3)) (q (w 0x21020c2c1851081 0x5ec42041898312 0x121e49c884082f7 0x79211fc23f1081) (w 0x76442041e5841a 0x61e0c3884083b3 0x21020bec17d1081 0x87c420423d847a))) (q (q (w 0x12564b08840843f 0x279a24eca4d1081 0x8344ad44ab841a 0x12e61068c068967) (w 0x30fa25ecca31081 0x34e442044c7841a 0x132e59f88408993 0x3532269c20d1a79)) (q (w 0x33ac42044dd841a 0x138e710884089c3 0x2102276c9411081 0x386442044f39bce) (w 0x13ee734884089eb 0x210227fce151081 0x399c42045059e2a 0x14467cd88408a1b)))))))) (q (q (q (q (q (q (q (w 0x210228cc20d15dd 0x834490451da06a 0x14b681e88408a4f 0x210229ac7c51081) (w 0x2304420453d8dc6 0x151662a88408a87 0x2102299c5331081 0x8344b3454b9c6a)) (q (w 0x153e56888408a9b 0x13a2b4ce131081 0xf44420404f841a 0x15ce1068bea87a3) (w 0x21022bfc20d0b21 0x334c42045818f4e 0xc2e18588408b07 0x2102157c2af1081))) (q (q (w 0x371c420404d809a 0x16c61068e308b23 0x21022dac9a51081 0x210c42045bf9a82) (w 0x172648188408b8b 0x34ca2ebc7cd1081 0x83464345d9841a 0x17c66f988408bd3)) (q (w 0x21022f9ce4b1081 0x342c420460199c2 0x193e34588408c57 0x210232bc8611081) (w 0x227442046619e16 0x19c65fc88408cdb 0x210233ccc991081 0x3c7c420467d9ee2)))) (q (q (q (w 0x1a164e088408cff 0x2102345c9b51081 0x8ec420469b9672 0x73e0e788408477) (w 0x21020fcc1f91081 0x42442042eb85d6 0xa4614888408213 0x21020d2c1a51081)) (q (w 0xacc420428d851a 0xdee1bd88408567 0x2102137c26f1081 0x83420b42d585aa) (w 0x123e2478840882f 0x157a2a9c5531081 0xb4420420d841a 0x95612a8840805b))) (q (q (w 0x21020c8c1911081 0xe6c42043b18762 0x47e08f88408737 0x21021a1c3431081) (w 0x524420455f8f6a 0x1abe01588708293 0x4e40568e510ec5 0x295209cc6af027a)) (q (w 0x4161828105049a 0x377a2eac4f10ba9 0x12c413a46b1820a 0xcc41344275894e) (w 0x1b2e12e887084d3 0x1872366c01b1055 0x96409d861d815a 0x1b3e36682a310b6))))) (q (q (q (q (w 0x129c6378c010019 0x4f4316871510e2 0x1b8e43b82eb026e 0x17e407787951eb5) (w 0x3be34985c70b42 0x5bc07786650d5d 0x21d443d85a10dc6 0x1a4c151887710fe)) (q (w 0x21ba077c6cd0d9e 0x21dc43a887b0c36 0x4e4437461b81de 0x1b34077861b10ee) (w 0x1cc2077c6bb10fe 0x114c39841398982 0x1f5c43a847b0982 0xb643ee872f01c6))) (q (q (w 0x3f2c42d88810bf2 0x97439844538546 0x1dec2298871095e 0x3bc43a887701c6) (w 0x21dc7e5847a88a7 0x1f7439780e30fae 0x3bc44085f905b2 0x4e230dc2a310b6)) (q (w 0xe6e1758a1b0736 0x21c45c684af0869 0xa8c30d839b086b 0x3bc44088750d9a) (w 0x3c6a1cdc45310de 0x442c5831f0b52 0x23c12786d5067a 0x1f7439782a70556)))) (q (q (q (w 0x7040b785f90f2a 0x1b412b86d4849f 0x6ec182831f05ce 0xe6c0e0824f1e46) (w 0x1f743bd86df0862 0x2204229886f01c6 0x3bc42d887710ea 0x3be58686cc80db)) (q (w 0x1af4036c87f00da 0x7060b28d7a8377 0x356c127c32d054d 0x1cbc07187d7135e) (w 0x5bc2c4856b0fba 0x95e2fc87950b42 0x31bc00643059f96 0x53c25a88711a7e))) (q (q (w 0x884043432d894e 0x1f8c439814b0a02 0x206473a877501c6 0x21c450d8aa2810f) (w 0xcb40868087096a 0x1f5c38b847b094e 0xb643ee872f01c6 0x3f2c440885b0bf2)) (q (w 0x1b34175806d10ee 0x21e0dd887b0546 0x21a0a5cb8d0eb9 0x21da043c06d0d86) (w 0x21c151885b060a 0x21ec361806c810f 0x1ae4036c87f010e 0x21dc062886e810f)))))) (q (q (q (q (q (w 0x23c6d140c590b6 0xdc00881ed0396 0x25146ad82a70556 0x342201bc16f1362) (w 0x10a42c586330b3e 0x2b425184a10662 0x1e543ee872f055a 0xc7477941bb8bf2)) (q (w 0xcd2110c82b0166 0x1944148503022a 0x21bc53280ff188e 0x21ec440882b0442) (w 0x21c2e3887710ea 0x1f7437b80e30ef6 0xc1642d8e750eb6 0xc7640c814d1001))) (q (q (w 0x4dc43987671e5a 0x30dc43a887b1102 0x1dec1828579010e 0x1f7436f80e30fc6) (w 0xcb642d8e750eea 0x21c465281130019 0x20a4253887307ce 0x22044378a650e4e)) (q (w 0x1dec43b887510f6 0xcd673a875b01c6 0xbac04385c7065a 0x216a196c2a3060a) (w 0x37c15642218442 0x21dc398816f1ab6 0x216c0438e7f04b2 0x21c21cdc7dd0e5e)))) (q (q (q (w 0x129c1f382c10376 0x5bc39388291ab6 0x21ec440886f14ca 0x38c3bd825910ee) (w 0x39d43ad87dd0e5e 0xcb443a885b0736 0x6ee043806d0b8e 0x1abc4398da70c41)) (q (w 0x10a4272432d9102 0x30c1c3846916f2 0x21d443d882b11ba 0x21bc19c8e750eb6) (w 0x216c357832d186e 0x6ec2bc8087111e 0x1b040dd813d026e 0x94c43841bb80da))) (q (q (w 0x1b43608304865b 0x171c0238334860b 0xa8c18282eb010e 0x3cb43b9831c85d7) (w 0xc764408873026e 0x21c42d887510f6 0x38c3bd83050376 0xcb443742eb85d6)) (q (w 0x21d40dd887b018a 0x39fc17580e30ef6 0xcc4306858a818b 0x101c20283f118ca) (w 0x5bc41484f707ea 0x21ec440873110e6 0x1e5407187e310ee 0x20a443943058bf2))))) (q (q (q (q (w 0xc14196c88114ca 0x19d41758875018a 0x1b040dd806d010e 0x4dc823808780da) (w 0x1b43608087027a 0x21cc4a882bc810f 0x6ee07e8394818b 0xbae2d684b10a6d)) (q (w 0x1b603686bf010d 0x21e5c283071001 0xe82183c0471055 0x3fe419ac82b1436) (w 0x12bc213439586a2 0xe6e43f887510e6 0x21c41eb806d0afa 0x1b40ae83951cfe))) (q (q (w 0x21ec1e0886e872b 0xe541e0c87f10ea 0x21ec1fd886e872b 0x21c41fdc87f10ea) (w 0x11ee2e1887088a7 0x1abc250c5c310fd 0x14c2251c85b04b2 0x139643a8adb0982)) (q (w 0xfec393825d0735 0x21ec43a887f095e 0x2ae40908a6484bb 0x14de40c88730f82) (w 0x21cc2b58bbf0819 0x220432681510c62 0x9642e383cd0d7a 0x216c2fc82d910fe)))) (q (q (q (w 0x1b40ae882b029e 0x21fc12c847b072a 0x2da4439415190b6 0x89c0858a3509e2) (w 0xe5412c86bd1102 0x216c2fc82d910fe 0x1cd2085c4a302a2 0x1f5c35d88810c9a)) (q (w 0x21fc085885b104a 0x42e08586c310ea 0x23a415589350c25 0x59411585e10b3e) (w 0x143471188f70c46 0x347e5849b092a 0x1f42aa80ad1216 0x20ac2ba83e50546))) (q (q (w 0x546036815d0216 0xa845b780a300a9 0x164433f817d02c6 0xe562ba86bb07ca) (w 0x1aec1ca815110fd 0x1b40ae882b0d7a 0x17a20a8c10b0546 0x15d400f807d0aaa)) (q (w 0x1c4c14b8be2872b 0x159c1c1876b0c96 0x21cc73a83b90aae 0x12bc2be83d71cfe) (w 0x21d435d887b07f6 0x20ac0a8839510e2 0xa8c036810b02ba 0x1af443f82a31f96))))))) (q (q (q (q (q (q (w 0xa840798dae82a3 0x342aa8163051a 0x15d4271866d0a0a 0x3449481a8851b) (w 0x150c14683e50d8a 0x2b43db428d8aea 0x21d425787310276 0x123214bc39510e2)) (q (w 0x114425c815f04f2 0xa541928a5b0b66 0x574415828d0aea 0x20ac14b828c84f3) (w 0xa8c036810b02ba 0x2f4a14bc87f02a2 0x131c1cf832f01e6 0x296c228808b177e))) (q (q (w 0xa5c0d4829504f2 0x20ac0a8828d072a 0xa8c036857502ba 0x1cbc127408b8216) (w 0x22a079c7dd0ace 0x1b40ae882b161a 0x21d2085c6b90117 0x10ec0364151865a)) (q (w 0x42c0a8415d8116 0x9e613a8730849f 0x21c2146c33108d1 0x57214ac1f91b62) (w 0xbac438415d9cfe 0x220443984f702ba 0x39fc08582a310ea 0x1d141b1879882bb)))) (q (q (q (w 0x19408a42978ea2 0x39d43ad87dd0dee 0x44c5ff800c8543 0x18d425682ce8227) (w 0x13a4089842910e2 0x2efc14b82a11056 0x1d6c16c84f10a0e 0x17e431f84a708c6)) (q (w 0x21bc53287271cea 0x171c43a888110f6 0x216c12c84d10afa 0x93c0ae810b00da) (w 0x356404586bf02ba 0x21ca085c08b0d82 0x44e43a888105c2 0x21cc159834910e1))) (q (q (w 0x22044378a651e96 0x9f4110885b10ea 0x42c04586b91056 0x88476b82a300da) (w 0x1b4085882b04fa 0x15d461b827882bb 0x1b404586b910ea 0x12c443842218216)) (q (w 0x21ec43781f90e4e 0x11446fd424f90ea 0x22c35c824e84f3 0x93e110815d00da) (w 0x1dec13eca651541 0x21c414bc87501c6 0x88412783950567 0xa8c036810b02ba))))) (q (q (q (q (w 0x411c036c08b0d82 0x1b04036813d026e 0x1b604586bf0116 0x96418380b304a9) (w 0x22e6b7806d10b6 0x311a085c6b90d99 0x21e42f182a10336 0x220443d886f1056)) (q (w 0x1ee43bd887710ea 0x216c085815d81c6 0x1dba045c06d0116 0x25441b0419b9ae6) (w 0x22e823882b0116 0x4ec05687291d8d 0x8863ee872f0546 0x232444580d71179))) (q (q (w 0x1ee43bd88b3118e 0x88404540d781c6 0x2b44d6422190b6 0x1b46b7813b11ca) (w 0x18d41c38336849f 0x21e4545876f188e 0x21d4440887b10de 0x17e416c80e30ef6)) (q (w 0x93c12acb8b0f4a 0x22c03687dd0e5e 0x93e110885b04b2 0x355c08c87530151) (w 0x1140208f831402 0x6440b280c90992 0x2b401282ad06ba 0xbf4086813b15b6)))) (q (q (q (w 0x17c40dc8f6505ce 0x1f7436f872f0546 0x216c12c808b00da 0x93c0a8824f0442) (w 0x1060458b0d0442 0x14fc45f408b8d7a 0x220454e8a7e8153 0x10403682a30116)) (q (w 0xb6c43c404190b6 0x220443d886f10e6 0x183c716408b90ee 0x21e45458b411dca) (w 0x216c151887710f6 0x17e43ca87dd1366 0x1040368b8b0f4a 0x26241cd88708083))) (q (q (w 0xf042be83d7060e 0x1042bd80010d7a 0x4c0ba40c980da 0x30c46c874301f6) (w 0x1ae40644013868e 0x3ee35c84a28193 0x441540c98192 0x4541b68f0e8003)) (q (w 0x2bb44cc8c4700ca 0x1dec43a826710de 0x1f7437b80e30f72 0x1b0443d8e750eb6) (w 0x6c00988711756 0x21ec43c882b0bc6 0x1042be857b1102 0x1f7439786f70192)))))) (q (q (q (q (q (w 0x9f2009c06d10b6 0x21d414a8871060e 0x324020811d03f2 0x39d43b580e30ef6) (w 0x1b0425041158026 0x32402081f910e2 0x45442d82590026 0x102064d0470027)) (q (w 0x2c3406486c10002 0x374400d40018026 0x21ec43c882b0b76 0x4e036800110b6) (w 0xefc08384570735 0x21c465a8531084e 0xf5c4c482990242 0xee4071877b0afa))) (q (q (w 0x32643d887510fe 0x21bc02584e51031 0x15ec43f8f4f0192 0x1cbc071877b0082) (w 0x29545aa80130fba 0x216c12c806d10f2 0x9d42ab40418002 0x1a4c35c80408097)) (q (w 0x10247a040418d7a 0x2b6c064c87b1002 0x38c3dc8875022b 0x1f7436f8bc50026) (w 0x21e4020888104b2 0x466000806d10b6 0x135c21484e710e5 0xe1c5d18a3509e2)))) (q (q (q (w 0x174408c8a8702eb 0x22040e18b550bc6 0x38c3f1887b10f2 0x2e2c3d285f905b2) (w 0x216c12c806d0002 0x452020c0fb0082 0x21fc38c80e30f72 0x178c5e285d102ea)) (q (w 0x220412c81c316aa 0x216c43d88790026 0x1f7436f80e30fc6 0x2e2c3d285f905b2) (w 0x6020806d0002 0x1c6c2ab84650cb5 0xd441e2818c8027 0x3ee800816c8083))) (q (q (w 0x21d443f84c10e29 0x21ec000869310ee 0x46609b882a822b 0x14c208ac0ef0229) (w 0xcd40b685370062 0x1dec43a83070532 0x45442d83c101c6 0x1eea018c01b10fe)) (q (w 0xfec1fa83f10662 0x1dac0188871102e 0x1b3443a887f1cea 0x2e7c6b78a1a8063) (w 0x4272853705fe 0x25dc366811510b6 0x45643f88751cea 0x11d4306845f0fa1))))) (q (q (q (q (w 0xfc41c383310ba2 0x1cac1fa840507de 0x21c4257881707f6 0x21fc0e183b9022a) (w 0x216c000887910ea 0x39d44bb876b0d26 0x2e2c3d280e30fae 0x356443d806d0062)) (q (w 0x45636280318d72 0x44a062ca270189 0x21c40618743037e 0xa8c08e815d018a) (w 0x21e443d800110b6 0x21dc2bb88751102 0x1b401887dd0dee 0x21cc0a68c32818b))) (q (q (w 0x4764158307026e 0x4740a88a6508e5 0x1f8c2338819018a 0xa8c2bb80e30ef6) (w 0x21e443d885b0002 0x21d4018888100da 0x216c0598112818b 0xb9408741138062)) (q (w 0xd4256834d00e2 0x1d0c46c824501ee 0x44c22d88710186 0x45433a885b0002) (w 0x21d4440887910f6 0x1bdc071877b018a 0x1b401887dd0e5e 0x140c1b6874481ef)))) (q (q (q (w 0x311c5c780ff0542 0x216c07b886f0e4e 0x21d4440887910f6 0xc407187b90ef6) (w 0xc1c53240f780da 0x21c42588aa10e62 0x1dec07b882b03f2 0x31443a803101c6)) (q (w 0x4f408c8db3018b 0x1f3c00940c5818a 0x8bc0ad86fd1e0e 0x1fcc5758d7d0466) (w 0x1f744fc87b90dbe 0x19d4000887701c6 0x22042f18875022a 0x3140e1887b0062))) (q (q (w 0x3de036887910b6 0x3c1c439835f1889 0xe1c3e7801309ee 0x17443c7873f1032) (w 0x1e942b884671afa 0x2e2c4fc87e30dbe 0x70c2f180e30fba 0x216c00080f70afa)) (q (w 0x21e443d81150cea 0x21d4018888100da 0xcfc3dd4013818a 0xe4119822f1446) (w 0x5bc18f87f3017a 0x1dac3ee872f0d5e 0x118462e40bd9cea 0x1a7c783871b1a96))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c25880dd0f76 0x35f42e880bd0ae2 0x1ee436f876b0f4a 0x39d45c589f90ef6) (w 0x4c35780e30fba 0x21d42f180c50386 0x443d88791102 0x19d4036803110b6)) (q (w 0xc635e8013822a 0x3d405ecce51031 0x12d44388a2710e6 0x15dc43b8fcb0e2e) (w 0x21ec009885b0002 0x20ac43f888110f2 0x1b7c07187e30036 0xa8c73a87750fba))) (q (q (w 0x9a43ae40c580da 0x3f2c04e84b501bb 0x3de0fc887101eb 0x39d4397876b018a) (w 0x6c43f882b0fba 0x4c36080310546 0x44e3608012821f 0x20047a08e2700e9)) (q (w 0x1d62f181c30c8a 0x22047e582570d61 0x1f8c3dc800110fe 0x21e443d8b8b0f4a) (w 0xa8c036803101c6 0x6089810f10b6 0x1f743b5872f01e9 0xa8c062887f1cea)))) (q (q (q (w 0x1b0401880010d5e 0x2bf400640018026 0x3ca009ca071ade 0xc62bb887702de) (w 0x1652062c6bb0001 0x964079c87f13de 0x1afc03680c510b6 0x144415410f8002)) (q (w 0x21ba089c00100a3 0x4e40238a27086a 0x44c08785770546 0x374c062888100da) (w 0x4361800110ea 0x289c2b28870808f 0x1cbc08785770546 0x11c03688770fba))) (q (q (w 0x40dc40c410f90fe 0x21cc414831b00ee 0x1f7436f89b3021e 0x21e4089804710b6) (w 0x314440887700da 0x1b0c00086bf10ea 0x435f80ef0002 0x20ac07b887e808f)) (q (w 0x1f74397801b008e 0xa8c0628e750ed6 0x19ec1b48b9a80ef 0x10c44378299196a) (w 0x3d3c64786d70f42 0x430582590c9a 0x1f5c3bd80470afa 0x35f439780e30fc6))))) (q (q (q (q (w 0x216c3ee86df0386 0x4a07bc0c51102 0x1cc465a84f107ea 0x11c06282990242) (w 0x2e7c0b389aa8027 0x41443886d71e46 0x1cbc3f184d1075a 0x70c6be8b8b0f4a)) (q (w 0x1dec21887dd0dbe 0x2542a0410581c6 0x12dc25785fd172a 0x414439873109ee) (w 0x4c43780ff15ea 0x1dd4071877b01ee 0x314440885b1cea 0x443c887f1b56))) (q (q (w 0x21fa009c07700da 0x1cbc02382a301ea 0x1abc73a876b0fba 0x37404e40138026) (w 0x1dac3ee872f0596 0x12c439840479cea 0x435f801280db 0x175c20583ec8003)) (q (w 0x4e00086cd108e 0x5da03bc001108d 0xcc447283f3074e 0x239c52c858702ca) (w 0x22c445c89f51166 0x1dc11b8085116a 0x4e00985f90f2a 0x1b1443886930c59)))) (q (q (q (w 0x20d441d883300a6 0x6c00088271072 0x17cc6bd40138026 0x1c0048185050e) (w 0x4c42385d707da 0x8dc1f640138002 0x1da009c01300ee 0x4e00980538252)) (q (w 0x254415e858f10e1 0x27642d888110e6 0x1ae42bc8c371056 0x3a92062c8750026) (w 0x1dc06ec6b90a3a 0x4a062c013018a 0x2b1c19340f58d72 0x17e416c8e750eea))) (q (q (w 0x3de2198b8b0f4a 0xe641f7819910e9 0x344e184a71822 0x1dc009848b1ade) (w 0x27604e8874820b 0x1dba082c0f5020a 0x43e43c88811516 0x2e2c3d2811390f6)) (q (w 0x3d4245893d070e 0x20ac08280c500ee 0x4166b78ea681eb 0x256449e83870225) (w 0x31435c8b8b0f4a 0x1dc009848b01ea 0x3d604e882a818b 0x34346893d074a)))))) (q (q (q (q (q (w 0x122c06286b90a3a 0x3208ac0770026 0x171208ccd6f17d2 0x46407a411d839e) (w 0x1ae424581150aee 0x3d600980c500ee 0x564331852b1855 0x35ec00e82b51c0a)) (q (w 0xe7409d8c8501c2 0x4dc08e80450086 0x256449e8ab50016 0x41406e85771666) (w 0x3d403b848b0d72 0x35640298013018a 0x1b34021c6c10027 0x3762eb813a818b))) (q (q (w 0x4a070c077018a 0x43423c40f58d7a 0x314672804301ea 0x2202021c0e10026) (w 0x3d643d88790eca 0x7415a8e050c96 0x2ad4022813b1af6 0x4140868959127a)) (q (w 0x10c35e80c519ca 0x3840098077046e 0x10e028801380a6 0x27d445180f71165) (w 0x24f41c3819310c6 0x10a029c23710e2 0x14a062c07701ba 0x8dc361810512b2)))) (q (q (q (w 0x10c03b8013018a 0x472029c0130d7e 0x4c29a816306e2 0x2ad44c5800c8027) (w 0x4c4ac8cee818b 0x15dc08280c50016 0x14c02180dd046e 0x4e03b812900ee)) (q (w 0x10e4ac8eb11d4d 0x1c004868f02d1 0x1b3403b8e7f0086 0x21cc3b980bc8087) (w 0x21d435e88811cfe 0x1dc366808510b6 0x32ec1c940438086 0x1dc3668043019a))) (q (q (w 0x14e1fa86428087 0x3a7c2f2838b0ba1 0xcc6b784b510e6 0x31c06c800d067e) (w 0x2564438813b015a 0x21dc43c887b0d9a 0x1dac021890910fe 0x4c5c587a51cea)) (q (w 0x1dc3668a9300ee 0x1da021c0771d02 0x10c004800708fe 0x1b345538ea68087) (w 0x1dc062cd6f0086 0x21c41fa8b80819b 0xf5c4398427196a 0x33402182990afa))))) (q (q (q (q (w 0x32d2066c87510fe 0x3346b7812103ee 0x21d443f80430532 0x14c456d8536819b) (w 0x1b3442d8e7512ee 0x3760218299019a 0xa6406e86bb0e61 0x21d443f80cd0086)) (q (w 0x10cc38e80bc819b 0x2f636688731102 0xac41f0887110b6 0x37602180cd0d7a) (w 0x10c06e8e7f0351 0x1af405e40dd819a 0x15ec0118871018a 0x374066885b0086))) (q (q (w 0x8e06686c300ee 0x1d42f18ee11775 0x21ec43c89091102 0x26cc3d2885b0026) (w 0x2e2c2fd87b90fc6 0x1af406e80e30fba 0x33436180cd0046 0x1ae4011c0ef10fe)) (q (w 0x20ac35c809c8087 0x295a03ace7f0046 0x122c6b7800d08a2 0x313c7438516817b) (w 0x21d41218872818b 0x33603b885b1056 0x411c01186c100e9 0x135203ac0230d82)))) (q (q (q (w 0xbb42ff824d015a 0x2e2c440897f00be 0x21e44848a8b0d32 0x1d442d88771056) (w 0x1dc245887b0026 0x15dc245811881bb 0x21e44a881a681c3 0x3be009800110b6)) (q (w 0x37403a807701c2 0x10a471540dd9056 0x2ff41f984e70662 0x119c2e88819070e) (w 0x21c435c88810bc6 0x15ec0668c1306b2 0x21ec42d80dd00ee 0x1e9443a890910f2))) (q (q (w 0x39d43b58b8b1376 0x336011801300ea 0x15ac40989f91101 0x20640068be908a2) (w 0x69c07780eb1ade 0x1dc2458001019a 0x242443c887b10b6 0x16a03ac01300ea)) (q (w 0x20aa066c523024a 0x411c01186c100ea 0x8c35f80230d82 0x35bc25883fc80eb) (w 0x21c405680c7001a 0x1d443a89590276 0x1dc73a876b0916 0x38656d881881bb))))))) (q (q (q (q (q (q (w 0x21d435c80bd0639 0x442d887b108e 0x39d44bb80dd00ea 0x38406440bd8046) (w 0x21ec43c888108ce 0x1f8c03a801310b6 0x10c07188750f72 0x129c3984013817a)) (q (w 0x4a021c16d0592 0x8c36080230d7e 0x1fe360807e8027 0x4e01180750026) (w 0x21c44e1855f0019 0x1d6c3b58521094e 0x39d4268877b196a 0x21dc04e853d104a))) (q (q (w 0x21bc43a8a650af2 0x216c0fa887b1056 0x1dc08585c70026 0x1d643bd807a8047) (w 0x171c4e380e30e4e 0x21bc43d885b09a2 0x7d443b88750026 0x21d4196802300ee)) (q (w 0x1a5a011c10b0026 0xca411480ad094e 0x21bc4158ed70e4e 0x299403ac0131b3e) (w 0x4c011887b10ea 0x4bc0088bc88047 0x3c3a008c05f0bfe 0x22042f18aeb044a)))) (q (q (q (w 0x1e945e680650022 0x2e2c31f86dd0eb6 0x209473a8cb50f72 0x21ec09488771516) (w 0x4c532887910de 0x21d453280751056 0x8c42d807710f6 0xd3c07440118026)) (q (w 0xdb41298f0f10e2 0x274312875b12ee 0x216c73a87270c7e 0x299443c886f10f6) (w 0x4c011888110ea 0x20ac00d86b90022 0x6e1ec88588023 0x442389590021))) (q (q (w 0x21c42588b1c8023 0x4c42d8a650022 0x8e0688b9e8023 0x162a008c01110e9) (w 0x1ee43cb86171f0a 0x17ec2d084030f96 0x21fc4008b8d104a 0x4c42d886f10ee)) (q (w 0x1b344ac805f90e2 0x1b340088a2100ee 0x221416686c880eb 0x20c3918b2080f7) (w 0x1ee30c807b0672 0x44360807510f5 0x20e360801080eb 0x2760008023108d))))) (q (q (q (q (w 0x2f603b812900e9 0x3764008fab05bd 0x1b340088a210c8a 0x39d43ad886f00ea) (w 0x2f42fd89910db6 0x46041887b0026 0x2e241f64075a08e 0x4442386cd027a)) (q (w 0x288436640838002 0xac02f40838106 0x1b3202fc0110106 0x1b3451080110356) (w 0x4c06e886e8107 0x17ec36d89910eb2 0x211c02f81290c8a 0x643d80830002))) (q (q (w 0x1fc00086c100e9 0x1802000c0110002 0x1b0c00040118cfa 0x1d635d800080bf) (w 0x7fa028c0510001 0x2d6c43a407f81fe 0x2f620088168107 0x376464888b1016)) (q (w 0x38643f8a9300ad 0x3a643a8b85044d 0x402886bb15b6 0x20042008f0481d7) (w 0x3ac009886f10fe 0x1aec07440eb90ea 0x395443940e98002 0x436180ea81df)))) (q (q (q (w 0x2b6c02f882081d7 0x3a407580f780a2 0xf24400405f80be 0x4e009886f10ea) (w 0x3a627784b31929 0x17e00086bf00bd 0x38c3bd8adb0025 0x1dc02f802310e2)) (q (w 0x274028401380a2 0x1e4440402380be 0x2064028c87f10ea 0x8c03bc87100bf) (w 0x4c03a80e30ef6 0x8e44f87b68027 0x1aec43f813910e9 0x436180130002))) (q (q (w 0x4c6af80f70027 0x435f80010d86 0x21fa009c2dd0003 0xd0a03ac87b1c4e) (w 0x7ec00081db074a 0xf5c1d284970af2 0x107c00040798002 0x11ac1c48cb4813b)) (q (w 0xcc40cf83eb07ea 0x23ec1dc85a1070e 0x21d443b8a8b06ea 0x1ee443c887f10f6) (w 0x17ec524879701c6 0x180c35940eb87ae 0x147c409898f0cde 0x3de000831112ea)))))) (q (q (q (q (q (w 0x13c4351872b1191 0x382c05184e9070e 0x27407541058002 0xc84284410b8372) (w 0x23ec57a8c4707be 0x2a2c1ba886f1032 0x211c43d882b10ea 0x1bdc071877b10fe)) (q (w 0x4362fd87970fba 0xdd408683871cf1 0x313208ac69301ae 0x25d428f8813177a) (w 0x46600083111cf2 0x6e404e810b0229 0x327407b81188217 0x296207bc09d0216))) (q (q (w 0x21e443d88770382 0x42e2fd879710fe 0x14240f987110391 0x16846238c970c22) (w 0x43440c80650772 0x21d443b886f14ca 0x1dec43f887b1056 0x1f7437b80e30f72)) (q (w 0x4c64e85fb0eb2 0x3dc085410d81ae 0x1a6446a40f7813a 0x1f5208ac8cf1186) (w 0x1b1208cc8b112f2 0xe1c69140f781ee 0x1e02090c6a3023b 0x311c2b684f117ea)))) (q (q (q (w 0x38c3bd8893118a 0x132c4b88a0c829b 0x5660008ccb05f6 0x174207bc6b901ed) (w 0x48446285e3023a 0x2312090c5fb1492 0x6e4090415d8ada 0x3dc04e887910f6)) (q (w 0x46608c88b282d3 0x20bac6991101 0x9ac000417784ca 0x6461368000831b) (w 0x20ccc3090001 0x77c000419f83aa 0x6ae0ed8000834f 0x20dfc93f0001))) (q (q (w 0xbdc00041c185e6 0x73e17a80008387 0x20eac3110001 0x4c0e541db85f6) (w 0x77e009825e8397 0x4020e4c0130391 0x9cc00041018026 0x7360e6800083e7)) (q (w 0x20ecc1d90001 0x9c400041f584ee 0x7e6177800083ef 0x20ffc30f0001) (w 0x278c0004221861a 0x89e5028000844b 0x211bc4ab0001 0x1eb40004243897a))))) (q (q (q (q (w 0x93e5938000848b 0x2129cb2f0001 0x4c6d242578996 0x97e60f800084b3) (w 0x2132c4e10001 0xe14000426789da 0x9ae50f800084d3 0x2136c9230001)) (q (w 0x2ba40004271907e 0x9de0098c1884e7 0x213ec94b0001 0x382c000429596ce) (w 0xa8677580008533 0x215acec90001 0x2e9c00042c99676 0xb365d680008597))) (q (q (w 0x2167cef50001 0x4c37442dd975e 0xb865fd800085bf 0x2172c0131f01) (w 0x330400042e78a22 0xbb628c800085d7 0x2177cb3d0001 0x1c0c00042f38a4e)) (q (w 0xbde296800085eb 0x217dc5450001 0x14cc00042ff985a 0xc267be8000860f) (w 0x2186c54d0001 0x3ff4000430f8ae6 0xc6e61080008623 0x218eca150001)))) (q (q (q (w 0x160c00043218b02 0xcd66588000864b 0x219bcf210001 0xabc000430b8616) (w 0xcfe6578000855f 0x2026c04d0001 0x2aa400043478b62 0xd365f280008693)) (q (w 0x20fdc1fb0001 0x25d4000434f8b7e 0xd766e2800086b3 0x21b0c8d30001) (w 0x1724000402f805e 0xdb631d800086d3 0x21bace8f0001 0x2f7c0004215842a))) (q (q (w 0xe2600986d0870b 0x21cacad90001 0x1924000439d9b7e 0xe9e3be8000873f) (w 0x21d6c62b0001 0x195c00043bf8c9e 0xf361ea80008793 0x2002c0130009)) (q (w 0x5fc00043d58cc2 0xf662f7800082ff 0x2111c2230001 0x19cc00041b38366) (w 0xfae665800087c3 0x21f6c6710001 0x2d8c00043f38cf2 0x100e34280008803)))))))) (q (q (q (q (q (q (w 0x2149c2930001 0x2ac000423b8476 0x42608480008157 0x2148c2910001) (w 0x92c00040218042 0xdee1bd80008497 0x2205cfd70001 0xb54000415782ae)) (q (w 0x1036209800085ab 0x2209c01308b1 0x1294000441f8932 0x7be00981ee8003) (w 0x98a1b5c01306d5 0x27443c40138026 0xe1c27884ea84c7 0x178c4cf85d1188e))) (q (q (w 0x2924071877b029a 0x3dc08c887b0bf6 0x5a40dc809d04c6 0xe1c73c888081ef) (w 0x327444786a30d32 0x6e407b887b10f2 0x12740b140f7813a 0x7ac5328614829b)) (q (w 0x5a607187b90bce 0x23c0488df50c69 0x5a412c408f8172 0xfac134814c8123) (w 0x8e207bc0f702d3 0x21fa12cc9dd0d4a 0x21c41c880c308fa 0x21ec2bb869304b2)))) (q (q (q (w 0x27407b882b10ea 0x100c0df827884b3 0x96612c86c484c7 0x405400e8e7b0c7d) (w 0xe64197834b0052 0x25e42e840299a46 0x348c01483871166 0x108c0dc85fb1492)) (q (w 0x5ec0d6823d0d72 0x58c16e800d09fe 0x2742bb825904a6 0xa60ec81cd01ee) (w 0x222a0d6c23d09fd 0x222213cc8bd07ce 0x6cc2e8858507be 0x5420982790bc6))) (q (q (w 0x10a423486051d06 0x30c46c8421141a 0x38c3f1877b09a2 0x29243ac87dd0dee) (w 0x21d4423882b0bf6 0x7644b688710372 0x27401482590d72 0xa6823816901ee)) (q (w 0x6e41eb80eb03f5 0x15b4476855c81ef 0x13cc214824d0c6a 0x240ec853b141a) (w 0x9662fc82d9010a 0x10a406b8d631191 0x14ec506825909e6 0xb64042800903b2))))) (q (q (q (q (w 0x25b41fb42598bf2 0x76443d825903f6 0xf4412680e684b3 0x1f0c5948165112e) (w 0x22c40ec81b913ea 0x9e62fd87971166 0x25b42148769112d 0x39d43b58279044a)) (q (w 0x20cc45c888711ce 0x2742bb80f704b2 0x3de0ec802910f6 0x8966b7848b0799) (w 0x21d404281851af5 0xd8207bc02901ee 0x201a0bcc2d302f2 0xf2c2ab840906fa))) (q (q (w 0x13bc73887bf10e2 0x2cb408c8155043e 0xad416781331d56 0x102c5f4816305a2) (w 0x7340ec81570806 0x27443d85770372 0x4ce01480f702f2 0xe7412a415583b6)) (q (w 0x5e4136824d044a 0x3dc0aa8133013a 0x61405341558052 0xd3c18b800d0402) (w 0x93c5f4827d1666 0x4cc19f815503e6 0x2742bb80f702f2 0x123a014d0470052)))) (q (q (q (w 0x2a5c5fe84150b7a 0xc0a07bc44d1bd6 0x13a44c6848f088e 0x1cac40b84f107ea) (w 0x58c07b887110fe 0x100c0d5823b0332 0x21fa07bc0e30ef6 0x113473885570982)) (q (w 0x38c3bd80f700ee 0xa40e784030d76 0x13a41fa83ce80ef 0x3de1a9843f07e2) (w 0x142099c23f09fd 0x21c4028c0e30ef6 0x4cc0b181991032 0xe6419786bb01ee))) (q (q (w 0x8ec03b8a511a46 0x224203bc1cf0052 0x12bc41d88c3179e 0x3de4388bb7136e) (w 0x340cc813302c5 0x7640d58a0d089a 0x21a0aac23b039e 0x2e1434140878236)) (q (w 0x261431742019102 0x21fa112cdf510b2 0x1aec0aa82fd0402 0x10a473a876b01ee) (w 0x73c43a8077141a 0x1de0d581d90052 0x28f45288abf065d 0x55448280f682ab)))))) (q (q (q (q (w 0x11442228875001a 0x7640148dfb0852 0x6ac2bb80770bea 0x12bc08288c280ef) (w 0x13c407185570ef6 0x3de43880a309d2 0x1aec082c24d01e5 0x55601480770356)) (q (w 0x80645989f501cd 0x2312127c36f1185 0x956127864d203a 0x5540df8133060d) (w 0xa40ec807703f2 0x21e043887480ef 0x1dc11d83eb0299 0xa203bd0470052))) (q (q (w 0xdea03bc0770d7e 0xcdc18e83690af2 0xdb417741338356 0x122c25d414d8636) (w 0x1dc01486bf02ab 0x2bfc14384028477 0x14ec0048e8084b3 0x96609981d904b2)) (q (w 0x9344fa8df71175 0x21fc0ed80a70cfa 0x17e416c86bb04b2 0x2d72053c1330d7e) (w 0x1afc35d81f30592 0x1aec0cc808684b3 0x9b40ed81cf1fb6 0x9640538371047e)))) (q (q (w 0x8ec82381330aee 0x132014c0770052 0x1362bc83250d56 0x1de02681b901d5) (w 0x21e7c180270f91 0x32740ea8b9d0525 0x95c7358077027a 0x1340858029009a)) (w 0x1a4c43e80d6809b 0x3bc5fb1492 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1135039063265132683),(2,1992482575180009390086),(8,8892154881982526660654),(9,1072090532207275337998464704534),(13,76170370235846239235522592),(14,14161666199),(15,1058472920454586482),(16,8523359626942741372974),(17,614085967412084763520942735382),(20,1035951074295660590),(21,1761313),(22,101716906524718),(23,136901480046743),(24,579425456084811334407837638703),(27,51513710409124042249651836107134205999),(31,3925385819705789048481302547171431579302223899),(32,136904701567183),(33,623991603198946682674336243744),(35,1040398040282357815),(36,36574249258400280969076767),(37,1040445319886372896),(38,42041865998560410451532100539717148718),(39,8633846428353745231919),(40,9298276029008342941725),(41,113804889907271),(42,963870386486919302),(43,1035928528602734689),(44,69520835506133846121111594),(45,2332729673507765141262236626706454),(47,106394770402116380348047392),(48,76171477202666979987226711),(50,827030388608137522873677111307),(51,65289926773522866186215450),(54,1135026959375065120),(56,479138344104267963209567688571807458213894),(58,13577920662906461806640),(59,344406966260216787753281331539986826477600),(60,1058472370967797806),(61,6937198172229635205747202488721430),(62,1058472920454709362),(63,15054128499941815476256),(64,479173073694554327207190252339709734019099),(65,871585959134137421904051568672),(66,9150666050926625734753),(67,70730204160213833235882030),(69,896344759624742164816830513267),(71,916146359717950851494646571027),(72,39881018329732619654267717923020816390),(76,3724368744993824620565539639617852106329964558),(78,1925166),(80,20106541055307373028807192243696033818),(84,8855491124144945102947),(85,118208171499634),(87,10551893424771143294983),(88,12618117945200271351839),(94,4464548962835624099857),(98,139103993290959),(100,111230030490288337657274415),(101,8486470661088258187378),(102,19109721485375612037220242445979213834),(103,8634062628074028089458),(107,5030631863655118206320157563633696),(108,136345280888854),(110,614088989246703207151989088288),(112,1117019163707301985),(113,413),(114,463918595677175822),(115,8080191877072380379178),(116,69521315265626845542768687),(117,5030631863655118206320706714943520),(119,12618554797664271786006),(120,1116992766837407775),(121,9298276034515498328114),(122,1135039063197122620),(123,2765610947132982524366924778509366382586839072),(125,127008023150799),(127,12987070831176561827872),(128,10404368996933625331722),(130,9298276034515498852467),(132,14429708334),(134,22655951786595334193581154852474139477247481200672),(135,109417084888105854285258826),(137,109417084915129658790273098),(138,623996742056120814831286444074),(140,623994323983120713863026966570),(141,132503030603822),(142,14698537035),(143,318540521099832580475467690464295337975814),(144,623991301115065712363856289834),(145,1117012568717549599),(147,517964540790104090),(148,15503646766),(149,851248505401106459),(150,465561775549424746444293421530953195708434),(151,1288047087694594062),(152,1288047087694561294),(156,1135026960985759776),(159,10604478497),(160,10604380193),(161,436899197472858143),(162,874050957662197947152369704974),(163,826971452515142071626267508750),(164,5111763977948954719372634825564206),(165,103371644043208278906953783),(166,118209782317203),(168,9298240000220116664352),(170,1117019166459158711),(171,136901479989383),(172,70730241049201681709817902),(173,222104838832168),(174,9298194909241348546659),(180,1392686),(181,13208413748962376736809),(182,127008090284239),(186,9297676989236350083114),(187,12282405043),(188,136901479964718),(189,92919940833326),(190,127004935774254),(191,136904835522726),(194,100616522227758),(195,127005875298350),(196,127004801294382),(198,12148170899),(199,1044962121572868231),(200,12148170866),(201,1117019163707097185),(203,309521584070644009649404862496),(204,12685058205),(205,109415424190182539075010641),(206,1360118426701742121),(207,15772000427),(209,72544072541012140537995378),(210,1085494517681938478),(211,15771984011),(212,1058472921126355058),(213,15771983918),(214,92918464438318),(215,9298140883638408863804),(216,1540347079158325279),(217,114861309292456182767509602),(218,62480003920862672815812206777862651959),(219,9150643529629887086707),(221,2150160748464657939917601346150427),(223,98415552807026),(224,12617924778),(225,1540266),(227,8486470648441726771297),(228,1342097980676988938),(229,1342130966025822218),(230,11611234350),(231,1540274),(232,9150580471538992431218),(233,8275507875632336085717309616029727),(234,16980091037),(235,113652235457531251960594505),(236,11476754478),(237,1458346),(238,13960339527),(239,1378131176279400466),(240,10551947481160811274251),(241,307043890308155370335036063782),(242,1053936882281431087),(243,311),(244,9298240006267967193133),(247,7342497225312352008637223834566662),(248,12655011426750351990831),(249,12282388594),(250,12013690994),(251,12282388627),(252,12685041835),(253,12281856078),(255,16980091053),(256,579425459885313506398970462250),(257,9298276025714439249980),(258,120410952581213),(259,72543814282106348826730577),(261,8892389116448727556303),(262,1080943080708104206),(266,12282151026),(267,1360113478899417126),(268,1360113478899417102),(269,1360113478899384334),(270,1360112928808026126),(271,97318256042030),(272,12684992669),(273,1085468127121170478),(274,7505115550092952816780514607906870),(275,100616455241842),(276,34155733464320174276730894),(278,932353981027123232),(280,4543799557756877097648252462030870),(282,1121523315909517519),(283,128657021624367),(284,120960977657970),(286,97318121644078),(287,132503030800430),(288,8523219964218478682138),(289,1022413883913068590),(290,11409711218),(291,977399330868158599),(292,123709286916303),(293,129208119345198),(295,9150639029324633497699),(297,136904365744242),(298,76171477274750962438660195),(299,100064887201838),(302,7140022271289093693307721685327904),(303,100616455241875),(304,1058472920455176375),(305,68312389252322244730699822),(306,8670987648019867975726),(307,15771942958),(308,1417262),(309,1515701),(310,100617327837352),(311,132506654679086),(312,61057469068393686743040046),(313,134155586691186),(314,127007485337689),(315,1918668573440794230794),(317,819754100241612915),(324,35364179619045444489150503),(326,109407246106646),(327,4612231017211802509372),(328,74961924031618763497300014),(330,101167352037490),(331,1080987069696368672),(332,120410080772243),(333,481935193277063238),(336,828762948294066311),(339,1396146674501828646),(340,968374537145335943),(341,1396146674501730326),(342,1396146124410372118),(343,12080734254),(344,1058472921126330575),(345,1080987070234214432),(346,16980025522),(347,12655011423452152913952),(349,41210936224587150240700897138117329011),(350,64984374927203939310100506),(357,139103388999794),(358,1135031363327942770),(359,12147990675),(362,92369513758766),(363,8523409193480704614602),(364,3449203),(365,896306371617738378730550288463),(367,3320540048901900681222),(368,16980091048),(369,5111736738432681950130636503375898),(370,34457706651298199509360650),(371,11611021358),(372,409845160357314579),(373,12684951709),(374,1035946124077326383),(376,1013429227600076998),(377,1035928529676689455),(378,9298276030114297864306),(379,103366375030830),(380,62476251402708054973642869016728633416),(381,103363086532654),(383,12617965682),(384,3724370105957280796572412520803682689225408584),(386,343044507361673531910620238909192190418976),(387,103365368234030),(388,138550546153628),(389,129207784284206),(390,128654806958127),(391,8634040113378720899119),(392,129207784521867),(393,9335043388333549133969),(394,517972787932028935),(396,58830448975883),(398,12282314866),(399,463901001343385614),(400,828762946817572910),(401,279803768576604364068803043350),(403,12765664862997775466522),(404,360331405596942367),(406,9298239996920775581728),(409,37783175096029308653264927),(410,15772041355),(411,15772041262),(416,23576710133417695275835402),(417,8486434630092149047342),(418,916177787546131378791088799762),(419,1053962723153567791),(420,129204831215731),(422,15772123275),(423,11946516526),(428,16980000925),(429,123151476981792),(430,139103993348269),(432,136901547188390),(434,1058472919313989746),(437,32040334496790677406572567),(438,12416549031),(441,121510599196879),(442,12617769107),(443,29319698144468883111936022),(444,1058466323519627465),(447,1040455773166624969),(448,69521499733005453788569671),(449,1747449987975569480),(450,100066967830643),(452,4206091864026900660242),(455,36574175471404191230189575),(457,117661637206151),(458,132506923581613),(459,1121523314097201198),(461,614085967374745421759193399328),(462,16979959978),(463,124259243548786),(464,127008023109782),(465,1035951073959657561),(467,1139539913844285554),(470,1058421787727904814),(471,61484056442545548688442607980019204146),(472,97316510761006),(476,544997683828957216),(477,19109822793423367188100046196108943382),(478,11811536935),(479,126456052146222),(480,1117024664017289248),(482,13893214406),(483,66528171712567),(484,10134577198),(486,100616723579014),(489,195611453197918226425913270294),(490,138554237534254),(492,1017933376915955826),(493,8080637727937260683286),(496,136354609651826),(497,1504246261309063182),(498,9150666051479267237934),(501,1482922),(502,1139511320367743022),(505,1139497026381037614),(508,8080642240883341328416),(509,9150666047629633970208),(510,12618554848791562485782),(512,101167351783538),(513,94018043166766),(517,100617327558790),(518,8670798477591716356242),(519,355814610286411807),(520,8302021240248908120221),(521,8782565635006296249892509514383366),(523,8080642291466648051759),(526,1058466323317743731),(527,9298240006268302483570),(530,37782879903088132489469969),(533,5111761499046967536030421218492446),(534,391856601444909087),(536,123323420671536547729367072),(539,118211393020039),(540,1117015866782564441),(542,8302025743848803926161),(544,118211795902578),(545,569518312424578215683681878046),(546,120410819158130),(548,8154447287109207810198),(549,120410953375858),(551,118211661160562),(552,120410684416114),(553,9150666047630171815968),(554,963886882650996851),(564,47834259308566),(565,1117015858729320480),(567,117269752542751101043810383),(568,76170591596771825752129568),(571,1135043461982658749),(572,9298276037814301646908),(574,8080218893171848118294),(576,64984227425315542352191535),(578,4464621029226292109350),(579,1044962120431624238),(581,13893034119),(584,1540279456911474710),(585,1540279456911376406),(591,123709622509772),(601,1035943925054070831),(605,1117019166458962054),(607,72543592885088743304986653),(609,15533140412437671641110),(614,623989487689330235919275655198),(617,8523413684433464639535),(618,8486326530504804843567),(621,1558296054712647754),(622,69823804979453883109654575),(623,1558296054712582170),(633,968374537145081902),(634,96767157788718),(637,15637749806),(638,8634062633025789911178),(642,1085494518957285422),(653,120410953302163),(658,16980353057),(660,1585320401323032608),(663,8855473083357954695207),(668,557135886064202096774431907871),(669,70730241085243671257890931),(675,123623216985036756824997898),(676,355810211233259542),(677,1121523315976249390),(679,1040455773166034990),(680,38219726894767858523100628846864089120),(681,8523220008206661992494),(683,53332488683552),(684,563016481593032760),(685,8486213872887242481687),(686,72544035606949261717733408),(689,560804450630298467830773527373399300587526),(690,11437526317885521584175),(691,66528238829624),(692,127005405274158),(698,129208120270962),(700,15436898419),(701,15705333875),(703,70730241085224981237751855),(710,12766061192959392145434),(714,1053968764427460658),(717,563003285842837578),(723,563003285842886688),(725,13577348635934796931113),(726,12214525975),(727,891425031574052344718489616454),(730,127005002620974),(736,30790016974870),(745,27506272499040244306853919),(746,995357646566129743),(748,8523413693780991590447),(758,968389382498607239),(760,70730646931628243549503534),(762,1017933926738837618),(763,1053968764359983142),(764,420),(765,424),(766,481935743771099215),(767,17594266632214),(771,4243215057748501389391),(772,10551947455322220896270),(780,103372308143959300899389462),(782,136351656894514),(787,4746623644122356301449358861582367),(793,63779392602162),(795,517972787932479526),(796,63779392733266),(798,124808731189362),(799,53332488618016),(800,134155586650226),(802,131951059410991),(803,1974396),(810,1058466322848080019),(812,41210733274188887150868609200074178592),(814,103367400792108542871592982),(815,544999334170386520),(819,1139528917520367730),(820,68727262249052),(821,34156102471269142070222927),(822,1085494518957006894),(831,9150666051479267491886),(833,563016481593065532),(835,8855085730906832756774),(836,409871001766641678),(837,571994192503022838055887429655),(839,8043748803868984664179),(842,563012083009585200),(844,4612203994514123972650),(845,1040455772629164078),(852,26391433527334),(855,704545),(858,436899196801646618),(859,355801964828868625),(867,213856219643910),(869,871580820129447861405612777504),(873,222652312666118),(874,224851335921670),(875,224853617901608),(876,3449143),(878,3514655),(880,123709756686493),(883,74962256289213462840000544),(885,3350811),(886,3383583),(887,27808651527870649867649046),(889,100954161410891702050938959),(890,213310893555784),(891,3547423),(893,218256548134952),(895,1135018167241547869),(901,3186987),(906,307045703955184262902547415072),(907,544997684231733304),(908,2039904),(911,563003285641101341),(912,3186995),(915,508960090113040416),(917,12987052816778924843040),(918,70729761325728686972256298),(919,3547447),(920,1135026959375073312),(921,10551893412126692392977),(923,17780392067639157665472765989098807306),(929,10551929453568162258970),(930,224306009833544),(937,131953543487632),(939,111829881547431942942285874),(941,3514703),(948,1540297598853333023),(949,3514711),(951,13356005721448725102666),(954,3514715),(955,222108463186019),(959,517963990832963606),(960,58830449360938),(962,486447589735653418),(964,396364600662482975),(969,563003285104230429),(970,3449191),(971,3481959),(977,10551893420373029634070),(978,3416427),(980,856757880895007686586643243027),(981,1288079524898267165),(987,8080110801832988901398),(990,1135030266030686301),(992,119857237205085),(995,3416435),(996,1053962173465280650),(1001,1823983689688825871),(1002,517973337956999210),(1004,9298212975317508284491),(1005,4169428061659701960721),(1006,432),(1008,29319698112917294823981070),(1012,74962256262181963698995232),(1014,123624987840968476690931730),(1018,53332220174353),(1019,14361550871),(1021,936862529195171882),(1022,409868250168680467),(1025,1080987069696835665),(1028,4612194984015663063088),(1030,355810211233259546),(1031,4612231017210795745367),(1044,563003285842821152),(1070,63473070155292609173970966),(1086,109416273159295822887477290),(1089,7505070978810781986970028349177906),(1095,1035951070201561121),(1100,114905475416096),(1103,136354475982937),(1104,391843406298734606),(1115,7896026205543435853850),(1132,10551929453568162258958),(1133,65894464024291018871464051),(1136,11437499269896189689875),(1137,11142342353119804121105),(1141,129206509478033),(1142,1117019166458298457),(1148,481939042305957930),(1151,13872496542763753201752),(1152,47830903545870),(1154,343),(1155,4612167953620597448730),(1158,8486322008206566809616),(1162,896344759624742151614636867626),(1165,66196436765371994835517454),(1166,1040440377856114857),(1167,1396198901304148006),(1171,4612194984015260409898),(1172,1117016967099867250),(1174,9150666051479267770566),(1176,1040451924674601105),(1181,1040451924875534483),(1185,76171477238713925323776114),(1186,11142297321521979711530),(1190,12322888955435275247623),(1191,127008760848519),(1194,123708951281809),(1196,14429905055),(1201,454664764074847113837390175494599036100635),(1202,1288082823433150478),(1204,121504357154906),(1206,8634062633025789837426),(1207,132506184548448),(1208,950359589014364275),(1211,3514721),(1212,9298240005718076661856),(1213,1040455773166428295),(1214,4612231017210728636476),(1216,12987016787981905428497),(1217,8855491084563197567006),(1218,9150404784419448447030),(1220,74962256293718162583183475),(1224,3481903),(1225,11437445227251558113302),(1226,9150666051477992169518),(1229,1135043461982617789),(1231,70730646877534465519370282),(1235,3383639),(1236,6288116497256650051988519800659990),(1239,13872496542763753201720),(1241,3547439),(1243,9150593984536427307062),(1245,3416445),(1249,986407080079843475),(1250,846816880043695580120248672326),(1254,139103322202322),(1256,34155733468823776454246414),(1258,1053962723153600659),(1259,1058472920119394418),(1260,108203104070562660382826534),(1268,124259512524914),(1269,17594266599438),(1272,13208413754460270542886),(1273,8633787858466026315806),(1274,8634112177563386011744),(1279,1837521980254511180),(1285,9298276030116244635762),(1286,1053962723422486666),(1289,9150593986729276547159),(1292,118208171425926),(1293,118208171532426),(1296,15100797073),(1297,1918659564040838266886),(1298,32340684347767820887670790),(1300,9298275992726473170974),(1304,100615985488010),(1305,114363102060679),(1306,13651153631026661179442),(1311,13208332681418425950255),(1312,14020088509751603503133),(1314,931005871429888218022766116918),(1316,3481963),(1321,13355960682153647882282),(1324,108203325485551235583762470),(1328,123709756268691),(1330,131955220553809),(1339,13577366650333239574576),(1341,129207717552333),(1342,14429708426),(1344,1013431426891849943),(1348,124259109585010),(1349,128658296430691),(1350,1121520566459342962),(1353,12282224775),(1354,1035927981262946350),(1355,14698561741),(1357,74962256293718160435232903),(1360,1585320400987488288),(1370,70730646931632093517660294),(1381,27506272503542194532073478),(1382,8486430115495793778730),(1386,134150553231474),(1389,10671595665),(1390,1040449725517127830),(1392,1013413832088191132),(1397,13577312604388663763017),(1400,10551893420373096783894),(1402,12987052816778052313120),(1406,120960977100914),(1414,1302561),(1416,14206428078128464511811598),(1417,118761685926023),(1419,86441553801710807428620317),(1421,118211593576519),(1423,1288047087694594070),(1428,886401642377635721902182555727),(1430,116010826260627),(1435,8560329705974532849870),(1440,108207494967663784778072111),(1445,98416425255046),(1453,871585959134110393705056444448),(1454,9298276030114096889970),(1461,309521584070576447957808676896),(1465,12987016787981636984849),(1466,534855082268526168386226962446),(1470,9298240006267967471818),(1474,138548934877277),(1475,9298240006267967348906),(1477,416),(1478,126458200178759),(1480,30830486416546749686562822),(1487,120410952876146),(1489,114852565094406983399596124),(1498,8338910223695174844530),(1499,846820507706706249576388157522),(1500,117659959279639),(1503,129207382007947),(1509,118207567044679),(1535,1040450275608092807),(1542,12618090908207934595091),(1545,1121523315976560841),(1546,1040450275608289415),(1547,12322934001327489499150),(1549,972895730905047175),(1553,1116992773749678110),(1554,1841989291971141638),(1559,12986944727088460570656),(1561,106390785351392678063595552),(1563,9298240006267967594703),(1564,1044962122311327951),(1568,118211460325511),(1571,12987016787981905813536),(1572,129206576603275),(1575,129207382008015),(1577,7261360160768925175141195976376392),(1579,279803768576604378913216659487),(1581,13960339531),(1583,121510599155912),(1586,7707625170669437038695704552898632),(1589,120960977641586),(1595,1058473471284396146),(1596,129207314825355),(1597,13892198471),(1599,120960977641619),(1601,1040455772629557383),(1608,114363102470279),(1610,986405979695497331),(1614,123155906789409),(1618,14429708423),(1620,117658348609675),(1621,1116992769656299574),(1622,118211392823431),(1626,53332220182560),(1629,118211392749703),(1630,109412029908202684592807978),(1634,1824007878944710662),(1639,9298140911124588765262),(1642,1058472920589369458),(1643,13872514559911175979096),(1650,15100797085),(1651,28110587807869520008265734),(1652,132505043869767),(1654,100061396852759),(1666,1040451924875952278),(1667,287),(1670,1135007169977245719),(1671,972895730300936330),(1677,14429708435),(1681,14698537162),(1682,71032915262005098922950770),(1687,129207382008013),(1698,1135039063399309484),(1703,1666447868322136114),(1704,1085496716839960746),(1711,15033663521),(1718,1657439569421631536),(1719,14698537099),(1721,13892198475),(1725,11409866798),(1732,12322906976431257542726),(1734,7018560508610361091499881717309471),(1737,123155906691105),(1739,1085496717980573866),(1741,16979836961),(1743,113260301246479),(1744,23575750664013640577925126),(1745,164378196393990),(1748,623994323983093688972834766890),(1749,1974368),(1751,8523413693231168536710),(1752,12618581872588349956151),(1753,15032655903),(1766,1134992874514653275),(1767,74962256289213462838968352),(1771,98416962125958),(1781,120960977658003),(1784,13355966599),(1786,8634112154473641828406),(1788,729175),(1789,124258908258418),(1791,111230030490288337657126959),(1794,134154512908402),(1796,1843312),(1798,8855419053355559501905),(1799,846853145309220564801958363154),(1815,9298140884736309698590),(1821,7464550728467797728579036809797680),(1828,12282224787),(1832,136354474958935),(1833,963883576465236046),(1838,12322906976431257542670),(1842,7895918098815776399390),(1848,1135030265493815389),(1849,8855364996965891448886),(1850,428),(1851,7600878300365559554063),(1852,139102919409821),(1855,15772377295),(1856,132506587684998),(1862,13356577678601401155626),(1867,9298276032309361516649),(1873,12322780866295170981919),(1874,12282224778),(1878,59487983428382150590640564383324520527),(1887,7464550728467797728603775821422622),(1889,968375087236694151),(1896,9298167939323516395550),(1897,8265123242997524987979),(1899,927828387811295254),(1902,569514684466311517818929283094),(1907,11437373169657520111647),(1912,886401642377635721902182293551),(1918,16174530593),(1919,118761685672083),(1920,123151208546336),(1927,1837537373954220104),(1942,106390084321065885076029457),(1943,15053002578592818323462),(1950,10551893424772149936159),(1954,123709756661965),(1956,1751930493697449994),(1961,13577366650333239771184),(1964,299598718729367594470465421318),(1970,1053962173465280683),(1979,127006882013353),(1985,11812519982),(1987,113813010128967),(1990,14020088509750865256508),(2003,9335110971468507898056),(2005,113259361722383),(2007,9298140877039728304144),(2011,8043744286519219970071),(2021,16644489273),(2022,9298212975316300472413),(2025,109412398870107956041179215),(2030,108203104088588605979025455),(2031,111829881506892948152139803),(2036,74962256293718162583183510),(2038,9298240005716868702286),(2039,940910601039015841510602686524),(2049,14905478146905801613352),(2052,111225787635561995961163824),(2054,1080950779504500769),(2059,1053965472469172313),(2083,15033679905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538730 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e0c01388db1a1d 0x99403b40278012 0xa412b8579009a 0x32f443940778372) (w 0x1dc43c886f111e 0x9942fd8a490372 0xa412b8579009a 0x75464e810c80ef)) (q (w 0x13413280770386 0x15e4014869304ae 0x2924045404d8d8a 0x2e46d040778bf6) (w 0x182426f85ff0072 0x20641c7812b1302 0x21cc41588770f82 0x1dec3ee86f7108e))) (q (q (w 0x75473a877501c6 0x1e2432c40a78d26 0xcc41a98871095e 0x29c17d87c91056) (w 0x21ec1df83d70d26 0xc1a085c87f0356 0x364c1f981d5035a 0x42c43a410d993a)) (q (w 0x42e026810d0052 0x35ec0ff817b02c5 0x9141f581c3001a 0x42e02683bf0216) (w 0x29c099c7c1188d 0x29e071877b03aa 0x1c540408c2f0141 0x21bc439882b10ee)))) (q (q (q (w 0x1dec3ee86f7108e 0xee473a875b01c6 0x134014887b0d26 0x1cdc2ff404d8216) (w 0x22b40328081188e 0x20ec42b87e91122 0x1dec3ad804d119e 0x38c73a80d70dee)) (q (w 0x42c34980290fba 0x19ac806404d8356 0x21e4437888f10e6 0x42c014804d0d5e) (w 0x21ea026c8750356 0x75464e887f014e 0x21d402681c30052 0x39cc00d404d8d8a))) (q (q (w 0x6e40d58da88037 0xe7c65d84028103 0x29e67689ea8143 0x17fc3ba83271f6d) (w 0x22a2085c8711cea 0x8ac23484330ac6 0x1f2400780870662 0x8c401a84ad156a)) (q (w 0x1bdc07180c311b2 0x27fc5b9417b8fba 0x21546d086d50d6a 0xe47db80bb0182) (w 0x42c58f8743025e 0x1dec3ee86f710e2 0xfc393410b81c6 0x1dec3ee86f707fe))))) (q (q (q (q (w 0xfe73a875b01c6 0xd0a11dc6b90099 0x1a643b781b9070e 0x229445388af0ada) (w 0xf542fd8a491152 0x1bdc4b242598af2 0x135c4c042658fba 0x15b418a87811b42)) (q (w 0x9e6071877b1196 0x5cc2cd89d90559 0x101c1f78071070e 0x6e413c882907ea) (w 0x1f241988353152a 0xefc1eb8265024a 0x38c3bd87dd0e5e 0x15e41ea85fb0f2e))) (q (q (w 0x1c612c80fd01f2 0x31040068eff039d 0x1a841fa84a705fa 0x178c41485a709ee) (w 0x38c3f188bd118a 0x1dbc6b9882882e7 0x1c44298df510b2 0x17ec52483bf02e6)) (q (w 0x1c612c857907aa 0xd040b9c79b0b5d 0xcc40b942659e92 0x27ac18a87c90d8e) (w 0x20a42d3836704ca 0x215405488d1118e 0x3e407e8071117e 0x1e5c1df83d70cea)))) (q (q (q (w 0x9642bc83d50bf6 0x2c7c15e8d0c80e3 0x9643ee86f700e2 0xe2c39086f480e3) (w 0x12b4254828503be 0x11c43ab876f0c5e 0x21544298df510b2 0x1544219817b01f2)) (q (w 0x96403888710216 0x17ec52483bf07ae 0x15e41ea85f905b2 0xfd462d85cc80e3) (w 0x133441b898313e6 0x17ec5248835107a 0xa4038857907aa 0x2c4a038c23b009a))) (q (q (w 0x284006801d048e 0x2b2a050ca8d073e 0xcc41d98469076e 0x2ad43e483ef001e) (w 0x178c63240a98186 0x3e642a8853080a 0x3e43a180fd0151 0x169c27b83f5095a)) (q (w 0x1bdc43988811052 0xefc5c587dd1376 0xefc33a80a110e2 0x26ec63240a18aee) (w 0x2e2c2ab8405080e 0x3b4441e84cd1306 0x2740b480a11072 0x13433a802900e2)))))) (q (q (q (q (q (w 0x1ff40f7404d8476 0x1bd438581c880e3 0x20242818aeb03d6 0x311c03286990bc6) (w 0x22a445288a701fe 0x1dec3ee86f7110a 0x39d43ad80e30f72 0x2a67f6899e8143)) (q (w 0x194c13b85a518a5 0x19a42b681ed0516 0x22247f6888b1fde 0x15e41ea803f080a) (w 0x17ec3cb80e30fc6 0x3e607e84f71052 0xa411d804d02a1 0x1aec026c875208e))) (q (q (w 0x3f409c887e81fb 0x21d402686bf0052 0x1f642b68070809b 0x17ec52488c51196) (w 0x3f63ee86f703c2 0x64a026d0470099 0x55402640ff8916 0x129c12683ae8217)) (q (w 0x15b42d081c709e6 0x22b44528ead0e4e 0xb642fd8797110a 0x4e6042887b0bf2) (w 0x32f403287fd0121 0x1f7437b886f071a 0x17ec5248e750eb6 0x246042800f10f6)))) (q (q (q (w 0x311c1ff84af0601 0x244444855d071a 0x39d43ad877b0772 0x1c2048c0e310f6) (w 0x2244127838d00ca 0x1d6c3ee86f70122 0x21ec2fd8a491cea 0x19609c8085001e)) (q (w 0x1c634980d71056 0x2464458fcd188d 0x1dec038842b00ca 0x21fa032c87b01c6) (w 0x21e4447886f1652 0x1e5c43d80650d5e 0x37444d40658bf6 0x201405e889480e3))) (q (q (w 0x10bc2fe40bd910a 0x1b5436387450706 0x30bc0f08af50ffa 0x1c405e886f071a) (w 0x38c3bd87dd0dee 0x9c11f826c80e3 0x9e111800709e6 0x9c0388e650885)) (q (w 0x364c02b8011001e 0xa4032887f0022 0x46085809d009a 0x7bc035833d0d11) (w 0x12435787fd03c2 0x22e44fa8ed3110e 0x20cc45888a31166 0x17ec37b8a490022))))) (q (q (q (q (w 0xa404e810b0fba 0xbfc1f6899a8023 0x2a2427980cb001a 0x7cc1ec827307ae) (w 0x2742bb801103f6 0xf52008c04d0052 0x15e443c80278d72 0xcc418a811e80af)) (q (w 0x594056863713d6 0x9b416883610572 0x5e403982e702c6 0x1dec619888080cb) (w 0x19635c806501c6 0xb9c55a826d069d 0x702035c48b02f2 0x21ca038c1b905fa))) (q (q (w 0x15e4013887b00ca 0x14a2032c87700ae 0x27cc717883d0336 0x1943bd8a49106a) (w 0x1ae407185fb00ae 0x15e2bc802710f6 0x196015806b1b25 0x9c03286bf00ad)) (q (w 0xa402680110af2 0x55c201405790ea 0x1ea43f64065839a 0x30bc19c865d03a6) (w 0x229c445889b07fe 0x1dec3ee86f7117a 0x39d43ba876b0eb6 0x284457406b81c6)))) (q (q (q (w 0xaf457580f880e7 0x120c4498fed0152 0x3f2050c0e30f72 0xffc7e9829b067a) (w 0x17ec524856d0142 0x38c3bd809100e6 0x222401f82e28123 0xfe21580730122)) (q (w 0x2a412680711fdd 0x1b1a038c883199e 0x397423787fd002a 0xe3414d81e1188e) (w 0xb6403883ff0e4e 0x1bdc3bd87e30eb6 0x17e401f806b00e6 0x10ac3ee80e31cea))) (q (q (w 0x15c014887b0d72 0xfe0088579004e 0xe342b6894d03dd 0x4435f803e80d7) (w 0x10cc1c685d2807f 0x21cc437882b0672 0x1c63578879111e 0x1d6c52481e100d5)) (q (w 0x39d43fe85fb0dba 0x228c4598ed3110e 0x1c401f88331162 0xa42bc802700ae) (w 0x7cc19b40278022 0x32c032831c807f 0xa401f857707b2 0x4401381fb07ae))))))) (q (q (q (q (q (q (w 0x2b40114011809a 0x4408488710276 0x44586802390ea 0xa627c8126804f) (w 0xefc55a8df10f91 0x440848027013a 0xfe35d83fa804f 0x1f240848df11569)) (q (w 0x124a026c09d077e 0x4ec44f80ad171a 0x42473a876b10e2 0x155a013c011004e) (w 0x1963de8057913e 0x4ec056889f0efd 0x7ec07f88a3112e 0x18e2035c10907ae))) (q (q (w 0x10cc30385870cee 0x17ec1ec856d0f2e 0xce445185771166 0x221c04e88971162) (w 0x8c03580e11172 0x2c3401380110212 0x294c1d140238022 0x17ec3db8a49202e)) (q (w 0x2d2c0dc8dfb10e2 0x15dc6b78109152a 0x348c1c380ad00f2 0x9e008813b003a) (w 0x13c401388991465 0x4409d801d09d2 0x4ec4ea80da804f 0x9c04e80110212)))) (q (q (q (w 0x1edc1c08e5280d7 0x10a4056887108d2 0x1ac0038a0d0276 0x440848027013a) (w 0x2b6c6e6402790ea 0x81c4018e0d0aae 0x1dec35f86b91542 0x21c4011804d01c6)) (q (w 0x21d401380110212 0x28c2011c011161a 0x44011813b0792 0x21e4090887a8023) (w 0x8e0dc86c30d7a 0x27aa013c0790022 0x9c54a406b8166 0x240118384804f))) (q (q (w 0x8e0088079004e 0x9e0d584fd0805 0xbf435e86c308f1 0x100c50680a3039e) (w 0x4401182570356 0x2b844b886e080e3 0xfac0e181db0616 0x15e4008807102b2)) (q (w 0x28d40ae40718046 0xbf40e7824d01ce 0xb6443c811508f2 0x10a435e86c30bf2) (w 0xe140dc81ab141a 0x95c01180710012 0x324419740238022 0x143c63540718492))))) (q (q (q (q (w 0x98c7a2807080e7 0x35bc03c81690aee 0xeb2038c01100e6 0x2c4c505857718f2) (w 0x112c11c89cd1502 0x98a03cc01100e6 0x2742bb816903b2 0x266c32040918046)) (q (w 0x1dac25a8bb68143 0x10a443f88711cea 0x2740488007141a 0x1e011807100f2) (w 0x2462bc86bd07a9 0x42051c87d10f1 0xbf423c40bd8d7a 0x24406bc1cf0197))) (q (q (w 0x4404880bd020a 0x1cb2048c0110d86 0x64415a40db84e2 0x38646c884681bb) (w 0x2ad2073c0a710e1 0x7640488403073e 0x3e600381ab0aee 0x13642e885e31101)) (q (w 0x25436a87611c1e 0x1d0c46c8469006a 0x39d43b586dd0186 0x21e443d85fb1492) (w 0xd4c43888471056 0x3e40078f650662 0x1c05e81b90122 0x2bc437400f8356)))) (q (q (q (w 0xef4057c0c30826 0x213406d885881f3 0x21ec43880f901b7 0xed40dc8403073e) (w 0x28207ec1d90356 0x3c406d40a183f2 0x110405081cf049a 0xed40dc887b1286)) (q (w 0x1b7400780fd03b2 0x15dc05e87dd1cea 0x3c600380910356 0x1f7473a86dd01f1) (w 0x3c443d80db10e2 0xed405e81b90122 0x7640d58007001e 0x20c44c187848123))) (q (q (w 0x36e41b883d105a 0x21fc43b90091101 0x21e407187b910f6 0x3c06d80910456) (w 0x6ac0dc8007017a 0x3e0b480110d86 0x3b9a048c23d0281 0x99c0b280f19f96)) (q (w 0x58a07cc7dd0e5e 0x3e435740918122 0x3e6007882b108e 0x3f643d8a8b0365) (w 0x17ec3f18a491102 0x3fe361887901c6 0x21e443d817510ed 0x3e435e86c30372)))))) (q (q (q (q (q (w 0x1af407f85f10022 0x21a07fc0f90022 0x2ed400681910122 0x5a403881cd07c2) (w 0xefc07c85770056 0x2312043c0ff001e 0x21ec07e81151652 0x6e436188790152)) (q (w 0x1abc00881590d7a 0x1e5c07187e3001e 0x3e404385fb1492 0x1b0c35e808a8123) (w 0x17ec52480110122 0x1aba048c0f9010e 0x6b40b140a98de6 0x5a407ec1cd0806))) (q (q (w 0x2ed40c8886f0152 0x1c73a875b07c2 0x3c01580110d86 0x24407c80870aee) (w 0x21fa003c0110d82 0x16b430c400f81de 0x27443887c90662 0x22c0848e750ed6)) (q (w 0x1af412b85fb1492 0x44011809d0d86 0x2e342344023800e 0x1af45058429016e) (w 0x2740398577108e 0x424438801100e2 0x1a011c023000e 0x2152011c023009a)))) (q (q (q (w 0x52c43f404d948a 0x1f5c7e5804d00e3 0x21c473a80e30ed6 0x1b0c01180070212) (w 0x1e00886c10022 0x21cc40c89071101 0x11e2011c87910de 0x4417b82fd0d7a)) (q (w 0x1c1eb81fb0916 0x1b0c00886c1013a 0x954319404d8022 0x13cc214824d0c6a) (w 0x76401386bd141a 0x1e42fc82d90022 0x1af40794073800e 0x1e403981db049a))) (q (q (w 0xdb415f40738022 0x100c20589d5165a 0x76450681cd000e 0xbd203cc04d013a) (w 0x2f403c80090a76 0x1cc2bb800703b2 0x1ce0b4809d009a 0x34c0bb802d0641)) (q (w 0x1e6003818509e6 0x73403c814d0805 0x28a03cc00703b2 0xf640dc85fb1492) (w 0x1cc03c8577000e 0xc7203cc09d009a 0x1cc03c80bd00ee 0x1b04003809d009a))))) (q (q (q (q (w 0x1e00886c30022 0x200443a840908d5 0x460be8f83047a 0x440b182b508f1) (w 0x1c4c48871039a 0x73c17e83370af6 0xd6414788808023 0x4443c8c9d10fe)) (q (w 0xcdc43d81cf05fa 0x10cc06184688023 0x21c44e28a13136e 0x35a026ce750ed6) (w 0x21ca039c6bd066e 0x4203bc847162e 0x11440e8401180e6 0x1b7403b407395fa))) (q (q (w 0x113c438882b1cea 0x1ab440c8e0515fa 0x73c36283590d4e 0x1dc08686c480ef) (w 0x1e6746887880ef 0x6e4043c5fb1492 0xf84045c3370ad6 0x100c03b86bd10f6)) (q (w 0x460038011132a 0x15ec00383e50805 0x58c0be867e80ef 0x73400382b50123) (w 0xbf423c83370af6 0x21ca04ec1cf066e 0x21e44378881124e 0xd5c27d84868153)))) (q (q (q (w 0x3814229844f0806 0xad40b181cf0d4e 0x73404e80110d8a 0x15ac0434011800e) (w 0x1e2043c87b07ca 0x21c20183e10ad6 0x6e42fd8a4910f6 0x4400386bd066e)) (q (w 0x22c5ae4011813a 0x73c09f819906b2 0x76c04e801110f6 0x1de0d580768023) (w 0x1c03b818d0121 0x440d5857b039a 0xd5c7bb84f480ef 0x1adc40040878346))) (q (q (w 0x39c5248125122a 0x1af406d88b70bf6 0x1af4054408b88a6 0x21c0458d9310f6) (w 0x3f42b5863d141a 0x7d4183899507ca 0x7e403b81bf0322 0x1c0dc81ab03b2)) (q (w 0x3b443940118022 0x46008816880ef 0xa9a043c0cb0385 0x317c6f5408b9f96) (w 0x2460b6837f0a36 0x21d45c284af16d5 0xb3c43f809d9102 0x6ac2bd850502c6)))))))) (q (q (q (q (q (q (q (w 0x2daa054c2fd039a 0x20544db884f0a16 0x21c205bc85710b2 0x24436180a98152) (w 0x6ac2bd869b0806 0x3d92048c0070022 0x1b0c05481ab06a2 0x1a6c20181cf0122)) (q (w 0x1c2828163056a 0x73400881ab0af6 0x3e0c2c98f648123 0x63404840a98356) (w 0x14140b1869b0806 0x15ec0e68011000e 0x153c29d40918356 0x15ec0ec80070806))) (q (q (w 0xf7423440bd8356 0x2244061879313d6 0x27441d88b911aa 0x66417e80b71032) (w 0x6ac2bd850502c6 0x11343618871039a 0x283435d8429017a 0x2440ec8011000e)) (q (w 0x189c42440918356 0x664101409d90b2 0x58c0e782fd0122 0x6ac2bd86bb0a0a) (w 0x2460e680070022 0x220443a897d10e5 0x206403b8022816f 0xccc43740239056)))) (q (q (q (w 0x32e415887910e6 0x58c0c6866d0805 0x1c008857b0a0a 0x2460d58091039a) (w 0x141420182cf02c5 0x32746c9811b0ad2 0x7342bd80910d86 0x24600880070356)) (q (w 0x21cc437842510e9 0x35e43c88811002 0x5a2065c0cb1101 0x11dc70240918122) (w 0x1242073c44f02da 0x2ee421c8875056e 0xa7c3de8e050852 0x21c40e6816305aa))) (q (q (w 0x39c361857d04de 0x6fc43f80730d76 0x2440d2840305f6 0x1ce0ec8011000e) (w 0x90c30f828d090d 0x1c7c42740e78186 0x20640738859136e 0x20ac35d86c305aa)) (q (w 0x100c050826f10e2 0x25b40678429088a 0x4400386bb141a 0x73c0d5807303b2) (w 0x9bc0b140a18122 0x284011819901cf 0x4400386bb039e 0x8e03981cd0356))))) (q (q (q (q (w 0x1c0fc826f060d 0x15ac47c887280e7 0x3f45ae886f019e 0x21e46c981990292) (w 0x73c011813d027e 0x6e40d581d900e6 0x4404886bb0d86 0xa4427401182d2)) (q (w 0x17fc061868b102a 0x4a4008402390e2 0x39c41ad4011800e 0xf141fa832f088e) (w 0xad42cb80a907e2 0x58c0c682cf0d82 0x4460981cd0a96 0xa60d5857b000e))) (q (q (w 0x1a44197837318fd 0x348c2c983e90732 0xa7c13580071f06 0x58c201818d039e) (w 0x4460981cd0a96 0x24144e24073800e 0x1a42048c871094e 0xd4403980910152)) (q (w 0xa7c13580290662 0x58c201818d039e 0x440d5857b0a96 0x25e2014c1cd000e) (w 0xf74308407393fe 0xd436a807310de 0x11a424885ff002a 0x1dac36e80e119da)))) (q (q (q (w 0x5607187b91cea 0xedc00a8ebf1065 0x1c2cf85b7065e 0x5607187b90022) (w 0x21c400a8b370d21 0x21ec0138429088e 0xad404481d9141a 0x73c14f826b0d82)) (q (w 0x152c0b18403031a 0x73400380110af6 0x19a00ac1ab0052 0x12fc70684a701da) (w 0x6e406d80810c7e 0x3b470640678356 0x20403380230c7e 0xa400a87bd01b6))) (q (q (w 0x6e436082cf1032 0x58c201818d056a 0x440d5857b0a96 0x1e200ac1cd000e) (w 0x3d42348a490c52 0x111c05280ad0bf6 0xad40dc887b1262 0x6340e7829d05fa)) (q (w 0x6ac2bd854b02c6 0xa60e680070022 0x206401480770045 0x1b0416787531056) (w 0x100c0c6804110e2 0xcc40e6854b02c6 0x4400a821f0b3a 0x8e00381ab0af6)))))) (q (q (q (q (q (w 0x22a46c483b11005 0x1ee471d88c7111a 0x39d407180810eb6 0x9c36081ab0456) (w 0x167c19880231b5e 0x5410f85990b3a 0x764201818d056a 0x6ac2bd854b02c6)) (q (w 0x560e680070022 0x229c4578f531151 0x27406184690866 0xcc407180db0f72) (w 0x2f4438822b0b3e 0x153c2b485990b3a 0x1ae400481890d36 0x15ec0dc80070022))) (q (q (w 0xb3c64e40238356 0x15ec2a581630d82 0x440e680070356 0x5a40118403002a) (w 0x8e11081c2802b 0xb940958f8d10e9 0xb4348845d0c96 0x1d0c01a84a708d2)) (q (w 0x1b743f187890186 0x39d40718847014e 0x9e41582fd0d82 0x16e40be835110e2) (w 0x5400883970662 0x3e0a014c103000e 0x35c415402d847a 0x5f436086b9005a)))) (q (q (q (w 0xa406780070022 0x1ae420182fb062e 0x58c0ec80150496 0xa60038011039a) (w 0x21c431e8027039d 0x333c3998fae804f 0x6c31f86dd0186 0x200c4158da91cea)) (q (w 0x9c08183088037 0x21c400d8a0d0c7a 0xa41aa81ad06ae 0xe5c0be85b90662) (w 0x7340ec81630a96 0x4436086b90372 0x5a400380150496 0x9e11082fa8037))) (q (q (w 0x58c2e7856b0a95 0x1c0b480270372 0x62407e8d7a804f 0x292401380070012) (w 0x220443d85e30bf6 0x6c09f8d9310f2 0x92c00886c10d72 0x21ea00dc007002a)) (q (w 0x9e2fd8a4900f2 0x1ae41f581b90496 0x6c129856b000e 0x4435f80150022) (w 0x1b12008c0070252 0x73414883f319ca 0x3dda00ac011000e 0xf9409d8243004a))))) (q (q (q (q (w 0x1a9c56a813a8037 0x6fc17d80150612 0xa440b1801b0806 0x4400381cd03b2) (w 0x841ce86c4802b 0x13a40d7401b8212 0x25c45a581350ac2 0x21fc0e1833705fa)) (q (w 0x8c1ce85b50692 0x5400d81090042 0xe7404380070022 0x4400a81090042) (w 0xabc006401b800e 0x16d400d8023848a 0x9a00ac007002a 0x6e4320801b8ad6))) (q (q (w 0x64418383eb053e 0x584148824b01ba 0x44003801502be 0x4241348020802b) (w 0xab2010c0070022 0x9a012c8470b5a 0x58c2a5856b0372 0x8412580150d72)) (q (w 0x94a013c1cd000e 0x1ae40dc80270036 0x1c010824b002a 0x16d41f58022802b) (w 0x560108007002a 0x5400381cd01cd 0x16d4122800c8037 0x8400382af0036)))) (q (q (q (w 0x206436180508037 0x21c40af83070332 0x1aec35f801b0212 0x2c3400a80110042) (w 0xf2400640158022 0x842a982271526 0x1c0088015030e 0x232c74b8fdc800f)) (q (w 0x1702008c859118a 0x17e436c82a70ab6 0x1c73f8acc802b 0x2062010c1b90037) (w 0x20ac42388730f56 0x8e73a86dd03aa 0x1c4238fcb0029 0x8401181cf049a))) (q (q (w 0x7946b78acc802b 0x3da010c1b903fe 0xa642748a970892 0x9ec4b8809f0402) (w 0x8435e81cf049a 0xc4c64e40218372 0xac29286bd0afe 0x28a010c021027a)) (q (w 0x44464e402781d6 0x7940fe8027027a 0x73c13d809b0016 0x1e9401080230d7a) (w 0x6e400380151716 0x2434471882a802b 0x17ec35489910a5e 0x6e400a80070c8a))))))) (q (q (q (q (q (q (w 0x15e461b8acc802b 0xba45114021800e 0x26bc1b182c50682 0x18c4f8822f0cbe) (w 0x5bc4a2864d071e 0x211c4408873063e 0x38c3eb887710fe 0x21ec2fd87971322)) (q (w 0x8e4158acd07ae 0x20ac43f80c301dd 0x211c3578e750ed6 0x58c0ca80210046) (w 0x860dc8007033e 0x21ec008869910ed 0x842fd879710f2 0x4600a81b9000e))) (q (q (w 0x184200ac36b025d 0x16840b7858b18f6 0x1ee443b887f108e 0x21ec2fd879701c6) (w 0x8656685db0bc2 0x1d200ac01513d5 0x5410785db0bc2 0x20ac2e38877108e)) (q (w 0x38c3dc8e750dba 0x4400385790042 0x211c77888788023 0x1e5c010c87710fe) (w 0x1c008887b0bf6 0x21dc2b2887e8023 0x1abc00385f90db2 0x4635c8011108e)))) (q (q (q (w 0x56c12882c3054d 0x1b643548233045e 0x72a011c16f0bf2 0x1c3c01181b903d2) (w 0x2df41c387fd0fa6 0x18c61b88eb10e6 0x1f6c00a88011b3e 0x1b742e3857910ee)) (q (w 0x20ac42380239cea 0x9443b08344804f 0xd0451286d505b6 0xeec04780bf0186) (w 0x18dc2d185a5038a 0x2d04545816f0d32 0x1e5c43b888110f2 0x1e9442380298bf6))) (q (q (w 0x9c4158b8b0f8e 0x46003801110f6 0x1aa40ce87d32005 0x5bc2fd8991063e) (w 0x9c0dc81da804f 0xab4126825b04a2 0x1b6443b816f1dce 0x211c35780c30bf2)) (q (w 0x9e43d882b000e 0x19442ca40118022 0x23c05f8a2504a2 0x16a431b81e30776) (w 0x211c43c8b4102de 0x1e5c415887710fe 0xb62fc82d90bf6 0x5201ac6bb0021))))) (q (q (q (q (w 0x21d200ace750dba 0x4943618873057a 0x5473f8fcb0556 0x17e436c816f0b8e) (w 0x3c44384051800e 0x1b640088d9f00a2 0xd4440816f0bf2 0x21dc00385c7002a)) (q (w 0xa9a028c8471056 0x56a033c251058a 0x6f42b686d302d6 0x5404780bf038a) (w 0x17ec3cb89eb063e 0x1b640b7806705b2 0x33a42fb40738bf2 0x1cc02e8d9f1002))) (q (q (w 0x1c43b887f02de 0x17ac01c8a2280e7 0xc7c3ea8781062a 0x6461182aa8073) (w 0x19c12d8039144a 0x5bc0b58a3f0c62 0x20ec41b883d13e6 0x1e5c03988351452)) (q (w 0x17e416c86d90bf6 0xf0c6734039800e 0x1414186830d3a 0x6431b4067812e) (w 0x4bc18c806702e2 0x1f8c73a86dd13d6 0x75c2fc82d90c62 0x38c3eb85fb0f2e)))) (q (q (q (w 0xa0c787868280cf 0x1b0c00286d5109e 0x25c033806900c6 0x2614429863103ae) (w 0x89442c8df510ae 0xb6401c8851104e 0x17ec2fc87d70f2e 0x44003805101c6)) (q (w 0x3bf400886bf006a 0x93404540058022 0x17e436c8005056a 0x1ae443b800702de) (w 0x1aa4119887a8023 0x8c43d403582ce 0x211c41580070022 0x1a4c35c802c8023))) (q (q (w 0xb6452480288047 0x8c43d85fb0bf2 0x1c00888471056 0x8e0b786a88023) (w 0xa62fd89910431 0xb601d8da30395 0x3d6201dc6bf0021 0x21cc0f680370ffa)) (q (w 0x367c3268e7f0d3a 0x264407187e310fe 0x1a42fc86d90bf6 0x171c440801500c6) (w 0x17841c380070046 0x8c0dc85db0bbe 0x65c43a4023800e 0x21fc00d88730d86)))))) (q (q (q (q (q (w 0x8c10788810c16 0x1413f80110076 0x171c43b80150af2 0x2e44704005800e) (w 0x1aec002882a802b 0xe2002c8470022 0x1aec00280110d7e 0x3bf4002c8470022)) (q (w 0x4401380048023 0x21c41d0886e800b 0x1bc2ff8743015a 0x2622008c7dd0dee) (w 0x654170401b8082 0x9340dc83bb0382 0x8e3ee872f055a 0x8c01a9003042d))) (q (q (w 0xab415587d30502 0x1f744d9872f002a 0x1ee46b687fa802b 0xb0c2e0402381c6) (w 0x1a40318a2304a2 0x9e0038167024a 0x18cc23283630511 0x25460685c10922)) (q (w 0x179c2f280270126 0x5410882130046 0x4940038e750ed6 0x15ec00d887110f6) (w 0x5600380050022 0x21e2011c06f10dd 0x1aec0038023002a 0x56423882b00d6)))) (q (q (q (w 0x9e1d581a70bb9 0xd6415840f000d 0x2284438403790de 0xac435c81b68073) (w 0xee01b8005002a 0x31473a876b01dd 0xdc00a887f0186 0x20ac01d88710d72)) (q (w 0x1ac4154015908e 0x8740f5802c8077 0x8c01d402d8436 0xee2538b748047) (w 0x10a431a82a50059 0x21c400d8add0ad6 0x2e406180bf025e 0x1b744d982d9015a))) (q (q (w 0x39d43ee85f913d6 0x6ec294402d800e 0x13dc25486ef09b6 0xb62e3802c80a3) (w 0xb42bd801b0071 0xac402081b6805b 0x1c6201cc005006e 0x3a02dc87300b6)) (q (w 0xf5c02d8e750ed6 0x39fc01c8871001f 0x15f40038011024a 0xe60028037005a) (w 0xeec15581a10c25 0x178c2e88213041e 0x16c6918879070e 0x1ee43ee872f07ae))))) (q (q (q (q (w 0x1c5c587a501c6 0x174410983ba80b7 0x21e443f85e30b56 0x2e2c3d280e30f72) (w 0x1ac08e800e80d7 0x49443d800700b6 0x15ec00d801110e2 0x15f4003802d0072)) (q (w 0x1400a80371102 0xd8c1748b90801f 0x21c4118804d1426 0x1afc36181b68023) (w 0x10cc0284015801e 0x21fc23e88748037 0x15ec2ec88710186 0xb636186bf000e))) (q (q (w 0x21c406183d70021 0xb4361806900c6 0x3c35f857d13d6 0x15ec2ec88710186) (w 0x1c0028037002a 0x2efa007c8471056 0x5140068c4709e2 0x246c22683ff182a)) (q (w 0x30941af8f2e8023 0xe1c73c8819099e 0x274462b87e10032 0x10fc00884a70646) (w 0x15f400383ff1236 0x63a008c8710d72 0x62c0698c150576 0x4200ac1f70816)))) (q (q (q (w 0x21bc43a800700de 0x3c35c83fb10f6 0x1d6c4b188728023 0x904393863f0dba) (w 0x21d443783ff1cea 0x4643d8011001e 0x1c9c19480ad1795 0x3512016c3ff0a92)) (q (w 0x69c01381c30412 0x5fc0c74027977e 0x105c00640378316 0x8a201bc007006e) (w 0x21d4003886f00de 0x9c01b887110f6 0x54400780110d8a 0x62c15440118022))) (q (q (w 0x1c00a8417001a 0xde35e80270d82 0x21c4003842d10dd 0xde008800f006e) (w 0x9ac0c0819f02c5 0xe615c82bf03b6 0x54318856b0001 0x2b416c8039049a)) (q (w 0x21fc76b864d0bf2 0x1b0435e80071102 0x1e4200ac00f0022 0x203c0f0856f0a8e) (w 0x21bc6cf887f10e6 0x21c473a86dd1102 0x1af43608037002a 0x15f42e380070022))))))))) (q (q (q (q (q (q (q (q (w 0xb443a40119056 0x56003887b10de 0x37c4d740378d7a 0x21fc76b864d11fe) (w 0x1f5c43b887b1102 0x54360803701c6 0x21c200ac011000e 0x21bc6cf88750452)) (q (w 0x54003803790f6 0x2ec04c404d8d82 0x3b5c5c6880d0092 0x21bc6cf887f10e2) (w 0x13473a875b10ee 0x442e38007002a 0xb401b40119056 0x21ec003886f10ea))) (q (q (w 0xb64808870802b 0x5201bc6c10029 0x13c0e140498d7a 0x41c40c8153022e) (w 0x11e45d182fd09e2 0x38c3f180491102 0x21e443f880d041a 0x44003886f1b3e)) (q (w 0x18e2008c037002a 0x4443d401580ce 0xde35f80119056 0x93451a84291a09) (w 0xbe439540498072 0x2bd40248871095e 0x1f5c16c80ad10e6 0x17e42a4819712ee)))) (q (q (q (w 0x22043268e7501c6 0x171c2be887510fe 0x126003860b0d76 0x1cc41c684f70075) (w 0x87201dc88110e6 0x5c5208ea30b96 0xcc36a81010032 0xec2688347001a)) (q (w 0x1f8c73a875b12f6 0x203404680ad01c6 0x1bc3ee89b30a92 0x5e375888110f2) (w 0x151c1a380330a75 0x193400b88710196 0x21d443f88810862 0x39d44bb86dd0af6))) (q (q (w 0x1aec01b804900de 0x1b0c003800f0022 0x159a00bc86f0022 0x21d415082c10982) (w 0x15e41ca86c31d02 0x1524056887f0c9a 0x2a2c00a401990de 0x191c326801910f2)) (q (w 0xa8c6cf887710fe 0x5c0038011001e 0x1fda008c82b006e 0x122c4f580ad0086) (w 0x5636088750d72 0x39fc00bc0cd10e5 0x54031804110e2 0x21d400383d70afa))))) (q (q (q (q (w 0x2b400d40158d82 0xd9c17682f310e2 0x21cc398800d1052 0x542bc8c370002) (w 0x171c1eb800710ea 0x25dc3ba86c10d7e 0x122c35c88811cea 0x21d2000c00f0022)) (q (w 0x2b43fb82350086 0xc3200ac48b13d6 0x660038d6f0816 0x21c43608875002e) (w 0x15f400a80630082 0x5624583d7000e 0x6cc1268fdf10e5 0x27ac09780ad09aa))) (q (q (w 0x38c3f18e750dba 0x2e2c3d285f905b2 0x17dc7c38a76802f 0x1a6400b8213041e) (w 0x44c43b8a8b070e 0x122c003887b002a 0x2e2c3d280e30f72 0x435f88791102)) (q (w 0x635c800f0022 0x2b742b5824d1a9d 0x1b1200acfe90072 0xe940628c4f05ae) (w 0x39d44bb825c8037 0x203c66287768067 0xde43f888110e6 0x30400d80330d7a)))) (q (q (q (w 0x2b4097801510e2 0x17e44f586dd05b2 0x171c2be80011cea 0xfba00ac011001e) (w 0x1af420d80370b1a 0x171c12e88731002 0x6c73a89770eea 0x1a402e826110e2)) (q (w 0x15f40008007002a 0xc9a00ac011001e 0xcc41c38469024a 0x10cc20d895507de) (w 0x21c4439839b1002 0x6473a877507ae 0x320c4c4802d00ba 0x1c2be80150af6))) (q (q (w 0x56000800f0022 0x30dc627869312d1 0xea4188401b89a2 0x1c176800c805b) (w 0xde05888728067 0x21400d80330245 0x30da00dc579005a 0x1a3c21f83791f4e)) (q (w 0x6c1c985ed1836 0x84c00b401b8af2 0x1af4440810f00f2 0x21ec545887514b2) (w 0x1e5443f887910ee 0x2145c587a50bf2 0x400a801b000e 0x3b0a00bc00f0022)))))) (q (q (q (q (q (w 0x296438b81650582 0x21fc43c887710f6 0x5c1c98c1b094e 0x542fc87950036) (w 0x56000800f0022 0x65c439820b0d95 0x182c43f888110ea 0x1aec73a89770b8e)) (q (w 0x335c44040178d86 0x30e4253859f10fe 0x5c2bd86bb02da 0xda00dc0e30fae) (w 0x320c43f88710032 0x39d43b580170af6 0x54000800f0036 0x10dc00640178022))) (q (q (w 0x12ea00dc2ed1ade 0x1c00d868f0d86 0x440008017002a 0xe4c25d401b801e) (w 0x5400b801b0d86 0x60008011001e 0x195412f836d0571 0x102c1e6819f001a)) (q (w 0x4415400f9ade 0x325404482de8003 0xca41c3803d0676 0x21d408183ff182e) (w 0x1344357802b193a 0x21bc6cf887b0f46 0x4673a875b0dba 0x200ac3c710fd)))) (q (q (q (w 0x1b046d940179b36 0x435780150002 0x1754275401b908e 0x305c19483870912) (w 0x21bc008887514ca 0x39d43ad887b1b3e 0x4fc00040118d5e 0xcc448e82ea805b)) (q (w 0xe1c1268ea3039e 0x21fc21484eb146a 0xb436086e10a2a 0x17e43ad82d90022) (w 0x443788811cea 0x4600d8017000e 0x3632019c06f07c5 0x299409681470952))) (q (q (w 0xde43d886f0d5e 0x21d4360876910fd 0x21cc21987a9006e 0x1d6c36e886f1b3e) (w 0x1c73a87750ed6 0x3bf400080110d5e 0xe1c07440118002 0x223c437806f01ca)) (q (w 0x21ba01bc6af0056 0x11b420883f50066 0x3a42598455070e 0x39d43ad802d0dc2) (w 0x4015813d006e 0x6e00380110036 0x39d43b580b500f5 0x411c360802b0d5e))))) (q (q (q (q (w 0x4600080110036 0x24b200dd0470001 0x8dc195800d06aa 0x13ac1d2857b061e) (w 0xb436086e10a2a 0x35bc000802b000e 0x62016c01b0022 0x15e461b80050726)) (q (w 0x40158017005a 0x77429c40058022 0x21cc0a086af0836 0x1400080110036) (w 0x4361801a8003 0x4cc43a40019056 0x3eac014400590de 0x4632283850372))) (q (q (w 0x16b453284b106ed 0x5e2418875171a 0x2b6c43d893b0009 0xd240068e7512ee) (w 0x1200dc001194a 0x1c006887b068e 0x134a002ce7512ee 0x1140a884ef0936)) (q (w 0x4ec005857b070a 0x2b6c35c8007000a 0x21c400d8001194a 0xd2450c4005852e) (w 0x129c780401b8002 0xa6000801b17fe 0xaca016cc9502a1 0xa600288030052)))) (q (q (q (w 0x40038dd70619 0xcc00580108067 0xa60148005000e 0x1401480090021) (w 0x5c4384005800e 0x4200bcd1b0023 0x5c0068011994a 0xa600280010692)) (q (w 0x46437f8a650c7d 0xe1456d81b9008a 0x1ae40008017001a 0x400880050052) (w 0x6e402c4011800a 0x76c0058dd6802f 0x402c81b9070a 0x1c0088645000a))) (q (q (w 0x191400b83848017 0x14008800b0012 0x1140164005800e 0x256409d802f03b6) (w 0x400286b9001a 0x140008e491526 0x20646fc871e800b 0x313c439400995b6)) (q (w 0x2604796887909e2 0x39d44bb88010192 0x12a005c0e30f72 0x21d40058adb170a) (w 0x1ae4003887b1102 0x1cc2008c001000a 0x35bc2fb801d1636 0x340b7813b0692))))))) (q (q (q (q (q (q (w 0x1c43a8877108e 0x1ae400880050002 0x2a008c00100aa 0x21ec44088750012) (w 0x1c68d88710d72 0x260008011000a 0x16b425887b71b61 0x211c43a8e750ed6)) (q (w 0x40048ca510e2 0x2e00780188013 0x2564438806d10e9 0x435c848b0016) (w 0x2002c009000a 0x14004c13d026e 0x82007c3c1000b 0x29f2008c57b09ba))) (q (q (w 0x17e43ca80110692 0x3c0028001000e 0xf1c423400f90f6 0x1443f800f10e2) (w 0x21d43db83fc801f 0x21c47288e750ed6 0x3c09d8ca5015a 0xe6a007c0050002)) (q (w 0x12bc1fd87270016 0x21d443f88710afa 0x44ac887b0976 0x4549800f000a) (w 0x227c2614005801e 0x24002400b8bf2 0x23b2007c6bf000b 0x2b42ab8cab1326)))) (q (q (q (w 0x213a00bc7dd0e5e 0x1cbc26980171352 0x13c405687dd1f96 0x13ac09d857b0936) (w 0x1141a48c9509de 0x40038385001a 0x761a4800c802f 0x73c17e80b710fd)) (q (w 0x2b47e585c1049a 0x435d88470276 0x5e002800f002e 0x21c4010c5ad0f6d) (w 0x5c0078d1b113e 0x1aec03040298002 0x346c44f88710052 0x400b800f000a))) (q (q (w 0x1aec01080608053 0x22e42ac896e8043 0x3f2c68d889f0052 0x14000800f002e) (w 0xa66528000802f 0xa4438889f0041 0x21d40078005002e 0x864ac8000802f)) (q (w 0x1074752402d802e 0xce00b8001005a 0x25dc5ad8adb00c9 0x1afc35d80211cea) (w 0xcc00b80050002 0xf6c43a403390ea 0x76c056802f113e 0x14ec64a80450276))))) (q (q (q (q (w 0x4003834712b2 0x20a019c033002e 0x21d201bce7512ee 0xdc56d87bd00ae) (w 0x1aec000802d001e 0x3542007c0050066 0x340d38c490752 0x409d8001018e)) (q (w 0x1afc005402d800a 0x1400080ad01a2 0x5c007802d0032 0x5c54980010276) (w 0x32002c0090002 0x32004cdeb177e 0x6c4e186c3004e 0x29ec24f80090a26))) (q (q (w 0x28840024009800a 0x298400e400b8002 0x10747528001000a 0x12004c0010012) (w 0x1b04101400f8d7a 0xdd417e800f000a 0x5e0048001003a 0xbf409d802f0405)) (q (w 0x3c0068335069a 0x2400b8e490002 0x140008ce50002 0x5e36080048013) (w 0x21e44378dff1101 0x2c07187b90d86 0x3c0038009000a 0x1b040088e088017)))) (q (q (q (w 0x2400385f90f2a 0x211a008c0050016 0x21c400b8015802a 0x14c26d40118022) (w 0x1a54056877508d2 0x4ec73a84330a02 0x21e4439881910f6 0x6e322888110e2)) (q (w 0x6c198841907e1 0x4dc056814f0c32 0x39d43b580190276 0x8400b8871001e) (w 0x140058a210022 0x1600380090002 0x5443840098052 0x1454980170012))) (q (q (w 0xe7c06a40018002 0x373c002c57500fa 0x482386b91f96 0x2400f8dce8013) (w 0x482386b91f96 0x2bc73b81308013 0xcc4249876d0dee 0x20ac69284d302ca)) (q (w 0x21c400080070aea 0x3e82386e68017 0x1f5c57886811121 0x124c3b689a70dee) (w 0x31dc1b2859f0662 0xb2c1ae81630306 0x3c2ba882b0016 0x244388bb9113e)))))) (q (q (q (q (q (w 0x1ae47e58001000e 0x7c0024009a08e 0x2635d8008800b 0x21dc059816f07a5) (w 0x2e415884710de 0x2a6a004c6bd0011 0xe9c1f0800d129e 0x3e00086bb0aea)) (q (w 0x12ec6e782c10801 0x852008c001208e 0x7ec0038af1015a 0x1af400840158002) (w 0x1ae400486bb001e 0x3e68380148013 0x411c008ced7000d 0x5600080051772))) (q (q (w 0x34bc4f48cd50879 0x4f409f81410a2a 0x4400081a90aea 0x40028bb9002a) (w 0x7ac36b807e800b 0x1bb476e8b110ef6 0xb1c16180b302de 0x367c43b800b12ca)) (q (w 0x21d4423886f1102 0x1f72008d0471056 0x1a009c0b30026 0x4600280090022) (w 0x1c341c480030395 0x7ac36c86fb055a 0x5bc76e86f11622 0xb1c05982c31e7a)))) (q (q (q (w 0x21bc6cf88770016 0x1c000882b108e 0x1c2001c5c7000a 0x21fc005c87703e2) (w 0xac35788470d82 0x1c00280110006 0x2e1c6cb81628007 0xbfc2068181053e)) (q (w 0x9cc1668b2d052a 0x40f9857513ae 0xc007882a800b 0x36200ad0470023) (w 0x144158b8d016a 0xc357802b0012 0xe00880150d82 0x411c4378035108d))) (q (q (w 0x1c0118846800b 0x21743b581b08013 0x21fc00084b51cea 0x211c5dc86c11f96) (w 0x14004802b0d5e 0xac00740059056 0xc32004c82b000a 0x7cc00382151952)) (q (w 0xc00280090002 0x2e7c63c8a1a8007 0x81431f40058896 0x1ae4532802b065a) (w 0x93448f40098002 0x22007c5f5173e 0x1c9c43d40098d7e 0x21fc260802b10de))))) (q (q (q (q (w 0xfe4398401190ea 0x4435d802b0002 0x21d4004887f0982 0x21d42588cb48013) (w 0x4435f8a648023 0x244388003161a 0x11c005401190ea 0x21c4258801110fe)) (q (w 0x211c00388750012 0x1a1a00ac6c10013 0x21dc0b785a11442 0x400380050352) (w 0x253c006400590f6 0x15d420f89290276 0x21c400586bd0352 0xc0008007000a))) (q (q (w 0x21fc004884710de 0x1600486c3002a 0x1ee4005ca211bfd 0x1c35e888101c6) (w 0x24437800310f2 0x1600486c3000a 0x2b6c6af803f00bd 0x39d43fa89771002)) (q (w 0x21fc260895910e2 0x21bc00188750022 0xcd47524009800a 0x22008c00103e6) (w 0x2c44040158d7a 0x1ee443c886f002a 0xc004801101c6 0x243618007000a)))) (q (q (q (w 0x21fc0b784848007 0x16423887b10ee 0x129c1a8822d10e9 0x21da004c00302da) (w 0x1c41588470026 0x400183d703f6 0x4602080028017 0x21c443a82750f6d)) (q (w 0xf5c0fd80111772 0x4e36080010006 0x20ac43981430e31 0x444388013000e) (w 0xbc400440118016 0x26001816d06a2 0x4e43884b5008d 0x211c008887f0012))) (q (q (w 0x400183d703f6 0x11c42340098016 0x400183d703f6 0x411c360887f096a) (w 0x12005c0090d5e 0x1abc003800b0d86 0x400183d703f6 0x2600490470d82)) (q (w 0x21d42d687b70e61 0x1ae41eb81fb1bf2 0xc02088710d82 0x93430e400b8002) (w 0x3ec220866715ba 0xc00083d703f6 0x4402388708023 0x211c2be86bd0872)))))))) (q (q (q (q (w 0x400183d703f6 0x21d2008c00b10fe 0x3ec2538731098a 0x7ec423816d036a) (w 0x38c3eb800107ae 0x443ee872f0026 0x211c0058fcb10fe 0x400183d703f6)) (q (w 0x21d473f83048017 0x1b044238001000e 0xf5c0fd86b90d7e 0x433a800b0006) (w 0x21c412680248023 0x1c6b7800f061a 0xc1eb81fb108e 0xc1443a400f8002))) (q (q (w 0x211c33a80070d82 0x1ae400083d703f6 0x5bc0f3800e8027 0x7ec42388770026) (w 0x442bb800707ae 0x400186bf0016 0x21ec2408870801f 0x7ec4238fcb000a)) (q (w 0x21fc000800307ae 0x1c0058877001e 0xcd4055800c800b 0xa9c438824d195a) (w 0x21fc3ee872f0aca 0xf5c0fd884702de 0x36aa006c0070002 0x3400280310982)))) (w 0x1c423887f10ee 0x2c0078fcb0012 0x400183d703f6 0x3))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,32),(4,158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2538730 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (w 0x409e81370011 0x0 0x0 0x0)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h76 h77 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2538730 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3903 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1113 82),Z2020,Z2789⟩,⟨⟨(R Z402 u71 71),(R (R Z4078 u32 32) u96 96),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u18 Z1290 18),Z2166,(R (R Z3096 u59 59) u64 64)⟩,⟨Z643,Z1507,Z2339,Z3495⟩,⟨Z952,(R u98 Z1840 98),Z2598,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1176 u71 71) u95 95),Z2055,Z2904⟩,⟨⟨(R u65 Z447 65),Z4123,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R (R Z2219 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨Z726,(R u63 Z1572 63),Z2368,Z3553⟩,⟨(R u18 Z985 18),Z1887,Z2652,Z3800⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4019 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,Z2093,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z530,Z4155,Z530,Z530⟩,Z1394,(R u12 Z2242 12),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u12 Z782 12),(R Z1768 u33 33),(R u63 Z2396 63),Z3637⟩,⟨Z1037,(R u34 Z1917 34),(R Z2696 u114 114),Z3831⟩⟩,⟨⟨⟨Z310,Z4055,Z310,Z310⟩,(R Z1259 u17 17),(R u34 Z2125 34),Z2992⟩,⟨(R u12 Z584 12),Z1453,(R Z2302 u61 61),Z3341⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R u128 Z2477 128),Z3706⟩,⟨(R Z1070 u81 81),(R Z1979 u55 55),Z2753,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),Z2031,(R Z2805 u114 114)⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u18 Z1303 18),Z2179,(R u128 Z3114 128)⟩,⟨Z709,Z1532,Z2344,Z3506⟩,⟨Z962,Z1854,(R (R Z2616 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3965,(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2064,Z2920⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4129,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R Z1364 u59 59),Z2224,(R u128 Z3217 128)⟩,⟨Z738,(R u98 Z1735 98),Z2375,Z3574⟩,⟨(R u82 Z1000 82),Z1894,Z2656,Z3806⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,(R Z1233 u96 96),Z2100,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,Z1403,Z2254,Z3318⟩,⟨(R u12 Z790 12),Z1778,(R u63 Z2402 63),Z3644⟩,⟨(R Z1044 u17 17),(R u98 Z1937 98),Z2706,Z3837⟩⟩,⟨⟨⟨Z317,Z4061,Z317,Z317⟩,Z1265,(R u34 Z2135 34),Z2998⟩,⟨Z620,(R Z1470 u61 61),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3445⟩,⟨Z924,(R u34 Z1811 34),(R Z2483 u111 111),Z3721⟩,⟨Z1076,Z1985,Z2761,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3917,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1135,Z2041,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4112,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),(R Z2193 u59 59),(R Z3121 u123 123)⟩,⟨(R Z718 u77 77),Z1536,Z2357,Z3525⟩,⟨(R Z967 u81 81),Z1868,Z2624,Z3774⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3971,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1188,Z2074,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u12 Z517 12),Z4135,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1370,(R u12 Z2230 12),Z3223⟩,⟨Z749,Z1746,Z2379,Z3589⟩,⟨(R u82 Z1010 82),(R Z1901 u97 97),Z2678,Z3813⟩⟩,⟨⟨⟨Z288,Z4044,Z288,Z288⟩,Z1239,Z2109,Z2969⟩,⟨⟨Z557,Z4164,Z557,Z557⟩,Z1424,Z2276,Z3324⟩,⟨Z812,Z1789,Z2450,Z3670⟩,⟨Z1053,(R u98 Z1948 98),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨Z323,(R (R Z4068 u32 32) u96 96),Z323,Z323⟩,Z1273,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨Z625,(R (R Z1494 u77 77) u95 95),Z2329,Z3463⟩,⟨Z936,(R u98 Z1826 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨(R u18 Z1087 18),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2776 u50 50),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3946 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1153 u55 55),Z2045,(R u128 Z2899 128)⟩,⟨⟨(R u65 Z434 65),Z4118,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1328 82),Z2205,Z3196⟩,⟨(R Z722 u77 77),(R u63 Z1566 63),Z2362,Z3539⟩,⟨(R u18 Z972 18),Z1880,(R (R Z2642 u119 119) u123 123),Z3791⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3977,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,(R Z2086 u33 33),Z2947⟩,⟨⟨Z524,Z4139,Z524,Z524⟩,(R (R Z1390 u95 95) u123 123),(R u12 Z2236 12),(R u128 (R u127 Z3291 127) 128)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1763,(R u63 Z2388 63),Z3620⟩,⟨Z1023,(R u34 Z1906 34),Z2682,Z3826⟩⟩,⟨⟨⟨Z305,Z4049,Z305,Z305⟩,Z1248,(R Z2116 u97 97),Z2978⟩,⟨(R Z561 u76 76),(R (R Z1445 u76 76) u96 96),Z2294,Z3333⟩,⟨(R (R Z829 u76 76) u96 96),(R Z1794 u97 97),(R Z2460 u64 64),Z3684⟩,⟨Z1063,Z1959,(R (R Z2747 u119 119) u125 125),Z3860⟩⟩,⟨⟨⟨Z393,(R (R Z4074 u32 32) u96 96),Z393,Z393⟩,(R Z1282 u81 81),(R u98 Z2158 98),Z3086⟩,⟨Z631,(R (R Z1498 u77 77) u125 125),Z2333,Z3488⟩,⟨Z948,(R u98 Z1836 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3756⟩,⟨(R u82 Z1103 82),Z2014,Z2782,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3906,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1114 82),Z2021,(R Z2800 u114 114)⟩,⟨⟨(R Z403 u71 71),Z4103,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u18 Z1293 18),Z2170,(R u128 Z3109 128)⟩,⟨Z671,Z1508,Z2341,Z3496⟩,⟨Z953,(R u98 Z1841 98),Z2604,Z3762⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1177 u95 95) u119 119),Z2057,(R u128 Z2905 128)⟩,⟨⟨(R u65 Z452 65),Z4124,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,(R (R Z2221 u111 111) u123 123),(R u128 Z3214 128)⟩,⟨Z729,(R u63 Z1573 63),Z2370,Z3559⟩,⟨(R u82 Z997 82),Z1888,Z2653,Z3801⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4025,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,Z2094,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z531,Z4156,Z531,Z531⟩,(R u12 Z1397 12),(R u12 Z2243 12),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u12 Z784 12),(R Z1769 u33 33),(R u63 Z2398 63),Z3639⟩,⟨Z1038,(R u34 Z1922 34),(R Z2697 u114 114),Z3832⟩⟩,⟨⟨⟨Z314,Z4056,Z314,Z314⟩,(R Z1260 u17 17),(R u34 Z2128 34),Z2994⟩,⟨(R u12 Z588 12),Z1455,Z2307,Z3382⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1801 34),(R u128 Z2478 128),Z3716⟩,⟨(R Z1071 u81 81),(R Z1982 u55 55),Z2755,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3913,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1121 82),Z2032,Z2859⟩,⟨⟨(R u1 Z411 1),Z4109,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1306 18),Z2185,(R u128 Z3115 128)⟩,⟨Z712,Z1533,Z2345,Z3517⟩,⟨Z963,Z1860,(R (R Z2619 u55 55) u59 59),Z3769⟩⟩,⟨⟨⟨Z173,(R (R Z3966 u32 32) u96 96),Z173,Z173⟩,Z1182,Z2065,Z2922⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4130,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R Z1366 u59 59),Z2226,(R u128 Z3218 128)⟩,⟨Z741,(R u98 Z1736 98),Z2376,Z3575⟩,⟨(R u82 Z1007 82),Z1898,Z2665,Z3808⟩⟩,⟨⟨⟨Z276,Z4039,Z276,Z276⟩,(R Z1234 u96 96),Z2102,Z2965⟩,⟨⟨Z554,Z4161,Z554,Z554⟩,(R u12 Z1404 12),Z2255,Z3319⟩,⟨(R u12 Z795 12),Z1779,Z2435,Z3651⟩,⟨(R Z1048 u17 17),(R u98 Z1938 98),Z2710,Z3839⟩⟩,⟨⟨⟨Z318,Z4063,Z318,Z318⟩,Z1267,(R u34 Z2137 34),Z3001⟩,⟨Z621,(R Z1471 u61 61),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3449⟩,⟨Z926,(R u34 Z1812 34),Z2488,Z3722⟩,⟨(R u18 Z1077 18),(R (R Z2005 u111 111) u119 119),Z2762,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3940,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1141,Z2042,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4113,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3177⟩,⟨(R Z719 u77 77),Z1546,Z2358,Z3531⟩,⟨(R Z969 u81 81),Z1872,Z2630,Z3784⟩⟩,⟨⟨⟨Z194,Z3972,Z194,Z194⟩,Z1189,Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u12 Z518 12),Z4136,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1375,Z2231,(R Z3228 u125 125)⟩,⟨Z750,Z1751,Z2380,Z3591⟩,⟨(R u82 Z1011 82),(R Z1903 u97 97),Z2679,Z3816⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4045,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1242,(R Z2112 u97 97),Z2971⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,Z1429,Z2281,Z3325⟩,⟨Z818,Z1790,(R Z2456 u64 64),Z3680⟩,⟨Z1057,(R u98 Z1949 98),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨Z353,(R (R Z4069 u32 32) u96 96),Z353,Z353⟩,Z1274,(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨Z626,(R (R Z1495 u95 95) u125 125),Z2330,Z3464⟩,⟨Z937,(R u98 Z1827 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3738⟩,⟨(R u18 Z1089 18),(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2778 u50 50),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1154 u55 55),Z2046,(R u128 Z2900 128)⟩,⟨⟨(R u65 Z440 65),Z4119,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2211,(R (R Z3198 u61 61) u64 64)⟩,⟨Z723,(R u63 Z1568 63),Z2363,Z3540⟩,⟨(R u18 Z974 18),Z1881,(R (R Z2645 u119 119) u123 123),Z3793⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3979,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,(R Z2088 u33 33),Z2948⟩,⟨⟨Z525,Z4140,Z525,Z525⟩,(R Z1391 u123 123),(R u12 Z2239 12),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),Z1764,(R u63 Z2390 63),Z3632⟩,⟨Z1025,(R u34 Z1910 34),Z2683,Z3828⟩⟩,⟨⟨⟨Z307,(R (R Z4050 u32 32) u96 96),Z307,Z307⟩,Z1251,Z2117,(R Z2989 u50 50)⟩,⟨(R Z562 u76 76),(R (R Z1446 u76 76) u96 96),(R Z2297 u61 61),Z3335⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1795 u97 97),(R u128 Z2473 128),Z3686⟩,⟨Z1064,Z1962,(R (R Z2748 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z399,(R (R Z4075 u32 32) u96 96),Z399,Z399⟩,(R Z1285 u81 81),(R u98 Z2160 98),(R (R Z3092 u59 59) u64 64)⟩,⟨Z632,(R (R (R Z1499 u77 77) u95 95) u125 125),Z2335,Z3489⟩,⟨Z949,(R u98 Z1837 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3758⟩,⟨(R u82 Z1107 82),Z2016,Z2783,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3908,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1115 82),Z2025,(R Z2802 u114 114)⟩,⟨⟨(R Z404 u71 71),Z4104,(R Z404 u71 71),(R Z404 u71 71)⟩,(R u18 Z1297 18),Z2172,(R u128 Z3110 128)⟩,⟨Z674,Z1509,Z2342,Z3500⟩,⟨Z960,Z1850,Z2610,Z3763⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2058,(R Z2908 u119 119)⟩,⟨⟨(R Z455 u77 77),Z4127,(R Z455 u77 77),(R Z455 u77 77)⟩,Z1355,(R (R Z2222 u111 111) u123 123),(R u128 Z3215 128)⟩,⟨Z735,(R u34 Z1719 34),Z2371,Z3560⟩,⟨(R u82 Z998 82),Z1892,Z2654,Z3803⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4034,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1230 u96 96),Z2096,(R Z2962 u123 123)⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,Z1398,Z2250,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z786,(R Z1770 u33 33),(R u63 Z2399 63),Z3641⟩,⟨Z1039,(R u98 Z1932 98),(R Z2699 u114 114),Z3833⟩⟩,⟨⟨⟨Z315,Z4059,Z315,Z315⟩,Z1262,(R u34 Z2131 34),Z2995⟩,⟨(R u12 Z590 12),Z1464,(R (R Z2323 u111 111) u125 125),Z3385⟩,⟨Z917,(R u34 Z1802 34),(R u128 Z2480 128),Z3718⟩,⟨(R Z1072 u81 81),(R Z1983 u55 55),Z2756,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3914,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1129,Z2039,Z2871⟩,⟨⟨(R u1 Z417 1),Z4110,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1308 18),(R Z2191 u59 59),(R u128 Z3116 128)⟩,⟨Z713,Z1534,Z2354,Z3521⟩,⟨(R Z964 u81 81),Z1866,(R (R Z2620 u55 55) u59 59),Z3771⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,Z1185,Z2067,Z2932⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,(R Z1367 u59 59),Z2228,(R u128 Z3219 128)⟩,⟨Z747,(R u98 Z1739 98),Z2377,Z3578⟩,⟨(R u82 Z1008 82),(R Z1899 u97 97),(R Z2670 u50 50),Z3809⟩⟩,⟨⟨⟨Z282,Z4040,Z282,Z282⟩,Z1235,Z2103,Z2966⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,(R u12 Z1410 12),Z2257,Z3321⟩,⟨Z805,Z1780,Z2446,Z3661⟩,⟨Z1051,(R u98 Z1942 98),(R (R Z2721 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z319,Z4064,Z319,Z319⟩,Z1268,(R u98 Z2145 98),(R Z3013 u114 114)⟩,⟨Z622,(R Z1473 u61 61),(R (R Z2327 u77 77) u125 125),Z3460⟩,⟨Z934,(R u34 Z1813 34),Z2499,Z3724⟩,⟨(R u18 Z1081 18),(R (R Z2006 u71 71) u111 111),Z2767,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3944,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1146,Z2043,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3194⟩,⟨(R Z720 u77 77),(R Z1548 u96 96),Z2359,Z3536⟩,⟨Z970,(R Z1875 u33 33),Z2636,Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3975,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1192,Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u12 Z519 12),Z4137,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1381,(R u12 Z2233 12),(R u63 Z3246 63)⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),Z1752,Z2381,Z3596⟩,⟨(R u82 Z1012 82),(R Z1904 u97 97),Z2680,Z3817⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4046,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1245,(R Z2114 u97 97),Z2972⟩,⟨⟨(R Z559 u76 76),Z4167,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1441 u76 76) u96 96),Z2283,Z3327⟩,⟨(R (R Z826 u76 76) u96 96),Z1791,(R Z2458 u64 64),Z3682⟩,⟨Z1058,(R u98 Z1950 98),Z2736,Z3854⟩⟩,⟨⟨⟨Z357,(R (R Z4070 u32 32) u96 96),Z357,Z357⟩,Z1277,(R u98 Z2154 98),Z3071⟩,⟨Z628,(R (R (R Z1496 u77 77) u95 95) u125 125),Z2331,Z3465⟩,⟨(R Z940 u17 17),(R u98 Z1828 98),Z2525,Z3739⟩,⟨(R u18 Z1094 18),Z2011,(R Z2779 u50 50),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3951,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1155 u55 55),Z2047,(R u128 Z2902 128)⟩,⟨⟨(R u65 Z441 65),Z4120,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨Z724,(R u63 Z1569 63),Z2364,Z3542⟩,⟨(R u18 Z981 18),Z1882,(R (R Z2646 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3980,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,(R Z2089 u33 33),Z2958⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,(R (R Z1392 u95 95) u123 123),Z2240,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z777,Z1765,(R u63 Z2392 63),Z3633⟩,⟨Z1027,(R u34 Z1911 34),Z2692,Z3829⟩⟩,⟨⟨⟨Z308,Z4053,Z308,Z308⟩,Z1254,(R u34 Z2119 34),(R Z2990 u50 50)⟩,⟨(R Z563 u76 76),Z1447,(R Z2299 u61 61),Z3337⟩,⟨(R u82 Z906 82),(R Z1796 u97 97),(R u128 Z2475 128),Z3690⟩,⟨Z1065,Z1965,(R (R Z2750 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R Z400 u71 71),(R (R Z4076 u32 32) u96 96),(R Z400 u71 71),(R Z400 u71 71)⟩,(R Z1286 u81 81),(R u98 Z2161 98),(R (R Z3093 u59 59) u64 64)⟩,⟨Z633,Z1500,Z2336,Z3491⟩,⟨Z950,(R u98 Z1838 98),Z2594,Z3759⟩,⟨(R u82 Z1108 82),Z2018,Z2787,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3909,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1119 82),Z2028,(R Z2804 u114 114)⟩,⟨⟨Z405,Z4105,Z405,Z405⟩,(R u18 Z1299 18),Z2174,Z3113⟩,⟨Z681,Z1510,Z2343,Z3505⟩,⟨Z961,Z1852,(R (R Z2615 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2063,Z2912⟩,⟨⟨Z492,Z4128,Z492,Z492⟩,(R Z1363 u59 59),Z2223,(R u128 Z3216 128)⟩,⟨Z736,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2374,Z3572⟩,⟨(R u82 Z999 82),Z1893,Z2655,Z3805⟩⟩,⟨⟨⟨(R (R Z244 u71 71) u77 77),(R (R Z4035 u32 32) u96 96),(R (R Z244 u71 71) u77 77),(R (R Z244 u71 71) u77 77)⟩,(R Z1232 u96 96),Z2097,(R Z2963 u125 125)⟩,⟨⟨Z550,Z4158,Z550,Z550⟩,(R u12 Z1402 12),Z2252,Z3317⟩,⟨(R u12 Z788 12),Z1777,(R u63 Z2401 63),Z3642⟩,⟨Z1043,(R u98 Z1936 98),Z2700,Z3835⟩⟩,⟨⟨⟨Z316,Z4060,Z316,Z316⟩,Z1264,(R u34 Z2134 34),Z2997⟩,⟨Z619,(R Z1469 u61 61),(R (R Z2324 u77 77) u111 111),Z3439⟩,⟨Z922,(R u34 Z1810 34),(R u128 Z2481 128),Z3719⟩,⟨(R Z1074 u81 81),(R Z1984 u55 55),Z2757,Z3875⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z1132,Z2040,Z2872⟩,⟨⟨(R u1 Z420 1),Z4111,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),Z2192,Z3117⟩,⟨Z717,Z1535,Z2356,Z3524⟩,⟨(R Z966 u81 81),Z1867,Z2623,Z3773⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3970,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1186,Z2070,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u12 Z513 12),Z4132,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1369,Z2229,Z3222⟩,⟨Z748,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2378,Z3579⟩,⟨(R u82 Z1009 82),(R Z1900 u97 97),(R Z2673 u50 50),Z3810⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,Z1236,Z2106,Z2968⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,(R u12 Z1414 12),(R Z2275 u76 76),Z3323⟩,⟨Z807,Z1781,Z2448,Z3665⟩,⟨Z1052,(R u98 Z1943 98),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨Z320,(R (R Z4067 u32 32) u96 96),Z320,Z320⟩,Z1271,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨Z624,Z1478,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3462⟩,⟨Z935,(R u34 Z1815 34),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨(R u18 Z1083 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z2768,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3945,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1151 u55 55),Z2044,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4115,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1325 82),Z2200,Z3195⟩,⟨(R Z721 u77 77),(R Z1552 u96 96),Z2361,Z3538⟩,⟨(R u18 Z971 18),(R Z1877 u33 33),(R (R Z2641 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1198,Z2080,Z2946⟩,⟨⟨(R u12 Z522 12),Z4138,(R u12 Z522 12),(R u12 Z522 12)⟩,(R (R Z1389 u95 95) u123 123),Z2235,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),Z1754,(R u63 Z2385 63),Z3613⟩,⟨Z1021,Z1905,Z2681,Z3823⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4048,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1247,(R Z2115 u97 97),Z2977⟩,⟨(R Z560 u76 76),(R (R Z1443 u76 76) u96 96),Z2285,Z3328⟩,⟨(R (R Z828 u76 76) u96 96),Z1792,(R Z2459 u64 64),Z3683⟩,⟨Z1059,Z1958,Z2745,Z3858⟩⟩,⟨⟨⟨Z363,(R (R Z4073 u32 32) u96 96),Z363,Z363⟩,Z1280,(R u98 Z2157 98),Z3085⟩,⟨Z630,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2332,Z3467⟩,⟨(R Z941 u17 17),(R u98 Z1829 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3745⟩,⟨Z1100,Z2013,Z2781,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3952,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1156,Z2052,(R u128 Z2903 128)⟩,⟨⟨(R u65 Z446 65),Z4122,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R Z2218 u111 111),(R (R Z3200 u61 61) u64 64)⟩,⟨Z725,(R u63 Z1571 63),Z2365,Z3543⟩,⟨(R u18 Z983 18),Z1886,Z2647,Z3799⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4017,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,Z2091,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,(R (R Z1393 u95 95) u123 123),(R u12 Z2241 12),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u12 Z778 12),Z1766,(R u63 Z2394 63),Z3635⟩,⟨Z1032,(R u34 Z1916 34),Z2693,Z3830⟩⟩,⟨⟨⟨Z309,Z4054,Z309,Z309⟩,(R Z1256 u17 17),(R u34 Z2122 34),(R Z2991 u50 50)⟩,⟨(R u12 Z575 12),Z1452,(R Z2300 u61 61),Z3339⟩,⟨(R u82 Z907 82),Z1799,Z2476,Z3697⟩,⟨Z1069,Z1971,(R (R Z2752 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R Z401 u71 71),(R (R Z4077 u32 32) u96 96),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1288,(R u98 Z2163 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z634,Z1506,Z2337,Z3493⟩,⟨Z951,(R u98 Z1839 98),Z2597,Z3760⟩,⟨(R u82 Z1109 82),Z2019,Z2788,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
