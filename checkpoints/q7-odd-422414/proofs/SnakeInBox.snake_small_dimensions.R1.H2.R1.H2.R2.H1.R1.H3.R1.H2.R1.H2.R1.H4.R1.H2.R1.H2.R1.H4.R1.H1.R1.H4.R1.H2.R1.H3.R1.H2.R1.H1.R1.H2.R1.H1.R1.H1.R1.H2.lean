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
private def s2538828 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1753174) (lf 155655) (lf 155655)) (lf 11142112670088899641358) (lf 63228026183699) (lf 66528306159701)) (node (lf 936836693155217544) (lf 11437260579666835947542) (lf 8120967257) (lf 3162383)) (node (lf 14698373267) (lf 47834058006599) (lf 53332555800609) (lf 3473751)) (node (lf 127005875364007) (lf 6241787981) (lf 130307900137643) (lf 3506559))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 1744981) (lf 1693419988130267224)) (node (lf 14161436819) (lf 66524279136297) (lf 14832853195) (lf 3326245)) (node (lf 14832345229) (lf 127007486173319) (lf 194620672491619) (lf 3514795)) (node (lf 12416589993) (lf 44535523139599) (lf 13429734148749316948012) (lf 100066027552796))) (node (node (node (lf 11476770955) (lf 131956428636256) (lf 11476770955) (lf 11476770955)) (lf 100617462112403) (lf 48934106587207) (lf 1711436585662906428)) (node (lf 47832446984199) (lf 12685107379) (lf 123709890978005) (lf 3424567)) (node (lf 53328528793629) (lf 14564335817) (lf 127008828350631) (lf 3309933)) (node (lf 129204361732267) (lf 44535523155985) (lf 1657386792527921232) (lf 117658348077086))) (node (node (node (lf 43432789794827) (lf 138555109113976) (lf 43432789794827) (lf 43432789794827)) (lf 7852204085) (lf 118211594469526) (lf 1974497)) (node (lf 10330573028833030750228) (lf 139100906021021) (lf 9298167940976811344028) (lf 3162439)) (node (lf 1482921) (lf 120410416455883) (lf 132506789404841) (lf 3252619)) (node (lf 90673421238059478307651596) (lf 132506252353743) (lf 1666395641519816786) (lf 123157516910646)))) (node (node (node (node (lf 1204363) (lf 1917034) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 133605092925651) (lf 13724936101522781667380)) (node (lf 1204243) (lf 101717107957911) (lf 123709622509769) (lf 3490077)) (node (lf 981886983952629906) (lf 56630151012359) (lf 12986944728738600517664) (lf 3391835)) (node (lf 1035923583082487942) (lf 14027432139) (lf 1062978719843958954) (lf 100065222246416))) (node (node (node (lf 1140924423) (lf 128657222615126) (lf 1140924423) (lf 1140924423)) (lf 1080961228892078224) (lf 6241853525) (lf 16712114393)) (node (lf 2080563219) (lf 136901614297269) (lf 53332555817045) (lf 3309867)) (node (lf 18144022421519) (lf 1035945575462789254) (lf 15705358563) (lf 3309923)) (node (lf 15637881001) (lf 12322848423588720623630) (lf 132507057873069) (lf 117658213859356))) (node (node (node (lf 86321394720907) (lf 128658296356966) (lf 86321394720907) (lf 86321394720907)) (lf 102816619585683) (lf 12617996333166656897094) (lf 16980549821)) (node (lf 100615985488007) (lf 1548349) (lf 139103053766869) (lf 3359035)) (node (lf 2214830097) (lf 15638012041) (lf 127558852591782) (lf 3441009)) (node (lf 129205167055019) (lf 53331750412305) (lf 16175177937) (lf 128653464518686))) (node (node (lf 43433863536647) (lf 12148170901) (lf 5973401685) (lf 3195139)) (node (lf 12550660253) (lf 4228341791) (lf 6510338139) (lf 3342667)) (node (lf 30239724216359) (lf 120410282221707) (lf 1080992019110232232) (lf 3506553)) (node (lf 15906218155) (lf 123709085524113) (lf 134706483716307) (lf 136351656640566)))) (node (node (node (node (lf 2617368583) (lf 2064508) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 133605361377491) (lf 136905641320629)) (node (lf 5570224147) (lf 101167352135846) (lf 1794139) (lf 3440927)) (node (lf 1286173) (lf 12027736550504451858438) (lf 15101304993) (lf 3539291)) (node (lf 3825541159) (lf 14832771277) (lf 1941613) (lf 119856431841296))) (node (node (node (lf 109962438189190) (lf 123159932829786) (lf 109962438189190) (lf 109962438189190)) (lf 32439284424723) (lf 14564368595) (lf 16712016057)) (node (lf 5838725143) (lf 136351858475176) (lf 68725718605909) (lf 3457327)) (node (lf 10551960982613844549646) (lf 5973352521) (lf 57731273482279) (lf 3424615)) (node (lf 32438747504683) (lf 114363102478534) (lf 1135039063399416012) (lf 128653330300956))) (node (node (node (lf 918828892453707914) (lf 138553901154406) (lf 918828892453707914) (lf 918828892453707914)) (lf 837769598330101906) (lf 119311441748167) (lf 1139544861982818492)) (node (lf 819742003734659206) (lf 68723570860077) (lf 139103053766813) (lf 3162431)) (node (lf 88521357631633) (lf 58829174317131) (lf 62129454243913) (lf 3539313)) (node (lf 1053937981860438154) (lf 62128917192721) (lf 16175145137) (lf 138549069316126))) (node (node (lf 1187857) (lf 16443220149) (lf 66526426882121) (lf 3293443)) (node (lf 12550643851) (lf 11732412989545260630046) (lf 6376087639) (lf 3457359)) (node (lf 10847144907794660253702) (lf 129207314768011) (lf 59930565173323) (lf 3391869)) (node (lf 15906349229) (lf 8855446076609772716176) (lf 134156727894226) (lf 119859250413626)))) (node (node (node (node (lf 4765048839) (lf 126457662455886) (lf 4765048839) (lf 4765048839)) (lf 11215841098488869093392) (lf 981902380739747986) (lf 1117027414004367540)) (node (lf 12013723795) (lf 100617260679318) (lf 1558297154291458122) (lf 3178789)) (node (lf 12684894365) (lf 127008023060679) (lf 15101206689) (lf 3408225)) (node (lf 11879653543) (lf 15906480269) (lf 68726792478797) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 136354072559706) (lf 2885804043) (lf 2885804043)) (lf 11289668611578937106450) (lf 14832836821) (lf 68727329366109)) (node (lf 47832446984211) (lf 11584834534455804051498) (lf 68725987057749) (lf 3162419)) (node (lf 10738720918) (lf 14027399367) (lf 1612345298024710182) (lf 3359083)) (node (lf 58827831861259) (lf 13893189830) (lf 1974385) (lf 100066161770526))) (node (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 3825639475) (lf 972895731106496662) (lf 2072817)) (node (lf 963870386419851398) (lf 103916399665309) (lf 139103053717661) (lf 3195205)) (node (lf 123156108132508) (lf 58829174300683) (lf 66528037642313) (lf 3178869)) (node (lf 7315234859) (lf 114912858316945) (lf 1990771) (lf 1490998))) (node (node (lf 97317584773257) (lf 31339772796951) (lf 6510288981) (lf 3482023)) (node (lf 14698143891) (lf 1745097) (lf 6376054815) (lf 3342675)) (node (lf 127005338443943) (lf 1053962173398212746) (lf 1630362445917470762) (lf 3383707)) (node (lf 26941189316623) (lf 63228026200147) (lf 1099011914909499570) (lf 131953878499386))))) (node (node (node (node (node (lf 141838208024582) (lf 1785946) (lf 141838208024582) (lf 141838208024582)) (lf 11142112669538808283150) (lf 12470512451469814947858) (lf 68727597867093)) (node (lf 936845489248239752) (lf 11437260579666835849238) (lf 8120901705) (lf 3211535)) (node (lf 14698373259) (lf 56630687899719) (lf 53332555735073) (lf 3490135)) (node (lf 127005338427527) (lf 7315529805) (lf 129207851638955) (lf 3539327))) (node (node (node (lf 13355901063) (lf 138552290541646) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 5973385299) (lf 1693419988130267192)) (node (lf 1946329107) (lf 8120639543) (lf 14698569931) (lf 3211559)) (node (lf 14832607389) (lf 127008023044231) (lf 194621209362531) (lf 3539297)) (node (lf 11879653513) (lf 44535523106831) (lf 13429788191944845393964) (lf 102265050841116))) (node (node (node (lf 1400971) (lf 133055940280416) (lf 1400971) (lf 1400971)) (lf 133602945179827) (lf 48934106587159) (lf 1711436585126035516)) (node (lf 100615985488019) (lf 12685107371) (lf 123709890977997) (lf 3473719)) (node (lf 2214846481) (lf 15638077641) (lf 127558852821190) (lf 3285391)) (node (lf 102815948431499) (lf 53331750412361) (lf 1657386792527921200) (lf 119857371365406))) (node (node (lf 43433863536651) (lf 7852236853) (lf 1777753) (lf 138555110064352)) (node (lf 10330573028833030750216) (lf 1135011022027194524) (lf 9298167940976811278492) (lf 3211591)) (node (lf 1482925) (lf 129206509478091) (lf 136904835915977) (lf 3375481)) (node (lf 11879686315) (lf 123709085573265) (lf 1666395641519816754) (lf 126456051843126)))) (node (node (node (node (lf 9799024774) (lf 1966192) (lf 9799024774) (lf 9799024774)) (lf 11812593834) (lf 118211795902611) (lf 13724936103172250435636)) (node (lf 1543675923) (lf 101717107859607) (lf 136904298930391) (lf 3522845)) (node (lf 981886983952629898) (lf 56630687883271) (lf 12986944728738600452128) (lf 3440987)) (node (lf 1035927981128999046) (lf 14832738507) (lf 129758144315562) (lf 102264245534736))) (node (node (node (lf 4899086345) (lf 131955757547606) (lf 4899086345) (lf 4899086345)) (lf 1466419) (lf 7852466261) (lf 16712114361)) (node (lf 5838659603) (lf 136901614297257) (lf 53332555817037) (lf 3457325)) (node (lf 34636696838159) (lf 5436416071) (lf 16242229475) (lf 3342691)) (node (lf 15637749897) (lf 12322848423588720590862) (lf 139104127639757) (lf 119857237147676))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 133603213631667) (lf 12617996333166656897046) (lf 16980484317)) (node (lf 118208171532423) (lf 33539064504349) (lf 121510733455517) (lf 3391803)) (node (lf 6509830173) (lf 8560262142083443769480) (lf 127008761233574) (lf 3457393)) (node (lf 129204361715851) (lf 62127843434513) (lf 16175177905) (lf 131951999451166))) (node (node (lf 43433863667727) (lf 16443154611) (lf 53332287348809) (lf 3227907)) (node (lf 14698143901) (lf 4228309039) (lf 6510338135) (lf 3359055)) (node (lf 30239724199943) (lf 129207314800843) (lf 1117020816129196200) (lf 3187075)) (node (lf 12685025453) (lf 132506252353681) (lf 134706483716275) (lf 138550679928886)))) (node (node (node (node (lf 4764852231) (lf 117661569302606) (lf 4764852231) (lf 4764852231)) (lf 62125695688749) (lf 120410953375891) (lf 139104664576213)) (node (lf 5570453523) (lf 101167352135830) (lf 51133398278219) (lf 3473695)) (node (lf 10478164982626875768844) (lf 118211393167559) (lf 15101272273) (lf 3244381)) (node (lf 7046766631) (lf 15906513101) (lf 68727060930667) (lf 123154966773776))) (node (node (node (lf 109962438246537) (lf 126458467762266) (lf 109962438246537) (lf 109962438246537)) (lf 63225878470707) (lf 14832804051) (lf 16711884985)) (node (lf 5838921751) (lf 136351858458792) (lf 68725718605901) (lf 3506479)) (node (lf 86441664369572614550765582) (lf 7047094345) (lf 1612345848116297798) (lf 3457383)) (node (lf 58827831877675) (lf 114363102478534) (lf 1135039063399415980) (lf 131951865233436))) (node (node (node (lf 17043571204107) (lf 131957099724906) (lf 17043571204107) (lf 17043571204107)) (lf 1089971177462849682) (lf 119311441748119) (lf 778303)) (node (lf 963857191810515078) (lf 68723570860061) (lf 123709890928797) (lf 3350935)) (node (lf 123705863954589) (lf 58829979623499) (lf 62129454243881) (lf 3391859)) (node (lf 1053944578930204810) (lf 101553901350691461298487368) (lf 132506789224625) (lf 100067235512366))) (node (node (lf 44531361898509) (lf 9002857885867424759956) (lf 5973401673) (lf 3326211)) (node (lf 14698127499) (lf 630857) (lf 6376087631) (lf 3490127)) (node (lf 10847144912192706764806) (lf 981897982156300426) (lf 59930565173291) (lf 3416479)) (node (lf 15906218125) (lf 1728595) (lf 134156727894194) (lf 123157785346106)))) (node (node (node (node (lf 10134560903) (lf 128656685744206) (lf 10134560903) (lf 10134560903)) (lf 97318524526737) (lf 1089988771796639890) (lf 1135043461982617780)) (node (lf 14161207443) (lf 1515577) (lf 1558297154224275530) (lf 3195173)) (node (lf 14832378013) (lf 118210990497927) (lf 1013430876934635680) (lf 3440993)) (node (lf 12416524455) (lf 8707854109071898132620) (lf 68726792478765) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 138553095848026) (lf 5033287691) (lf 5033287691)) (lf 11289920813158069854226) (lf 16443449557) (lf 68727329235005)) (node (lf 30238650327047) (lf 1414164371881812018) (lf 68725987057741) (lf 3277107)) (node (lf 1318945) (lf 14564270279) (lf 128108608643271) (lf 3391851)) (node (lf 10994520702001000833034) (lf 1712209) (lf 62129722695761) (lf 102265185058846))) (node (node (node (lf 43432789811215) (lf 136355548954736) (lf 43432789811215) (lf 43432789811215)) (lf 4094074931) (lf 118761685926038) (lf 2072801)) (node (lf 5972877333) (lf 139100906021045) (lf 139103053652125) (lf 3227973)) (node (lf 123156108116112) (lf 58829979607051) (lf 66528037642281) (lf 3277173)) (node (lf 4094042157) (lf 123709085573321) (lf 64329148555347) (lf 113261912113206))) (node (node (lf 114910844559497) (lf 34638307680295) (lf 8120901717) (lf 3514795)) (node (lf 12550660235) (lf 1745101) (lf 6375989279) (lf 3359063)) (node (lf 100616656707719) (lf 5436448843) (lf 1630362445917274154) (lf 3408255)) (node (lf 25841409253391) (lf 63228026216531) (lf 133605831098546) (lf 136351925076026))))) (node (node (node (node (node (lf 1138823) (lf 1835104) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 12470512453668838203410) (lf 68727597867061)) (node (lf 936845490254913676) (lf 11437260579116744491030) (lf 123709622509781) (lf 3244303)) (node (lf 837756402579685514) (lf 56630687948871) (lf 53332287299617) (lf 3539287)) (node (lf 127005875298439) (lf 5436448781) (lf 129758144512202) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 6241820755) (lf 1693419988130136120)) (node (lf 116560313360530) (lf 8120639541) (lf 120960977617098) (lf 3326247)) (node (lf 8117414157133615890572) (lf 963883583378350214) (lf 194621209395299) (lf 3162467)) (node (lf 15637815465) (lf 43435743043599) (lf 139104396091627) (lf 1277980))) (node (node (node (lf 1663115) (lf 136354475212896) (lf 1663115) (lf 1663115)) (lf 133603213615283) (lf 48934106488855) (lf 16980549869)) (node (lf 118208171532435) (lf 12550824107) (lf 139103322218715) (lf 3506487)) (node (lf 6509830175) (lf 15638143177) (lf 127558852821158) (lf 3375473)) (node (lf 129205167038635) (lf 44535523123217) (lf 1657386792527724592) (lf 123155906297886))) (node (node (lf 25840603750407) (lf 12416622771) (lf 53332287348821) (lf 3162371)) (node (lf 10671595667) (lf 4228341815) (lf 9298154428528259072156) (lf 3342663)) (node (lf 12081004712) (lf 113813212455051) (lf 136904835915945) (lf 3424633)) (node (lf 12684992683) (lf 132505178595473) (lf 1666395641519685682) (lf 128655075131446)))) (node (node (node (node (lf 1105927) (lf 1982578) (lf 1105927) (lf 1105927)) (lf 11812593830) (lf 133605361361107) (lf 139104933028083)) (node (lf 3422724115) (lf 100617327796375) (lf 136903762043081) (lf 3359007)) (node (lf 981886983818330250) (lf 12027664488512367419398) (lf 12986944728738332016672) (lf 3473755)) (node (lf 1035927981531652230) (lf 15906480331) (lf 1062978719843958954) (lf 1179664))) (node (node (node (lf 92918464454791) (lf 136353804124246) (lf 92918464454791) (lf 92918464454791)) (lf 32439284441139) (lf 7852499029) (lf 136905641107641)) (node (lf 2080563207) (lf 101717040857256) (lf 68725987057755) (lf 3359023)) (node (lf 10551960966121102950414) (lf 5973286983) (lf 16242262243) (lf 3359079)) (node (lf 8560118009301034123400) (lf 12322848423038629232654) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 133602945163411) (lf 12617996333166656798742) (lf 16980353213)) (node (lf 118209782210711) (lf 68723570860085) (lf 139103053766861) (lf 3506491)) (node (lf 53328528777233) (lf 1663051) (lf 1908841) (lf 3482023)) (node (lf 129205167022219) (lf 62128917192781) (lf 132507057660081) (lf 133051511095326))) (node (node (lf 81605370651179753903570950) (lf 12685090997) (lf 66526963769431) (lf 3260675)) (node (lf 12550643859) (lf 4228309023) (lf 6510338127) (lf 3408207)) (node (lf 56628540203047) (lf 120410416439435) (lf 1117024664621220008) (lf 3219847)) (node (lf 11879686285) (lf 8855446076609906966672) (lf 134706483585203) (lf 1523770)))) (node (node (node (node (lf 2617434119) (lf 119860592590926) (lf 2617434119) (lf 2617434119)) (lf 62125695688745) (lf 133605092909203) (lf 139104664576181)) (node (lf 1220755) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3490079)) (node (lf 10478164998020239958036) (lf 127007486189767) (lf 123709622460577) (lf 3318163)) (node (lf 3825606697) (lf 15906611405) (lf 62129722712141) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 128657491050586) (lf 1138699) (lf 1138699)) (lf 63225610002451) (lf 16443416787) (lf 1121530463204868280)) (node (lf 30238650327059) (lf 1531963) (lf 51133398229021) (lf 3522863)) (node (lf 10551960982613777367054) (lf 7047159881) (lf 1612345848116297766) (lf 3506535)) (node (lf 32438747488267) (lf 13960339658) (lf 1135037413930401964) (lf 136349911810076))) (node (node (node (lf 43431850270731) (lf 136355146301546) (lf 43431850270731) (lf 43431850270731)) (lf 1089973376486105234) (lf 118211661586583) (lf 25636356158)) (node (lf 963870386419851410) (lf 68723570810909) (lf 123709890863261) (lf 3547567)) (node (lf 123705863954577) (lf 58829979639883) (lf 66527500755017) (lf 3424627)) (node (lf 3288703019) (lf 123709085573325) (lf 16174948529) (lf 1425454))) (node (node (lf 44533509398543) (lf 1499191) (lf 8120901719) (lf 3350935)) (node (lf 14698373277) (lf 178126521466952) (lf 6376087583) (lf 3211601)) (node (lf 100617059377319) (lf 1053955576194228362) (lf 59930564976683) (lf 3506557)) (node (lf 1433647) (lf 50033618231379) (lf 134156727763122) (lf 126456320278586)))) (node (node (node (node (lf 11208302727) (lf 131955220676686) (lf 11208302727) (lf 11208302727)) (lf 132503030849709) (lf 1089990970819895442) (lf 2039929)) (node (lf 1466515) (lf 66524279136309) (lf 121510733439179) (lf 3260709)) (node (lf 14832345237) (lf 127008023109831) (lf 1859683) (lf 3473761)) (node (lf 11342766217) (lf 1695823) (lf 68727060930637) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 126458870415456) (lf 5033517067) (lf 5033517067)) (lf 11289920815357093109778) (lf 16443482325) (lf 1711436585663037532)) (node (lf 47830836371463) (lf 1414164371881812010) (lf 68725987057693) (lf 3309875)) (node (lf 2214846493) (lf 15638012103) (lf 128108608643239) (lf 3457387)) (node (lf 102816082665643) (lf 53331750412365) (lf 62129722695729) (lf 1294366))) (node (node (node (lf 43433863553039) (lf 138554572243056) (lf 43433863553039) (lf 43433863553039)) (lf 7852171315) (lf 972895731106496662) (lf 2040049)) (node (lf 5973155863) (lf 103916399599773) (lf 9298167940976811344076) (lf 3293509)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 13282160193960348811304) (lf 3309941)) (node (lf 7315267629) (lf 132505178595529) (lf 64329148424243) (lf 117659958689846))) (node (node (lf 114910844690577) (lf 30239992635415) (lf 66526963769417) (lf 3547567)) (node (lf 14698143883) (lf 14228750536) (lf 1843297) (lf 3408215)) (node (lf 127005875314855) (lf 6241755211) (lf 13355929156955920744490) (lf 3441023)) (node (lf 11142112670088899674150) (lf 50033618214931) (lf 2007157) (lf 138550948364346))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 120410953392339) (lf 13724918087124272185396)) (node (lf 936845490254913672) (lf 101717107957927) (lf 136903762043093) (lf 3522841)) (node (lf 981871590655541386) (lf 47834057990151) (lf 12986944728738600517712) (lf 3359067)) (node (lf 819750800968704134) (lf 7315628109) (lf 129758144512170) (lf 86871082516496))) (node (node (node (lf 891803995751907463) (lf 123159664394326) (lf 891803995751907463) (lf 891803995751907463)) (lf 1080961229026328744) (lf 7852433491) (lf 1693419987324829752)) (node (lf 1237015) (lf 8120639529) (lf 1810525) (lf 3162411)) (node (lf 1302559) (lf 1035941177416278150) (lf 133606435250403) (lf 3260771)) (node (lf 12416524425) (lf 12322848423588720623686) (lf 132507057873101) (lf 113260167282716))) (node (node (node (lf 13624500363) (lf 138553498501216) (lf 13624500363) (lf 13624500363)) (lf 133602810945683) (lf 47834326425623) (lf 16980549853)) (node (lf 118209782145171) (lf 103366643826858) (lf 123709890977949) (lf 3522871)) (node (lf 53328528793617) (lf 14564270217) (lf 1044962122311188646) (lf 3408241)) (node (lf 102816082649227) (lf 62128917192783) (lf 1657386792259289136) (lf 126454441230366))) (node (node (lf 43432789794823) (lf 12685058227) (lf 66526426882133) (lf 3187075)) (node (lf 10671595659) (lf 4228341807) (lf 9298167940976408625308) (lf 3162443)) (node (lf 1368103) (lf 129207314784459) (lf 128108608430249) (lf 3449251)) (node (lf 11611234445) (lf 123709085556881) (lf 1666395090623021106) (lf 131953610063926)))) (node (node (node (node (lf 1543626759) (lf 2031736) (lf 1543626759) (lf 1543626759)) (lf 11745444006) (lf 133604958691475) (lf 136905641320661)) (node (lf 3422740499) (lf 828762948696850582) (lf 1117015867454554312) (lf 3408159)) (node (lf 981886983952547978) (lf 12027736546106405347334) (lf 15101305049) (lf 3490139)) (node (lf 3288670247) (lf 13758980237) (lf 129207784521898) (lf 113259361976336))) (node (node (node (lf 110510650499207) (lf 138552827412566) (lf 110510650499207) (lf 110510650499207)) (lf 63225878454323) (lf 7852433429) (lf 16712016089)) (node (lf 3691241495) (lf 136351858475188) (lf 53332555816989) (lf 3440943)) (node (lf 10551960982613844549654) (lf 7047028807) (lf 1892455) (lf 3408231)) (node (lf 1400875) (lf 114912858300615) (lf 130307900154029) (lf 126454307012636))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 133603213598867) (lf 12617996332616565440534) (lf 139104664395965)) (node (lf 118209782145159) (lf 33539064438813) (lf 121510733389981) (lf 3522875)) (node (lf 6509830161) (lf 50033081294923) (lf 66528037642343) (lf 3506545)) (node (lf 837765199746654346) (lf 62128917192777) (lf 16175145169) (lf 136350046027806))) (node (node (lf 81605370723237347941498886) (lf 16443187381) (lf 6510288983) (lf 3285391)) (node (lf 14698127507) (lf 4228243487) (lf 6510338079) (lf 3440975)) (node (lf 56628540137479) (lf 129206509461643) (lf 1925227) (lf 3375485)) (node (lf 15906250925) (lf 8855446076609906933904) (lf 133605898215603) (lf 117660227125306)))) (node (node (node (node (lf 4764917767) (lf 123159127523406) (lf 4764917767) (lf 4764917767)) (lf 62125695688721) (lf 133605361344659) (lf 134706483601589)) (node (lf 1237139) (lf 101167352037526) (lf 1558297154291458130) (lf 3522847)) (node (lf 10478164998020239958028) (lf 113812943986823) (lf 15101272225) (lf 3375457)) (node (lf 7046897705) (lf 14832738445) (lf 62129722712109) (lf 128652524994576))) (node (node (node (lf 1006739467) (lf 131956025983066) (lf 1006739467) (lf 1006739467)) (lf 63225878437907) (lf 14295916693) (lf 2072701)) (node (lf 47830836371475) (lf 33539064487979) (lf 68725718605853) (lf 3211569)) (node (lf 10805829783) (lf 7047028745) (lf 1612345848116068390) (lf 3342697)) (node (lf 58827831894059) (lf 13960339654) (lf 1135039063399170220) (lf 138548935098396))) (node (node (node (lf 43431850270727) (lf 138554169589866) (lf 43431850270727) (lf 43431850270727)) (lf 1482805) (lf 118761685926086) (lf 2072825)) (node (lf 963870385950048390) (lf 68723570745373) (lf 139103322218653) (lf 3178821)) (node (lf 123705863938193) (lf 50033081278475) (lf 66527500754985) (lf 3506547)) (node (lf 4094009387) (lf 132505178595533) (lf 1085497268139327664) (lf 102266795671606))) (node (node (lf 114910844559501) (lf 31339772796967) (lf 66526963769429) (lf 3449251)) (node (lf 12550660243) (lf 1679561) (lf 6376054863) (lf 3162451)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 1630362445917470794) (lf 3359103)) (node (lf 26941189349391) (lf 63227757764691) (lf 1099011914909499570) (lf 128655343566906)))) (node (node (node (node (lf 13355786375) (lf 133054732320846) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 1089990970954113170) (lf 66528306077753)) (node (lf 1728659) (lf 3825655849) (lf 14832853203) (lf 3309861)) (node (lf 12684861581) (lf 118211393151111) (lf 63229100089443) (lf 3490145)) (node (lf 15637749927) (lf 44535523139655) (lf 68727060930605) (lf 86871887822876))) (node (node (node (lf 1155211) (lf 128657893703776) (lf 1155211) (lf 1155211)) (lf 102816619602099) (lf 1761367) (lf 1711436585663037500)) (node (lf 47832447049751) (lf 1414164371814629418) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 18144022470673) (lf 13490512009) (lf 128108608413863) (lf 3244397)) (node (lf 96218878664843) (lf 62127843434573) (lf 62129454063665) (lf 113260301500446))) (node (node (node (lf 25840603750411) (lf 136355683172466) (lf 25840603750411) (lf 25840603750411)) (lf 4094107701) (lf 118761685827734) (lf 2040033)) (node (lf 5973155873) (lf 139100906021037) (lf 8265136760400524181660) (lf 3342661)) (node (lf 1417385) (lf 12175328519691929477130) (lf 132506789404873) (lf 3342709)) (node (lf 7315365933) (lf 114912858284177) (lf 63228563054643) (lf 119858981978166))) (node (node (lf 792721505079361672) (lf 11437260579666835947558) (lf 6510288969) (lf 3383707)) (node (lf 14698373279) (lf 1630279) (lf 53332555800657) (lf 3424599)) (node (lf 100617059360903) (lf 7315497035) (lf 1630361895557480490) (lf 3473791)) (node (lf 11142112670088899674126) (lf 63227757748243) (lf 68727597867123) (lf 1687630))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f52431c41108ad 0x219e3c68865842e 0x21a61e384ed074d 0xed2435c34105f9) (w 0x14ca436c3b90672 0x219c2e3486f85fe 0x21ce02c81fe90e3 0x1a3243ac7790e59)) (q (w 0x153c422468d8ef2 0x12044204877907a 0xf641da487990b6 0x213c240883c90f7) (w 0x21fe3b3876490fb 0x22063b287670e91 0x149c2a148838b8e 0x221e1a183b6910b))) (q (q (w 0x1c6a356c7790d59 0x14343b288898ece 0x1882446c6251117 0x1a3438b488f8a9e) (w 0x1952449c1331123 0x225e33d88958f02 0x226e09988998d2a 0x227633f87770ca9)) (q (w 0x1de43b1489f8ec6 0x228e3bc87169143 0x229638b87790eed 0x22a628688a78caa) (w 0x14cc455c8750ec5 0x1b22456c54f111e 0x22c638b88af8ef2 0x14e4459c6790e65)))) (q (q (q (w 0x22de0cd8292916b 0x22e618a88870a85 0x1afa45dc89f111d 0xdac25248a19142) (w 0x22fe14d8292917b 0x1292460c19f0ad9 0xe2443548c38822 0x1d12463c3b7118b)) (q (w 0x232e3bb88c98ef2 0x23362a786550b8e 0xf64467c3df05f9 0xee4436832891a3) (w 0x1a5e33e869691a7 0x16142fd836b0831 0xedc1b188ce91ab 0x1d8439f48cf8772))) (q (q (w 0x168e17a85a30db6 0x5fc39fc1c9041d 0x23660b681fc91af 0xa4a441c883111d) (w 0x17a42c248db8496 0x191c322836b094a 0x1ab6356874491bb 0x189246fc24b058d)) (q (w 0x1d34349489f913e 0xbfc1dc48e18d62 0x239604b813891c7 0xa621efc3df076d) (w 0x1952473c53902ce 0x23a63ec87ed05ca 0x2354475c09f0bf5 0x93412788e891ab))))) (q (q (q (q (w 0xf440a7850c91d3 0x23be467878d11db 0x2354474800b062e 0x19fc33b87770e36) (w 0x201c44787630eca 0x13a432c880b0bfa 0xbf41b788dd1006 0x2024322858506c6)) (q (w 0x203c236843f0c26 0x22e432d88050cae 0x19142c2836305fa 0x23ba45cc6131012) (w 0x223c3b286770e36 0x221c2a188070902 0xbf445c88010626 0x19142fe858506c6))) (q (q (w 0x203c32c880b0c26 0x237440184e90cae 0x221e32d88051012 0x219245cc2e70fa9) (w 0x171c432c211041a 0x59c467878d07a2 0x19dc39687490a6a 0x1d8c3b282ff0cfe)) (q (w 0x14742fe888f115a 0x149c40384810a9e 0x2024405880f110e 0x196c32c8657100a) (w 0xbb43de48878c26 0x2092467c7d9115b 0xee246ac4e909d6 0x6a414848dd918e)))) (q (q (q (w 0x21c2474c17d0a92 0x6dc0ff48718a9e 0x4ec240850c91df 0x23ce0c1854891e3) (w 0xeda47ac24f0015 0x55409c48f787c6 0x1a643b586b891f3 0x15aa35cc15d0476)) (q (w 0x186a47dc33d0a7e 0xb3431f48fd84de 0x156c2e148ff8c0a 0x740184901842a) (w 0xce41a0845e9207 0x1cb6464872c920b 0x241e31388810b85 0x4c2484c5930a9e))) (q (q (w 0x99412848e191c2 0x201426288109217 0x10c4462490d9006 0x243e0c08544918b) (w 0x24463b887730e31 0x1bc2489c7210e3d 0x1c8437946f18e9a 0x1b02359c6b30de7)) (q (w 0x224428549158cee 0x24663bc8706922f 0x19ec366491b8e2e 0x247e3b986ca923b) (w 0x247438749218d1e 0x248e078800a923b 0x24643b7492581da 0xbd433a86de924f)))))) (q (q (q (q (q (w 0xf6c17e49298d42 0x24b618e83b09257 0x1952495c4c31255 0x19e4358477d8efa) (w 0x20142758800925f 0x42c00481089263 0x42e1ea82fc8213 0x13e440049338ffe)) (q (w 0x3f400549358f7a 0x1b1249cc0f9126f 0x1d9c37f46c58cf6 0x113449ec6911277) (w 0x25063bc86fa927f 0x245434849438ec6 0x171c33e8750928b 0x1a5436282848ea3))) (q (q (w 0x251e17487bc8d8b 0x1954358874d0efd 0x1ad24a4c2010d63 0x24ec377494b8cfa) (w 0x253e0c08298929b 0x1fa2266c4cd05f9 0x25463f087dd08da 0x1dc24a9c9410e2d)) (q (w 0x19ec34a49558ee6 0x2c07e88028cf7 0x1a561f9809f092e 0x1aea49fc93f0259) (w 0x8f634e823d0cde 0x1a82337c6d705e9 0xee233ac15d0cea 0x10c16346a188aa)))) (q (q (q (w 0x25660e3800a92af 0x2a4adc41308b5 0x257e07d895d81ee 0x1f524b0c1c90411) (w 0x7242c5496385d6 0x183630685f292cb 0x161a4b3c0430015 0x1de437549698a4e)) (q (w 0xeac4b6c71712d7 0x25c63b9870892df 0x25d624b89738dfa 0x1bba4bbc6f10d25) (w 0xf541da49798ece 0xd9600582fd06ca 0x15224bdc36d0949 0x604107497d8302))) (q (q (w 0xed4194804712ff 0x153c4054981876e 0x260e32f8661101e 0x261640183fb1019) (w 0x261e3de82ef0fa9 0xd96203841306c9 0x1f224c4c54f0a6d 0x26363e6898b8a3e)) (q (w 0x82a4c7c51f107d 0x16bc2c44991838e 0x1e022c4c3630382 0x92414947818e42) (w 0x1d2e33c874a9327 0x2656022858b0a59 0x1eb442384b71061 0x7940f8858a932f))))) (q (q (q (q (w 0x266e1c985b69333 0x1ce63b187790e71 0x1704440c8810c4d 0x267e19083b6933b) (w 0x268616981b70579 0xabe1588161055d 0xdda158c7670ea9 0xc7c01347558712)) (q (w 0x1f7c0b688329347 0x269e3b18626934b 0x26a606580c50015 0x26724d5c3bb076d) (w 0x19924cec5930a9e 0xc34c89ad8ed6 0x180431249af82ba 0x26c624086248c03))) (q (q (w 0x1d4a4d9c5ff0f9d 0x228431247538ee6 0x26de0db8202936b 0x1f424dcc1670a71) (w 0x199400149b39366 0x30c00546658cce 0x1d1a4ddc0c90ccf 0x8c1db49bd92aa)) (q (w 0x27062ff85e4937f 0x270e14188a10c4d 0x11624e2c1e303a5 0xf7417e49c785fe) (w 0x272e04b800a9393 0x26c233ec67d0d9d 0x5b429c46cf8546 0x2736457876e9363)))) (q (q (q (w 0x273e02180450b1d 0x171a4e8c36b0771 0x189a4e9c3d1042e 0x232437549d58a9e) (w 0x275e0d7820e9193 0x171a4ecc1c90415 0x132426648819102 0x1cf24edc4a5099b)) (q (w 0x7ac105473d8e9a 0x66410541e583ca 0x277e0db857a93bb 0xeda39dc7730e75) (w 0x147c2bf49e187ba 0x279633e82b893c7 0x1bda356c6ad03fd 0x279e36b86f78ed6))) (q (q (w 0x1b9a4f4c5fd0c49 0x130449546e78ed6 0xcfc19e81ac9257 0x27ae2c98642835b) (w 0x27b6252809f126d 0x13dc4f7c3b90ffd 0x14641db49f19002 0x84012813913e7)) (q (w 0x1ffc49a89311272 0x2004278880309ee 0x27de151880e93eb 0x116c189848505f9) (w 0x2c20989f988c2 0x13d4401836d06c2 0xdb440149fb8f7a 0x31c3de800b09ea))))))) (q (q (q (q (q (q (w 0xcec19349fd819a 0x200a4ffc46108b6 0x13cc500c7bd1272 0x28163ff8a0389f6) (w 0x2802503c9390f79 0x2a500c4e909de 0x282e0228a09813e 0x2836244831308bd)) (q (w 0x4e428b8a0b08b5 0x201450289fd13f6 0xaca4fdc9f51402 0x10c446349fd84de) (w 0x27d4012845f08c2 0x200a463c9fb0042 0x1ffa500c4f30946 0x942308a01118e))) (q (q (w 0x231e4fa89fb0042 0x4e24fdc0250772 0x13b43de88050a2e 0x117c4fd87ff09f6) (w 0x27ee4fa8021004a 0x281a500c5930b89 0x13cc40189fb09f6 0x1d9e3b38730940f)) (q (w 0x622507c9fb1271 0x14641da48b7916e 0x281c09c87ff118e 0x13a440289f5019a) (w 0xee2507ca0f1006 0xf6c4994a11863a 0x28561da8a138ffe 0xbf250bc7ff080e)))) (q (q (q (w 0x25ec26183b30626 0x286e26182fc9433 0x129250ec4c10949 0x31c4fc8a1f8986) (w 0x286650e8a190016 0x285c50c8a1d1425 0x13bc27a88051006 0x281c3ff8a0f0f7a)) (q (w 0x231e4fa88c713f6 0x82a4fdc2d30f49 0x62c0cc8a078086 0x26a422b831d031a) (w 0x283e1ce8a13090a 0x231c507845b13e9 0x13d43de89f5090a 0xe745098a1d1006))) (q (q (w 0x840128458941f 0x27d45098485141e 0x942304a0f873a 0x10e417e4a178042) (w 0xe44482845b1433 0x1ef450b8938943b 0x13a42778a219006 0xed44fa8a0f100a)) (q (w 0x288e28f88b4941f 0x1ffc27d84f31441 0xec2507c9f5141e 0x28863ff8a130626) (w 0x1154512c5190271 0x117a513c3b50772 0x289c3de4a29804a 0x200c27984f50ffe))))) (q (q (q (q (w 0x289e50789f5080e 0x28565138a150ffd 0x196c4084a039406 0x1d8c31285ff144f) (w 0x8cc13f86bf0cfe 0x203c15180ff0fda 0x59c32984630916 0x13ec3de88c70fb2)) (q (w 0x13cc4018411101a 0x117c4fa8a0f142a 0x27d45018021004a 0x1ffc01283b89407) (w 0x24e4501880509da 0x13a427788030f7a 0x2012501ca03100a 0xd8c2748a0f93f2))) (q (q (w 0x257c07c81d31006 0x11c00589a91416 0x282e50189f50416 0x121450ac09708b5) (w 0xdb41b0800b05fa 0x13d4402880306ca 0x66450587bd09de 0xc4c0c6818b02be)) (q (w 0x280c46389f5063a 0x6360128a05004a 0xbf21b2c33b08b5 0x20143ff848506c2) (w 0x3143de84ef09f6 0x27d4209846108ae 0x13d4401818d1406 0x102c2428458918f)))) (q (q (q (w 0x1ffc40283b71426 0x3e440184f309d2 0x2c0c689f51352 0x281446387bc940b) (w 0x284c1db48c78016 0x13ec4028a058ffe 0xeda505c18d09de 0x122422c4905920a)) (q (w 0xdcc2768413100a 0x1ef44d489050ffe 0x231c17b82f91416 0x63450189f50016) (w 0x231c0228a02918f 0x24160b18228918f 0x285c462c8c508bd 0x840c68a0313ea))) (q (q (w 0x15cc2e14a0b918e 0xeda2b9c1fd0a6a 0x285a0c6c18d1416 0x231c50189f50946) (w 0x6343ff84f31006 0x121424482fc831b 0xa8c14b87d8918f 0xc7c23049f58536)) (q (w 0x40449a800b1407 0x282e02284a301fe 0x257c09c831f13e5 0x13d440088050f7a) (w 0x282c40184f109d2 0x116c04f810c9417 0x1ef409c851702a6 0x13a427a8801100a)))))) (q (q (q (q (q (w 0x2422515c80309e2 0x11d44fa880710ca 0x20443c683b70642 0x23e428c880f1016) (w 0x24c432f86610cb6 0x24e409c8a031002 0x13bc5074865831a 0x202443287bd126a)) (q (w 0x28ac251836b06c2 0x116a432c0451416 0x200409c85170946 0x13dc3de88051006) (w 0x1ffc27d84ed09e6 0x152c403486590ca 0x283e0af82b29417 0x1ef2515c1b70fd9))) (q (q (w 0xec43ff84fb0272 0x219422f85170a26 0x27ba4f8c86513e2 0x21944f8880509da) (w 0x28b650983b093e3 0xed2517c43305f9 0x21942524a3190ca 0xaf44eb88709467)) (q (w 0x19fc33b86c90e92 0xb4c31187630eca 0x1e342ff89f50796 0x260c407880b1022) (w 0x197c330865b11f2 0x194c5198411101a 0x1e9407f87ed031a 0x24e4191880701d6)))) (q (q (q (w 0x27c440184fb0f7a 0x28c43ff84f71002 0x1d262608a1a8d93 0x200449c831b0d92) (w 0x1ffc27d84f70f7a 0x1b2640189f11462 0x17fc3b2c65f101d 0x13cc1da87fe93af)) (q (w 0x1892364c8650d92 0x2894364486588ea 0xf5420389f89437 0x13ec40187ff1426) (w 0x286c3de893509ea 0xc7c49c46c98d92 0x13bc40187ff0f7a 0x24c440284e909da))) (q (q (w 0x26a2364c9f10d92 0x286e3de89f181fa 0x28c6364880509de 0xc4c22b849d1441) (w 0x231c26082fd073a 0x202224eca310986 0x286a261c8070a3e 0x1b2424e87ff09f6)) (q (w 0x24cc1b083b2893b 0x115c2448485118e 0x1ffc04b800b0046 0x1b244d487bd09f6) (w 0x11425249339462 0x1ffa24ec49d1266 0x3f43de84fb145a 0x1b2422a8a31008a))))) (q (q (q (q (w 0x2812499c49d080e 0x24cc4d487bd09f6 0x28c424e8455080e 0x1141da449d8d92) (w 0x1abc39985729267 0x19fc33b86790e8a 0xa0c35f86c10d86 0x5b432982a30a9e)) (q (w 0x19de49987fe8ae7 0x13d43de84f31352 0x19e6364849d1006 0x26a4357c0450771) (w 0x1ffc36484f50f7a 0x1afe24e880309e6 0x1b062e3872d0a6d 0x13a4361c65f1009))) (q (q (w 0x15ce10b85728e67 0x1f54502c043041d 0x634399880f0ae6 0xf8c3c686c9014e) (w 0x13cc3ff83e11016 0x83a2b9c4e9100a 0x260c36047338396 0x1ccc3ea886702da)) (q (w 0xc7440385731012 0xf8440586bf05fe 0x1f6433c83bb07c6 0x20143de80cd1352) (w 0x13cc27484f50ffe 0x1b240c6849d1006 0x15dc39c8626893b 0x152c2a4851d0a9a)))) (q (q (q (w 0xa8c2c9899d100e 0x196c407881108ea 0xeec1f0880b0cbe 0xd34498818d076e) (w 0x26ec3ec836b1012 0x8c27b87ff06da 0x200427888031272 0x636364849d126a)) (q (w 0x27ba2b9c73d0af5 0x63440189ed0046 0x24d440084f709e2 0xeca33cc6c9093a) (w 0x130450989390046 0x24d449886c90cf2 0x13c440184f70ffe 0x6360c6849d1002))) (q (q (w 0x1ad2085c3db0215 0x66c0c443db8ea2 0x19e645b8298893b 0x19fe33f876f0c85) (w 0xbd400189ad0dad 0x8b411889ae8d6b 0x1b06138861a8d7f 0x92c14c464f8c9e)) (q (w 0x1b5e494815c8d93 0x138a39cc09b01ad 0x1432270c4e105f6 0x1c843a744e387a2) (w 0x24a6208845a8ea3 0xec2498c43d0be1 0xd94230493586d6 0x1f4c02c878886cb)))))))) (q (q (q (q (q (q (q (w 0x8f611e815c8fa7 0x31c4cec0cf0015 0x27b64488508935b 0x2c409749ef825e) (w 0x92c2fd4a1b89f2 0x28b62a0852a9443 0x1a3a518c2410525 0x17fc44f4a338ee6)) (q (w 0x28de4538508946b 0x125451cc9710ef5 0x13a42568a3b8caa 0xd3c1ab86b4947b) (w 0xd0c19c8548947f 0x290e245845a9483 0xdd6252804506e9 0x186613585ed0c31))) (q (q (w 0x19fe24a867f0e0d 0xc2383c5930aed 0x69c19fc01f067e 0x11344a9850c948b) (w 0x291e174812e92a7 0x291c384ca330e11 0xfd435a4a338932 0xd5424c4a4987fa)) (q (w 0x2c0df81649497 0x9ac13882c6949b 0x293e448850c84e3 0x153c240888b0c4d) (w 0x29460a888e49117 0x294e17e840706e5 0x126252ac31d08c1 0x221c2fa4a57895a)))) (q (q (q (w 0x27764ee820e94b3 0x142252dc65b05c5 0x161252ec4971236 0x1d4438f4a5f8b56) (w 0x298612585f28ea3 0x298e2a883cf0b81 0x1bfe37f88890a11 0x2226225893d0265)) (q (w 0x1702527ca4f025d 0x15842a24a65878e 0xf0c286456182fa 0x29a6240850894cf) (w 0x14ca535c1990311 0x1c0a536c7290a4a 0x11343c0c6550f02 0x29c644c8a4694df))) (q (q (w 0x28da539c77b0ca9 0x12b451b4a75897a 0x1dc43b9877a94ef 0x1dee31e87718caa) (w 0x1c3a36fc6df05e9 0x1dfc32a4897912e 0x1ddc45185068eff 0x1c0e39087028eef)) (q (w 0x228e05f82ed14dd 0x73a537c1cd11e9 0x1e0a53cc2510012 0x29ee32a82bf0cfa) (w 0x1b1a53ec36f0015 0xa043c186c78daa 0x2cc1518a7f8caa 0x115c011845a9503))))) (q (q (q (q (w 0x1c843ba86429507 0x2a1628487758e3e 0xed2543c2d30575 0x1b1c1424a8987c2) (w 0x2a0c19384569517 0x940118296951b 0xa4c0108188951f 0x246c2854a918522)) (q (w 0x2a5613086089527 0x195254bc0bf025d 0x153c29948cb9196 0x2a6e0d082969533) (w 0x151254ec09b0525 0x2a862b28a9f82fa 0x2a8e30882430be5 0xc9236dc6db05e9))) (q (q (w 0x152a552c545004a 0x23042a54aa78642 0x1dcc53948c18a86 0x1dce15e86cb8d96) (w 0xed2554c62d0525 0xd9c50f4aab86c6 0x154438a8a6c943f 0x3c0018a490ce2)) (q (w 0x1124226835707fa 0x1bac37d88690756 0x1c5c39087790e6a 0xc1427585070e3e) (w 0x67c2b446eb878e 0x1bee2fe86408ad3 0xbd238fc48f08b5 0x13d432a46dd8dba)))) (q (q (q (w 0x29b628e85f08ef3 0x17c42fd826b0c35 0x168e0ee85a2955b 0x1952557c48b1519) (w 0x25b428547778eee 0x28fa4b6c05b0752 0xbd2558c3fd07ea 0x25bc28649e793ce)) (q (w 0x1c3e390870e92df 0x2a32559c0bf0501 0x11c1b94ab5890a 0xaea55bc5870b0a) (w 0x25e439846cb8d96 0x1de4452850a8e63 0x28e424b4779895a 0x130445e48a58caa))) (q (q (w 0x25e618283a68983 0x2a51cc30510d1 0xc7422b4ab98132 0x2af655c845a9577) (w 0x112255fc1670a69 0x16c0984ac19286 0x2b1601282989587 0x240a563c04506e5)) (q (w 0x10f43274903833a 0x2b2627a8a468c9f 0x2a5a52bc4e914ad 0x23544784a9785da) (w 0x23c6275895291ab 0x293a4a9c4e914ed 0x13a452e4a4f89de 0x1a560c6869494bb)))))) (q (q (q (q (q (w 0xa3bcc4ef0ef1 0x19cc00146718ce2 0x19a633480028ce7 0xa335c66b0005) (w 0x1a640ae40038cda 0x1a6634d815c8cdb 0x57234dc69d02b9 0x1aac0f0415d8d3e)) (q (w 0xbc636882f083c3 0x195217ac6d905e9 0x1d340f046558f06 0x1a26390868883c3) (w 0x1a2a343c6d50d0d 0x1dac392468b8daa 0x1a7e3b586e08d3b 0x1a9a340c76b0d01))) (q (q (w 0x1dac17846a78ed6 0x19a63b6866885e3 0xbd234cc76d0d31 0x1d8433542f58eda) (w 0x1aae3b086da8cd7 0xa368c7430e4d 0x1d0c34d40038e86 0x19c638a86708d37)) (q (w 0x1a9236ac7150db9 0x1b4c33946a58da6 0x1b4e0cf88fa8ce7 0x2a5a30cc4350c31) (w 0xb9c4d046d989f2 0x1b7627a8a328db7 0x2652370c0051301 0x13e445147158086)))) (q (q (q (w 0x1c9631c85c08e43 0x1c9e23884670da9 0x1d0e53989710935 0x2a3a6cac1111d) (w 0xd544bc4761804a 0x1db64b886ec8ed7 0x1b5a3c1c3551475 0x155c36b48a38662)) (q (w 0x26c33c48fb8aaa 0x232c2e24979800e 0x26561b083b49303 0x17ea498c4331261) (w 0x4c24d0c5f3086a 0x2dc3394a3392ee 0x249c24c4a3b817a 0xb4c25b864314ef))) (q (q (w 0x2b060118138952f 0x2b2e18383010d69 0x292a566c8cb0b81 0xfcc5364acf896e) (w 0x2b4644b8a4a94db 0x1062569c09b0831 0xfcc2fa4ad58142 0x15340b3854895af)) (q (w 0x22640974ad985fe 0x28ce51983a895b7 0x28ca56ec0070219 0x28ce0a1805b0796) (w 0x2b7e12680c30525 0x11824c0c5931301 0xc8c2304ae1882a 0x10062008a3e95c7))))) (q (q (q (q (w 0x125a572c76d0929 0x25cc2254ae7924e 0x11d40588ae9892e 0x1c3c39a4aeb87f6) (w 0xb4c573864095db 0x2bbe37883ac95cf 0x190454385dd092d 0x170446483a695e3)) (q (w 0x2bce0f485b69193 0x2bde2c28af58b1e 0x28fa57cc0b30895 0x222257dc3070602) (w 0x222623a80b10286 0x77c2d086d50e81 0xc1402d893e83bf 0x1d0625183b48b43))) (q (q (w 0x4e249fc1431435 0x12dc5734afd8192 0x2bfe053813895cf 0x2c062cf859d0dad) (w 0x2bda581c5930b81 0xfcc22d4af786d6 0x2bc625b8af0960b 0x25e2583c4b7092d)) (q (w 0xac438549798142 0x49404a80a49613 0x29617f8460812b 0xc42585c9e70805) (w 0xf1c3bb43118026 0x15760cb855c8eef 0x2c3626c84db05f9 0x1252587c51d0bcd)))) (q (q (q (w 0xbec2474b1187e6 0xbfc1f984569627 0x107258ac869092a 0x2c5e22f84570136) (w 0x2c6618c855f0a85 0x2c6258dc3190a85 0xc441d34b198a4e 0x149c55643118752)) (q (w 0x2c7e2938584963b 0x17c254aca950c4d 0x1882590c6130812 0x18542f94a95952a) (w 0xe041be83a69647 0xec0078672964b 0x1012593c3ab074e 0x2ca6224844d0122))) (q (q (w 0x1576310855d0c49 0x12fa595c09b0015 0x161225fc6ab0e26 0xd7a355c5a706ce) (w 0xd7e1d583a70076 0x19ca1c7c38f0101 0x33c57147138152 0x10ec19d848e95c7)) (q (w 0x2cb606385f508c2 0x17042e383870b45 0xbfc22f45a38a9e 0xe1c1be8576965f) (w 0x2cce18c84569663 0x244632089110a11 0x2cd62a5833d0a89 0x149c58f838b156d))))))) (q (q (q (q (q (q (w 0x2ce6191845e966f 0x4ba589c2f71625 0x8ac1404b3b922e 0x185412285f2967b) (w 0x106e04f841a967f 0x2c425a0c09d0525 0x2f451f4b11869a 0x2d1618284489687)) (q (w 0x146a5a3c3f30891 0x16742e04b498686 0x2c5a1dfc3bf1697 0x2c125a6c2f90632) (w 0x92c1484b05814e 0x2d4616f8164969f 0xbf25a9c9770751 0x2bca265c4cf0996))) (q (q (w 0x133e2c2858f072a 0x117a579c0cb1671 0x229c2854b558196 0xd7c373866e914f) (w 0x2d6618d845e96af 0x12f416987750a15 0x150c01281868eeb 0x99412a4b5b8a8a)) (q (w 0x6145aec299052e 0x2dc2274b5f8192 0x169c2c24b6187fe 0x123424382fc96c7) (w 0x2d9e2b1854296cb 0x2ce258dc5631635 0xe444354b69819e 0x106c252486b8872)))) (q (q (q (w 0x297e1b38a5e8837 0x94e163809d04a5 0x18403386730dd1 0xc145b083ab06be) (w 0x1df415885e096c3 0x2db62a6854296d7 0x10025b7c2490531 0x246c24c440187f2)) (q (w 0xfec5a24b718a12 0x17ca3c0c781168b 0x105c2fd4aa99552 0x25ac48c8b1496e7) (w 0x2c0e1e38b02962b 0x2dd630882450be9 0x2b562f88ad50be5 0x2c6a548c24b1521))) (q (q (w 0x140684b778a4e 0x2bc61698af096f3 0x2bdc26782fb0835 0x2dee18e85428837) (w 0xbf25bec4311179 0x7a40e74b7f86c6 0xbfc28f85329703 0x1ade34c86b69707)) (q (w 0xd725c2c31f076d 0x182a1aec66f0dce 0x182e2f085e704ba 0x10d621e84351179) (w 0xeda373c46f15f1 0xdac20d4af9863a 0x2e1e3a885c48837 0x112c2248017061d))))) (q (q (q (q (w 0xbe41898b16802f 0x2c5e1b783b4861f 0xec25bec43916f9 0xd8c5b14b89862a) (w 0x2e2e3a088bc96c7 0x1b8a5c6c5ff0c81 0xbe426f46e385ea 0x2e461a683b4971f)) (q (w 0x2e4e36a875d0c0d 0x12625cac54d0a91 0x2e4a5cbc8950e1e 0x116a131c2630856) (w 0x17c25ccc415018e 0x2e762048b9b8c1e 0x98e32182630c79 0xec243dc36310f5))) (q (q (w 0xf5c4e44b9f86c6 0x272620a845a87af 0x9425d0c0bf1591 0xd341dc4ba384ce) (w 0x28be1c58a2e974b 0x1d7211cc6bb0471 0x11b428646bb8daa 0x2ea619083b8974f)) (q (w 0x2a9a5d5c1b90afd 0xc842a44bad830a 0x10c420e4baf830a 0x27c04b8a549763) (w 0x150c1a288c09767 0x2ede3818756976b 0xbf25b3c31516cd 0x1d442e34bb98726)))) (q (q (q (w 0x112a3a8c3d109c6 0xfec2244bbb87f6 0x2efe2a785c6977b 0x1daa5e0c91d0579) (w 0x2a125e1c35515ca 0x2e1c2714a85897a 0x153c4414b8787a2 0x18143018b009107)) (q (w 0x2f1629388c08c0b 0x191430d81630b6d 0x2f1e0108b2a8c8b 0x72410681830a51) (w 0x2f2e1b58ba89793 0x56a5e6c31f08bd 0x39c0054bcf80fa 0x162c2e5820a97a3))) (q (q (w 0x2f5624087e897a7 0x25425ebc0e50015 0x1fa25ecc6570cb6 0x12044a94bdb88ea) (w 0x2f7e293858e97bb 0x2f861dc83d906ed 0x23725f1c2d30c85 0x280c18f845f0862)) (q (w 0x15642ad8b0097cb 0x2c060658be48ab7 0x2f5a4eac9d50fc5 0x120451b4bd781ce) (w 0xb7416c816497cf 0x135426982fc97d3 0x2fb62578a5c97d7 0x2fbe21d84310be1)))))) (q (q (q (q (q (w 0x2fba5f8c2230415 0x17fc3104bf38a4e 0x2fde10e820a97eb 0x83a5fcc5d50415) (w 0x72c5fdc9dd0316 0x2ef41fd897497fb 0x2ffe012820e92eb 0x83a600c5d91459)) (q (w 0x12924e2c20d138a 0x88c1064c03813e 0x301e0bc8544980b 0x269a569c43115a5) (w 0x246c24a4c099282 0x25cc2244c0b8a12 0xe341b949738936 0x2a52606c58f0b0e))) (q (q (w 0x68c19f46bb8d76 0x14da607c081010a 0x153c455c6271156 0x62e0cf818a9823) (w 0x2bd658f852715e9 0x304e12286110be5 0x822536ca6d0e0d 0x2741634c1582f2)) (q (w 0x306600480d6982f 0xbf260dc4f50261 0x69c0194c1d862a 0x30860a6879e983f) (w 0x152a611c31f0765 0x1d9c29a4c2582ce 0x30a62fe8634984f 0x117a615c34d0761)))) (q (q (q (w 0x7fa616c457178e 0xf6c1004c2f9296 0x28040db86ac87b7 0x30c65d8845e8d5b) (w 0x942619c0cb0015 0x30d62fd85f104d6 0x1d561dc8755076d 0x83c61bc0431389)) (q (w 0x231646283b69873 0x27fa61dc59b0c7d 0x10442fd4c3d8826 0x17c413585fa987f) (w 0x75c4d74c418822 0x310412885fa9887 0x26f44f54c418822 0x31160c08296937b))) (q (q (w 0x150c2a5819f030d 0x311e0658138830f 0xc7c501843108bd 0x312e1f287929893) (w 0x2e062c78b810b09 0x179a626c31d0a95 0x9541494c4f87e6 0x2d740c481610336)) (q (w 0x314e2c8858a98a3 0x1b8c1864c55869a 0xfc61c883f08dc7 0x7f22f2c7530bc9) (w 0x8cc13f4c579296 0x28444628a5498b3 0x114446e48c5863a 0xc742a444518862))))) (q (q (q (q (w 0x2cbe2318b2e98b7 0x152a62ec31908bd 0x1460c4c5f8046 0x314e0d78c529833) (w 0xee24dec9bd1401 0xeec5c84c618046 0xa440648ab898c7 0x5b441e4c65852e)) (q (w 0x278618b89e098cf 0xae21eec3dd0651 0x31a6172822d059a 0xbd617a86f507a5) (w 0xf4e10782c50531 0x1bd62c3838d0b1d 0x31ae02e806b0f0d 0x31ac3df80590f1d))) (q (q (w 0x31b618283aa98d7 0x1f62637c3cb0b8d 0x1ac44d496392c6 0x31ce4a9880298e3) (w 0x112a633cc670fc1 0x51c3c64c75817e 0x142263bc8050f7a 0x16a42c34c79897a)) (q (w 0x31f61e387fe98f7 0x1bd42c784a3158d 0x279432a4ac7858a 0x1ffc03587bc93cb) (w 0x12bc549849898ff 0x19c43544a938ca6 0x244c3ab46a98376 0x32062368a5c8eaf)))) (q (q (q (w 0x2a4a641c3fb14b9 0x10cc20e4c8586aa 0x29dc4f5449f893e 0x59253bc65306aa) (w 0x268447e4c87837a 0xf245494c898be6 0x19844024c8b86aa 0x5360a68c8a991b)) (q (w 0x1f544af82e70fd9 0x1fb2645c181030a 0x1f640c182e512be 0x1fb2645cc8b12c6) (w 0x17fc4064c8f9172 0x324e293854a9923 0x325640383051001 0xb1a64bc5270a89))) (q (q (w 0x27c2fa4c9984da 0x6840cd82089937 0x327e43a8534993b 0x1c32640c3fb1901) (w 0xb7c1294ca1916a 0x83c0e089c49947 0x329e2d68586994b 0x99464c4ca98382)) (q (w 0xf241e8881c9933 0x12b425787b69957 0x32b64af87f28f6f 0xa64657cc8b0cf1) (w 0x32c6066800b013a 0x32ce0ad848b0565 0x33414c81390336 0xf645b24cb582c6))))))))) (q (q (q (q (q (q (q (q (w 0x79c65a80830566 0x814522819b02c6 0x33414c8181064e 0x222c4054cb58676) (w 0x20c40783bb07ca 0x201c0288b65100a 0x21ee09d887b02aa 0x56c4fc85151555)) (q (w 0x74c43d80cd08b6 0x6041028327196a 0x39414d86531962 0x1184522845b0676) (w 0x27414c8139013e 0x56a43dc0cd0016 0x2aae22d82230a2e 0x203c5558c111015))) (q (q (w 0xa6c40381650552 0x118c0cd816701ca 0x27c23082ff08b6 0x4e404e82990302) (w 0x86c6594aab819a 0x3941058aab02c6 0x116c04e82990336 0x4e443d800b013e)) (q (w 0x27414c8caf019a 0x32ba43dc0cd0016 0x145c4024aab819a 0xfcc09d846317da) (w 0x14da608c8030f4a 0x12dc5134caf9306 0x1cd438786951963 0x592657c803195e)))) (q (q (q (w 0x120410d880f0552 0x20140ad8bed0106 0x29141938339195e 0x201c608845f05fe) (w 0xfc07387a51006 0x21ec09c813b01fa 0x27fc1f9819b02ce 0x3341438aab0302)) (q (w 0x1f428c815a8673 0x2aac19c89330416 0x21ec09c80e70086 0x1ed219cc287019a) (w 0x120441c4a458902 0xce41078c8e9557 0x25ba19cc87b0086 0x204243dc6530792))) (q (q (w 0x99414c496f8cae 0x304664782b302fe 0x6840cd820d191d 0xce4659cc11195f) (w 0x32940b24cb5819a 0xaa4647817f196f 0xce40028caf196a 0xb9617287d88673)) (q (w 0x25ac1d44caf8fda 0x19d43958522996b 0x32ee1aa83a69973 0x32ba65ec41513fd) (w 0x32c4af4cbf8672 0x330e65f8cc18272 0x946184cc5826e 0xf1c6424c31942e))))) (q (q (q (q (w 0x200c3d287ff1012 0x197c32e88051016 0x4ec5808c990392 0x3ec00580e901fe) (w 0xabe1578cc3197e 0xab40d0819b0419 0x5fc1e942ad855e 0x3ec156800b055f)) (q (w 0x32fc07b8cbf198a 0xf2c2c988c8855b 0x200c408880b06aa 0x2bbc38643d38ca6) (w 0x2bbe0bf82989193 0x117c0138347183d 0x30ce6198138983f 0x2972642c17f041d))) (q (q (w 0x3dc65f4cc3895a 0x331e20582fc998b 0x200c4028bed0f49 0x4ec231848b1993) (w 0x9409c83f308be 0x3dc074800b142e 0x326415980fb01fe 0x258c0668cbf0336)) (q (w 0x197c0ad4ccb855a 0x333e1558164999b 0x2022668c1a90565 0x196c330898307a6) (w 0x1e3440387ff158e 0xbfc18f829901fe 0x3ec00583230a56 0x258c06686c916de)))) (q (q (q (w 0xf4c28b845a87a7 0x55407d800b183e 0x33465f8b6f0272 0xf4e66582ad12c6) (w 0x189c24c85550801 0x1c6c407891910fe 0x2fb428486330e2e 0x1ffc4068807095e)) (q (w 0x118c40188050f4a 0x194c22d8ae31406 0x100600689630536 0x179c28f858f1011) (w 0x12bc24b870b0562 0x20143d2880d100e 0x2da429586531006 0xbec2188c4914a6))) (q (q (w 0x10041f9841d05f2 0x3ec07f80e90016 0x2dbc36481390276 0x332c14c822b197e) (w 0xf4c1568963019a 0x2c50b829887a7 0x3dc06680fb058a 0x118c28b8cc88803)) (q (w 0x9422f81390276 0x3a4162800b0532 0xfcc66280fb01fe 0x258c06683d30802) (w 0xeb21e9c2ad197e 0x20ea200c65315ca 0x1eae3db87ab097a 0x1f6a3dbc65315d1)))))) (q (q (q (q (q (w 0x1bfc5dd4a53860a 0x2b1e28f87e28dff 0x232632988c90931 0x3032572c2db058d) (w 0x11d43b24ae98392 0x30362fd880c8ecb 0x194c3db8bbb07e6 0x11bc3b28804983f)) (q (w 0x15fc28e8c1f197f 0x1c34385873d1276 0xb140d786530932 0x307e1aa8963041e) (w 0x2044662c65b1009 0x307c25b84af1993 0x8c01087550ffe 0x2cc2b780fb0272))) (q (q (w 0x330440080ff1006 0x8409c4c1f8fb2 0x307c404873f1983 0x3a44b187a50016) (w 0x7242c74c1f81f6 0x2b5e2fe8ad69997 0x203260fc0f7183d 0xbe42724cd38bea)) (q (w 0x17e44064cd585ee 0x202a2edc51d0bb6 0x1eac4cb45f98cc2 0x335e2c987c8932f) (w 0x34260fcc1f119d 0x83266cc45b1506 0x5dc1064cdb8306 0xf9c1f482fc99bb)))) (q (q (q (w 0x3386010820c99bf 0x592671c1e902c9 0x31ea672c221043a 0x9040b2852b0382) (w 0xe044514ce7849a 0x17040ed819504be 0x6562e1863f0c7a 0x228e2c380470b09)) (q (w 0xfb61f682f707dd 0x170a1f7c3c70a15 0x25341d34ce98a9e 0x114082494d8892) (w 0x33b615885e699d7 0x15b2566c5931599 0x6dc2bc4cef868a 0x33ce25687c299e3))) (q (q (w 0x221267ac14b0f3d 0x151267bc3450676 0x15b45ad4cf98aca 0x33f60af81c119f7) (w 0x33fe19280070831 0x942680cc890525 0x18c414b4d03852e 0x341e17d83729a0b)) (q (w 0x34262d3855f05f9 0xed2685c045021d 0x1040284d0d86d6 0x147c45a877e9a1f) (w 0xb9e1738b96916b 0x15b25cbc4750ff5 0x11bc4224d118686 0x12044134d1388ea))))) (q (q (q (q (w 0x345e06681389a2b 0x9ac2f680a104a9 0x344c68a882c8bdb 0x34561aa8856905b) (w 0xa4a68cc46f1025 0x17ea2f6c45b0bda 0x26412a4d1b8a52 0x15a268ec2970522)) (q (w 0x17b40c08635067a 0x1974066845f052e 0x11bc407880107a6 0x17b623188050902) (w 0x14dc25b8aed092d 0x201c49c89831006 0x59c0c0817f0f4a 0xa5c0a982ff07e6))) (q (q (w 0xce468b845f08b6 0x203c23a8801019a 0x17b432d865f1022 0x194c15a84630f7a) (w 0xad464782e505d2 0x17b623687c08673 0x179a576c1cb0415 0x2ede1fd8bbb176e)) (q (w 0x347e0d2819f0419 0x2fe6499804317f1 0x348617b837710d9 0xd5428f8ca10935) (w 0xf1c3ed4ca18ca6 0x2c43ee4d238fce 0x2b4e2298ad29a4b 0x126224fc09f093d)))) (q (q (q (w 0x13e463a4d2789ea 0x2eee2788bba98eb 0x2bba694c1c117ed 0x13cc5254aef819e) (w 0x1dae279876a9497 0x2b0a583c4f5160d 0x13cc5674ac389f6 0x2d162798b44959f)) (q (w 0x2d7a575c4f115d5 0x13cc3c04b5f800e 0x13e627c88888f03 0x2532444c4f112e5) (w 0x13dc2d0494d89ee 0x1d0e27d87428b43 0x3624b9c4fb16c1 0x1b9a06ac0d5000e))) (q (q (w 0xba460d40d989d6 0x1b9e2788bbc85d3 0xfba187c48d061d 0x93c64d43ef89da) (w 0x1dde2768776891b 0x28ca3c1c4f30f05 0x13c44ba4a3389f6 0x2d8627b8bc292eb)) (q (w 0x19ae335868500dd 0x1a1602284a106ed 0x2ef64d0861b0be5 0x4125e1c17f16b9) (w 0x2fb2082c005000e 0x149c5524c9b87f6 0xce46414aa5910a 0x34ae28f85349907))))))) (q (q (q (q (q (q (w 0x62a56ec00515b9 0x2a120c5c0250a7e 0xf243ce4a858ca6 0xf243d34d2d9046) (w 0xb4c5424d2f8f0a 0x11c0f481d2950b 0x34c61da820b0b02 0x240a54bc355152d)) (q (w 0x1042da808305ee 0x83410581e903a6 0x1ffc1e4878c8083 0x1061dd8d310082) (w 0xbdc0f381511a1d 0x15ac1a480870106 0x1ffc1e4878d0416 0x6040ba86d3076e))) (q (q (w 0x175c0f3c20d0776 0x198432e88050082 0x251c1dd82e50cb2 0x3232020c2b5191e) (w 0x323c4a382e503ce 0x30c51841e7856a 0x5fc0e5800a8da7 0x2a12518c20d0416)) (q (w 0x294447287a50276 0x20143ff83c90f1a 0x19842c88d311022 0xeec19c85d70cb2) (w 0xad464780411462 0x79a020c2e5128e 0x4e2020c0410cba 0xce4329850d0276)))) (q (q (q (w 0x79e17289470186 0x189413785ff19a5 0x339c149829b0566 0x323c19c818102ea) (w 0xb944a380c3056a 0x32443124a85901e 0x319414c829b049a 0x1c6c43f809f150a)) (q (w 0x2014407881103ce 0xce4330865d0cb2 0xb944a380c30012 0x2a16395852483cf) (w 0x3202020c04103cd 0x203c408813b095a 0x197432c88e5100a 0xaca0f3c8030cc2))) (q (q (w 0x79a640cadf0cba 0x58c640880d1272 0x834105817503a6 0x2400382b5191e) (w 0x10602082e5128e 0x10440083d31681 0x1064a382e50186 0x79e1da83dd0771)) (q (w 0xf76105817f12cd 0x323c0208c81841a 0x27fa020c2e5056a 0xf4c149800b0142) (w 0x339e193845e9923 0xa62375c37f0dd5 0x28c2687c0c3049a 0x17d42f98529013e))))) (q (q (q (q (w 0x2a698c20d0302 0x9345264d33837e 0x2b7c6994a4d8486 0x34c4308862b02ca) (w 0x5d40bf820b149a 0xad44a38c8f041a 0x23b43614a4d85ca 0x20442c9857891db)) (q (w 0xb9406189669a63 0x7040b24d33928e 0x328414988090552 0x2c401809d07f6) (w 0x59c4a380431272 0x201c182817f02ea 0xad464782e50302 0x1c0451188089a6b))) (q (q (w 0x29c061844d1462 0xce432983051a6a 0x82c526880d128e 0x8340c0880702ce) (w 0x288e15a8c8f05ca 0x200406680431921 0x82c4a3839d1446 0xb94106817f0302)) (q (w 0xca2511c2b5191e 0x704194c7551a42 0xa4c15682a902ca 0x10c49c800b013a) (w 0x5fc0ba8181128e 0xab615a8c8f05ca 0x334005804711a5 0x288c3ff82ad0186)))) (q (q (q (w 0x5fc0c0820b128e 0xad464782e5041a 0x288e2578c82855b 0x3192518c0eb1005) (w 0x2c0bf80c91966 0x251c17280fd01f2 0x82a526c2b5191e 0x2741ee4c8392ce)) (q (w 0xf761e98293052e 0x2012640c09d1901 0x4e41dd88d50a32 0xbfc18287ff076e) (w 0x1da443a89130a6e 0x201c2a786270ec6 0xa4c0b38c8b0536 0x203c19c8a4d0532))) (q (q (w 0x202c1ee88011902 0xad464782ad0082 0x1e92020c2e5128e 0x30c64142ad8296) (w 0x251c17280410192 0x15b2020c2b5191e 0x25f21eec545166a 0x11323b4c54d05fe)) (q (w 0x194c182854f1812 0x21442a788609813 0x320e2f7852a9903 0x161c2c28047039d) (w 0x34861818a489967 0x4e402280c90015 0x31940bf800a9a6b 0x2dc62578b709a6f)))))) (q (q (q (q (q (w 0x1e9469b836d1006 0x1b4c69a813b02a2 0x1ffc17283390ca6 0x87c10d8165128e) (w 0x1b4e1a680411172 0xb9415a80c91821 0x288c4064c11928e 0x3e404f88030bea)) (q (w 0x2394528813b0f4a 0x20044998c110016 0xaa413283d304de 0x86c1da81650da6) (w 0x251c3c687ff043e 0xf1c45c804105ca 0x2712369c3bb07a2 0x2c086817f06d6))) (q (q (w 0x58c32f82b29447 0xa4c14c819b0452 0x4e40a98a23013a 0x1ffc40283b51376) (w 0xb9415a878d0796 0xeec2dc88b90082 0x26ec09c4a238da6 0xb94511880502aa)) (q (w 0x196c66a4a238da6 0x20401883470a36 0x1ffc1e5878d043e 0x3f4073803f076a) (w 0xd1e00283bb008a 0x5543c683cb0ced 0xeec0208805068e 0xd1e51188b90da6)))) (q (q (q (w 0x1b4e3c983cb102d 0x251a511cab90521 0x9041484347868e 0x34e61698b8c9a6b) (w 0x34ee2c386f50b6d 0x2136426854f10bd 0x10410883391105 0xce4440485f868e)) (q (w 0x22061a380410422 0xad4005817f1949 0x23b2441c8b905ca 0xce4329874f1226) (w 0x59445c821b0f1a 0x1040d082e50552 0x2024022858a91db 0x84432b88111402))) (q (q (w 0x78c44181ef068e 0x68417282a902ca 0x3332441c8ed0082 0x220c061813901ca) (w 0x203c15481650436 0x22e402082e50342 0x30c5a04883928e 0x141b788d291db)) (q (w 0x34dc4dd8b40999b 0x39c5128bce9683 0x2d0406681391266 0x2f3e02288d2944b) (w 0x1ffc5a08005144a 0x251c45c804105ca 0x1d14500896e944b 0x104108876b12d6))))) (q (q (q (q (w 0x2fb4361496f868e 0x4ec07383f30f4a 0x5fc09c8c9113fe 0xb9419c80cd052e) (w 0x171269ec9471172 0x1d2c51c86e70dd6 0x1c5c38e896b1282 0x201440884ad0a0e)) (q (w 0xce4329865f0cae 0xc141a380410422 0xe7469e880112de 0x1bae401852f144a) (w 0x31140648d3312fd 0x22e417286eb100e 0x1c69b46eb928e 0x203c37580fd1272))) (q (q (w 0x220c4a388b905ca 0x220e1aa849a8dd7 0x162c230880907e6 0x8a418281ef1002) (w 0x20141dc81550ffe 0x200c69b850d008a 0x4e452688ed0276 0x21d4489898905fe)) (q (w 0x171c3a2874f1232 0x59c0ba82050a9e 0x194c6228297100e 0x10410882e50672) (w 0x251c1a385b91172 0x201a3a7c6eb0c3a 0x9942a782990302 0xa6c0d082b31102)))) (q (q (q (w 0x22e402082e50e9e 0x22e23a7c6eb0c3a 0x30c064800b140a 0x22064a382e50e9e) (w 0x112c29a83f30bb5 0x171c3a2894110ea 0x201c42f854f0bfa 0x22040b38181051a)) (q (w 0x84419c86531002 0x1bac1a388b90082 0xb943a780cd014e 0x30443334347928e) (w 0x319413282a90532 0x88410e816505ca 0x10445c83471016 0x199e1aa857e8bb7))) (q (q (w 0xb940c08a050bb5 0x4ec54946eb9172 0x39409c88030f4a 0x2c4dd880501f2) (w 0xd3402283bb07c2 0x202c17283b9076e 0x39c0ad474f868e 0x3345a0813910bf)) (q (w 0xf841d781e707a6 0x202c11186eb05ca 0x1d3c02088b9068e 0xebe3298b7083cf) (w 0x32323a7c3d30525 0x200c3d2813b075e 0xd3407c80e50272 0x24cc1da800b1376)))))))) (q (q (q (q (q (q (q (w 0xb9419c87ff03ce 0x20420f3c3471016 0x25d425b88818cb2 0x23b61a3880b0672) (w 0x17d24b5c66102b5 0x23b44068adf04de 0x200440187a5060a 0x90407c809f01ca)) (q (w 0x201c172800b1922 0x88410e81650dd6 0x10445c83471016 0x4e24b7c1e7073a) (w 0xd1c405822312d6 0x25bc07380411172 0x1a542fe85f692d7 0x204416984b70c82))) (q (q (w 0x255429c851d1646 0xa3440688b312e2 0x23b438086fd02ce 0x113410788030f4a) (w 0x10c07e80e7060a 0x29c06689bb1002 0xce432981e712d6 0x594375880705ca)) (q (w 0xd1c4058221043a 0x2042020c0411172 0x5fc2ed41e7895a 0x22e41728041000a) (w 0x25c0834041928e 0xce604b80d085cb 0x2d4a1a3c38d0b69 0x1b5a1c6c12d06aa)))) (q (q (q (w 0x92c64442a7854e 0x176e26a88c68b6b 0x34a2fbc4b715d5 0x8fc0b246958046) (w 0x1ed425b88388daf 0x22e62ff87e88dd7 0x23b660b8045020d 0x188a3eecbdb0fb9)) (q (w 0x1adc10c49478a9e 0x1ade20885f08433 0x14aa4b5c4111505 0x84149496f92fe) (w 0xa4a502c24b169e 0x2896010817b0dae 0x261a526cc990565 0x194c5344aeb993a))) (q (q (w 0x118419d8a188ca7 0xf2c5004a1988b6 0x29de25b8a7694d3 0xb1a5a9c4751775) (w 0xb6c5a84b7183ca 0x2f6e3a985e296a3 0x304669d81ef0b0d 0xa42648c0c70525)) (q (w 0x11c1da4d338302 0x1dc63b88b8c9a7b 0x2b5e24b8ad70c81 0x225444e870f0ede) (w 0x35062a785349a7f 0x1efa6a1c0cf052d 0x2cc4e14d45860a 0xa024e1c2a308ea))))) (q (q (q (q (w 0x32740b24d478466 0xaa46674d499932 0x225437983ac999f 0x35360de8c169a97) (w 0x353e40b83551061 0x35463eb81b70fc9 0x1fca6a9c0a708b5 0x31626aac18d17ce)) (q (w 0x2bc6924c598082 0x355e24085069a4b 0x1ace0ff86b30751 0x19526acc34d0af5) (w 0xd144314c5798ae 0x1ac4494863867a 0x1043bf489387de 0x357605f82829ab7))) (q (q (w 0x8040fe80391885 0x1b2e02086ca83fb 0x2982621c1c5194d 0x237a653c5b50c56) (w 0x18ac2fa4d5f838a 0x358e21d88fc9ac3 0x35962088a170e7d 0x359e2c385cb1821)) (q (w 0x16da6b4c2310509 0xbbc3de43998732 0x219e433880a9ad7 0x23bc3f2816d1091) (w 0x6841134d6d8402 0x35c62c98cf09adf 0x21404081a3044d 0x35d612585f49ae7)))) (q (q (q (w 0x1262507c163141d 0x7bc0424bc19782 0x1640984d7783e6 0x35ee25c86d49af3) (w 0x82a5a5c3cd1695 0x35fe0e48d7d9ace 0x1b7a6c0c04304e1 0x163a6c1c4bb0972)) (q (w 0x11f45334d8586e2 0x35ee25d8d7a94cf 0x2a9a6c3c7290a45 0x540b84aa78306) (w 0x5c60d88674802b 0x15146c4cd1f07b9 0x363669287c09b17 0x363e150829d0ce9))) (q (q (w 0x36225b8c1c716e1 0x2a6c4c90f0302 0x29c14c4d9181da 0x365625788a69b27) (w 0x15e26cbca0f03a5 0x12b42854d998e7a 0x36761b58c029b37 0x367e23b847d0dc5)) (q (w 0x8326d0c5d5076d 0xdb45e34da382fe 0x369e1b683b49b4b 0x36a650781c71a91) (w 0x33e26d5c36b1511 0x36b62938cf982f2 0x36be2c98d991ab5 0x36c62fd89a10831)))))) (q (q (q (q (q (w 0x12626d9c3c9114d 0x2b5a2bac6430aea 0x366a56bc95512e2 0x2ec3324d9b87a2) (w 0x3c19886b49b6b 0xe1401b842f0116 0x4bc284850b0c82 0x1dbc08b81150262)) (q (w 0x22bc344867b1226 0xb4c25e82bb0d9a 0x2cea01bc4ef0082 0x22e2778041095a) (w 0x125a08ac7091495 0xfc41da4117895e 0x2264561438590da 0x10be0208d9487e3))) (q (q (w 0x1a26150816904fd 0x36d2384c04114f5 0x149429a4899816a 0x1040db89e4915f) (w 0x19402f867093cb 0x36d6021858e9b2b 0x162a6dbc1c10b15 0x2126dcc1e303de)) (q (w 0x604106404d809a 0x36f628f85e69b77 0x2c8a54fc1a9153d 0x1cec2bf4dbf8486) (w 0xa426e0c51f14e6 0xba2133c26704da 0x10444e4dc380d6 0x2dce1268b729b8b)))) (q (q (q (w 0x34724efc35513bd 0x27b46bc4dc782ea 0x20424f6c041095a 0x12b441c4c7398e6) (w 0xb740b24dc990c2 0x11b41e488209b97 0x1f526e6c5090a16 0x59c0fc8dcf841a)) (q (w 0xbfc1d941f98422 0x30be61786549ba3 0x162a6e9c46314b9 0xc144d845af8b5e) (w 0x11ac1e188f09bab 0x7142d748f18602 0x375e5f8880a8b5f 0x1ef43ea8c7f1135))) (q (q (w 0x1424236879a9bb3 0x34bc5d34dcd9b9a 0x34b45d34ddb8f6a 0x37346ed84bd10c2) (w 0x1e3c1e38798974f 0x15942a4478f9956 0x12b41e488148f33 0x82a655c5090a1a)) (q (w 0x376e0de8dcd8436 0x87c6eec1750419 0x1c3c22184969bbf 0x378e5bf85849bc3) (w 0x1c5a4a4c16d1291 0x378456d4c9f993e 0x27ba6f0ca37112a 0x1743c649ef895e))))) (q (q (q (q (w 0x1de44014de58ffe 0x12b43c84de78f7a 0x33cc3e8479d8f3a 0x37a611586ca99e7) (w 0x202a6f5c17d1a39 0x2fc3ef4ded8cb2 0xe0c0ef4def904a 0x1320efc63d0c82)) (q (w 0xdec24c404d844a 0x29cc4538971044b 0x1c08346418956 0x9ac0b24df1800a) (w 0x14003810e84d7 0x22be34e88ae9be7 0x37d66ca80b715b5 0x14e26fbc2330d95))) (q (q (w 0x6140054df98a3a 0x164c40e4dfb8a52 0x12a436f4dfd9036 0x215c25688349bff) (w 0xbfc5b68a649c03 0xbf42d58de296db 0xfde1fb86b49bc7 0x92c3f681b714f5)) (q (w 0x34842264a7b8456 0x155454a4d218896 0x19cc254875d0dbe 0x2dc4a98a371bea) (w 0x19402f8d210252 0x24ec44e876308da 0x89428345558efa 0x1c5c4b885550956)))) (q (q (q (w 0x896236889d14e6 0x1e922aac1b7057d 0x12bc5254df5895e 0x38161fd84969c07) (w 0x592703c35b0935 0x5b46954e0983c6 0x214c4a388549c17 0x251c3fd4e0d9092)) (q (w 0x1e12707c7f50ff2 0x1f42708c141028e 0x1e1a709c7fd05d2 0x1eb2610ce111842) (w 0x51c4f6413f827e 0x38460588ada93db 0x208267ac14519e9 0x12043cd4e158902))) (q (q (w 0x14242858e150792 0x52c0a787848f37 0x2f7c0f48b1e9c2f 0x3866240886083d3) (w 0x208a70dc4bd0f69 0x34b270ec7a7097a 0x387e2868509095a 0x38863cd84ad1c31)) (q (w 0x2182417c46f105d 0x388470f4e1b9c36 0x208c0358c1a9c3f 0x38541e388789c43) (w 0x21e627e85090a16 0x1e9a6fecdfd1045 0x52c3d94e158296 0x2e02711ce150eee))))))) (q (q (q (q (q (q (w 0x10b435d4e2586d6 0x22ec1e7838110fe 0x22a451b877d0a9e 0x118401289fe9c4f) (w 0x2fbc5564e29852e 0x38b61e388a89c57 0x1e7441d8aab1955 0x20ea555c79b1c3e)) (q (w 0x2ed422f4e139c26 0x217451a88589c3f 0x387e18e8e1e90b3 0xeda717c36f0771) (w 0x36944964e319a22 0x23046888abb169a 0xf7418e8b7b176a 0x37ae0b08dea9b4b))) (q (q (w 0x32d242cc85910b5 0x117a65ac7170792 0x22744d34e33863a 0x237271ac54f134f) (w 0x232c6374e37863a 0x153c4e948cb842e 0x38e6012818893a7 0x278a71dc2170ea1)) (q (w 0x1dea4f1c34d036e 0x6942a24e3d8b26 0x23840ff4e3f82fa 0x34b425e8d2e91c3) (w 0x20ae237882a9a5b 0x1ea2697c9eb106d 0x6146324e4188de 0xe4c6bb4e438016)))) (q (q (q (w 0x28da2d8c5b30b62 0x35543fd45b39c46 0x1a161c586849aab 0x1d3a0f9c1f30731) (w 0x7d44334399819a 0xaee02082ba8e9f 0xafa15ec0410579 0x10415c42bf8082)) (q (w 0xbc602082f08573 0x23ba433c041150d 0x13dc63648ef8082 0x2a1e2798cba89ef) (w 0x381a08bc4e9022d 0x13b45334c6d89ea 0x32ee2748d9a94cf 0x2f02356c0410d59))) (q (q (w 0xbbc6bc4bc18082 0x27b627489ec9aef 0x2cea4a4c2eb1291 0x1046b644ef89de) (w 0x13b627688929677 0x27ba01bc141006d 0x13ec638489389d2 0x1dce020877293df)) (q (w 0x2bc2274c4e90dfd 0x13cc6a546ff8082 0xfc627d83f089e7 0x3812275c4eb174d) (w 0x13c469044fb89e2 0x2e9e29385f095e3 0x351a638c2ed1ab9 0xbac3444d218082))))) (q (q (q (q (w 0x2ace1768ab28d13 0x15526a3c4f51aed 0x13c45db45558082 0x13b617784ec89e3) (w 0x27ba0a0c1411125 0x13d453d42ef85de 0x3fc618895e89eb 0x33a441b4893819a)) (q (w 0x1d462a7875093df 0xaea53dc897022d 0x164c41f4bb78cfa 0x35166a287c69863) (w 0x27426a5c5df0afd 0x9346754d5d85fe 0x1e8a6b6c5fb094a 0x32026bbc7f1096e))) (q (q (w 0x1e12640c9a7146a 0x265c3b84d798286 0x366e4228843108e 0x1ece3e5813d0f65) (w 0x32e26bcc13d1af1 0x164c6b8890111fe 0x32e61e584f69203 0x34ea356c3cb0d59)) (q (w 0x5d44b04d3b83e2 0x3816124800a92c3 0x1fca703c18107b9 0x8e23f7c7ef08da) (w 0x320442640038006 0x4fc3e24239934e 0x216209fcc210f26 0x6437142398472)))) (q (q (q (w 0x1cb429c46e38a6a 0xee41dd82ff1402 0x1b94186472d876a 0x1b9652287ac861b) (w 0x104450f88c71519 0x21660b08dc6909b 0x313470f819f1b49 0x85c3564a4596f6)) (q (w 0x2cce59982fc8d5b 0x2ab2610c4b71a71 0x32062088d6d1262 0x1ae4351800102e5) (w 0x96c0c780018d32 0x155415e820303b6 0x24bc0b9c1b711de 0x15563478693123e))) (q (q (w 0x1a4e41989ef1071 0x35e43cf81490f0d 0x1f143a887868d33 0x1fbc3fd46a38f9e) (w 0x1d4625788388d73 0x1fbe17f81671311 0x370a4f7c05d11dd 0x34e603580410aaa)) (q (w 0x138a6b6c2491921 0xbfc54c4d79828e 0x371e04b80d29b4b 0x2cb270fc24d1921) (w 0x2cb620a8b99049a 0x13da4adc0c712b5 0x5143de4e23878e 0x20c02481589c8b)))))) (q (q (q (q (q (w 0x6740c44087810e 0x6760a7878c8313 0x1b22723c95f1c89 0x198a724c24b116e) (w 0xeec6e84e4b89fa 0x92406386789ba3 0xed40f7899a9c9b 0x72c1b7820b0b16)) (q (w 0xa640508b5c9c9f 0x92445b8b6e9ca3 0x394e4af8986916f 0x1c5c43a8abf041d) (w 0x12bc40486530a3e 0x1143d288030b1e 0x153c0e380f10206 0x39560d0820c957f))) (q (q (w 0x21ba55fcabf1395 0x147c38b846110ea 0x2024329880107e6 0x163c2578c9b17da) (w 0x40c02287a51006 0x21be2a781c701e2 0xeec1e383b70ffd 0xa6c455888b05fe)) (q (w 0x9245b7829302ce 0x153c55f886f0016 0x3954147486f9c8e 0x21bc4034abf82ea) (w 0x21be295880d0902 0x5940ba8c9d169d 0x71c46f82db05be 0x27c30a8d7496df)))) (q (q (q (w 0x371c46d8abf0566 0x257c5b7800b165a 0x394c437824b09fa 0x202c02087ed1c96) (w 0x1e940a0880290df 0x120400580f10206 0x257c04b87bd014e 0x29ac0c480868283)) (q (w 0x38d445489f50776 0x153c71d878d09fa 0x257c3ea8481100e 0x1ef2043c1410016) (w 0x3934400895f1c22 0x202c4378e47010e 0x19cc1e78dfe810f 0x1204054850d0a12))) (q (q (w 0x19ec174806500be 0x227444a86410e2e 0x2e0c404414194e2 0xeec3ff8b170766) (w 0x153c4548e271c5a 0x168a0c4c77d0ece 0x125c27f85c10ae2 0x11f423b854f0936)) (q (w 0x18dc240818893eb 0x1e92535c045100e 0x12bc3de8abf81ca 0x278c40441418282) (w 0x50440188bd1806 0x389c71684a70ffe 0x1cec04f8637146e 0x116c400414194e6))))) (q (q (q (q (w 0x2e0e231846d13c7 0x2c04b809f0282 0x201c3f687d514d6 0x391407382ac8283) (w 0x45a6e3c14114d7 0x1e94406880107f6 0x39140728adf1a2e 0x33d26ffc13b1006)) (q (w 0x37fa71dc0f901de 0x22544d3870f0536 0x25c04f8b831c76 0x153c0a08dc70016) (w 0x392c4378087100e 0x1a0433740879016 0x138c03783cf0952 0x1c5c71688a9146e))) (q (q (w 0x27d46d2406f913a 0x2e0c40083f308be 0x1904037846308da 0x29c417480a7001e) (w 0x19ec44e87450fda 0x1df43b388950e1e 0x117c3f78b5c80df 0x1a060e58d848283)) (q (w 0x200a4fac189100d 0x2e0c1f987a514f6 0x27d42368801019a 0x27d602280e701fa) (w 0x229c1dd83c70ced 0x3c43d28803095e 0x10440a046778206 0x118c2368b831002)))) (q (q (q (w 0x200c3b380a70312 0x1ef4037877d15b6 0x19dc01a8009100e 0x21bc725863713ea) (w 0x1be022808703ea 0x5920a0c4090be9 0x26240b38ca51a6a 0x1e346ef83b705fe)) (q (w 0x138c14d83bb0ffe 0x1c5c71a88a91c5a 0x6263be8767113a 0x2e0c22f87ef1ca1) (w 0x11b440080c71732 0x1d9c005818908c6 0x200a0c4c8070efa 0x120451b86779bea))) (q (q (w 0x1bc005810101da 0x21c437818910de 0x220c3ff406f80de 0x2a043c8091006) (w 0x626535813b11ca 0x202c0378e4500de 0xd7601d835c80df 0x354a3f7c0911615)) (q (w 0x1bc407486f88c6 0x220e32c87aa80df 0x107417c843119cd 0x1e942368c9a93eb) (w 0x29ee406880114d7 0x220e4c3888317cd 0x31ca5f3c9531101 0x39340054ce78902)))))))))) (q (q (q (q (q (w 0x354e1fd8dbc9a6b 0x201c40688b51011 0x36f602087ec9b0b 0x27fa6e3c9531021) (w 0x89470949f593ea 0x2f9c03742258fa2 0x17342c54be7991e 0x72c1b78aed076a)) (q (w 0x2bb61108ddc8b9b 0x371a6bec1cb1af9 0x5d41044df59b7a 0x17fc4884dff8442) (w 0x2a760508a9c9223 0xec2709cc950ffd 0x1eac51b4e3b87ae 0x2c07b80ed130e))) (q (q (w 0x391c23688009c8f 0x3c44414e479a6a 0x220e0378e4701f6 0x220e4418c8f19cd) (w 0x23ea53dca7b1005 0x188416b83f906a6 0x2e3452e849904ae 0x20240b287a50bfe)) (q (w 0x201c40688031022 0x1c644aa87171232 0x1eac284871b10fe 0x3c45768bf704af) (w 0xb5e03788830086 0x1c6e00580ed14f5 0xa640ba8a0f04ad 0x27404b80ed1ada)))) (q (q (q (w 0x220c16b871b0016 0x12044018df50902 0xb5e081800a84af 0x12f43d248838202) (w 0x37d651b8a7b9022 0x37d2723c0f31b7a 0x37d66de800b01de 0x95c24088831c8e)) (q (w 0x273c6bf8d3484af 0x14ac12b89cf0e36 0x220e080800a8e37 0x95c29589cf0e36) (w 0x1c6c6de8c728e37 0x22c415e4d358902 0x14ac4e78df49163 0x95c38d8d350902))) (q (q (w 0x2ef212bc06f0cb2 0x2c02182710cb2 0x92c5108a61013e 0x1c6e294825700de) (w 0x1eac42880e70449 0x2f9c40142258016 0x20ea3d5c4810e36 0x1e746e389331956)) (q (w 0x22a451b87170776 0x2fc46de8481113a 0x1eac32c800b0086 0x23aa38dc71b00de) (w 0x95c38d87ab813a 0xb5e16b871b8a52 0x19642368e470015 0x1bc38d82d71002))))) (q (q (q (q (w 0x3cc32c8c8085af 0x104449c8a210016 0x1c6c3d5806f05ae 0x2a4216bc2570a52) (w 0x266417181611932 0x11402180f112ae 0x1c6e12586590016 0x195451b86970449)) (q (w 0x162c2d2880312a6 0x11b400580450086 0x1c6c64787d51002 0x95c16b806f0bb2) (w 0x22fe45f889e844b 0x25c45b8c8f1706 0x27404f85f50bfa 0x1c6a112c257044a))) (q (q (w 0x169467348eb9c9a 0x2c02280430b16 0x1bc11288eb191e 0x894596825705ae) (w 0x2f4a112c25709fa 0x592475c0450086 0x9bc0ba89999a52 0x27c14982990bea)) (q (w 0x23ac005809d012e 0x95c16b806f044a 0x129464a8b46844b 0x28dc49d84a71c3a) (w 0x3334400846d0efa 0x2a342e48d0c9523 0x129427382f90872 0x16942d38a910822)))) (q (q (q (w 0x11402180f30b16 0x13f438d8c8f0016 0x89412b82d700de 0x2e0c2fe88be8b4b) (w 0x27c0808dbd0bea 0x95c2d2809d012e 0xeec2eb4225844a 0x15ac10e85a9111a)) (q (w 0x23f40ba82f902ca 0x2e0c2fe829b04de 0x27c2fa82930532 0x23ac005809d012e) (w 0x95c16b82250cb2 0x292c3df422580de 0x147c33342578f92 0x15ae49884dc85af))) (q (q (w 0x8940c4c1891c89 0xfda2d2c80f044b 0xf946d343f787fe 0x22360038b5c8e37) (w 0x14aa45fc1530271 0xdac4e88b810642 0x16d45024a91800a 0x2d1e32d8af6965b)) (q (w 0x321a5e9c17f1389 0x2f9e106820f0342 0x1c624841d1405 0x320610787d49893) (w 0x27e20a0c6130281 0x32ae1ea810b0812 0x339e12684150bf5 0x27e65068cc713f1)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(10,10847144907794660253719),(11,6937391252185562137352696987500616),(27,4612122900030191558685),(32,516155),(38,8892267487368991449233),(55,74962256289190918019096670),(67,12766200861180407038034),(69,309514329630138465305336471574),(74,66498742345067554189582476),(82,118211594076231),(106,117659959279767),(108,1540284404713799735),(130,102265185861767),(132,119859250970780),(133,123709286916303),(138,1292591923102179407),(139,1558298803491717149),(159,1008893188419747873),(160,1139544310817661106),(166,32342344752912631104512017),(174,222104838832168),(184,15089702393262884872232),(185,52178324404540922302098899846178398222),(195,8523413684433464967302),(196,8993382433),(197,128106460790951),(198,95),(202,63145794036037720617211347521329856569),(206,9664471073),(214,7416487435123968778406),(239,7707625169460437423097580949741640),(240,128452353101016640017219596),(242,12685009069),(243,138544975421531),(244,1094503917571096749),(249,138554573168781),(252,3288653839),(254,50179614501320403205255507223513284614),(268,1918682085339255078928),(274,74961887142613322434355294),(284,41875712504042078660083253263066447928),(286,34456525915544702910005266),(297,8929070911221921120426),(299,104580717400720310513917982),(305,7707625170669437038695704552898632),(307,103916131229862),(309,134702188298408),(312,134702725243050),(339,36573105438660073663922220),(342,10469777441),(343,842273747377504391),(344,3449203),(348,1414163272303001642),(349,172627352576050),(350,172627352576042),(351,172627285393450),(363,109412029908202684592807978),(370,981871590655582346),(371,3468402267055859392559),(372,10551947470165694996494),(375,355810211233259542),(376,1751934893287653406),(378,33853465102418673280843848),(390,15052930516600733884422),(391,9187568539678377894089),(392,6775131975356348764950071230414920),(404,70730646931632093517660294),(412,100066162565254),(415,13356040329),(419,1135037413930393772),(430,32039633624114613744893967),(431,6775141880085588885621298107613254),(434,118211594494102),(442,8634067138824709456076),(450,8855446083207043825808),(454,2170450587824128617940609004650510),(455,7674768884197953249416),(460,968374537145278527),(471,29319808829433625991970845),(479,13577366650333038239821),(489,118209916428351),(491,132505379938511),(493,279805883901564223847603159054),(494,9150666051479267508390),(495,113812943978641),(502,1080987069898670224),(503,12987016787981905813536),(504,355818457570467857),(507,34759827421229969580310534),(512,227808473316528056540720521230),(525,623994928667413969166757707983),(535,29319919523412165397839901),(538,1103511116020621519),(552,119311441748175),(582,134156727574675),(590,1035929630799093894),(591,16242155731),(607,37480131907821365445066780),(608,8670983144970466771151),(609,128658296430691),(613,121510733349021),(614,139103053766856),(615,9298240006267967611082),(624,1135030266232520860),(625,106389641527148872540094481),(628,284755528881373903497283764246),(629,7140032177226189398194071995605024),(630,279803768724178316658479456278),(631,29319845686886377241960470),(632,34760233285634986286137366),(633,3357663246472329019406),(634,601694174053358496465805500447),(635,12322888959833724805134),(636,36573216146140614382198798),(637,1558308699163549783),(682,5821333838919515568113521405583374),(685,37783396483989687744757812),(686,931039717331005828323848421448),(688,1085494518957400233),(692,1080992019110232231),(693,76171292771278136769462476),(697,1914089222441615402),(698,7708172341677700133828069851365419),(708,8670987641972487217325),(720,255042247670909129261353975825),(721,61147003124512628533347499552801423432),(722,9150620989088540139614),(727,1058458625931436205),(728,9298240007368015610001),(729,594273484292513737198533279806),(730,76171477315281164759933111),(742,1085496716705521803),(749,1013431426757615773),(754,1878064824006098994),(758,7895918098815776399390),(763,37783396492986990186455069),(764,1843312),(768,13872496542212319518776),(770,37783396502006285545832488),(773,921139219441970303187357958226),(774,1139547611231699122),(780,136355885244595),(800,3579091738697572794400),(802,9150688574425945243852),(807,136355885326525),(809,12987052816778924646432),(810,28991799358),(818,213856219643910),(819,13355924648408021327914),(820,216055242899462),(821,23575750664013640577925126),(822,213308745809960),(823,213310893555784),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,119857237205085),(828,8486326530506415587462),(829,3514655),(830,3547451),(831,309517654286876930768894509116),(832,1058470171944280203),(834,15705284811),(835,3547417),(836,11437526291494759424041),(837,3547421),(838,3383583),(841,911198831170329092483483123760),(842,963879732268687506),(843,3547423),(844,86871888756769),(845,220455571390504),(846,3187043),(847,3187015),(848,968389932254576791),(849,337597329574430211664341890452043625398302),(850,3350823),(851,3186987),(852,17531121683048928624328710),(853,1085496717980950733),(854,309519165923708230582120095758),(855,13893157003),(856,20334755902),(857,1906744597028558015456429025345550),(858,3099395317538511470598),(859,1099011914909573335),(860,9150593984536695742522),(861,7626493056676983223126425174900808),(863,17833685210871661313736710),(864,1135043461982617789),(865,2039904),(866,10588710351726105116694),(867,3547447),(868,1094477526070509718),(869,51681073520690),(871,1693419988130209847),(872,3285347),(873,8265069165717538734161),(874,222656742391880),(875,842273747646120104),(876,1288077325875019807),(877,11585118287070851620893),(878,27808651491856696322809878),(879,224306009833544),(880,64685206127272410331078795),(881,59485062437019035034756677438475403335),(882,1117015863359905820),(883,12618090910408166268998),(885,9150566931049000927325),(888,3481935),(889,3514703),(890,129207784546474),(891,3187027),(893,1711502556964552764),(895,7708172398800109287982643586490397),(897,3514711),(899,13356005721448725102666),(900,51681006338090),(903,3514715),(905,1841989291568349190),(906,133056746512523),(909,1085487920612253835),(911,74961665925842512922607766),(912,396364600662482975),(914,111225787617547597250273360),(915,1824024375511933004),(918,4198958953514868380447751885160486),(920,2941263),(921,129204361674891),(924,963886330949066886),(925,3416427),(926,3481963),(927,129205167055014),(928,120410684915919),(929,3357676760020258635807),(932,123709890977992),(933,3481969),(934,2454458798286921186300601679102022),(935,131951059410991),(936,9150566911255912357917),(937,3416435),(938,1053962173465280650),(939,3039585),(944,109412615340170),(946,15100223575),(947,3449191),(948,1040432130981437511),(949,100949254004974105169363023),(950,2842959),(952,37783396492988639789695036),(953,51681073520682),(954,309517654397566396361548759069),(955,4169401060405654708286),(956,37782510941179012079419423),(957,4612208495364099768382),(958,28186492990),(959,28454928446),(960,34760417753075723381891134),(961,3948017612972844769342),(967,1080977169931051089),(972,1121523314097201318),(973,871584748658430950585114787872),(974,9298140877039728304144),(981,16309305491),(985,1080950782457413665),(987,27808651554922487624491030),(1001,6715398548333900587023),(1006,1117010367546597430),(1015,34457559077345613054541847),(1045,1080981565830078553),(1046,136354475982937),(1047,1135024762163830873),(1062,601709891971112877298493800648),(1068,8929061902373466005673),(1071,1008894837888516235),(1073,1094502817254269129),(1074,1693419988130127928),(1075,1414199006430904349),(1076,12322934001327489499206),(1077,14832836817),(1078,13893189833),(1079,118211593576471),(1080,111227595520068409375907920),(1081,91276186993368266130579473),(1082,3383655),(1083,9150621011627119288416),(1084,871584749913088770774261268512),(1085,240186966904296145429062623246),(1086,1117019166458298457),(1087,3449209),(1088,1974396),(1089,120409073729670),(1090,1094503917638443206),(1091,1139545412208287850),(1092,3357703786016606339142),(1093,299615645461932319830211756064),(1094,8929061901822569136263),(1095,13872496542763753201752),(1096,2892063),(1097,73147945028910507017625746),(1098,28723363902),(1099,23287545918),(1100,1751930493697449994),(1101,3468267126628559273998),(1102,27716730942),(1103,4464634535077439062072),(1104,3088695),(1105,129758144512139),(1106,423388948615282750),(1107,3579091739247529934880),(1108,3579091737048506679328),(1109,36573843430029008950460454),(1110,10603716663),(1111,117581244339748101895807014),(1112,194067829317674),(1113,3481959),(1114,34760565381074805980643366),(1115,69520134534379144305860742),(1116,9150404784419448447030),(1117,36574286196931022201487422),(1118,1058466873409683663),(1119,123705729720470),(1120,9150666051479267770566),(1121,1094495670428688586),(1122,127008023109782),(1123,123709622509772),(1124,27808651514382943347269646),(1125,34155991750262405615443985),(1126,36574175471425634928410672),(1127,12215107647),(1128,116562259992721),(1129,1035945575932575878),(1130,106393515870362343802937424),(1131,1058448729051619463),(1132,91277699689437103546294314),(1133,1094477526137757846),(1134,119311240388806),(1135,1094478076094898346),(1136,232751467506954641783738589198),(1137,13893189703),(1138,10738720915),(1139,108205613165563492789141574),(1140,1040440377856114857),(1141,132506923163787),(1142,65893947393870761792094364),(1143,11142315338119512449038),(1144,3579060206902842753046),(1145,1044962120431952007),(1146,1094477525801844870),(1147,123708951281809),(1148,123705729663121),(1149,36573880323514957748928556),(1150,1135043461982617785),(1151,14020088512500382261301),(1152,4237642543515028428393852329292736487647207468),(1153,13423141001),(1154,1080963428250878096),(1155,36574175493949131160223792),(1156,309521583996834513706558095408),(1157,837771247731761298),(1158,121504357154906),(1159,1044962122311065775),(1160,2535600816706162270679768838406176),(1161,3514721),(1162,3449143),(1163,10588867999156358742048),(1164,3383643),(1165,2892123),(1166,2842939),(1167,3416379),(1168,2580767),(1169,102814874484870),(1170,12550643846),(1171,3121499),(1172,1094495120471548054),(1173,1013431426891784399),(1174,1040449725382910154),(1175,3481903),(1176,133605831188693),(1177,13960339595),(1178,1058466322915647686),(1179,120407194747014),(1180,14698143878),(1181,3449175),(1182,2810143),(1183,1288077326344773649),(1184,3383639),(1185,3088727),(1186,2547999),(1187,13872496542763753201720),(1188,3800452647788931833870),(1189,3547439),(1190,26599578134329822517215302),(1191,1040432131183337622),(1192,9150593984536427307062),(1193,4612122917624927993888),(1194,3416445),(1195,103366643826827),(1196,842269349062525062),(1197,986407080079843475),(1198,102815008637062),(1199,12550660230),(1200,8670811988390934077609),(1201,12215238719),(1202,1062978718233223343),(1203,11476811910),(1204,1094504467595583658),(1205,1094495120471548039),(1206,1967626492089843368627883596832785),(1207,1089995916675768490),(1208,3416411),(1209,465561775549407417097021457150760446427167),(1210,4243165518152600313926),(1211,2744607),(1212,1035943925054292115),(1213,990912328639307915),(1214,1044962120432017583),(1215,127005875364010),(1216,37783101309054662612598832),(1217,15100354663),(1218,133055537406035),(1219,11678236735),(1220,13208413754460270542886),(1221,8633787858466026315806),(1222,8929278060856559296542),(1223,8634085096041432768608),(1224,102816149790859),(1225,842274297670189203),(1226,120410483581133),(1227,1135030266030686301),(1228,1085496714893582504),(1229,1135039063399211180),(1230,968374535333232778),(1231,127007553347719),(1232,133605831123122),(1233,7933032288087505436807),(1234,8486484158686758821927),(1235,4464580491881910616120),(1236,118208171532426),(1237,13893156945),(1238,118209782145162),(1239,1918659564040838266886),(1240,13208332681418425950255),(1241,9298275992726473170974),(1242,1400686012351053880),(1243,91277847263391892178780174),(1244,1612380482732572742),(1245,100615985488010),(1246,37783101309053563100954672),(1247,114363102060679),(1248,13651153631026661179442),(1249,4464580488031875031078),(1250,1053944579131490442),(1251,972895731106103367),(1252,1094493471136465043),(1253,10134569094),(1254,3121467),(1255,15772434571),(1256,129207314800838),(1257,111225640025575111036100625),(1258,931000429492393648415188647990),(1259,123703447691379),(1260,129205167063215),(1261,1139531116342493384),(1262,11745444009),(1263,109411771653779054783848495),(1264,132505044328583),(1265,118761349890134),(1266,3948026603128125538351),(1267,186372858675272),(1268,1693488158186602552),(1269,14020088508102268911676),(1270,309514329630174494103362068497),(1271,91277847339953085911261201),(1272,120410952949911),(1273,123708951281825),(1274,599232500292500697545736077446),(1275,16643465271),(1276,8302003220902327795859),(1277,85770296074299),(1278,136355885031592),(1279,8486470663288824971398),(1280,13577366650333239574576),(1281,968389382498336903),(1282,1094477526137757831),(1283,11812593803),(1284,14161100934),(1285,124258102853734),(1286,1013428127551529110),(1287,16644513965),(1288,127008023109834),(1289,123709286916174),(1290,118761685926035),(1291,118211594215559),(1292,995413729243398294),(1293,1288077326344781855),(1294,995413729243439254),(1295,1058469622188753101),(1296,1094498968359362743),(1297,6789226069126523469958),(1298,6899911046515666509959),(1299,1843324),(1300,972895728220422279),(1301,102261762416683),(1302,133056142303399),(1303,121510196502728),(1304,10671595610),(1305,4169319985715012165649),(1306,37783396492988639521259576),(1307,3579091739248066805792),(1308,100949475365906288218857546),(1309,1842020078430904330),(1310,4612122917624525439038),(1311,27506161805062804009533446),(1312,127007620407462),(1313,1121520016703504534),(1314,74962330121229603585056975),(1315,10551960980964577107990),(1316,27506272503542194532073478),(1317,1558304301117038671),(1318,1116995524341612712),(1319,29319698112933787565547542),(1320,87421711704209),(1321,7600878270131204579382),(1322,1040449725517127830),(1323,1558314197057232970),(1324,9335146991469098057834),(1325,1013413832088191132),(1326,3579082731499056414752),(1327,1139539913509396685),(1328,1099011914909311159),(1329,13577312604388663763017),(1330,13577312604388730871887),(1331,12987052816778052313120),(1332,111225787599529898527817745),(1333,47152571595003665094205472),(1334,896342341883292443312474710090),(1335,8966176068551625236614),(1336,3468267141472033431574),(1337,27918057534),(1338,37782510954694209008042013),(1339,309519165923762284773838913565),(1340,56221766037669437796352171),(1341,138548934877277),(1342,1058459725509836934),(1343,3468267139824309649430),(1344,4464535452035601326130),(1345,118761685926023),(1346,224308023345251),(1347,12322906976431257542726),(1348,132506252337354),(1349,15975159621249294188566),(1350,8486475169637500305608),(1351,109413756493959),(1352,73148683042801838890270855),(1353,29319808793404828973006877),(1354,931043344219167655751412547668),(1355,309517654766501283884396142621),(1356,13208413754460270772294),(1357,824256049930616982),(1358,116010826260627),(1359,1040455771153162409),(1360,1121523315976364201),(1361,1121529913046130869),(1362,73450914556265487358607560),(1363,1040455772629491847),(1364,75264598406563314047271062),(1365,7140032177226632345231822393425952),(1366,9298276039463033012434),(1367,75264118786712700272099528),(1368,27506272503543844001349638),(1369,11437373169657520209951),(1370,69521536631065378811396296),(1371,8707921672962785788108),(1372,98416425255046),(1373,1040450275608510671),(1374,7969961829223145488518),(1375,10671513628),(1376,109412145684615),(1377,10551893428619433992209),(1378,896316943107276935),(1379,8486321992267675230262),(1380,10551947470165694996502),(1381,26297235985448724523532298),(1382,37783101309060161110409278),(1383,12765709907790410670109),(1384,3948026620722459303998),(1385,119861331779735),(1386,9003105606939157643476),(1387,1032515441575152629865475956796),(1388,127000640020519),(1389,423372451981025302),(1390,119859250954375),(1391,1094475876803010707),(1392,1094492920239800467),(1393,1040449725516931207),(1394,1139513522210095274),(1395,37783211930970660580843549),(1396,71032730812578761746538634),(1397,833259400894595135),(1398,132503433502889),(1399,968374537145409671),(1400,6936839127603273488371326264623110),(1401,1040450275608092807),(1402,76171292834334579537576138),(1403,76171182131347190535807180),(1404,127008023118031),(1405,27506272508047443628711954),(1406,100616052662407),(1407,10738720791),(1408,118211392823431),(1409,111225787599529900205940815),(1410,118761684885527),(1411,12765709898993713274909),(1412,3039579),(1413,34457559077345613054541842),(1414,139103053611165),(1415,1666456664415027250),(1416,12766097270135124099163),(1417,136354476007629),(1418,68625776815219043325679982822327705674),(1419,129206576603275),(1420,8966203116541158547657),(1421,1121523315976626377),(1422,76171477315286115515269330),(1423,1094504467595583690),(1424,1139544311555875029),(1425,1139544311555596466),(1426,12322848430735546228806),(1427,1012735900909727103666564030482),(1428,6937420966373282454330931436748870),(1429,116008611299462),(1430,76171477315281164759916679),(1431,118207567044679),(1432,1630361895557636173),(1433,8523368657785053659340),(1434,127008761258150),(1435,73450951463264434129682638),(1436,1040450275608019079),(1437,747786514375139103323181146126),(1438,11437787504121840328726),(1439,1139544311555645621),(1440,828762948495466634),(1441,1845914700889494800027447644577810),(1442,103367400792108542938767439),(1443,72544220164529619514024140),(1444,8597196169225585631392),(1445,13577366650333038387277),(1446,8929264583050610270409),(1447,1094477526137757862),(1448,139100906021032),(1449,12618117945200271351830),(1450,972895730300870791),(1451,55497418992198156086805039802011418694),(1452,972895730502123655),(1453,8560329705972183711912),(1454,8929061901822569136274),(1455,8929264565456209174663),(1456,264950301641537240492568870991),(1457,1085496717980852429),(1458,136903762043084),(1459,1121523315976560841),(1460,1040450275608289415),(1461,4280162592940142247998),(1462,911193692718559914615343013959),(1463,9335146978823103701131),(1464,842270998598623371),(1465,1094498968963309715),(1466,1121529911972421813),(1467,9187573052624927908041),(1468,819742003734659211),(1469,1044962122311327951),(1470,1058466323519676623),(1471,1058462474557808840),(1472,8670987639222433071242),(1473,945838393240854617),(1474,118211460325511),(1475,279807093454717274161278091281),(1476,1040445877025063113),(1477,1058466873409667279),(1478,14020088512500852293692),(1479,8265136760399987286172),(1480,13960339531),(1481,36272091640008665385730100),(1482,127006881923177),(1483,1116994968142667834),(1484,1094493471136735379),(1485,1121529913046376658),(1486,1121529913046393045),(1487,1058460275534569670),(1488,86441553801713007995387935),(1489,851282596369686674),(1490,13893156939),(1491,1099011915513651410),(1492,127007486197895),(1493,13355924648406880313355),(1494,1040455772629557383),(1495,1044962121035997319),(1496,1089990971155439762),(1497,127008023109779),(1498,9150666051479267909830),(1499,238048294428722),(1500,130306356682952),(1501,12618090910408166268950),(1502,9298276039463032750258),(1503,13577348635934461657136),(1504,28413151371721600211050538),(1505,73146875099735434166681735),(1506,74962367014719950362837190),(1507,116009685147786),(1508,8375664079363223412871),(1509,1058472920723611783),(1510,972895730904776839),(1511,1035945575932059782),(1512,87421711696006),(1513,8633913996643820191879),(1514,1116992769656299574),(1515,10671595654),(1516,1139528365683449910),(1517,1878064824006230066),(1518,4612231007314721095712),(1519,1094503917571096746),(1520,70730204169238078947467402),(1521,14020088505352482938909),(1522,118211392749703),(1523,842274847224881318),(1524,103916399558813),(1525,123709890822301),(1526,3579078226249758539805),(1527,133605831155925),(1528,132502896590993),(1529,1094503917571219669),(1530,13872514559911175979096),(1531,132502896615594),(1532,132505044115595),(1533,1035927981598785670),(1534,8671005642625087791238),(1535,109413152407687),(1536,124807925784691),(1537,120960977551507),(1538,132502896558225),(1539,1044962122311000233),(1540,2454451367623817491130021256298518),(1541,240188780772735502628699062304),(1542,124258908258418),(1543,936858134638633100),(1544,9298240006267967250602),(1545,1121529913046163637),(1546,1040428282691272873),(1547,103366643761299),(1548,117659959222411),(1549,10551947471814962438158),(1550,1040448076048335047),(1551,102816552321087),(1552,114852565094406981922807837),(1553,968388282987135111),(1554,127008761233447),(1555,1896072624640639014),(1556,1121523865061097589),(1557,114363102445643),(1558,972895730300936330),(1559,3468267135425726201870),(1560,8634085101539662078048),(1561,968361891486384266),(1562,8966135548799832473746),(1563,1053944579131531430),(1564,128655344132262),(1565,14020088509751536091181),(1566,69521315270132641979064454),(1567,1094498968963571890),(1568,73450582456316567458594962),(1569,1139539913509134509),(1570,1040432681274695830),(1571,118208238706823),(1572,8929206034605582499975),(1573,8892339564757392293904),(1574,1040455773166624934),(1575,1666447868322136114),(1576,599232499111764944048062873734),(1577,129206173147179),(1578,129204025663563),(1579,3468267135425726201894),(1580,11437499272096421175334),(1581,1044962121573064870),(1582,1040450275608436886),(1583,1040455769877831815),(1584,113813010702471),(1585,13892198475),(1586,828762947891486858),(1587,8486511180284925698087),(1588,11585118260682304167978),(1589,927828394320977935),(1590,12765628834200420605963),(1591,13577312602188029493265),(1592,11437373169657520111647),(1593,9298140851200600817696),(1594,12617969311018801094687),(1595,123155906691105),(1596,106390084249006641569333277),(1597,1085496717980573866),(1598,113257281757265),(1599,113260301246479),(1600,11409866798),(1601,126459072635059),(1602,100617059385479),(1603,842272098110234792),(1604,9298276039463032791218),(1605,127004801491007),(1606,1974368),(1607,12483674175),(1608,968375087236792467),(1609,1094503917571063974),(1610,126458199138375),(1611,1094503917638443174),(1612,102816753819818),(1613,34760196392146838866886685),(1614,101716571013289),(1615,1589827849979445286),(1616,2332742054721546701969483549368358),(1617,76473487157030168680571050),(1618,837765749569536138),(1619,9298253512116429856951),(1620,1139539913509036205),(1621,8966131047950527881366),(1622,1008893736698773562),(1623,12483739711),(1624,123701299994653),(1625,8707921672960638042284),(1626,106691282672723124969152526),(1627,6862999539571422969994),(1628,100949475365900790123339790),(1629,106390084321065885076029457),(1630,73450730012249808406995078),(1631,729175),(1632,91819959640199),(1633,4612122917624928157728),(1634,2072672),(1636,1015904),(1637,1058470170803527855),(1638,1058472370632253579),(1639,136901614297260),(1640,136355079725236),(1641,134154512908402),(1642,1135028616763613340),(1643,8633787863964255625246),(1644,7969961829223346978962),(1645,127005405601927),(1646,96768768680071),(1647,123709286916241),(1648,96768768532615),(1649,130304208887976),(1650,132503232192687),(1651,1094498968694874259),(1652,13577348635934797389872),(1653,914332989542072466),(1654,1896078671618916402),(1655,1117024664621359272),(1656,13355929156955920621615),(1657,9298140884736309698590),(1658,86871888371745),(1659,1094503917571219657),(1660,1121523315976298665),(1661,614090803558139179633424580776),(1662,5030631863957386563715866889134251),(1663,65894353330339971014918343),(1664,76171477315281164491440278),(1665,56221839824645732097507474),(1666,1121524412602171542),(1667,981901830581215370),(1668,8892398125847945208020),(1669,981896331680530578),(1670,129207314809039),(1671,1094475325906346131),(1672,1117024664621293736),(1673,136354474958935),(1674,9298212923638247186507),(1675,118209782218911),(1676,963883576465236046),(1677,1094503367748239538),(1678,8929061902373466046630),(1679,15637799081),(1680,11437499272096421175318),(1681,8855364996965891448886),(1682,117659958239255),(1683,1558296054712582175),(1685,13208386729564038815782),(1686,76169927396920719559073873),(1687,940906973449409311594649436220),(1688,13356577678601401155626),(1689,1040432681274720431),(1691,6789226074074862731402),(1692,18943669410329915909079727572120764447),(1693,76171182140359338062487722),(1694,114363102224523),(1695,601692660903777071975251820604),(1696,13208413754460270772262),(1697,968375087236694151),(1698,8486430102296889712670),(1699,10551947463568625229841),(1700,842274846889312426),(1701,109412029908191688335450154),(1702,846779546028318867),(1703,8265123242997524987979),(1704,8633913996085943459883),(1705,111829881547431942942285874),(1706,74961665795172143097921568),(1707,12987052816779059101776),(1708,1630414672786972714),(1709,28454928443),(1710,129207314800711),(1711,8966176069101918019757),(1712,1121529911972405426),(1713,1135043461982658745),(1714,73450914497709894297575559),(1715,1135036313881682090),(1716,93694038682141518159069203),(1717,10603716655),(1718,968376736571383955),(1719,1080965627274182828),(1720,109412398870107956040917039),(1721,72543223806133317556904076),(1722,1099011913835569335),(1723,8043618171438351753274),(1724,106389641527148872540086289),(1725,1824026575072108616),(1726,1135036313881665675),(1727,1135036313881764015),(1728,134702725243019),(1729,1837537373954220104),(1730,73148646198791157179727910),(1731,222109000056931),(1732,9150666051479267631279),(1733,9150666051479267565734),(1734,963870386419318807),(1735,1842038771873669164),(1736,102814874419334),(1737,100617260679191),(1738,1823983689688825871),(1739,9150639005139740221578),(1740,1914089222441812010),(1741,41875712504037242514240564064210632764),(1742,1058466873409659027),(1743,299610809242095478857383075846),(1744,132505044304049),(1745,100617126535303),(1746,13208765039629923311714),(1748,1116995524341653643),(1749,1085496717913841871),(1750,9187573052624927580329),(1751,37783101309056862575353898),(1752,8966135553199758000274),(1753,29319919527915215470723089),(1754,129207784521867),(1755,1062978718233125037),(1756,129206173704365),(1757,127005875372207),(1759,1139544311555612853),(1760,34760565381074806249078826),(1761,86441553765684210439553055),(1762,27716730939),(1764,9298276025712023183453),(1765,851283145991192733),(1766,96218878656657),(1767,11812519982),(1768,113813010128967),(1769,8006323827737442795552),(1770,108202661326189092844003375),(1771,96218677125232),(1772,62266099888711475753386006),(1773,102816082665617),(1774,100617126535337),(1775,100617059377297),(1776,240188780772735502077600727071),(1777,9335110971468507898056),(1778,113259361722383),(1779,65892286903127867344273440),(1780,98412599410747),(1781,8929264565456276480169),(1782,2072688),(1783,8043744286519219970071),(1784,119857371906183),(1785,119859250970759),(1787,517965638221127735),(1788,1612413468081176614),(1789,8634098644228005576842),(1790,9298240005716868702286),(1791,1085468127255675049),(1792,9298212975316300472413),(1793,12765628837499559862301),(1794,842273747645841542),(1795,74962256293718160435437736),(1796,98967926169768),(1797,108203104088588605979025455),(1798,931005871798913197877985361976),(1799,931005871798895159290219675704),(1800,423386197889646623),(1801,126458200178759),(1802,927827291655487521),(1803,85771571437601),(1804,1135043453861503065),(1805,9298275991627162722397),(1807,1094492919300546707),(1808,5801393130688432485452799598133279),(1809,100949475365906288218857486),(1810,71032730817082911062605962),(1811,20605488388512722794067303033911885856),(1812,69521167673662056447795350),(1813,9298276039463033053394),(1814,34155733495850322625019936),(1815,129206509420683),(1816,9150666052577504313512),(1817,1040450275608486038),(1818,36574175471425635465281592),(1819,1040450825364340943),(1820,1035937327380496551),(1821,1085484072322023622),(1822,37783212016547850399481918),(1823,1040455771018895529),(1824,963856088674541596),(1825,8523224525001234464906),(1826,10603995169),(1828,73450729886136376067539078),(1830,69521167570066619963170950),(1831,9298240006266692165771),(1832,8929174493463661822102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538828,get4 s2538828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30f21b4c3690949 0x3e40054c3d818e 0x2c4d68ae0998f 0xda41ba4ae18a5a) (w 0xdd41b884a486d3 0x34d654f8dea9a53 0x29526c6c0b31b19 0x28bc2674da7814e)) (q (w 0x1ab2517c931155a 0x10341ba46ad80ba 0x3144e44dbd85f6 0x2d5618f8b549393) (w 0x30d26e3c1c717f5 0x16126f5ca8d0a4e 0x63444e4df58726 0x38764fb87d8913b))) (q (q (w 0x215c4118a4b1075 0x125c69788349c8f 0x6344aa89711c8e 0x20442c98a969a5f) (w 0x1e9440188090ffe 0x125a54bc18d1016 0x2f744024e47831a 0x12044d34bdd901e)) (q (w 0x63470e880f100a 0x394e0a287ca9c97 0x292c44bc18d112d 0x1e9409e87bc9cab) (w 0x6341698bc09caf 0x1045684bc186aa 0x37a469f4ad1831a 0x139269fc18d0082)))) (q (q (q (w 0x2cdc29383951262 0xbdc17c84dc9bd3 0x17465a850a9cb3 0x2a0a65ac18d0792) (w 0x39c005878307e6 0x129c3ff88031012 0x19844e484e10082 0x37ae4e48dea9cb7)) (q (w 0x161419385ef1589 0x13741ca838b166e 0x33422d845f0866 0x6346ab43279cb2) (w 0x37ac1f988a4958b 0x129c72d8803064e 0x198472c82b50082 0x36cc3c64327831a))) (q (q (w 0x36ce0c687ff100a 0x6340b686b10405 0x149c1ca856a8d63 0x245c561456b966e) (w 0x349a48bc18d0792 0x1a5c4b882e90742 0x10432a8a730ef2 0x20143ff84a7031a)) (q (w 0x391419387bd0cc2 0x200c3308327100a 0x292c40443279022 0x20223bcca7312e2) (w 0x2b0e25387ff15a2 0x46c09c4deb9006 0x34fe1698d3e9cb7 0x1e9272ec3271015))))) (q (q (q (q (w 0x2bd272fc4a71a7e 0x2c460c68b1d1622 0x2ab417f851d1531 0x391c40383f308ae) (w 0x397c26984d51622 0x25c46f584a71cba 0xc9c3be876714e6 0x2c46407818d0082)) (q (w 0x1ffc40283c71589 0x10444a89131016 0x1c641f74ac5831a 0x2c44562880e9cbb) (w 0xc9e4018327094e 0x2ddc6f48beb0ad5 0x1e32561c3271586 0xfcc24b4ac59976))) (q (q (w 0x1045398971151a 0x3964588c4a7031a 0xc9e1938ac30cbe 0x292a561c0cd1cb5) (w 0x13b2493c9eb124e 0x1f2a276c145015e 0xc9c4014b7799ae 0x2c560c68b14864f)) (q (w 0x229a193c3271021 0x143c1934cd7831a 0x10e472c848e9cb7 0x210272fce5b064e) (w 0x1ddc4054c319862 0x118c02084a70cba 0x396c72f87ff100a 0xf1c41b4327864e)))) (q (q (q (w 0x1ddc7294e5b902a 0x1c1a72fc18d146e 0x25c47234e6186aa 0x63402088a49cc7) (w 0x399e32d83269ccb 0x63470e8a7f0fb1 0x39ae3c188089cd3 0x2012736c659064d)) (q (w 0x2642fd4cf599ea 0x2012737c45b186a 0x192c59b4e719c8a 0x399e73388049ce7) (w 0x137a73ac4d71009 0x2cdc29383951642 0x39de32d8830966f 0x21e25c7c2f7171d))) (q (q (w 0x129c44a89130cb2 0xc9c7338041031a 0x1efc1e387ca90f3 0x2d660678b589ccf) (w 0x2ede1158bb70e45 0x39cc588865b171d 0xc9c73a8deb064e 0x200a588c3271cee)) (q (w 0x2e3c54683f31cca 0xc9c6f584a71ce6 0x392a732cb1109fa 0x201c407880b0a9e) (w 0x19647398ac309fa 0xc9c6f58b111cca 0x21e45888e450082 0x6760ce880490f3)))))) (q (q (q (q (q (w 0x21e6193865710f1 0x2cd422f8021030d 0x2c462938ac38632 0x16ca6f5cb8f091d) (w 0x143c6f545b3831a 0xc9c73a88790872 0x202c3bb87fe9bd7 0x21e402084a708c6)) (q (w 0xc9c32b8deb1cda 0x6343bc87fe864f 0x37ae33084e090f3 0x215c3e881151c41) (w 0x249c4044e219046 0x249e71087ff1016 0x257a3bcc18d0ef1 0x307c43c4e2195e6))) (q (q (w 0x99c52d4879894e 0x99e4ab818116e2 0x99c3ea8987124d 0x92c00589570592) (w 0x388443c8b9916d2 0x129c1938deb0fda 0x99e270850f0a22 0x29845de8d810015)) (q (w 0x105443c824b165a 0x33541338529151a 0x143c28883270fda 0x307c3bc426789c2) (w 0x99c72b87ff1a2e 0xc9c3f684e10a22 0x17f45364267894e 0x29cc71e87830e76)))) (q (q (q (w 0x1444270477986aa 0x249e19387ec90f3 0x3922536c4331569 0x30ca514c6c91452) (w 0xe2c07b858b039a 0x30ba55ac4e5072a 0x6bc6b98c6b0e9e 0xe44330858b0b5e)) (q (w 0x261c43c87d5072e 0xe541c5892712ca 0x13846f48a6d09ca 0x2ad40c6826719aa) (w 0x99c6f48a6d124e 0x200c43c8cd509c2 0x13960c6877884cf 0x1e341aa805d0759))) (q (q (w 0x1de60c687ff1012 0x21e63d38b070f7d 0x29b63ca816d0f11 0x31fc40386b10fb1) (w 0x197c1334ab59ad6 0xf244b6426789c2 0x25b605782ee89c3 0x142c38b89191495)) (q (w 0x1382583c18d0792 0x2c1c3c344e1831a 0x233c6d947878f92 0x198449380e9094e) (w 0x36a40054b0784ce 0x2bbc14c8b4f018e 0x2c1c5b4c24b0302 0x2492583c65d124e))))) (q (q (q (q (w 0x2c1c617c22319b6 0x31da583c267124e 0x249c0748b07185e 0x1e5a583c2670cc2) (w 0x63448b8131022a 0x323c2538d54822b 0x19741938661160e 0x271e1f989c6922f)) (q (w 0x3a44c3866117b9 0x2f765838267122e 0x24423e83bd1615 0x28dc45382ef0846) (w 0x1f4442388610f06 0x10fc5ee882310ae 0x1f5433085d9094e 0x99c48b80e9130e))) (q (q (w 0x1b22453c18d160e 0x364248bc185019e 0x229a583c8df0086 0x99a453c8030cba) (w 0x1fb46468e4501d2 0x248a453c8a7064e 0x233c7354b0b965a 0x3a458587ff17bb)) (q (w 0x99c19384a70fda 0x24c4556841507e6 0x2aa2453c8a70a52 0x1974453493195a6) (w 0x176c59948a79006 0x2292554c4d309aa 0x1cf473048a5831a 0x129c4524ad38e1a)))) (q (q (q (w 0x307c5998b0b87e6 0x134c5b485110a1e 0x258c585450f89aa 0x245c0788ae08a23) (w 0x2fac55483190a22 0x2b0c5f545118a1e 0x143e288850f0bb6 0x245c530864f160d)) (q (w 0x202a287c5110a1e 0x204440484e589ca 0x193e21c848e8a23 0x229c3f6850f0cc5) (w 0x2492287c32704ce 0x9cc0b24aa99506 0x4740de86310aca 0x2494163832311e6))) (q (q (w 0x2aa409185e90bde 0xc8c479411d8fda 0x474317892504e7 0x4543c3411d8fda) (w 0x15960bc8798822b 0x17a62fd8a8311e9 0x1e6619181830a95 0xc9c3f6811d124a)) (q (w 0x23d208ec2670a1e 0x3362554c2c701e2 0x116c04b81d101ce 0x2b0c0e18d909587) (w 0x1fb45418b071552 0x70e1938267023a 0x31dc63581151009 0x1ffc253811b0102))))))) (q (q (q (q (q (q (w 0x258c065801b0faa 0x2494191891708c2 0x70c5b2886b072e 0x143c32f811d0fda) (w 0x214a08ac32704ce 0x1f120e1c7e509da 0x31ac34b81310f0e 0x125c040871118ee)) (q (w 0x1ffc0c684a70236 0x1f545798b390036 0x30c442344ed92c6 0x1e1c72285088f0f) (w 0x1c5c40483550aee 0x125c38689190e7a 0x118c3ff818d01d2 0xe5c492891709da))) (q (q (w 0xfcc21984dd0722 0x47428e87ed022a 0x229c133850f0cbe 0x95a08ac4a7064e) (w 0xa420e1ca4b0386 0xe5e1258ccf02fa 0x45613381230229 0x1fb224bc917160d)) (q (w 0x30b42a544ed924a 0x13b627680050646 0x258c3ff8e5f1009 0x2aa60748b0708c6) (w 0x3914284891b0385 0x118c3ff80e9100a 0x2aa448b87d5031a 0x28820e1c65f094e)))) (q (q (q (w 0x70a498c24b1262 0x4543f684ed0246 0x99c193850f023a 0x138208ac803114e) (w 0x233c288411d828e 0x249459687ff01d2 0x45429487ed094e 0x200c1938267114e)) (q (w 0x1392270c65f0387 0x397c41f44e5919e 0x21743bb884689db 0x233c23184ed09ca) (w 0x2a341f98bdc89cb 0x1ffc72c80e909ca 0x45419387ed09c2 0x13862538267114e))) (q (q (w 0x92c5778123160d 0x28a4067892289cb 0x24c42948ce709ca 0x99c0e187ed09c2) (w 0x200c08a8529064e 0x2a0c2f78ae8822b 0x72449280f1058e 0x135446381230387)) (q (w 0x2592091c11504ce 0x2a32193c3950716 0x137421cc4330872 0x48c72c856b064e) (w 0x2c42091c927022a 0x13862938a2f0bb6 0x147426780f106e5 0x1f644c1816d0a6a))))) (q (q (q (q (w 0x249c3be8767100e 0x45433084e109aa 0x48c4b187d504ce 0x2d6449244d5831a) (w 0x99c26a85db17d6 0x3a455a44d5924e 0xe2c2c581af09c3 0x99c21c84dd072a)) (q (w 0x48c3ea8e59124e 0x139608a84d50ad6 0x7344d6848f1451 0x13741ca838b0b16) (w 0x4542b58e590872 0x10cc21e8d7489db 0x135427684e48a1f 0x197c091c9270246))) (q (q (w 0x6bc27087d489ab 0x99c49383270b16 0x10e426e838b072a 0x135472c81150ad6) (w 0x333c4d688da84cf 0x162c49385af039a 0x10e426e83950716 0x13542b58e590246)) (q (w 0x196c08ac267022a 0x99e67b8b108247 0x2cf21cac3530d69 0x28642fd86c7014e) (w 0x129c3c183f30caa 0x196408a44d5831a 0x202c240877689bb 0x1ffc253880f100a)))) (q (q (q (w 0x2c5226ec4dd0246 0xd541f787170c9e 0x129c32c87ff1016 0x200c60f813b100a) (w 0x48c5c784dd1012 0x2cda26ec927022a 0xf6a270c1150cb6 0x1e343a783cb00ba)) (q (w 0x244c6ab405d9016 0x153c1e385350e6a 0x1f64402880b02da 0x14743ff8807101e) (w 0xe2c19385850faa 0x1964325843909be 0x13844938115094e 0x6340918b8f09ba))) (q (q (w 0x28dc2318b3287b7 0x1ffc404878307e6 0x70c1334439831a 0x70e401843919ee) (w 0x14a440489f709a9 0xdcc4b242678ffe 0x10e626d80f10c96 0xfbc2a7851d193d)) (q (w 0x1964325880b156e 0x99c21c87d502da 0x136c25381c3100e 0x200c49382e109b2) (w 0x20143ec880f0ffe 0x4541ed8b0d09ae 0x70c0748e448387 0xf6c26b8927100a)))))) (q (q (q (q (q (w 0x3a446741c3822a 0x195c49383db0386 0x10c46f41c3822a 0x105448b800a84cf) (w 0x255c5308d750a52 0x249c125864d0c8e 0x20121edc1c3022a 0x123c51480cf00de)) (q (w 0xb7c6af44d5831a 0x137c19384d489b3 0x143c0918b8f166e 0x249c1ed81150cb2) (w 0x1a8c3e541238386 0x31ac3a788e10f8e 0x74231807f18ee 0x1f543648a291ade))) (q (q (w 0x33c50281af130e 0x237c074811b0242 0xb8421c8497160e 0x136432c812309ae) (w 0x4540e183db124e 0x45608a8657031a 0x48661089cd10cd 0x48e5f585db1699)) (q (w 0xa6457780c70015 0x4be0c6812e8387 0x1122099c18d0265 0x6342864327831a) (w 0x10e60c6850887b7 0x4b2098c18d0261 0x63409a412d831a 0x11260c68498826b)))) (q (q (q (w 0x142a24ac18d0929 0x6342834497831a 0x11360c6844c8933 0x112a227c18d089d) (w 0x63424d444b831a 0xea60c683a88937 0xe9a1d5c18d0755 0x6341d643a7831a)) (q (w 0x13560c6889a875b 0x28da26bc18d0cfd 0x63427144db831a 0x137e0c68a3489bb) (w 0x222a270c18d148d 0x63453f44e3831a 0x13b60c68a8089cb 0x1d32283c18d15cd))) (q (q (w 0x63444f4509831a 0x14360c686548a17 0x29ca287c18d0ef9 0x63444a4511831a) (w 0x17be0c6877e8ad7 0xc421afc18d06bd 0x6345934311831a 0x19360c687088c97)) (q (w 0x2b6a327c18d1651 0x63437f4655831a 0x1a8e0c68b248cff 0x2d5a37fc18d0ee9) (w 0x6346e24709831a 0x1dd60c68b868e9b 0x22a200bc18d002d 0x634173477d831a))))) (q (q (q (q (w 0x1dfe0c68acc85cf 0x2daa445c18d1169 0x63445d4895831a 0x1ace0c686b29137) (w 0x1dc23bdc18d0ef5 0x6343654771831a 0x227e0c68d5a8d97 0x15d2453c18d1b5d)) (q (w 0x6344f24575831a 0x22d60c689809153 0x10ba45dc18d15ad 0x6346e0442f831a) (w 0x245e0c68c5691c3 0x2522491c18d1bc1 0x6346ec4927831a 0x19060c686409263))) (q (q (w 0x1e6a3b9c18d0ee5 0x634708479b831a 0x255e0c68df69293 0x8e24c0c18d1c4d) (w 0x63471a4239831a 0x27960c68e3c939b 0xe32465c18d1195 0x6346cd438d831a)) (q (w 0x28be0c68c789453 0x269a51ac18d1555 0x63453a49a7831a 0x24460c68910946f) (w 0x3612112c18d0449 0x6340434a47831a 0x1be0c6806e810f 0x2332539c18d1c59)))) (q (q (q (w 0x63453848cd831a 0x29d60c68d7894e3 0x169253fc18d1815 0x15c524418d831a) (w 0x1dac1d683c100aa 0x113202ac30506aa 0x36343dc40578e06 0x54c3d245a59a4a)) (q (w 0x2b5430881649503 0x2aae0a1878c9553 0x113a49ec93d089d 0x398c3474ab5860a) (w 0x20541fd88789587 0x4ca43cc8131046 0x23b42c74acd80b6 0x131c0914ad78392))) (q (q (w 0x11e423f86de8247 0xd540db86b288f3 0x1ace0678bcc88ff 0x125a56dc06b0755) (w 0x2162570c3bd0956 0x2406948598342 0x1c5c1ed4ae7800a 0x104e2098a54960f)) (q (w 0x25e6003897913fd 0x11b42b589130931 0x2c3617f844c9617 0x143203bc0770249) (w 0x2c5609a8b118d2e 0x492592c9550a21 0x7ce2db81f303e2 0x1932593c1c913b9)))))))) (q (q (q (q (q (q (q (w 0xcec49a4b29836e 0x85c439433b8682 0x2012439c1271ad6 0x1db41d6493588de) (w 0x4ae1ce812b010e 0x113c37e8971010d 0x4ae1ce812b0edb 0x12442b7839d0ed9)) (q (w 0x1de4178476d860a 0x11cc386866f0de2 0x124404388890166 0x32c407487a485e3) (w 0x4ac3de80410fda 0x195c40747798922 0xf24408894d08da 0xd543bc8805095a))) (q (q (w 0x20123bcc3050ade 0x3a43d284af11f2 0x1043f687790f1a 0x15bc1aa812b0f7a) (w 0x1db405383050922 0x4e40aa89348ef3 0x12442b7812b0f7a 0x24ec193876d014e)) (q (w 0xd543bc84950e16 0x11a41784889860a 0xc9c444878d0782 0x12545b0870b1276) (w 0xd54095876d0ef2 0x1244182839d0ade 0x100403983a68257 0x2ac06d8a3f0226)))) (q (q (q (w 0x1a2c378893b089e 0x391c388870d0e16 0x2ac406dc47308d2 0x3244af411388e6) (w 0xf066ba880c85e3 0x9bc52e8c9b07e6 0x66c0b2846f0296 0xe6440082930532)) (q (w 0x12bc17881c5058a 0x3fc40180e90f4a 0x203445d87188297 0xb7c64d84391022) (w 0x32640cd816508de 0xb1c14982990592 0x11bc64d41c5895e 0x714125880d0803))) (q (q (w 0x200c07487a505e2 0x2bf20a5c14b01fe 0x281444941c58276 0x20041e98c6508d3) (w 0x71407d80f70296 0x36c5a2414b92be 0xfec723870b1276 0xc9c1e28ab081b7)) (q (w 0x1cd4379870309ee 0x92c6d8851d0a72 0x36c464880d0226 0x201c40188011c26) (w 0xf4c23440db8ffe 0x1e344f98de501b6 0x4e43ea813b02aa 0x59c0bf8c8b004a))))) (q (q (q (q (w 0x1e9407f80f705e2 0x20144af800d01d2 0x52c3ec41138296 0xd5447888090166) (w 0x11bc52e83af1562 0x3fc0aa8803100a 0xf1602087ed0276 0x11a66ba826f17cd)) (q (w 0x164c28e83a10af9 0x202c4088ca71402 0x198432d81af0422 0x1cf4096820f041a) (w 0x1c1438086970e96 0x1fb423483f30896 0x1cfc40487650082 0x564058817f140a))) (q (q (w 0xf143de8987119e 0x1043f6813b001a 0x11a450241598222 0x16443428650878b) (w 0x1ffc40889070772 0x202460489090a9e 0xfcc4a0844a88d3 0x14b43138d750ec6)) (q (w 0x201c4be854b0a9a 0x2c414c802308d2 0x40440084750016 0x9b440581c3101e) (w 0x88c36b82a904de 0x377c5f381c70422 0x1ef41078ddb041a 0xa6c4c3873f119e)))) (q (q (q (w 0x200a234c0410fda 0x250423484739776 0x189c10687630452 0xa6c4c3880b0a9e) (w 0xe522bec7bd0162 0x18040158029011a 0x38c070857f18da 0x1a1c39e89710ec6)) (q (w 0x1c1438086fd1282 0x2c41fd8bbb09e2 0xdfc35a40298286 0x1804029802b0146) (w 0x38c070857f0af2 0x1a1c39e8763025a 0x1c1438089410d2e 0xbfc6d0402b8286))) (q (q (w 0x1ffc006802b089a 0x4042d087a50016 0x50c014880301ea 0x6bc0e382230f1a) (w 0x147c2be820f041a 0x9bc4078a61101a 0x233c0b081630552 0x14a4403829b1012)) (q (w 0x1043f689870e7e 0x1fb45f387bd0162 0x2f9a014c9870082 0xa423a880f0552) (w 0x233c4c380410fda 0xae04f845a8053 0x233c4c3817f0016 0x2c231802a80a7)))))) (q (q (q (q (q (w 0xae467898702fe 0x202428f80a50a71 0xd3438b85af10ea 0x203425783af0872) (w 0x2d942458d75100a 0x59c50780530c5a 0x200c0158181100e 0x3b472b87a50202)) (q (w 0x27c02087ed1ada 0x261c467817f0016 0xbfc4c188aa80a7 0x604403816708c2) (w 0x203c04f829b0056 0x5d402981650552 0x261c0bf800b1ada 0xae02087ed119e))) (q (q (w 0x203c01582251009 0x35b402981650552 0x5fc02087ed0016 0x233c4c381750302) (w 0x14e4b8849a8057 0xa42046cc8501a5 0x233c4c38175058a 0x83a051c0410fda)) (q (w 0x261c46780a302ea 0x4b402d878c8147 0x1c44405869717e2 0x71c3de8acf14ee) (w 0x2964c380410fda 0xb240528b511021 0xe32052c0410fda 0x202c3c6805b0796)))) (q (q (q (w 0x1b5c1038bf70436 0x395c05282c7051a 0x233c3de80f10f4a 0x261c02087ed038e) (w 0x40c40140a5814e 0x1fb405180a5814a 0x3c43f640e18082 0x2d44163412d8082)) (q (w 0xe5602087ed06ff 0x13c60e3828d041d 0x384404896f139d 0x1043f681c7119e) (w 0x2b4c56740e1930e 0xfec71488008afb 0x2c2424d45a187e6 0x147c1aa85a10bce))) (q (q (w 0x114401858f1012 0x14ac403839d0206 0x384149822b188a 0x1043f681c7101a) (w 0x203a070c8cf130e 0x2943f645a18cba 0xf1c40240a58082 0x202c29a85c51306)) (q (w 0x23ac28e85910422 0x20242c78965140e 0x22ec3978747014a 0x20444038803096e) (w 0x60408180450f4a 0xa4c096839502ce 0x99c1258b4f0592 0x1043f681c701c2))))) (q (q (q (q (w 0x29605188cf130e 0x4aa070ca051395 0x200440485af87f6 0x201c2958d6d15d2) (w 0x1fb40bf81810016 0xe7446789870082 0x18064068491014a 0x1043f68d6d1339)) (q (w 0x14b42d78a0a8c5b 0x1fb4011873f1012 0x288c40689870082 0x384300862d1002) (w 0x29446780410fda 0x38414988ce81c3 0x92c30082968b5f 0x1043f680e10b5e))) (q (q (w 0x264c00540e1919e 0xb1464245af82fe 0x233c080800b0c03 0xa4402087ed130e) (w 0x200c080800b02fe 0x1043f680a501c2 0x2012052c8cf130e 0x1b5c14840e187b6)) (q (w 0x28c0bf820f037a 0x1043f68987119e 0x18741128c8c8c5b 0x18b44e546858b42) (w 0x1a2e2e68e4e8c5b 0xeec40584b71379 0x24cc1648bf91006 0x8440e382c70206)))) (q (q (q (w 0x1fb43ff89871322 0x1e9434588090082 0xa341ca812d1022 0x1fb431681c7041e) (w 0x28c46789870082 0x2012316c0a50ffe 0x195c32d868b80de 0x202428f872d1022)) (q (w 0x7bc4058587008a 0x203429586d717ee 0x83c0b388db0526 0x140e389910422) (w 0x1ffc05180410fda 0x18b46228807014a 0xa5a051c8cf130e 0x1fb431680a30b5e))) (q (q (w 0x28e46789870082 0x1e9440885f71005 0x1fb4076865b0202 0xaa440787bd0082) (w 0x203440280a3119e 0x9bc4078a61044a 0x72464385290552 0x5fc05180410fda)) (q (w 0x233c4c3818102ea 0x1fb430e8a4c814b 0x1b0a2d7c0a30082 0x200405887b708de) (w 0x35d22fbc4b70f7a 0x17dc1fd880d0c56 0x1e94080809f1006 0x20442d7880f01da))))))) (q (q (q (q (q (q (w 0x2c40080a5072a 0xa640bf81750056 0x233c4c380410fda 0x250c432402b8146) (w 0x8fc5f38986814b 0x1fb4467802b050e 0x2022015c0a30082 0x12441fd812b15d2)) (q (w 0x8fe3ff80410fda 0x20422d7c8811015 0x1cb43ff45f78bfe 0x2034022851f0afa) (w 0x2fdc0f2880b11be 0x8440b3897f100e 0x204409687a50416 0x233c1078287072a))) (q (q (w 0xac0e380a3193a 0x4b64c380410fda 0x200c0968c9902c9 0xac0e380a3193a) (w 0x40c4c380410fda 0x4b602087ed0056 0x32641438b7102c9 0x327409688090e7e)) (q (w 0x1043f6802b038e 0xae05188cf130e 0x2bac10481eb02c9 0x1fb40e48c99058e) (w 0xa2414589870082 0x4b605188cf0056 0xac145820f130d 0xaa143c0a3119e)))) (q (q (q (w 0x17fc0524395812e 0x11a420c40a596a6 0x14b411482f9078a 0x15242a585d10ada) (w 0xaa41ca800b0046 0x8345f380290342 0x6f40e381c31002 0x1043f6812d050e)) (q (w 0xac144828b130e 0x2fea014c0a3119e 0x12dc540402b8392 0x202a051c4ad100a) (w 0x4dc60f412d8446 0xbc401480410fda 0xa1e01480410fda 0x200a1cac2ab0525))) (q (q (w 0xa402087ed01fe 0xf24646880a878b 0x14c37644698796 0x11a41e283fb0752) (w 0x391c65887a48afb 0xa402087ed01d2 0x18b64b883c507f6 0x1043f6814b183d)) (q (w 0x2ac51f46b58052 0x2eec72383c50952 0x1c5c18083071282 0x1ad409d88d510f6) (w 0x10fc316880508da 0xd5440483fb0922 0x25c42be8469078a 0x1f640598b528157))))) (q (q (q (q (w 0x9946684301878a 0x322c72182990a92 0x384c18080f701f6 0x1bb437e83ab05fe) (w 0x1043f684690156 0x1874143843f0052 0x2bf44af40ab873a 0xc0601480410fda)) (q (w 0x2012183c1810a95 0x4ec0aa815114d6 0x307a234c3c50052 0x1043f684690602) (w 0x14ac07d823e8603 0xa402087ed100e 0x8fe1ce85d9078a 0xf72234c18312bd))) (q (q (w 0x14b42a28d1f0ba2 0x8fc234873f041a 0x1e340558de50faa 0x1043f6839d0602) (w 0x2ae30e85d90052 0x11a4190873f0ea9 0x11b45f6423f81f6 0x201c17f85088603)) (q (w 0x14644cf83b708ea 0x1043f6895f0272 0x202c01487ff050e 0x196c40885ff0cc2) (w 0x2ae05583c507f6 0x4ec07483010f49 0xa1c02087ed0272 0x2ac4028029078a)))) (q (q (q (w 0x1002055c3c507f6 0x3a43d281390276 0xa1c01480410fda 0x2042180c805078a) (w 0x197c18044018146 0x1002055c0ab101e 0x379429480db09b2 0x5546d8800d0f1a)) (q (w 0x257c64587a50276 0x10fc074813901ee 0x1b240b383c50922 0xa1c02087ed0496) (w 0x14a46d840db8052 0x201407b8c8b0296 0xe54154816501b6 0x258c12586c90526))) (q (q (w 0xa1c21f80290faa 0x1043f683c50922 0x1b240bf895e81b7 0x2ba443a8df88603) (w 0x53424b88090e2e 0x12bc0ac878d0792 0x1043f680e90f4a 0xe741e284910052)) (q (w 0x201c64a80050276 0x10fc0b3846912be 0xa41438301183e 0x1e321cac0410fda) (w 0x1e94257814d02b2 0xc0460f83c501d2 0x1cfc4048029050e 0x20341ce80db072a)))))) (q (q (q (q (q (w 0x257c02087ed0156 0x201401480410fda 0xcdc31340db8cbe 0x1bc43b180e300aa) (w 0x1c1438089410d0e 0xf14182812b089a 0xd24019405588ea 0x257c2a480271a3e)) (q (w 0x1fb454382ff08d2 0xf1414380290082 0x1bb44b8844881c7 0x198440583cb01c6) (w 0x38740598055100e 0xf141aa87d912c6 0xa40aa878d0276 0x5fc0e84055901e))) (q (q (w 0xacc64c80fb12be 0x1b241498a0f0336 0x1043f680290496 0x4ae0518a2681c7) (w 0xf1414380e300aa 0xa202ac56f0052 0x4ac08941598272 0x1043f683c50d92)) (q (w 0x44e014828702b2 0x149c4038c090bf1 0x387405980fb15d2 0x11d408987d912c6) (w 0xa40ac80551012 0x1fb41e28491050e 0x156407839d0082 0x1043f683950e7d)))) (q (q (q (w 0x52c014411392c6 0x201408980410fda 0xebc3d2411380aa 0xa402087ed01d2) (w 0xd540718c1f0276 0x201423681131012 0x1fb406d880f00aa 0x20341e282870082)) (q (w 0xb146d840558156 0x1d542948025041e 0x203407d80f7087e 0x1ffc4b1823f0156) (w 0xf14248895f00aa 0x36e02087ed0052 0xeec54989f31009 0x941dc83b7069a))) (q (q (w 0xf144b180db0e7e 0x1ffc0ac895f0276 0x3a43d2828700aa 0x36e01480410fda) (w 0x14a44f9814b1009 0x1b246d88c8b004a 0x3dc4af80db0496 0x1fb41e28491087e)) (q (w 0x1543ff81590082 0xa1c055880d0052 0x32c5f287fe80ab 0x200402087ed12be) (w 0x117a055c02900aa 0x20044af80cb0a2e 0xa402087ed00aa 0x38e449829681b7))))) (q (q (q (q (w 0x44e06580f7140a 0x3284385827b19d9 0xa407f8803010e 0x147c1ce80410fda) (w 0x1cc4543412b9012 0x203c2fc83cb1532 0x147c09583f3155e 0xe740aa878d101a)) (q (w 0x201c18d82ff0fb2 0x9439f88090646 0x257c089896301b6 0x200c02a880107a6) (w 0x1043f6802901fe 0x38744f4412b8156 0x2abc2f88463101e 0x21fc04383f30bd2))) (q (q (w 0x2a1c37686ef12e2 0x3ec330880b0796 0x5543c680ff1006 0xc6c17f80ab073a) (w 0x9439f85291012 0xc8c1e9811312c6 0x1043f6895f01b6 0x4ac02a88010052)) (q (w 0x44e68b8c1e81b7 0xa402a880101b6 0x374a06dc0410fda 0x9450b845f07e6) (w 0x92c14380e28257 0x1043f683d31ada 0x38e01480551002 0x2a4c3c683c71bad)))) (q (q (q (w 0x201409d8355029a 0x44c071896301b6 0x1e9416280551002 0xa407f880301d2) (w 0x285a0a5c0410fda 0x2ba439f8c8b1906 0x3ec1ce814b1012 0x3fc4af80e312c6)) (q (w 0x1043f680551002 0xd3454940e38052 0xc7c5c283b90776 0x1e9440180e30ffe) (w 0x4ec4af80e901fe 0xa402a88010226 0x36c40280410fda 0x202c32985a081c7))) (q (q (w 0x2a4c48c83c70e2e 0x2ac09d83551496 0x12bc02a88010226 0x3fc40180e90f4a) (w 0x201402087ed0052 0x4ac39f40ab81b6 0x200c25780ab1012 0x3a407f81370f4a)) (q (w 0x38c1cc896312be 0x44c09d80db100a 0x1fb401480551002 0xfec45240298082) (w 0x2ae1dd83a680ab 0x215206dc3fb0935 0xe2c1b940e38a3e 0x4ae1a680da8227))))))))) (q (q (q (q (q (q (q (q (w 0x4c20a5c0b30fb1 0x249c3eb414d80b2 0x113a0accb3b0fea 0x2b041dc423f87f6) (w 0x385c402427b91a6 0xc06237877c850f 0xcde2c28389156d 0x178c1c5c2b10a1d)) (q (w 0xe661dd8cd6872b 0xebe2e3889d0e89 0x112a181c3030a65 0x34fa1e2c4750162) (w 0x50c26a43d3896e 0x11a625b88ba8803 0x15aa284c1c11b99 0x2c9431f457d8e06))) (q (q (w 0x4d422383ac8bd3 0x179428844478de6 0x17e603581348bcb 0x126c09a83a5089d) (w 0x194e59289ea8c5b 0x10e22b9c5730bdd 0xd5408e4687895a 0x1ad65048b74823b)) (q (w 0x1b0e0b08163044d 0x17a2376c73d0bdd 0xd8460e45e98b26 0x1bbe46883b5076e) (w 0xf6a380c3d1092d 0x12bc224470b878e 0x1cbe2ef849a8e5b 0x15aa398c183041d)))) (q (q (q (w 0xd542b947358de6 0x1d1e2568cd68ae7 0x126a3b2c985010d 0x1f943b6c3fb06aa) (w 0x1f323bcc7df0fb6 0x1efc3e187c90eda 0xbc617886c88edb 0xd341b584491005)) (q (w 0xe661cc83b48f6f 0x272400548658052 0x118c236880117ca 0x1edc48c87170872) (w 0x4ec53d886506de 0x201a43ac80f0272 0x149c17f887b9532 0x2b7c64489f30a3a))) (q (q (w 0x197c407824d11ca 0x1b2243fc6611016 0x4e408689f3004a 0x22cc43f800b0192) (w 0xdac1b787b70e1a 0x4e4066827a8e1b 0xed41ea851915ea 0x12dc386487f8cc2)) (q (w 0x204443f836b1006 0x10c5ef470d8f4a 0x32409b827b0016 0xaf213dc0cd0186) (w 0x21fe1698be318a6 0x1fb4364802512bd 0x1c6433e895510fe 0x4e409d84970e46))))) (q (q (q (q (w 0xed41dc83bb04f6 0xedc1dd849684f7 0xbc44af8025038a 0x9ec3db89190e2e) (w 0x1c344028a7b0f4a 0x358443a41c59022 0x9340618adf013e 0xdac1b781c5021a)) (q (w 0x1c344028a7b04f6 0xe620e2c8110f4a 0x10e438b89190f6e 0x54c051880508de) (w 0x2f9409c88010276 0x39c401800b0192 0x71401480eb01ca 0x11ac36f41c59022))) (q (q (w 0x27543f4427b88ca 0xe6639a876a85e3 0x335a386c46f07b5 0x17fc283476b897a) (w 0x1ede02b856a8a0f 0x1043be4875860a 0x1dee2ff877a90ff 0x2252444cceb0949)) (q (w 0xa428848938a3e 0x215c25b87b09157 0x15fe376857e9193 0x1b9c2268def0f85) (w 0x236e05f87d88ddb 0x1432478c1451009 0x8cc32649079516 0x248649088669213)))) (q (q (q (w 0x101249ac2211829 0x1016226844f0846 0x108e1b781cb0b1d 0xe3a4a1c36b1b69) (w 0xdac436438f8712 0x138e1e384e2929b 0x143a03bc07d00ed 0x147c1ca4963984e)) (q (w 0x25961e388b4872b 0x206c40c8d531025 0x20f240fc815103e 0x20f24b7c7c7028a) (w 0x26ac3df4985931e 0x1f2c2378a730efa 0x200472286551ad6 0x8c06780a70cba))) (q (q (w 0x201470280c91ad6 0x261c30087d4930f 0xc1411f46019c0a 0x11ce2398800847f) (w 0x15aa300c65f0c01 0x20ac42049878052 0x15e02b89869057 0x1f124c7c0fb0c01)) (q (w 0xbbc3ff499199e6 0x263c05389938f7a 0xa405386549357 0x33d24eac7bd137b) (w 0x13c430049e981e2 0x18044f489aa89e3 0x263c27887d50cbe 0x24c6014893089e3)))))) (q (q (q (q (q (w 0x1b4e3c786d31081 0x335a3c7ccd71009 0xeec49949ab9322 0x265a3c7c0290f1e) (w 0x200a4f5c10301e2 0x20142568a7b01ea 0x195c32f878f1022 0x197c4f484f10c02)) (q (w 0x1f12278c98f0c02 0x2f6c45546018caa 0x1e3e3e687c7131a 0x34623e6c1c90b0d) (w 0xba2415c82b078e 0x10453842e99622 0x476256811c931b 0xeaa491c4ad1245))) (q (q (w 0xd34383498f8796 0xedc1dd877c93d3 0xcac19785c09413 0x49c4568b14865f) (w 0x282e059844c915b 0x72c4bf4a2388de 0x293606689bb199a 0xa640d0826502c9)) (q (w 0x2f3a52ec20d194a 0x25fc5e74a6b800a 0x1f44994a718086 0x37740b24a77940e) (w 0xee41c483b69503 0x248649084e08713 0x15a2545ce39076d 0x13c414b453f8a7e)))) (q (q (q (w 0x15a61f9832689e3 0x2aec20483d7076d 0x5f44fe4a93863a 0x27c14c82931aea) (w 0x27f6005824b012e 0xc7420a80c708c1 0x10ec2188d74955f 0x2c4998a9307ae)) (q (w 0x53c3be4431955e 0xeec1f2878d029f 0x10c441689fd1266 0x35d2218c8050cba) (w 0x10c40c649fd813e 0x267a218c65d100a 0x61419085490b9e 0x4ec57e8e448b9f))) (q (q (w 0x9401186c89527 0x27441dd8de6959f 0x5ec0bf8a8b038a 0x27446394ad39022) (w 0x2b4c36480cf105a 0x2a4c5678b2d0a52 0x10c432c865d0b9e 0xa433087ff100a)) (q (w 0x2904318856c8863 0x28822e7c8e90a92 0x141bb85290946 0xb7466786628c63) (w 0x160c46f82e505c2 0x173c31889d11b62 0x3241db83890772 0x141258021019e))))) (q (q (q (q (w 0x23a65678a05000e 0x136416e81c51be1 0x160c46f8c9902ca 0xa644e8817b140a) (w 0x329a26ccacf0496 0x15bc26c85f3110e 0x6141c483b90c62 0x281412588e90532)) (q (w 0x372c6f844d9959e 0x92c14c813902f6 0x203c466880a91d3 0x2343ea874f100e) (w 0x237c64c88e90192 0x1c4e885270b06 0x173a046ca05159e 0x1acc0468631030a))) (q (q (w 0x23dc1dd85190a26 0x92c1db83890772 0x196c653865f159e 0x269a046ca0509b2) (w 0x2343ff44d988ea 0x13ba046c4310052 0x204432d8805095e 0x1e94097868f08d2)) (q (w 0x40c72b87bd1006 0x99c16480f101f6 0x29c12589330776 0x144e1f1878c8863) (w 0x92c2f98649194d 0x5945b8849c8a33 0x1141dc85190a82 0xa64149819b04da)))) (q (q (q (w 0x10c612582670862 0x27f4137862b0565 0xa4c0cd84310016 0x10c44e5824b0532) (w 0x236014808d0ffe 0x20044068d531005 0x2382218c809100e 0xe54406449d869a)) (q (w 0x82a1cac809100e 0x58c65142c38586 0x173e236888e8a33 0xee2315c1831669) (w 0x10e2318c31f06c2 0x11b41ed488f88da 0x13c62788290919b 0x13c22b4c3050ad1))) (q (q (w 0xdd2474c17b0556 0x34a1bac459063e 0x17d2069c4170822 0x393222cc613081a) (w 0x1c61e49fd800e 0x236617588d89527 0x22da567c0410261 0x25ec1b448b7800e)) (q (w 0x25ee4bd8d2886d3 0x291a569c4b71781 0x10423f4a478052 0x5160a2894888ff) (w 0x1bb2176c2ed0261 0xa41ca46ed887e 0x15560208554872b 0x13d202ec02900b9))))))) (q (q (q (q (q (q (w 0x1040b944f58052 0x5ce1f183b48083 0x1ac2112c61d0449 0x1453846b185d6) (w 0x25e606389789293 0x8e2538c0291cd1 0x69471842398c3a 0x23ce19088f319b6)) (q (w 0x2ad2575c2a30f71 0xc8c0054ab5817e 0x104407e846101f2 0x2bcc1918bb49613) (w 0x21b45dc83b4964b 0x2cde1688c3a9667 0x142a055c34d0155 0xcf429f4b3b8bfa))) (q (q (w 0x14fe2c986fe867b 0x1df4417876b1c81 0x2cf639a8cb8905f 0x20f4421898512c5) (w 0x1df469684da9087 0x2d3633d8986968b 0x1faa5a9c5b7156d 0xfc0924b57815e)) (q (w 0x142a084c10f0212 0x69460a41258546 0x93c2fd4b61980e 0x66454d424f882a) (w 0x2a6e58881308bf7 0x20ea467c8cf1355 0x2bc32a49ab9a2a 0x20fc3c385729623)))) (q (q (q (w 0x335a5b4c831102e 0x2bac3e74b6b8792 0x203c271880a95d7 0x2dc640287ff100e) (w 0x2d3a467c8cf0f89 0x25860ba89610342 0x138a5c3c4ad1045 0x60c4e244e38546)) (q (w 0x2e1e5c38814971f 0x2bf25dcc305064d 0xf1c6fe4bc182a2 0x163a5e6c5c70b86) (w 0xa9a5e7c58519c6 0xa9623d8483054a 0x1612153c59d0b3e 0x11ee28d88a30226))) (q (q (w 0xa9c3bd84b10329 0x200c2ff889b128e 0x22743b787630e8a 0x289c407854f0052) (w 0xecc17f8536832b 0xeec46c816d0b7e 0x120e0c68804854f 0x1df4231846f13c5)) (q (w 0x271401283b70776 0xa409b80ff1272 0x30322cec8050276 0x2cc142822b0466) (w 0x167428a83751002 0x14a40b381370fda 0xee42508389076e 0x60c2878915004a))))) (q (q (q (q (w 0x3fc4e2817f0fb2 0x22c424b41378052 0x83c40282d3035e 0x94253892b1022) (w 0x22f443689db0776 0x4dc1b58d0d13a2 0x1e9407f87ed0276 0x27444e2413781d6)) (q (w 0x4e41bac0210046 0x4de49c80ff026e 0x2d1a250c8b51021 0x42c1ea840d0a56) (w 0x271403e815b1b56 0xee41908025041a 0x3f409b84a30e82 0x4de07f80eb1272))) (q (q (w 0x3fc49c80fd06e9 0xafa09bc1370272 0xfec119849b123a 0x19341158db086eb) (w 0x160c3f68375101a 0x83c39f8801035e 0xd3400580210196 0x4dc40183b90d5e)) (q (w 0x4e452687d911ca 0x2fec2a0858e86eb 0x2c02280430e66 0x239452683750046) (w 0x12b444043758272 0x1cfc07b87608a2b 0x162c0f782288b3b 0x17ec11445bf93ba)))) (q (q (q (w 0x4e403e85bf0382 0x1f8c05f87c68383 0x1d0663e880a8b7f 0x116a3b0cbfb0fa9) (w 0x104454183711396 0xdf438448a39186 0x294c2df437d874e 0x3514225832718ea)) (q (w 0xf0c6c14709864e 0x26ba458c43907b6 0x278e15080c10172 0x294e10d821f02c9) (w 0x93420a8aaf1a35 0x4861198120955f 0x1d52178c7dd05e1 0x2efc40747dd800a))) (q (q (w 0xea25a3c80b100e 0x147c54c4bbf86aa 0x2b0c0974bdb860a 0x1d9644b87649587) (w 0x1dca223c67b088d 0x2f147094897836e 0x2fc3f44bdd85fe 0x20945ed883297cf)) (q (w 0x1f3a5f6c839106a 0x1b8c2994bf188ea 0x1e343a78a688dc7 0x1c65e4a699016) (w 0x6d403186b097ef 0x302e05c8d689813 0xdee1bd83830aed 0x6460cb81910a69)))))) (q (q (q (q (q (w 0x2cd20cbc5270f55 0x149c18c8cf7185a 0x26845f78abc8707 0x2b1c3f24abd8812) (w 0x3056236877c958f 0x83c5fd80250fb9 0x30760db88d88fbb 0x307e5be833b05f9)) (q (w 0x1952613c0290a19 0x13f44788c2f8052 0x2272618c7d9015e 0x1bcc1d64c338052) (w 0x30f62be844e9877 0x1d3a629c4c71cad 0x31da62bc3e307c2 0x2ed263cc28701d6))) (q (q (w 0xbf22a1c5430c5e 0x2c2a5f9cbf319ee 0x30cc5834c7d895a 0x320e3308e70960f) (w 0xeec3308b071009 0x203c33088050902 0x12043be4c878cba 0x3bc53d4c8b8052)) (q (w 0x26a463e8800991f 0xa407581391006 0xeec73882ad01ce 0x19744078661100a) (w 0x321c09d86591022 0x53e1e4814e98fb 0xa4643c8f10601 0xedc1dd83e3100a)))) (q (q (q (w 0x2c465f844c992b 0x325417f856b0e06 0xed264ac8010052 0x20241dd81b7093a) (w 0x1f543f68e250efa 0x2034014813701fe 0x200c33b8974893b 0xc84403852b093a)) (q (w 0x2004237880d05fe 0x554402846f1412 0x1ef457e8bc10276 0x20040058029192a) (w 0x4ec57e8e70893b 0x136626c880e92eb 0xa5c14d865f1306 0x201c01483b70046))) (q (q (w 0x200440283e3133e 0x5fc0bd8a8a9413 0x20141f1899f1412 0x32561158b289413) (w 0x327e0648c9b8532 0x32863de8bc10f49 0x328e57e813b0e19 0x1c5c6518c870f79)) (q (w 0xeec27e8029113a 0xdac20689da990f 0x2c5e081c5021a 0x22f2651c39d011a) (w 0x321c00544cb8996 0x328c0a287bc990f 0x321c1db8029062e 0x127400588011412))))) (q (q (q (q (w 0x271459487d4828b 0x2343f681451012 0x9414c822b073a 0x282464383b70046) (w 0x5160058801093a 0x1c3c27a872d1941 0x2714401856b0faa 0xbf41b183611012)) (q (w 0x940118299028a 0xed41db834d062e 0x12740468a09190e 0x2c400839d0052) (w 0x10342658104828b 0x1d3c500431785f2 0x674180449d9016 0xeec01483e1100a))) (q (q (w 0x132e5e987d48603 0x16464d80a70801 0xa43f68c9f0f7a 0xc043a744019012) (w 0x6140bd89171516 0x7d40db840102ce 0x20243f6878d0052 0x1942200c00b0996)) (q (w 0xfec408880d110e 0x16ba265c49b14ae 0x246438b868709ba 0x46c402846f0996) (w 0x4ec086811902a6 0xd342b7878d15fa 0x200c0bf820f0b02 0x24fa08dc00b06d6)))) (q (q (q (w 0x1ef4265c50d0d2e 0x1e34014811b09eb 0xa4265411b8802 0x31f40e044cb8f1a) (w 0x5fc10680c9076a 0x132c3de41c18016 0x46e08d84010382 0x195c43981c50f79)) (q (w 0x162c2958b47035e 0x17142a68591175e 0x17bc3a2892f0b8e 0x31f4405874f113a) (w 0x38941b583b50776 0x70601487d50f1a 0x6740e28d470f79 0x171c5a389830cae))) (q (q (w 0x202c3a788030f1a 0x18e444d44cb900e 0x203c40885c308ea 0x197c32d89830892) (w 0xf441da8805069a 0xa440384cb0776 0x202c3a788030f1a 0x6141908c928997)) (q (w 0x8c5ae44cb8996 0x126c1a683b9004a 0x1c3c265880d07f6 0x22742b587450cf6) (w 0xed2265c8030052 0x1c3c24d834d0602 0x20341fd80290ad6 0x16be63e899e8603)))))))) (q (q (q (q (q (q (q (w 0x20143de846d13d9 0x220433081c5101e 0x132c18086590cba 0x200c3ea87ed0f1a) (w 0x2c200811b0382 0x202c3a783ae8237 0x267c2d7854d0776 0x6520e0c029175e)) (q (w 0x6561e888050cbe 0x20140ce87471021 0x6545a3865f0cae 0x1d1440388030f1a) (w 0x1d3c4058029113a 0x6561ce808d101a 0x28f4259833105e9 0xbfc40884950dce))) (q (q (w 0xed41db8659069a 0x1c3c38183fb0776 0x16e41ce80290ad6 0x67428a8cd6838b) (w 0x10840e28c8d09fa 0x6544f08b6305fa 0x23440681c10a56 0x2c1ce80290faa)) (q (w 0x200c40081450236 0x1ef402c8a9a832b 0x65407a80ff0d32 0x2c01488d70faa) (w 0x20040a2811b0f1a 0x1a640a687bc832b 0x19ec3c680f501fe 0x46c01487d5130e)))) (q (q (q (w 0x33220e0c801028a 0x1543d28677096e 0x1643de81c581d2 0x203440088030052) (w 0x71217ac39d011a 0x23440688030052 0x2dc09a41c5873a 0x7143de8c6d0006)) (q (w 0xfec44a825d05ea 0x147c0e084311006 0x1c3c3a98bad100e 0x14b44c385110cf6) (w 0xa43ea808d101a 0x2c0068275073a 0x51408d82b50f1a 0x7060ca88091002))) (q (q (w 0xc04788e3089d 0x15ac1a6835b0e06 0x14b45d6880711c2 0x200413a8029101a) (w 0x200c40482b5001a 0x6bc1ce808d04ba 0x232001c17f041e 0xe2c21841c5873a)) (q (w 0xc0e2852d175a 0x224c40340038052 0xa4406852d175a 0x20341fd80031012) (w 0xe4008803038a 0x704001813709e9 0x5143c6811b032a 0xe01488010016))))) (q (q (q (q (w 0x2e0208dc005000e 0x1c0c225419586c6 0x7160038bc28383 0xc17ac0cf17c9) (w 0xcc600380050603 0x20143c684dd1015 0x10060028bd28717 0x36c2210c0cf1405)) (q (w 0x132e1258a21013e 0x371a26ec4250805 0x87410444f5800a 0x2e62104c17f037a) (w 0x41228ace1f0c66 0x58448241058192 0x18ce54188008b5f 0x60c10685d10a89))) (q (q (w 0x221e7158a8290e7 0x362a449c02118bd 0x6a41ee48d78306 0x6ac2b648e38a8a) (w 0x11b44d341ab8692 0x11b431943498a9e 0x34ec2c3463388c6 0x23646ca8d86920b)) (q (w 0x148a46cc1b711de 0x57434e8d950d62 0x236410982150cda 0x30d246cc1b71ae2) (w 0x2e9a49fc18708aa 0x174c1db4a038c52 0xbf2504c31d16f6 0x2bc5644a8b8712)))) (q (q (q (w 0x27c64f88b089593 0x1252545c31d1515 0x102454544959236 0x994704491b9576) (w 0x2e6669b82990bf6 0x2e625e1c2431b61 0x395440b4b99840a 0xb8446f4bd3907e)) (q (w 0x321e4dd829898bf 0x28ba157c0c9055d 0x250c7124a2f88da 0x2c3658685489937) (w 0x1c3c32a80910935 0x11b422646558ad6 0x8439f4c9f860a 0x328e15182829943))) (q (q (w 0x282a653c3c70ed5 0x2dc3164a0b88ea 0x11141d5462d87fa 0x253a658ca73078e) (w 0x11c3aa4cb984ca 0x1c4c23c4cbd8772 0x5fc0c0822488f3 0x8340c583b68e27)) (q (w 0xee4516858e8317 0x6940cc8548945b 0x2e7e1ea8b9e8333 0x272a664c1810e7d) (w 0x33464a7897f0396 0x20042a68ccf09b1 0x8c5778ca50a92 0x34cc14d8cd1000a)))))) (q (q (q (q (q (w 0x33240c08029129e 0x333e01489a689b3 0x2c64281af0c99 0x136411587ed190b) (w 0x17ec1064cd19992 0x26468e8ce38566 0x136466481810482 0x2d745738cd08133)) (q (w 0x33240c081270132 0x1cd44c740998c3a 0x31941328ce299a3 0x1ef45af87331572) (w 0x13640c0861d0132 0xaac65b40999992 0x60400482411a3a 0x2644078cc909b2))) (q (q (w 0x2643998c848133 0x136411587ed0302 0x25a204cc7d51992 0x694704816503de) (w 0x60464b82431b76 0x26745ae4c8589b2 0x25fc0e58e090482 0x1364664818110b2)) (q (w 0x321404c8dbb190a 0x60461b40998faa 0x90616287d50132 0x83226cc1c71395) (w 0x2a7c0c082a91c12 0x26429682411a66 0x10c6cb48598faa 0x34cc01184d910b2)))) (q (q (q (w 0x14b41838241129e 0x1f544bf87d50132 0xc1e3b4844c8483 0x34cc6dd824319c9) (w 0xbfc0148cd089b3 0x118c2c987748ed3 0x203c32b86351022 0x20141e8819d182a)) (q (w 0x12823bac78d0052 0x1dd469e865b0776 0x1da43ff831d1002 0x34cc5478ab90bd6) (w 0x17ec0d281a112fa 0xa440582291c7e 0x1e3412080991012 0x834108897f03c6))) (q (q (w 0x25fa250c7d50302 0x1dd63ea87698086 0x1ef440083f309f1 0x27144dd81c31aea) (w 0x9bc4a7880f0eea 0x8840b282430cba 0x8340f184a109b2 0x1f540c0802912fe)) (q (w 0x12863c682410132 0xc26cc05b0ffd 0x1b244dd80970f7a 0x9043c68043138a) (w 0x1f54250897f0302 0xc7426c44f98132 0x694066897d0f7a 0x6960c0820d0bf6))))) (q (q (q (q (w 0x59412180430385 0x8340f184f9034a 0x6043c684a112fe 0x26b20d2c2410faa) (w 0x904121894f0ed2 0x1f5410d821f02ca 0x1c0c18341e3834a 0x200423a856b134e)) (q (w 0xa6c154880f03c6 0x90c4a78d33014e 0xa410d821f02ca 0x36ec0d282410faa) (w 0x10c0e841a58faa 0x6a464b815f03ea 0x2c320e8c1a502fa 0x78e23a89870e06))) (q (q (w 0x37b2183c4550a91 0x3c41aa82e31466 0x15543f688df011a 0x1764297802904ea) (w 0x69402c815f02c2 0x10f4323861a85c7 0xb8c40183690943 0x16409983070bea)) (q (w 0x29c014878d0286 0x5f464b880902c2 0x4ce06687bd034a 0x34c1b484a10be9) (w 0x155409a40d3800a 0x395c1dd838c85c7 0x234078803f0106 0xa413a82e30fda)))) (q (q (q (w 0x1ef42ec81a50a5e 0x2c09980d31006 0x316c06780c718fe 0x7440f18801019a) (w 0x6a40d38c971012 0x58405381a50512 0x2c52069c80f02fa 0x4ce3de80a70052)) (q (w 0x293a0a2c99d0289 0x246c4028e7108c6 0xedc2b383bb07c6 0xa4573831d18b6) (w 0xa420e8c7bd014e 0x1e340e88145049a 0x1ef40998c7f00b2 0x4ce0be80d3034a))) (q (q (w 0x20220a2c527139d 0x1fb40d281451652 0x4cc63282910456 0x34e0be80d3169e) (w 0x147432e88a71015 0x20240db86571022 0xe5c3f68aa10a4e 0x34e0d2815f01a6)) (q (w 0x1dc2099c47500ad 0x17fc2f4414585a6 0x10f421985f483a3 0xa2639a8a8683c7) (w 0x3982148c41d19b1 0x324c40642e38a3e 0x12a4255866e860f 0xe5e09d8c46871b))))))) (w 0x10ce25583bd0931 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,963884131992879242),(10,10847144907794660253719),(11,846849518089030855946956030024),(20,63),(21,8671005645374336917638),(27,4612122900030191558685),(32,6369424365788686804453782507085838),(38,8892267487368991449233),(41,229254281969738),(42,517964540790104126),(43,48384350666774),(46,8855085730906832756774),(55,9150666050926625734753),(59,66498631664601462463430801),(67,1558374128562061394),(69,309514329630138465305336471574),(70,133603213631566),(74,66498742345067554189582476),(76,129208119910446),(81,725166959570427995),(82,37783396492986990186659862),(85,1504317188130594886),(105,8966158051953891156119),(106,117659959279767),(108,1540284404713799735),(109,1558308699096408138),(112,1585390220042960928),(113,9150638968851158327395),(130,837770146475073671),(132,544759510679549847462653100178),(133,123709286916303),(137,995415378242396298),(138,1094496220117393614),(139,1558298803491717149),(141,117661637206151),(142,37782879903088132489469969),(144,37783396492986988307603485),(145,8929264586899236511901),(146,544999332492329015),(149,1558357079218675799),(150,97318524297328),(151,1288063580436160534),(152,1288063580436160526),(153,66526292525078),(154,1288063580368977934),(155,120410416210079),(159,1008893188419747873),(160,1139544310817661106),(162,37783396492987538264776733),(165,12214525975),(166,10551816859179431485457),(167,436897547668668433),(172,747786514375157185341655736334),(174,222104838832168),(184,15089702393262884872232),(185,123708951314577),(195,8523413684433464967302),(196,8993382433),(197,8597119600882812846255),(198,1117019163707097185),(200,1612345298024603689),(202,71032730763038616022532234),(203,133606435250323),(204,127006882013353),(206,15033565217),(210,15503646766),(213,136355549880457),(214,7416487435123968778406),(224,1932092624492707862),(225,7932924208295196278922),(226,8929061901823173116039),(232,37783396492999086156791868),(239,7707625169460437423097580949741640),(240,128452353101016640017219596),(241,133605495578802),(242,12685009069),(243,138544975421531),(244,1094503917571096749),(249,623994324093756131316914692244),(252,3288653839),(254,50179614501320403205255507223513284614),(260,8892172917275381571719),(268,1918682085339255078928),(274,1035928528602734689),(284,623994928667391393435467890744),(286,34456525915544702910005266),(287,103367400792108542871592982),(288,133056410607662),(295,1094498968694907027),(297,8929070911221921120426),(299,104580717400720310513917982),(305,7707625170669437038695704552898632),(307,1094478076094898315),(309,134702188298408),(312,134702725243050),(313,1044962121572802695),(317,1837521980254511180),(323,123155772473377),(324,3948013103325702045758),(328,599228873441254880664056217746),(338,544984488280006700),(339,59489078611643519304379446552884011050),(342,10469777441),(343,842273747377578119),(344,3449203),(348,1414163272303001642),(349,172627352576050),(350,172627352576042),(351,172627285393450),(353,103916399624367),(363,109412029908202684592807978),(369,896306371617738378730550288463),(370,981871590655582346),(371,414381198463688751),(372,3357586677029776121870),(374,1288059732145463310),(375,355810211233259542),(376,931005871429888218022766116918),(378,118211393020039),(384,932345737978658951),(385,13208337187768711700553),(387,1058472919313989746),(390,15052930516600733884422),(391,9187568539678377894089),(392,827042477460455760500823244872),(395,601709891565230457882338902151),(403,1540279456911474758),(404,70730646931632093517660294),(407,1657386792527667271),(408,13893034119),(411,8707921672962785812686),(412,100066162565254),(413,1058466323519627465),(414,131957033328807),(415,13356040329),(419,1135037413930393772),(420,36574175471427284665614392),(430,32039633624114613744893967),(431,827043686533867342118183862342),(434,118211594494102),(436,1053963273782313099),(442,1058459723630903455),(445,1630361895557537869),(446,6774587279018832520536411041497158),(447,1139513522008703144),(449,8966176092743297212554),(450,8855446083207043825808),(452,13893214406),(453,12987588814957059964960),(454,1747449987975569480),(455,923349534779777160),(458,1089999768120098866),(459,118208171401249),(460,32342566113845914806902846),(467,1504246261309063238),(468,1504246261309063182),(469,1504246261309030414),(470,1504245711217672206),(471,508963937866727472),(479,13577366650333038239821),(480,1098993770350174322),(482,1540297598853333023),(489,1094443435035156509),(491,132505379938511),(493,1585320401054597152),(494,9150666051479267508390),(495,113812943978641),(502,1080987069898670224),(503,12987016787981905813536),(504,355818457570467857),(507,34759827421229969580310534),(512,1053944579668435079),(514,846853145309220564801958363154),(521,8523382168583599734931),(525,623994928667413969166757707983),(528,968389382498607239),(529,1058470171138973835),(535,3579078221850168524829),(536,111834567592453645356679218),(537,12986944727089064566861),(538,1103511116020621519),(540,1585320401323098144),(547,1062178850905948235340437512206),(548,190221686366282),(549,1540279456911474710),(550,1540279456911376406),(551,1540278906820018198),(552,119311441748175),(556,1139544311086096562),(564,126039482614154373561286685),(569,12618554848791562485782),(572,29319734988390493440786438),(573,4787230566592869173743951543910560),(575,264946674421302480245042307086),(577,1117019166458962054),(582,134156727574675),(586,1589821252104241226),(587,1585320401323032608),(588,1585320401323098192),(589,190221619183690),(590,111230030490288337657135151),(591,16242155731),(607,37480131907821365445066780),(608,8670983144970466771151),(609,128658296430691),(613,8966135553199758074039),(614,139103053766856),(615,9298240006267967611082),(618,279240771163570190),(619,37782916774058281973399612),(621,436899747295903776),(622,12470512455318239862802),(623,4612231017210124419128),(624,1288061931168718870),(625,36574175471427284128686112),(626,279253966913945622),(628,284755528881373903497283764246),(629,7140032177226189398194071995605024),(630,544983387828838450),(631,29319845686886377241960470),(632,1121499123901980838),(633,3357663246472329019406),(634,1035930730847658123),(635,12322888959833724805134),(637,1558308699163549783),(643,37783396492986989851140125),(644,129204361732241),(645,544999332492329016),(646,3539006),(647,3440702),(648,3407934),(649,123709085573136),(650,1121529912307933331),(652,9335142475223409205418),(671,309519165923789306921090285597),(673,1080990919330308294),(685,37783396483989687744757812),(686,931039717331005828323848421448),(688,1085494518957400233),(690,1121523314097250473),(692,12618523262569463603279),(693,3506238),(697,3984978655114472964138),(698,940939006552453628518105317419),(702,2809918),(703,481939041164967978),(708,8670987641972487217325),(718,8670866033785418539146),(720,1974392),(721,61147003124512628533347499552801423432),(722,117659959279639),(727,131953543487632),(728,9298240007368015610001),(729,72543149938050993176117310),(730,76171477315281164759933111),(735,8486322015906839584791),(742,1085496716705521803),(743,113643491678320666228826199),(749,1013431426757615773),(754,522480784197009458),(758,7895918098815776399390),(759,3473470),(763,138546586230899),(764,10551893428620440625174),(765,100617193595030),(768,8264852966543722807318),(770,37783396502006285545832488),(773,921139219441970303187357958226),(774,1139547611231699122),(780,136355885244595),(789,1040455772226838663),(790,7018560560291902968517783527350291),(792,986406529787338887),(793,945830146903646297),(800,436899196801892384),(802,9150688574425945243852),(805,123624987840968476690931730),(806,3959832618),(807,846853145309220565352855535686),(809,4612194984015327379516),(810,3357640721874572009491),(818,213856219643910),(819,13355924648408021327914),(820,216055242899462),(821,23575750664013640577925126),(822,213308745809960),(823,213310893555784),(824,222652312666118),(825,224851335921670),(826,224853617901608),(827,119857237205085),(828,8486326530506415587462),(829,3514655),(830,3547451),(831,940939013525403965817992208413),(832,1058470171944280203),(834,132506587684998),(835,12987070831177367224352),(836,11437526291494759424041),(837,9150666050929377599622),(838,3383583),(841,911198831170329092483483123760),(842,963879732268687506),(843,3547423),(844,86871888756769),(845,220455571390504),(846,3187043),(847,3187015),(848,968389932254576791),(849,1504253408134668358),(850,3350823),(851,3186987),(852,17531121683048928624328710),(853,1085496717980950733),(854,37783101309046414865981457),(855,13893157003),(856,463901001343385614),(857,972895730905047175),(858,9187573026233292767366),(859,1099011914909573335),(860,9150593984536695742522),(861,7626493056676983223126425174900808),(863,17833685210871661313736710),(864,1135043461982617789),(865,131953543487662),(866,10588710351726105116694),(867,3547447),(868,1094477526070509718),(869,4027015218),(871,1693419988130209847),(872,3285347),(873,1080987069696835665),(874,222656742391880),(875,842273747646120104),(876,1288077325875019807),(877,11585118287070851620893),(878,27808651491856696322809878),(879,224306009833544),(880,64685206127272410331078795),(881,7261360160768925175141195976376392),(882,1117015863359905820),(883,12618090910408166268998),(885,9150566931049000927325),(886,846816880043695580120248672326),(887,1040451924674601105),(888,3481935),(889,3514703),(890,129207784546474),(891,3187027),(893,1711502556964552764),(895,37782916796570231252451357),(896,12987016787981905428497),(897,3514711),(899,13356005721448725102666),(900,846820507706706249576388157522),(901,12987016787981637378080),(902,1585320400987488288),(903,3514715),(905,824254950284402785),(906,133056746512523),(909,1085487920612253835),(911,74961665925842512922607766),(912,396364600662482975),(914,111225787617547597250273360),(915,1824024375511933004),(918,1558298803491651613),(919,12765664867396090413107),(920,127005338452103),(921,129204361674891),(922,2744382),(924,963886330949066886),(925,3416427),(926,3481963),(927,129205167055014),(928,131955220553809),(929,3357676760020258635807),(931,4612122917624391122976),(932,123709890977992),(933,3481969),(934,3383355),(935,131951059410991),(936,9150566911255912357917),(937,3416435),(938,1053962173465280650),(939,3039585),(944,1035927981262946350),(946,8929278093848820244542),(947,3449191),(949,4612122911575868964893),(950,856727655831627959770402185246),(952,4612231017210392854588),(953,4027015210),(955,4169401060405654708286),(956,856725237389638863760793460790),(957,4612231017211466842174),(958,436897547735777312),(959,4612194984016132833342),(960,34760417753075723381891134),(961,3948017612972844769342),(963,9298240005718076661856),(967,73148646198826344638726174),(972,1040455773166362759),(973,106394622638968621897580576),(974,9298140877039728304144),(981,16309305491),(985,1080950782457413665),(987,396364600662540310),(998,1062978719843836079),(1001,6715398548333900587023),(1006,70730646931628243549544618),(1015,34457559077345613054541847),(1039,7505090787060779112545627602010162),(1045,72543814282106348826730577),(1046,136354475982937),(1047,76170222544800059247542304),(1057,599233709661082646261868773414),(1062,601709891971112877298493800648),(1071,1008894837888516235),(1073,1094502817254269129),(1074,932356180050411552),(1075,1414199006430904349),(1076,12322934001327489499206),(1077,14832836817),(1078,13893189833),(1079,118211593576471),(1080,111227595520068409375907920),(1081,1085494518957334663),(1082,3800425643785434152982),(1083,9150621011627119288416),(1084,7018337710537631101633530939990094),(1085,13208904651218371756102),(1086,1117019166458298457),(1087,436897547735752736),(1088,1974396),(1089,120409073729670),(1090,1094503917638443206),(1091,76171477315281166639186055),(1092,66499000698567076326113426),(1093,4243233078742872473638),(1094,8929061901822569136263),(1095,12987052816778924843040),(1096,2892063),(1097,127008760848519),(1098,522480785270915134),(1099,58827899101231),(1100,1751930493697449994),(1101,4464634545523806371902),(1102,3383358),(1103,3473467),(1104,3088695),(1105,8966176086696251818199),(1106,50583642456126),(1107,4612194984015730008106),(1108,481918149437308975),(1109,416),(1110,30238650318862),(1111,117581244339748101895807014),(1112,123323420671523352985853984),(1113,3481959),(1114,4612194984014522073136),(1115,8486344547653704138899),(1116,9150404784419448447030),(1117,126039482614154373628649532),(1118,1058466873409683663),(1119,123705729720470),(1120,9150666051479267770566),(1121,1094495670428688586),(1122,127008023109782),(1123,123709622509772),(1124,9298212941231439978587),(1125,4169432578454475628561),(1126,12987052816778589241376),(1127,623989487689330235919275655198),(1128,116562259992721),(1129,1035945575932575878),(1130,106393515870362343802937424),(1131,9150666051479267565703),(1132,4036845962804783190922745389559607037423509522),(1133,100061396852759),(1134,119311240388806),(1135,1094478076094898346),(1136,4243233078743140909098),(1137,9150666051479267647654),(1138,10738720915),(1139,108205613165563492789141574),(1140,1121499123834757255),(1141,132506923163787),(1142,65893947393870761792094364),(1143,11142315338119512449038),(1144,15032655903),(1145,9150666051477992497287),(1146,1094477525801844870),(1147,123708951281809),(1148,123705729663121),(1149,36573880323514957748928556),(1150,1135043461982617785),(1151,14020088512500382261301),(1152,4237642543515028428393852329292736487647207468),(1153,13423141001),(1154,9298240006267967348906),(1155,279253416822489110),(1156,63225878470698),(1157,837771247731761298),(1158,121504357154906),(1159,1044962122311065775),(1160,309521584070576447957808676896),(1161,3514721),(1162,3449143),(1163,279249568330498086),(1164,3383643),(1166,2842939),(1167,3416379),(1168,37781108803955435071840278),(1169,37782510941182860370116639),(1170,12550643846),(1171,463901001410535438),(1172,1094495120471548054),(1173,1013431426891784399),(1174,1040449725382910154),(1175,3481903),(1176,927837191353401366),(1177,13960339595),(1178,1085494515534741673),(1179,120407194747014),(1180,14698143878),(1181,3449175),(1182,1292580927314640918),(1183,40379986168199147558125788063388024966),(1184,3383639),(1185,1058470171944542347),(1186,2547999),(1187,13872496542763753201720),(1188,963884131993116811),(1189,3547439),(1190,129207314800841),(1191,1040432131183337622),(1192,9150593984536427307062),(1193,4612122917624927993888),(1194,3416445),(1195,63225945612343),(1196,842269349062525062),(1197,986407080079843475),(1198,102815008637062),(1199,12550660230),(1200,8966176068551893704873),(1201,468430992672538662),(1202,37783101309056311812931632),(1203,11476811910),(1204,1094504467595583658),(1205,1094495120471548039),(1206,355814610286411807),(1207,1035951070201561121),(1208,3416411),(1209,465561775549407417097021457150760446427167),(1210,123157584338977),(1211,2744607),(1212,8486470661088258408595),(1213,990912328639283339),(1215,127005875364010),(1216,2515318406800869481697668424515616),(1217,15100354663),(1218,8634112177563386011744),(1219,428),(1220,13208413754460270542886),(1221,8633787858466026315806),(1222,32437740757014),(1223,12322933991431280402446),(1224,9298167939323516395550),(1225,927828387811295254),(1226,120410483581133),(1227,1135030266030686301),(1228,1085496714893582504),(1229,1135039063399211180),(1231,127007553347719),(1232,133605831123122),(1233,7933032288087505436807),(1234,8486484158686758821927),(1236,118208171532426),(1237,9298212975317508284491),(1238,118209782145162),(1239,1918659564040838266886),(1240,13208332681418425950255),(1241,9298275992726473170974),(1242,1400686012351053880),(1243,91277847263391892178780174),(1244,1612380482732572742),(1245,100615985488010),(1246,10133700639),(1247,114363102060679),(1248,13651153631026661179442),(1249,4464580488031875031078),(1250,1053944579131490442),(1251,972895727079022663),(1252,1094493471136538771),(1254,4464621029226359275576),(1255,15772434571),(1256,129207314800838),(1257,111225640025575111036100625),(1258,10604437536),(1259,123703447691379),(1260,129205167063215),(1261,1139531116342493384),(1262,11745444009),(1263,109411771653779054783848495),(1264,132505044328583),(1265,299607785746815195682787483658),(1266,4612208498113751253054),(1267,186372858675272),(1268,13356357008817132494946),(1269,1135030263950172253),(1270,309514329630174494103362068497),(1271,91277847339953085911261201),(1272,1094501717742641311),(1273,123708951281825),(1274,599232500292500697545736077446),(1275,16643465271),(1276,8302003220902327795859),(1277,85770296074299),(1278,8486470650642897944723),(1279,8486470663288824971398),(1280,13577366650333239574576),(1281,9187573052624927924434),(1282,1094477526137757831),(1283,11812593803),(1284,8892371099301170503857),(1285,1540297598853234743),(1286,1013428127551529110),(1287,16644513965),(1288,127008023109834),(1289,123709286916174),(1290,118761685926035),(1291,118211594215559),(1292,995413729243398294),(1293,1288077326344781855),(1294,995413729243439254),(1295,1058469622188753101),(1296,1094498968359362743),(1297,1540284404713701431),(1298,6899911046515666509959),(1299,1843324),(1300,5111781311527983705351631355232316),(1301,102261762416683),(1302,8929282591400865906855),(1303,106390084357094681826557981),(1304,10671595610),(1306,871585959134110393705056444448),(1307,4612122915973915475997),(1308,100949475365906288218857546),(1309,1842020078430904330),(1310,4612122917624525439038),(1311,27506161805062804009533446),(1312,127007620407462),(1313,1121520016703504534),(1314,74962330121229603585056975),(1315,1089999768119722022),(1316,27506272503542194532073478),(1317,1558304301117038671),(1318,8670902060383414247575),(1319,29319698112933787565547542),(1320,87421711704209),(1321,98967926202513),(1322,1040449725517127830),(1323,1558314197057232970),(1324,9335146991469098057834),(1325,1013413832088191132),(1326,56221876731642479375466634),(1327,1139539913509396685),(1328,1099011914909311159),(1329,13577312604388663763017),(1330,13577312604388730871887),(1331,12987052816778052313120),(1332,111230030490288337657126959),(1333,126458200187019),(1334,8486322008206566809616),(1335,8966176068551625236614),(1336,136351656067094),(1337,4169401058206027333664),(1338,12987016787981636984849),(1339,932341340938838155),(1340,56221766037669437796352171),(1341,138548934877277),(1342,1058459725509836934),(1343,29319845736440270149992480),(1344,824257699667894444),(1345,118761685926023),(1346,224308023345251),(1347,12322906976431257542726),(1348,132506252337354),(1349,1040449725651345608),(1350,8486475169637500305608),(1352,73148683042801838890270855),(1353,8486488680436113793171),(1354,931043344219167655751412547668),(1355,76171182126839191989092411),(1356,13208413754460270772294),(1357,34087008198670),(1358,116010826260627),(1360,1121523315976364201),(1361,1121529913046130869),(1362,73450914556265487358607560),(1363,1040455772629491847),(1364,616567590146571189319584022696),(1365,9663946783),(1366,9298276039463033012434),(1367,8966171580347039801491),(1368,27506272503543844001349638),(1369,11437373169657520209951),(1370,103366957998188231465033759),(1371,8707921672962785788108),(1372,98416425255046),(1373,1040450275608510671),(1374,8966135551550423122054),(1375,10671513628),(1376,109412145684615),(1377,27808651527887142609215510),(1378,106390785351392678063595552),(1379,8634112154473641828406),(1380,10551947470167238508575),(1381,26297235985448724523532298),(1382,86441110967250403264217105),(1383,1288061931168718862),(1384,481935743771074619),(1385,37782879876059936313393181),(1386,9003105606939157643476),(1387,581900130816564151434351984796),(1388,127000640020519),(1389,12322785372643577421855),(1390,119859250954375),(1391,1094475876803010707),(1392,12986944727088460570656),(1393,1040449725516931207),(1394,1139513522210095274),(1395,117658348609675),(1396,71032730812578761746538634),(1397,1116992773749678110),(1398,132503433502889),(1399,968374537145409671),(1400,6936839127603273488371326264623110),(1401,1040450275608092807),(1402,76171292834334579537576138),(1403,76171182131347190535807180),(1404,127008023118031),(1405,27506272508047443628711954),(1406,100616052662407),(1407,10738720791),(1408,118211392823431),(1409,111225787599529900205940815),(1410,118761684885527),(1411,53332220182560),(1412,8966158071747717619862),(1413,4464548965584940433470),(1415,1666456664415027250),(1416,34088551710751),(1417,136354476007629),(1419,129206576603275),(1420,8966203116541158547657),(1421,1121523315976626377),(1422,76171477315286115515269330),(1423,1094504467595583690),(1424,1139544311555875029),(1425,1139544311555596466),(1426,74962256293718162582790279),(1427,129205167055017),(1428,58827831918639),(1429,116008611299462),(1430,76171477315281164759916679),(1431,118207567044679),(1432,1630361895557636173),(1433,130306356666570),(1434,127008761258150),(1435,14020088509751536082989),(1436,1040450275608019079),(1437,1103448435065339960),(1438,34155954825249060804501518),(1439,1139544311555645621),(1440,828762948495466634),(1441,1845914700889494800027447644577810),(1442,623984045235574534627597467680),(1443,13577920662914648899632),(1444,8597196169225585631392),(1445,13577366650333038387277),(1446,287),(1448,139100906021032),(1449,623994324019996184319509495980),(1450,972895730904850567),(1451,1135007169977245719),(1452,972895730502393991),(1453,8560329705972183711912),(1454,8929061901822569136274),(1455,8929264565456209174663),(1456,1040455770481967273),(1457,1085496717980852429),(1458,136903762043084),(1459,1121523315976560841),(1460,5111761502069503500065462410526762),(1461,3579082724900241408017),(1462,911193692718559914615343013959),(1463,9335146978823103701131),(1464,74962256289213462838968352),(1465,1094498968963309715),(1466,1121529911972421813),(1467,8855491084563197567006),(1468,819742003734659211),(1469,1044962122311327951),(1470,1058466323519676623),(1471,1058462474557808840),(1472,8670987639222433071242),(1473,945838393240854617),(1474,118211460325511),(1475,9298140911124588765262),(1476,1040445877025063113),(1477,1058466873409667279),(1478,14020088512500852293692),(1479,8634116660276319305863),(1480,13960339531),(1481,36272091640008665385730100),(1482,127006881923177),(1483,1116994968142667834),(1484,453139555803097756709925568650),(1485,1121529913046376658),(1486,1121529913046393045),(1487,1058469621383405766),(1488,86441553801713007995387935),(1489,851282596369686674),(1490,13893156939),(1491,1099011915513651410),(1492,127007486197895),(1493,13355924648406880313355),(1494,1040455772629557383),(1495,1044962121035997319),(1496,1089990971155439762),(1497,127008023109779),(1498,9150666051479267909830),(1499,194075815280699),(1500,12618036865563303231567),(1501,12618090910408166268950),(1502,9298276039463032750258),(1503,12322906976431257542670),(1504,824246153520488583),(1505,73450582451812417874075794),(1506,74962367014719950362837190),(1507,116009685147786),(1508,8375664079363223412871),(1509,1058472920723611783),(1510,7464550728467797728579036809797680),(1511,1058470170803470504),(1512,87421711696006),(1513,70730425516595134570651710),(1514,1116992769656299574),(1515,10671595654),(1516,1139528365683449910),(1517,886401642377635721902182555727),(1518,614091710584585824026916094023),(1519,1094503917571096746),(1520,70730204169238078947467402),(1521,14020088505352482938909),(1522,118211392749703),(1523,9150404781668655423511),(1524,103916399558813),(1525,123709890822301),(1526,59487983428382150590640564383324520527),(1527,133605831155925),(1528,1116979574979878942),(1529,1094503917571219660),(1530,13872514559911175979096),(1531,8966153565948462940307),(1532,132505044115595),(1533,1035927981598785670),(1534,8671005642625087791238),(1535,109413152407687),(1536,124807925784691),(1537,120960977551507),(1538,132502896558225),(1539,1044962122311000233),(1540,3800385095994014294027),(1541,93694961032858202682998803),(1542,124258908258418),(1543,936858134638633100),(1544,9298240006267967250602),(1545,1121529913046163637),(1546,4464548962835691454496),(1547,103366643761299),(1548,117659959222411),(1549,10551947471814962438158),(1550,91277847448039477437923375),(1551,1058466323519627468),(1552,114852565094406981922807837),(1553,968388282987135111),(1554,127008761233447),(1555,432),(1556,1121523865061097589),(1557,114363102445643),(1558,972895730300936330),(1559,2147737622),(1560,12214607903),(1561,413),(1562,8966135548799832473746),(1564,128655344132262),(1565,1932087675817869326),(1566,391858252256100374),(1567,1094498968963571890),(1568,73450582456316567458594962),(1569,1139539913509134509),(1570,1040432681274695830),(1571,118208238706823),(1572,8929206034605582499975),(1573,8892339564757392293904),(1574,1040455773166624934),(1575,1666447868322136114),(1576,599232499111764944048062873734),(1577,1013431426891366433),(1578,129204025663563),(1579,1013424829015400495),(1580,11437499272096421175334),(1582,1040450275608436886),(1583,9335146978823103660189),(1584,113813010702471),(1585,13892198475),(1587,8486511180284925698087),(1588,11585118260682304167978),(1589,927828394320977935),(1590,12765628834200420605963),(1591,13577312602188029493265),(1592,11437373169657520111647),(1593,9298140851200600817696),(1594,12617969311018801094687),(1595,123155906691105),(1596,123160000331809),(1597,1085496717980573866),(1598,1974481),(1599,113260301246479),(1600,11409866798),(1601,16174530593),(1603,824256599485046922),(1604,9298276039463032791218),(1605,66526963695648),(1606,1974368),(1607,1135027512486404189),(1608,968375087236792467),(1610,98413471817775),(1611,1094503917638443174),(1612,102816753819818),(1613,8670987648569691291822),(1614,101716571013289),(1615,103367622153040725921095702),(1616,1058448728514551943),(1617,11437526295343385591830),(1618,837765749569536138),(1619,37783101264010418793480221),(1620,1139539913509036205),(1621,8966131047950527881366),(1622,1008893736698773562),(1623,12483739711),(1624,6774604611388197632482549650612238),(1625,8707921672960638042284),(1626,29319845682389375690997777),(1628,8523229028602338467990),(1629,106390084321065885076029457),(1630,1053962173465280683),(1631,729175),(1632,91819959640199),(1633,4612122917624928157728),(1634,2072672),(1635,120407194681478),(1637,1058470170803527855),(1638,1058472370632253579),(1639,66527433523256),(1641,134154512908402),(1642,1135028616763613340),(1643,436899746759032864),(1644,7969961829223346978962),(1645,127005405601927),(1646,96768768680071),(1647,123709286916241),(1648,96768768532615),(1650,132503232192687),(1652,13577348635934797389872),(1655,1117024664621359272),(1656,13355929156955920621615),(1657,9298140884736309698590),(1658,123155906789409),(1660,1121523315976298665),(1661,614090803558139179633424580776),(1662,5030631863957386563715866889134251),(1663,65894353330339971014918343),(1664,76171477315281164491440278),(1665,56221839824645732097507474),(1666,1121524412602171542),(1667,981901830581215370),(1668,8892398125847945208020),(1669,981896331680530578),(1670,129207314809039),(1671,1094475325906346131),(1672,1117024664621293736),(1673,136354474958935),(1675,118209782218911),(1676,963883576465236046),(1679,15637799081),(1680,11437499272096421175318),(1681,8855364996965891448886),(1683,1558296054712582175),(1685,13208386729564038815782),(1687,8458388799046729633446774136520764),(1688,13356577678601401155626),(1690,8929264587446643253417),(1692,18943669410329915909079727572120764447),(1696,13208413754460270772262),(1697,968375087236694151),(1700,842274846889312426),(1701,109412029908191688335450154),(1702,846779546028318867),(1703,8265123242997524987979),(1704,8633913996085943459883),(1705,111829881547431942942285874),(1708,1630414672786972714),(1710,129207314800711),(1712,1121529911972405426),(1713,1135043461982658745),(1714,73450914497709894297575559),(1715,1135036313881682090),(1721,72543223806133317556904076),(1723,8043618171438351753274),(1725,1824026575072108616),(1726,1135036313881665675),(1727,1135036313881764015),(1729,1837537373954220104),(1732,9150666051479267631279),(1733,9150666051479267565734),(1735,1842038771873669164),(1737,100617260679191),(1738,1823983689688825871),(1740,1914089222441812010),(1742,1058466873409659027),(1743,299610809242095478857383075846),(1745,100617126535303),(1746,13208765039629923311714),(1747,1040449725517127703),(1750,9187573052624927580329),(1752,8966135553199758000274),(1754,129207784521867),(1755,1062978718233125037),(1756,129206173704365),(1758,8966171583096624423118),(1759,1139544311555612853),(1761,86441553765684210439553055),(1764,9298276025712023183453),(1767,11812519982),(1768,113813010128967),(1770,108202661326189092844003375),(1773,102816082665617),(1775,100617059377297),(1777,9335110971468507898056),(1778,113259361722383),(1782,2072688),(1783,8043744286519219970071),(1784,119857371906183),(1785,119859250970759),(1786,1058470171273437386),(1789,8634098644228005576842),(1791,1085468127255675049),(1792,9298212975316300472413),(1793,12765628837499559862301),(1794,842273747645841542),(1795,74962256293718160435437736),(1796,98967926169768),(1797,108203104088588605979025455),(1798,931005871798913197877985361976),(1799,931005871798895159290219675704),(1801,126458200178759),(1802,927827291655487521),(1804,1135043453861503065),(1805,9298275991627162722397),(1806,16644489273),(1809,100949475365906288218857486),(1812,69521167673662056447795350),(1815,129206509420683),(1817,1040450275608486038),(1819,1040450825364340943),(1821,1085484072322023622),(1826,10603995169),(1827,190221686366290),(1831,9298240006266692165771),(1832,8929174493463661822102),(1833,1080950779504500769),(1834,481935743771074622),(1835,10604478497),(1837,8855419053355559501905),(1838,15348200029416728420384),(1840,109412398870107956041179215),(1843,8855364983771751915550),(1847,73450582442805770187129014),(1848,15033679905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf641c4804f181d 0x8b411888d887b3 0x2ca44a5873d0466 0x2032250c50d0bde) (w 0x2fcc45144ab987e 0xfec23a883889b3 0x303227cc44d089e 0x15561f9851d0bbe)) (q (w 0xb2e165822f0575 0x159e08a88630e91 0x20022efc3f30381 0x285c10745e988be) (w 0x1e0c31c88948beb 0xa42f7873d0aee 0x2fdc406461b86aa 0x20240e8880a8c73))) (q (q (w 0x2c440041d19022 0x1da60358a9a8c8f 0x2523baca970fd9 0x202a42cc1ed03d6) (w 0x2bec1d4486390f6 0x2c7430b8ba68753 0x21ee05384e48c2f 0x242411981fb120d)) (q (w 0x25a440642eb85d6 0x241e24087ce91b3 0x952208c4111019 0x90c40642558bb2) (w 0x916122880c8487 0x2032123c2471019 0x185440646118c22 0x17ce2f9880c8c2b)))) (q (q (q (w 0x20322f8c5f11019 0x23d440645278a4e 0x14b62ec852c91eb 0x10722f5c5eb1019) (w 0x184c406441d8bb2 0x1026204880c8c27 0x2032206c40d1019 0x176420f440f881e)) (q (w 0x105e20b880c883f 0x203220ac4151019 0x183c406424b8496 0x936126880c8c1f) (w 0x14aa38ac5d90e29 0x2884406452b8bb2 0x25a6556880c9237 0x20324beca6f1019))) (q (q (w 0x296440646c98d92 0x269e58e880c933b 0x20324e5cb211019 0x22144064a219632) (w 0x28ce56f880c910b 0x20324d0c9a11019 0x2c7c4064a59973a 0x2a3e2ec8b5e94df)) (q (w 0x203254bcad51019 0x2fbc4064a9f978a 0xc3e2ec830e955b 0x203220dc5d90835) (w 0x17646284ad59882 0x2bee2ec8b5c95bf 0x203257acaf51019 0x176424f4b0d9826))))) (q (q (q (q (w 0x1236246880c893f 0x203258acc891019 0x16d4406460d8c1a 0x2c665de880c8b6b) (w 0x2032552caa51019 0x1adc406496b92d6 0x2816502880c8d6f 0x2032530ca611019)) (q (w 0x2c8c40648df91be 0x2c7e5ba880c963b 0x2032590cc351019 0x24a44064b239aca) (w 0x2cfe59f880c9253 0x2032551caa31019 0x36c44064b4f9b7e 0x22ee45d880c96bb))) (q (q (w 0x20325afcbdf1019 0x36b44064b759a02 0x7a60f4880c973b 0x291211cc5d90471) (w 0x17645144a458bb2 0x2e9e5d3880c9453 0x291a426c84d1019 0x2dcc4064a478bb2)) (q (w 0x5060a0880c96e7 0x31225dec5d91ca1 0x32ac4064bc58bb2 0x27d62ec89f497bf) (w 0x2032548c5d91521 0x17644464b2d965a 0x2dbe5b7880c911b 0x20325f7c5d91a69)))) (q (q (q (w 0x45440647ab8f56 0x2fde737880c822b 0x2032607cdbd1019 0x99c40648c39186) (w 0x27264e4880c84cf 0x94a1e9c3d31019 0x358440642538bb2 0x2aa6554880c9827)) (q (w 0x203235ac6b51019 0x17643b64c35992e 0x236046880c8edb 0x207a218c5d90861) (w 0x17641ca481f8bb2 0x11a6234880c872b 0x210a5d8c5d91761 0x2c2440648438bb2))) (q (q (w 0x1e3e2ec878e9613 0x146222cc4591019 0x2e6c40645198bb2 0x1d962ec87649737) (w 0x2032451c8a31019 0x93c4064aaf955e 0x2f765ee880c849f 0x20324b0c9611019)) (q (w 0xe0c4064c3798be 0x2f0e5e1880c8707 0x20320cbc1971019 0x24fc4064bf397e6) (w 0x7162ec81c4927f 0x203255ecabd1019 0x221c40645158a2a 0x27c64f8880c910f)))))) (q (q (q (q (q (w 0x2032265c4cb1019 0x280c4064317862e 0x30fe687880c9407 0x48a516c5d91459) (w 0x176412041238bb2 0x34e069880c8483 0xa420f1c1e31019 0x136440642918bb2)) (q (w 0x159e2b3880c89b3 0x22922ecc6171019 0x118c72d845b07e6 0x268c5b484db19ae) (w 0xa409d822900f2 0x87c0ad4617835e 0x83439f81bd0c2e 0x19740658139041e))) (q (q (w 0x195c32f80e9132e 0x2294418461781fe 0xa409d880d89b6 0x285c4d1c46307e6) (w 0x265c30b8025185a 0x3a400286570cbe 0x185e065813901fe 0x14a40de8b3f02c9)) (q (w 0x2032620c9d90416 0x145c4d1480d8052 0x3fc50b80cb0272 0x268e0028025185a) (w 0x18640b281ef0ca1 0x8141bf82c1048a 0x268c25389971882 0x30b450b85171762)))) (q (q (q (w 0x140c1802502ee 0x4e407f80e9000e 0x21120bbc6170196 0x19dc40242058ea2) (w 0x22941f986328583 0x2014401880f09b6 0x1418f875486ff 0xa4160837e8c67)) (q (w 0x116c1f980868583 0x15ac38782c10a2e 0xa40bb873f0c66 0x4ec07f80e90c2e) (w 0x1ffa0bbc0cb0272 0xb06403880305ae 0x28a21bfcbb1142d 0x12dc72a45178052))) (q (q (w 0x5dc00546178052 0xaf20bbc0f701f6 0x15d625b82d30aea 0x247c2ba80e70f49) (w 0x15ac288876f0e1e 0x5dc3f68caf113a 0x24e440488111006 0x2e3c0054633800a)) (q (w 0x1dbc2ba8abe8ea3 0x247c2b5870f113a 0x14460bb87ed0a22 0x1d4428880f91005) (w 0x204465788090c66 0x1a1c402451182ee 0x1b3440789131486 0x116c433812108c6))))) (q (q (q (q (w 0x65c04f87a50466 0x204407c880301ca 0x4864d481770fda 0xd140cc80790065) (w 0x4e410680270a92 0x2c0c1832315e6 0x255a019c9a90242 0x1fb407387a505a6)) (q (w 0x1e6019881102ee 0xcc03c85271af9 0x145fe40338a22 0x4865b587fe80f3) (w 0x1e920ccc67f0f49 0x147c6cc41498292 0x11b441c43458bde 0x2b4c3d245119062))) (q (q (w 0x37ba319c8090ffe 0x4d23a8c0a7129e 0x153c69546c58d8a 0x1fd470587d6929f) (w 0x8cc1ca49a38fee 0x311c5e84a298fb2 0x202470587d89487 0x8cc5944abf900e)) (q (w 0x2bce59d8cd295a7 0x334a59dc57d1775 0x8ac6694b6b813a 0xedc204810a971f) (w 0xbfc2f44bfd88ae 0x31066bf8b5a8bd3 0x175a624c5271afd 0xf941da818b068e)))) (q (q (q (w 0x305410287b48317 0x6fc105420599ae 0xd1e0de820a837f 0x9fa2ebc3cd0931) (w 0x22b200ac281002a 0x39452142eb85d6 0xab615688049487 0x8541004c518cb6)) (q (w 0x4a444c866d02d2 0x2b563d58ad498b7 0x2e3a62fc029025d 0xccc1814b8f8bfa) (w 0x31961fd80168607 0x2da2642cd1f02c9 0xa8c26f4b698052 0x2cc59d883b1072))) (q (q (w 0x324e68c88169913 0x201264bc46f0f25 0x32ae40183fb01b2 0x2112657c3fb01b1) (w 0x2a9c4af4cb79b92 0x1cc44ae4cc98a5a 0x33244aec1c901f6 0x33461fd85e49993)) (q (w 0x200c3d284b70ee1 0x7444074ce39022 0x278e01d89e283a3 0xa440080ff0ec9) (w 0x20424aeccc912ba 0x18ec2f249fb93f6 0x8cc1fd895700aa 0x18dc51889fa8c77))))))) (q (q (q (q (q (q (w 0x339e2c983449993 0x712675c4010449 0x33de0378ced819e 0x112a680c0cf1789) (w 0x125424b457d8afa 0x135601484d4892b 0x1acc687c6af0015 0xbf2229c09b08a6)) (q (w 0xe242968a41081a 0x29062a589d1137e 0x114c68ac09b0005 0x1a52229c45315ce) (w 0x114e04d845308aa 0x1a564028c15101d 0x12524fdc9fb0fd9 0x26fc1dc83bb069a))) (q (q (w 0x114c06a44958046 0x1f0c679849481ab 0x114c06889bd0f8a 0x1ef224ac3f30136) (w 0x30c44834d199862 0x195c40280290efa 0x3445c283bb092a 0x39c406a809b08a6)) (q (w 0x125606a845513a2 0x1a8625186a101a9 0x241e67989e50fa1 0x35435084550ea9) (w 0x114c5bc84950d43 0x1cfc08744958136 0xebc405410f93a2 0xf841dd802918ae)))) (q (q (q (w 0x2d1a2a4c5490a9a 0x1d141f083bb18ae 0x1f542a4865f113a 0x2f1c35083b7021e) (w 0x35422a809b0052 0x26c2298b79092a 0x32c22a8d0e81ab 0x3182087c0d50136)) (q (w 0x107c07e800b0946 0x43e06a809b021e 0x160c0e482511631 0x83c1dc87550b5e) (w 0x2c5e38023041a 0x150458c44538136 0x29ac2d7820f04a2 0x3ec3578a070086))) (q (q (w 0x26c32d865f08a6 0x102406a83e107c6 0x43e085810f081a 0x1b1c24d89a50505) (w 0x38742b5850d0e1e 0xee41a68377060e 0x29c3ec865f0d5e 0x43c3ea83d507e6)) (q (w 0x43e085840d0052 0x43e08786af178d 0x43c1eac2ff1879 0x20041f980a70052) (w 0x107a087c10b0812 0x2c04d80cb01fe 0x43c06a809b01f6 0x27dc69087ec87c3))))) (q (q (q (q (w 0xa4053850d0d8e 0x125622a86ae88a7 0xf843ec865f08a5 0x115406b410f821e) (w 0x43c04d89bf076e 0x4ce099880e821f 0x200400586af05fe 0x33440043e18cbe)) (q (w 0x3341f0445381aa 0x26c053810f0192 0x1c34402410f81aa 0x1fb429f881087c3) (w 0x143640288091016 0x195c099453f8f4a 0x200a2a4c453014e 0xf8438b89191c8e))) (q (q (w 0x1abc17f8549132e 0xfcc07382ad01fa 0x3541dd8453021e 0x3540668d1487c3) (w 0xf541db43e187c2 0xa422983f3014e 0x43c40243d587c2 0x3540658b2a87c3)) (q (w 0x4dc3ea4453808a 0x1c5c4a080d8826f 0xedc1dd870d0fb2 0x114c40080d70046) (w 0xf5404d83f307c2 0x8c22a873881af 0x35e06b83b907aa 0x152c20f852706ed)))) (q (q (q (w 0x32c5e3809b1482 0x2cac01183890772 0x14c37e43e181aa 0x14e41e883301b2) (w 0x245422580df0505 0x5b42b5850f0e06 0x83c3ea802900a6 0xfcc294858313a2)) (q (w 0x21ea029c3b9069a 0xa44d0822b01be 0x15f41ea80d70fb2 0x20041f980a70052) (w 0x3540658419083e 0xf8402984a30136 0x8c06583b91002 0x3540538bc71656))) (q (q (w 0xf5406b87d9021e 0xf5424a8c1880a7 0x2cc651405380a6 0x35628e88a68137) (w 0x35e2bc851d0be5 0x13c2087c3a90755 0xea60b182a9144a 0xf5655d80531c65)) (q (w 0x17544cf43e196ca 0x2df471d441f99b6 0xbf421e84d888a7 0x149c51086ab0d6e) (w 0xf5418e8452892b 0x29c277445386d6 0x149c64d44d9943a 0x122e24583d48a93)))))) (q (q (q (q (q (w 0x35fa2bcc31f11b9 0x2d840b2457d8cae 0x31240e48b3f1886 0x2e7c46345d58a4e) (w 0x129c1dd84d88d43 0x16a62d48db689b3 0x16a62d48dff02c9 0x1aae1ea886b1259)) (q (w 0xc741ea848511b9 0x1ade47481648d5f 0x10644d343a98752 0x150c54f8c2d05f2) (w 0xc1c29386610cbe 0x150e32d8007000a 0xbdc57a83b706e5 0x196c6be856d1a22))) (q (q (w 0x22140cf86610cbe 0x150c2938187060e 0x2a7c17c89a68dfb 0x9ac63d85ad0cbe) (w 0x67c29385f1181a 0x9ae46c8307110a 0x59432f8c7b153d 0x149c17c84091786)) (q (w 0x9ac1838885033e 0x19142f947398dfa 0x342422f8563051a 0x9ac39c841905fa) (w 0x149c46c86f517e6 0x2437e8885060e 0x15b417b8af484d7 0x2a8c5a789a11a12)))) (q (q (q (w 0x11c5378bcf0486 0x22140cf852704d6 0x2c620cfc6fd060e 0x73c12681630cb6) (w 0x2ed461684cb0016 0x1bf40c085430a4e 0x197c330819f060e 0x2684126800a839f)) (q (w 0x2ff43228a9684d7 0x1bd41b98bf31a12 0x197c0e788d916be 0x150c37e819f04d6) (w 0x269a0cfc527110a 0x2420c865b0cbe 0xbf418a831906e6 0x67c29386f516be))) (q (q (w 0x2c1b78aa4839f 0x57c1ee856d004a 0x1984135c5270b6e 0x2d7c46c840f0812) (w 0x73c17c819f0dea 0x2c8218cc65f0a4e 0xf742b6828d1882 0x16dc135815f08b6)) (q (w 0x2fcc5af88d90cc2 0x268417c819f0dea 0xc6432f8527039e 0x82c0af8cfa851b) (w 0x93433085b71822 0xbe437a88d9051a 0x197c29381cf1342 0xc545bf41cf8cb6))))) (q (q (q (q (w 0xc6620a800a851b 0x197c4d38cff0646 0x149c1468ab705ee 0x29bc023865b033e) (w 0x3214603428d839e 0x91c67e8a7902ca 0x25f4005865f049a 0x268455b86610642)) (q (w 0x11c14682f905f6 0x73c0cf852714de 0xa363308af4848f 0x91c2c0865b05f6) (w 0x90c5ad42f9839e 0x9422a1c52702c2 0x30d42a18bcf02fa 0x584681417d8a4e))) (q (q (w 0x5f419e856d11c6 0x58467d417d8a4e 0x7340be8b1916ea 0xc8c20a800b1afa) (w 0x197c4d38cff08aa 0x67c29382fd0b4e 0x73c12385810cb6 0xbdc146417d85f2)) (q (w 0x73c12385810cb6 0x67c599817c833f 0xbe40e782470b02 0x67e030813082fb) (w 0x15bc01484c30afd 0x3945e08bd0839b 0xb9c33b8cc4839f 0x18cc40883550922)))) (q (q (q (w 0x91e1ce856f036e 0xa3604281eb044d 0x7d4146815f1ae5 0xa363308157009e) (w 0xa3404a86c30109 0xbec0fa81570cc2 0x2c443e24095809e 0x1efc5f88874851b)) (q (w 0x31ac33d81351002 0x26b4403811b0ad6 0x149c364807f014e 0x5ec0d081a70faa) (w 0x1adc0b28d490b6a 0x1b2203fc029140a 0x5ec0d0852901a6 0x1adc0b2807f0b6a))) (q (q (w 0xb6416e8925140a 0x237c61b8119023e 0x200203fc0e901e2 0x86c10340d38eca) (w 0x14cc4e385e68233 0x69e263851a823f 0x3432103c46308b5 0xb9e57b836b1bea)) (q (w 0x50e3c681430f79 0xbfc18e87211001 0xcf6063841285f3 0x10444518a1f118d) (w 0x24a452f8bf288ab 0x2fcc62e45438a4e 0x2ce418c458185fa 0x11c589831988b6)))))))) (q (q (q (q (q (q (q (w 0x16ac53786570dea 0x272c2c0854302fa 0x79c53f40478a4e 0x31da0f3c8051006) (w 0x79c09d838f0272 0x2a7c2d38a6f069a 0x18bc54f865902fa 0x118400e83f30822)) (q (w 0x118c5f98885060e 0x1459c83230706 0x1df42578e5a803b 0x2af44d341e789b6) (w 0xe0e2938009082a 0x2fcc2c0840908b5 0x741c18966871f 0xe0e293838f0dea))) (q (q (w 0x280a1c7c527139d 0xe3c0058319082a 0x11e023801d0706 0xc664028cc31005) (w 0xe0e03480630cc9 0x30aa2a1c0a71189 0x26222c0c4490776 0x18545d345a785fe)) (q (w 0xa439a45ab8bb2 0x8ac2fe85f28b6b 0x119c51f849a8bb3 0x258a233c3fb08e2) (w 0xf2464b46158052 0x18be014882f168a 0xe32319c3c90e19 0xf0c0cf86459132)))) (q (q (q (w 0x15ac3be84db0cf6 0xcb414446b78052 0x13fe01484ff071a 0xa41408945025d) (w 0x59436b8ae4825f 0x8419183068d87 0xc745da401d803a 0x16d62da8ada8043)) (q (w 0x334a33cc1f50cf1 0x1a3c11589550df6 0xb4c05f84e11242 0x1bee448888e8deb) (w 0x1df237ec9b51565 0xe8e01487b70746 0xa4445827d089d 0x15ac379810e8e6b))) (q (q (w 0x314023456b8052 0x1ce61f98b0e818b 0x15bc28a899d1ac5 0x28cc1268aaf19a6) (w 0xaca3b2c4151392 0x15aa3bec60d163a 0x5b404d47b78776 0xa4285487b8052)) (q (w 0x80601482008a17 0x80a0ffc02903fd 0xa409842038052 0x4d601481348263) (w 0xa0a140c0290501 0xa413f42838052 0xa16014828484ff 0x136a448c0291435))))) (q (q (q (q (w 0xa451e44db8052 0x137e01484de913b 0x139246ec02912a5 0xa427644e58052) (w 0x238e0148a4e89db 0x1dda3a1c0290e85 0xa428747778052 0x17be01485ee8a1f)) (q (w 0x1e023c1c0290f05 0xa460d47818052 0x1dfe014877e91d3 0x2252445c0291115) (w 0xa466b48958052 0x13be01484ee9283 0x270a44dc0291135 0xa40fe49458052))) (q (q (w 0x1dc6014877083fb 0x22d2279c02909e5 0xa41f848b58052 0x238601488e087e3) (w 0x190248bc029122d 0xa44c046418052 0x8e6014823892a7 0x27924b1c0291399)) (q (w 0xa446549678052 0x25f60148a369197 0x29ca2d9c0290b65 0xa463949818052) (w 0x229601488a4934b 0x2b3202ac02900a9 0xa458549b58052 0x1dee014877a937f)))) (q (q (q (w 0x15fa43ac02910e9 0xa42b9457f8052 0x1dae014876a8ae7 0x18021ccc0290731) (w 0xa449146018052 0x20be014882e9247 0x2d12421c0291085 0xa42f249c38052)) (q (w 0x271e0148b3c8bcb 0x2b0a092c0290249 0xa460549cd8052 0xba601482e893cb) (w 0x2f4a223c029088d 0xa40a649f78052 0xebe01483ae829b 0x19520a7c029029d))) (q (q (w 0xa465346558052 0x17e601485f89407 0x2592250c0290941 0xa43b449658052) (w 0xa2601482888ed3 0x3052502c0291961 0xa43164a078052 0x286e0148ce28c5b)) (q (w 0x1a52102c0290409 0xa41a446958052 0x48601481208693 0x241a50ec02919cd) (w 0xa40a249078052 0x1b1601486c4828b 0x1d1a510c0291879 0xa432947478052)))))) (q (q (q (q (q (w 0xd1601483448ca7 0x26da512c02915e5 0xa462d49b78052 0x74601481d09467) (w 0x322200ac0290029 0xa431d4a378052 0x26e014809a8c77 0x136251ec0291535)) (q (w 0xa40cf44d98052 0xa36014828c833f 0x2cea069c02901a5 0xa40f34a3f8052) (w 0xa60148cd083cf 0x1392140c22b0501 0x2162520c50b171e 0x414446485982c6))) (q (q (w 0xce13a8032820b 0x2952446c17712b9 0x1f524aec3d51762 0x95414a41c5838a) (w 0x58668881610352 0x1e343de80591479 0x10340798e570dde 0x10444a487d501fa)) (q (w 0x21b20d4c41114d6 0x125c402425586da 0x1fb415d86cd1226 0x27ec3a484a71cae) (w 0x334c11583bb13b6 0xed41c882fd087a 0x3cc444825506da 0x3f41ce808d0012)))) (q (q (q (w 0x197434a41a98352 0x28441dd880118f2 0x1c6c1b68a89076a 0xa5621f8a6a84ab) (w 0x386a070c46301c1 0x1411289410cba 0xaec06686008577 0x244c070845b014e)) (q (w 0x3cc1438407130e 0x2a241da83bb07ae 0x95414a88010e36 0x59c52340e186da) (w 0x25fc10782ff1c9e 0x3840d4836d0772 0x7dc2e242558086 0x343456785910776))) (q (q (w 0x1d2c404867b0b16 0x227c3b98897130e 0x1f5440587ed0f7a 0x27ec070836d04aa) (w 0x3f472b80fd0086 0x9560298ade81c3 0x38608180f301c1 0xc4c1db834108ad)) (q (w 0x129214ac49f099a 0x14508829504aa 0x3840d4836d0012 0x33d434a42558206) (w 0x3f41dd86570cb6 0x954070880101e6 0x250c52340e19266 0x25fc107852b02ce))))) (q (q (q (q (w 0x3841dc82ff0086 0x1f62070c36d0352 0x2fea0d4c7ed12ae 0xdb450880050086) (w 0x344c02b425581c2 0x143202bc8010b4a 0xbfc67a80570cae 0x3f408183b50776)) (q (w 0x3cc3d28bf901c2 0x10c10785411286 0x1412a88d30772 0x744206405786da) (w 0x42c32d84a513f6 0x250c02b865f0e92 0xee41078bf90a82 0xdb446983b510da))) (q (q (w 0x1408180f30086 0x24f436c405784aa 0x2544193410b817e 0x319c02c86c484ab) (w 0x1f1214ac4d90f26 0x1c6c09f82951282 0x94405381631336 0x78c2538a190456)) (q (w 0x230c20884c10992 0x2ccc1dd83930fb2 0x162c6868ccd0a56 0x3841b680091286) (w 0x3cc02180570faa 0x1f420f1c0fd0206 0xa563e2879f0ed6 0x1e5c536888b0f29)))) (q (q (q (w 0x261c33d8295029a 0xf5c56a840713b6 0xed446982ff0776 0xee4544813f10da) (w 0x3841b680050e36 0x14a407e810301e6 0x4fe02b87d503c6 0x1f4c3cb8ad30f15)) (q (w 0x261c33d8131029a 0x1f4c098414d8faa 0x30ba15dc67b017e 0x2b5453543418b4a) (w 0x38408181e30a52 0x127e07087d88727 0x19cc2a8830d1115 0x1fe43fa89a302da))) (q (q (w 0x2bc24f430d95a6 0x3c202449f985e 0x19b435f86f70616 0x76c38182151002) (w 0x245c56a825b0462 0x193444b89870d62 0x1f2c0db816d15a6 0x1ee43e487c70f76)) (q (w 0x1e8a202c5290922 0x200405f82eb027a 0x1f54202849f0fb2 0x3f401a80e100ae) (w 0x78c1c980f3027e 0x8d4142413d8206 0x1fdc032816d061a 0x1b1c17588ad0fea))))))) (q (q (q (q (q (q (w 0x1962878767184e 0x1ec410982cb1465 0x4a418681590fee 0x10fc03280b50176) (w 0x252c33e8767027a 0x1ecc1c98c270a1e 0x4fc202849f0fb2 0x38401a839d03c6)) (q (w 0x40c07980570faa 0x3cc67a406581fa 0xf8c34c413d81fa 0xed407e80f3027a) (w 0x3f43de413d86da 0x261c15d8c2e827f 0x284440080570dde 0x4f4070836d00ca))) (q (q (w 0x1bd43d84159827e 0x78e59487e510ae 0x78c35c84db0fe5 0x334c115890b0c6a) (w 0x129c3a4886b087a 0x276c59083690a76 0x1f540048159081a 0x21b408180f300ae)) (q (w 0x284440083b50772 0x2d7c09f813d01c2 0x566032804306da 0xf8c381865704a9) (w 0xfcc085814d130e 0xed4436805713b6 0x4fc09e83b905fe 0xdb40328a111002)))) (q (q (q (w 0x536081815901c2 0x1f5c3f582d30ee5 0x78e3ea8d510f42 0x78c11ac0bf185d) (w 0x40c0798057029a 0x2844400813f027a 0x536070836d00ca 0x1fcc42382331241)) (q (w 0x130425384ef0f5a 0x42c1f989db117a 0x21b408180f3017e 0xed41dd83b905fe) (w 0x20040ac813f027a 0x10c2c58b331422 0x566032836d029a 0x78e1f187d31479))) (q (q (w 0x1bfc3f58bd9160d 0x1e843eb81e30fc2 0x5342c5859102b2 0xed41dd813d027e) (w 0x3cc08180651422 0xdb407080570086 0x15c6ce800a80af 0x386619871680cb)) (q (w 0x2b5209ec0610ce5 0x2cbc1d5413f849e 0x258c5978988829b 0x15dc0ec86a882b3) (w 0x1f520ecc3550cce 0x17740e041e3938a 0x2cc09284e5130e 0x14c42e141c18546))))) (q (q (q (q (w 0x95661989170e8a 0x17e215dc47512c5 0x2c426a42cb969a 0xa5c0d0816485a7) (w 0x1452e42eb841a 0x5fc39f829702fe 0x201c65f8874861b 0x1400187ff034a)) (q (w 0x29c0fa8801000e 0x261a186c30d019e 0xeae22583938e06 0x83a202c51d11cd) (w 0x72c6be851d1372 0x9342028b74887b 0x2eaa202c43d0016 0x28ac404435986b2))) (q (q (w 0x10fe660800a887b 0x13aa24fc5271641 0x247427d44c19226 0x129c02a42bd857a) (w 0x1176053845c8993 0x8fa26cc5930ae5 0x140402a450d814e 0x261a29dc1291776)) (q (w 0x307a2a8c3051876 0x178a2eec3d51626 0x2bc09745318a62 0x32e4622412f8546) (w 0x4be119812e8c03 0x244c0cf8a670c89 0x118c26d46458cf6 0x2a605486708cdb)))) (q (q (q (w 0xeb2338c5090fa9 0xe321d6c0670612 0x11dc33746998cca 0x19ec0cf88990d6e) (w 0x17fc09246b7930e 0x9bc1328cd2824b 0x9be47987d484cb 0x6d60d881b5135d)) (q (w 0x4963fd81250ff9 0x3482362c52716b5 0xa0a26fc4df10de 0x35ec0ae46cd814e) (w 0x105620a8b6a8deb 0x1bde22f8bb108c1 0x1e3237fc3a50935 0x2540f141498292))) (q (q (w 0x1446384550286 0x395c07a8a1712d6 0xe5c7388411072e 0x2542ed8e70812b) (w 0x2561cb8e5712d6 0xe5c62983971ce1 0x231c027808088ab 0x146c72b871b8286)) (q (w 0x1dae1cb813b08aa 0x2ef43ec89090249 0x3d419f801b08c2 0x2164113820f035e) (w 0x1dac0168903010a 0x231c72b8143009e 0x146c23184850912 0x4ec32d86610cbe)))))) (q (q (q (q (q (w 0x39c422a8095072e 0xa442b3401b872e 0xc6c017834b170a 0x146c2698beb16b2) (w 0x1c09d8e710286 0xe5c72b801b072e 0x4ec738871b005f 0xe6a04ac3971cae)) (q (w 0x37cc39f83790b62 0x240c0428859044e 0x19845c28095005a 0x122446385db009e) (w 0x395c0a1865b090a 0x4ec00d802f1ce2 0x21a00dc397000a 0x14ac55b89870e1e))) (q (q (w 0xb654183f31672 0x200c40484c30c35 0x203a017c52d1126 0xcdc28e88950bfe) (w 0x10dc0f9802d005e 0x2a0c1f984070812 0x121432d87ff1022 0xf9c1f183eb17d6)) (q (w 0x50c32f83e919be 0x6c1cb813b1cae 0x83c0d08e088037 0x6c738402d841a) (w 0x3cc005801b872e 0x3bc72b402f9cae 0x6c49b402f805e 0x2022017c02f01f2)))) (q (q (q (w 0x27ec4ab4095848e 0x68623183d4824b 0xab4106c13b1485 0x2140d18030844f) (w 0xd9417e40318102 0x52610681488103 0x20420d1c9a911f1 0x1fb43d2880f028a)) (q (w 0x5240d18226828b 0x10240be8a8c8347 0xfac01787750352 0x39c4fd8cdf07d2) (w 0x231c32d813b1a2e 0x89c0a481a307ce 0x335401f80308353 0x12c018420d8a36))) (q (q (w 0x39c1068489118e 0x12e09d801b0cb6 0x68c02583e30351 0x12e01782270292) (w 0xb2438a833703a1 0x102421b810903e6 0x24017813b19b2 0x7420a4c04b1cae)) (q (w 0x7cc16487150b1a 0x4ec20484370212 0x12c0178d0b1cae 0x2b6a084c0430012) (w 0x1f543de85f912ee 0x115c053897f05fe 0x10c084845b151a 0x197c0a4804b0ffe))))) (q (q (q (q (w 0x12c72b865b09a6 0x337c1f483eb0776 0x2852084c3e7118e 0x2c66f88c70816) (w 0x50c084801b07ce 0x4260258e710096 0x39c20a4c60f19a5 0xf8c0a141a98096)) (q (w 0x42602581090352 0x2834189805308ad 0xf64463851b17d6 0x4ec0a18e711cae) (w 0x201a0d4c1090096 0x7ce2ff86211306 0x38342538ad11005 0x118c06f851b1c1e))) (q (q (w 0x17fc619876303e6 0xc2106c6610276 0x89e24488c7009e 0x834148c1150a36) (w 0x20443ff802f0036 0x395c09d81090cb6 0x203c0d48e710286 0x6c148420d8096)) (q (w 0x4ec08481a9005e 0x12c73881431cae 0x129c2c8877a8523 0x7cc231851b08f6) (w 0xa442958c330ec6 0x196c408880f041a 0x12c017813b1ce2 0x39c20d4c1a90212)))) (q (q (q (w 0x12c0d481f38cbe 0x4540918e568353 0x12c017813b0a36 0xbe0d483d50212) (w 0x1f52091ca530fa9 0x89c01741a98446 0x4247388e570286 0xbe00d813b0096)) (q (w 0x6c0058e5701da 0xbc0788e568037 0xbc07d801b8036 0xbc0d1801a805f) (w 0xbe0a88a428037 0x1ffc3a0814d1301 0x261c379801b100a 0x117c22884608097))) (q (q (w 0x140c0ed86428213 0x1b542e085c302ba 0x5363018b4b0c0a 0x5341e78725137d) (w 0x1d8c150829d0c42 0x30cc66789550e8a 0x2f820a6c46d1156 0x68e002899f0642)) (q (w 0x8366178b051149 0x334a113c6b7185d 0x104444342818502 0x182412e84e48523) (w 0x222a12ec6d50eba 0xa1218dc0110026 0x111432543378466 0x8743ea433f816e))))))))) (q (q (q (q (q (q (q (q (w 0x6f60de87d48697 0x1f52104c2090fa9 0x15943ea4379964e 0xf6602a8802872f) (w 0x3754142822b0aa9 0xe8c26a43e782da 0xfa668c88048747 0x1f521f5c3bb11c5)) (q (w 0x177c520440b91ae 0x21d44034437930e 0x2a1418144458ffe 0x1f52181cab10ce6) (w 0x1a7c1c644518baa 0x1c0c373832b18ca 0xcae4c384db160e 0x1f1c3df87810f85))) (q (q (w 0x129c26d44558f82 0xf0c4f3864e88f7 0x24ec37886a30972 0x143c2f784db160e) (w 0x134e05988748913 0xf0c5dc819f07ed 0x1a5c49d86f10d46 0x17bc26d8b07017a)) (q (w 0xc1443a8c270a1e 0x140e66587d48787 0x381a2aac93b08e5 0x228462c456597de) (w 0xcda2b3c54d0c4e 0x1a8c4b94337817e 0x16361f783c7060a 0x1fc435c88dd0ff9)))) (q (q (q (w 0x190451d827a8b63 0xd1a2eac32b185e 0x2604425421d843a 0xf3c58343479032) (w 0x177e36c87ea8bb7 0x1b9c23184c90a35 0x13264c387030276 0x1de22fcc3fb0a0d)) (q (w 0xb462246058db2 0x186e23689528c1f 0x189e25686fb1741 0x193e3f189530fd1) (w 0xe6235cc2f70649 0x216c4278855078e 0xa521ccc8211072 0x223c41046d59cce))) (q (q (w 0x19cc39546e787de 0x82c3ea46fb8a4a 0x604300860e8417 0x25041d084488c03) (w 0x30bc05386008c1f 0x12b432287ea8e37 0x4c4617860f196e 0x191640289870cf6)) (q (w 0x1912392c7690fa9 0x196445589710e36 0x6bc3b946458e4a 0x200c47886448e4b) (w 0x1d7605787d88c8b 0x1f62322c6610c89 0x11c400412f825e 0xed23b5c0a7017e))))) (q (q (q (q (w 0x36c1a685d51896 0x17c02c88c51002 0x26341748971014e 0x1ffa3bac52f1156) (w 0x68440047798c8a 0x1f543ba87ec8343 0x19843bc86450e36 0x1fb42a1898c8eeb)) (q (w 0x31d45d08b968a87 0x150c40083fb0fb2 0x261c33d87030ffe 0x1af22a1c6450eea) (w 0x59211dc23b1b2a 0x241b78bc303d2 0x157c44241e98a4e 0x9344d082fd062a))) (q (q (w 0x2fcc1ea81e90016 0x149c2b08bad16c6 0x157e65e897e83d3 0x20443c689ed1009) (w 0x1f543308af907ca 0xf5418e84630abe 0x150c32c877903d2 0x2c44c641e98fda)) (q (w 0x1fb40f485439002 0xeec6d384ee83d3 0xc6457c84ad07e6 0x20441ea8463100a) (w 0xc663bc86590cc2 0x204440786271009 0x200432c86610fb2 0x7a618c87ed03d2)))) (q (q (q (w 0x2dec23181670acd 0x200a18cc3d5189a 0x49c64141e983d2 0x1340c541e983d2) (w 0x1f52026c3e50446 0x20020c5c7690e36 0x29c02f88c50baa 0xdbc4d642238faa)) (q (w 0x88a2afc8c51422 0x14bc174898d0e36 0xf544004223873a 0x159e231846d0ac3) (w 0x189e1ea831d0d41 0x1abc1da812b1001 0x1f62322c9870e1e 0x309c0c586971592))) (q (q (w 0x1a863f688030ffe 0x200c4028223025d 0x144a097c6a10fda 0x904174864500b2) (w 0x1abc40045138fda 0x144c3ec898d017e 0x1fb440186a1025e 0x14ec254810e825f)) (q (w 0x43e00d8801078e 0xfec4c387030789 0x4bc401801b1002 0x149c6c4412f901e) (w 0x14ee05787e48a27 0x19160d7859111b1 0x2712010c02107a9 0x1c2a300c60115ce)))))) (q (q (q (q (q (w 0x5f438b88050902 0x34e46e188090d1a 0x200c2978275034a 0x1be426e46a18fda) (w 0x14ec33980871496 0x1843b580b5017e 0xba44c6870f00ce 0x1ffc35087d9130e)) (q (w 0x203c3f68803025e 0xfaa26ec1e91016 0x23141db8805014e 0xf5418e84630d5e) (w 0xfae26e87ed0a86 0x39c226ec1810c01 0xfac097812702fa 0x184565844c8a77))) (q (q (w 0x1264254856b0252 0x1c5c1e3846d0866 0x1c0c387862d1866 0x20046138697130e) (w 0x148c73044338036 0x19cc32d872b1022 0xd54223806700c2 0x20140be8809010e)) (q (w 0x1c3c39d862d0866 0x261c45586970e06 0x4bc29787ff184e 0x203c0f4880b1006) (w 0x7a61f5801b1002 0xf7e17c83df1181 0x96c22583fd0475 0x10459488970252)))) (q (q (q (w 0x20042978275034a 0x309c33e894b0036 0x200423a89870e06 0xbfc50540418036) (w 0x1043ec814311ee 0x20244c3870311e2 0x1fb440781e90a76 0xfac00d88011006)) (q (w 0x125a020c127025e 0x2ae2097c3bd0976 0x11c00e84ab139e 0x1da43ff41e98a4e) (w 0xef412083e8877b 0x236c1d143eb824e 0x200423683bd034a 0x203c02083eb092a))) (q (q (w 0x26021f5c7ff100a 0x111e40784338902 0x1ffc1f5880b100a 0x125634a880087d7) (w 0xc236847b1b39 0x201440785dd1002 0xfa402083eb00ae 0x65c00543eb824e)) (q (w 0x9ac0af8cb288f7 0x6141838b3507ba 0x7a45c0800b06ce 0x9ae289852716e6) (w 0x65e2068197093d 0x12a63a4892b1711 0x2e2c6ce866102c1 0x6145d788bd00a6))))) (q (q (q (q (w 0x5861b584a900ca 0x131448689fb1719 0x13f424884a7098e 0x3bc3cc800a898b) (w 0x1e9428e8a1f12f6 0x270443385e307e6 0x131432d88110bfe 0x309c3b782b10cfa)) (q (w 0x1041f5874d0a1e 0x1fb43ec8233101e 0x2fc1198a70898b 0x131440084fd8fb2) (w 0x1fb41de87d50482 0x69405882ee898b 0x1ffc02081e91002 0x18ac00541e9898a))) (q (q (w 0x28844988bdd0d02 0x196c4d383f3082e 0x65c330876b1002 0x149c0f487d915aa) (w 0x49c02083eb098a 0xbbe11a87d883d3 0x12a460188010006 0x7a41b580570c4e)) (q (w 0x39c40f4c04107d6 0x196c13543eb824e 0xb2e05882ca84d7 0x6c40087ff0482) (w 0x20043f684fd03d2 0x192262c1e90036 0x131c262836b1752 0x7a41f581271cae)))) (q (q (q (w 0x2ed45a444c58082 0x288417f8bdd110a 0x9ac46d849f07e6 0x3cc00d88010276) (w 0x131407785270cc2 0x7a472b83eb098e 0x2c5e58041024e 0x7a472b80f301de)) (q (w 0x216a079c041024e 0x1a8a0f4c88f0dce 0x1ffa135c38716da 0x11dc458418b8316) (w 0xfae0978a670dbe 0x188c62c81930029 0x2ca41f586a51b1e 0x220411985ff166e))) (q (q (w 0x143c48a818b0fb2 0x30cc38b87630ede 0x1fb440788090ffe 0x226200ac52f01e6) (w 0x19bc56784e100c2 0xfbc23b826b0327 0x1f6400a880b1302 0x1fb42968a670316)) (q (w 0x1c5c3ff8805101e 0x1bcc33d8c330e8a 0x49c73880f3130e 0x15c19e800a802b) (w 0x352c594418b975a 0xfcc0db89db069a 0xbfc18a8327191e 0x1cec1dd84db076e))))))) (q (q (q (q (q (q (w 0x22ac503846d0e06 0x62c0058801130e 0x15c2968241175a 0xc62135c8090fda) (w 0xc563ec880f1c3a 0x20442ff8e1d0df9 0xc54400846d0cb2 0x14b413587d90466)) (q (w 0x203c3f68041002a 0x49c738880501e6 0xfdc02f813084d7 0xbfc2268327017a) (w 0xeec1e783cd076e 0x203c402846d0d2a 0x39c412089870e06 0x202c6138697024e))) (q (q (w 0xbe461283368483 0x11b436382410fb2 0x9ac5228801184e 0x543f6880f100a) (w 0x295200ac0f30a5a 0x90602b8411135a 0x9ae20889bd14a9 0x35a18ac3690015)) (q (w 0x6cc59b859b0bfa 0x29c2fe828081af 0x10442318a550c4a 0x96c00041b387aa) (w 0x63c44b8b2903b6 0x309c4a581ff0406 0x54297812718fe 0x1fb40d281b704ea)))) (q (q (q (w 0x223a000c0f31012 0x300c25380ef19ea 0x261c2bf8913069a 0xc4008b730a3a) (w 0x6dc00080570482 0x49c0208015034a 0x3cc404880f0fda 0x2d43394001900a)) (q (w 0x64a0c7cc2f0176 0x26041f784771662 0xfac40886591016 0x2b5428e8359031e) (w 0x19ec3ec88090fda 0x299c455873b130e 0x76e61987170ffe 0x200423680bf0745))) (q (q (w 0x39143ff87d903b6 0x3cc00a81270002 0x76e40788050082 0x5413582351001) (w 0x1040ed80010fb2 0xa0628e857e8407 0x1f541a68187036e 0xf9402683b1133e)) (q (w 0x13609d88090cb2 0x184c2c88ba30ca1 0x1474377857708b2 0x3bc25283df069a) (w 0x1cec404804109a2 0x1c0c63a83f31156 0x11b417c804d130e 0x203c402801b1002))))) (q (q (q (q (w 0x80c67a8c770fb2 0x543f6800103b6 0x18f218cc12701e6 0xcbc30f8b370dea) (w 0xc644088593029a 0xa8414e804d1016 0x1c0c63a83f31482 0xbe439087450ede)) (q (w 0x1fb400a8c33130e 0x33d40ed80f31012 0x2014236812718ee 0x6c40080bf101e) (w 0x600087d90406 0x196c00040158cc2 0x59c5f783dc809b 0x31fc3f68809136e))) (q (q (w 0x159461387d51296 0x3cc093852d0cc2 0xb44480414d8002 0x1d2c39e876f0ee6) (w 0x20440db889f1866 0x203c40481a51016 0x534330865b0fda 0x53600080f30a5e)) (q (w 0xc0e880ef13f5 0x15c02680150042 0x534079852d0082 0x6dc06a8b7283b7) (w 0x694001880b1022 0x5402687ed1012 0x534120805701e6 0x29c200ac04103b6)))) (q (q (q (w 0x1f643f68233015e 0x2bc617404d802a 0x540a6c7d901ab 0x1e3402d88ac83b7) (w 0x27a202dc0bf19be 0xfcc5da84a50a3a 0x118c3908c7505fe 0x303c02d87fe8407)) (q (w 0x15c479800a80b7 0x1c0c101851b00b6 0x227c4c387d50e7a 0x2024408880b0942) (w 0x3bc330865b0fda 0x1f640268e57098e 0x76c09d801b1002 0x1040798001002a))) (q (q (w 0x27dc4184001824e 0x10617a8224802b 0x562026cced0449 0x2ef454e81670536) (w 0x16e67689ff13ea 0x1d1423b847d0b45 0x299c23b85a282b3 0x76e1e3898107de)) (q (w 0x343440083bb140d 0x80e2958c9b009a 0xd41a686550cd5 0xe740fa87550772) (w 0x1f5465e820e8483 0x11dc23e81de841f 0x1dbc256874711ba 0x33ac3ea41df9866)))))) (q (q (q (q (q (w 0xdec2ca85c08543 0x57405680a885f3 0xd1401e81d7185e 0x143c3b381910aee) (w 0xe1c6cf403d84be 0x1a544a08b070b82 0xbfc00c83b70776 0x202c2a788630a6a)) (q (w 0x30cc3a28807101e 0x1ffc402850f0ece 0x200c397864c8153 0x161c1a6836b035e) (w 0x261c38787ed0b0a 0x26240fc8130815b 0x17041dd83b705fe 0x2a4056859119d2))) (q (q (w 0x14ac40281db0ffe 0x201c407880b0a9e 0x19ec61987450e2e 0x22042878767130e) (w 0x204432d856f0002 0x1f5402687d88323 0x31fc7098a670d6e 0x30cc38b81270ffe)) (q (w 0x19ac23e8a7483af 0x6dc0dc8665071a 0x1c5c0e686551a4e 0x2e944c3870f1866) (w 0xbe43f681d7073a 0x1d14455873b1012 0x14d400c82ff1866 0x1d9c403854f0986)))) (q (q (q (w 0x64c3ec40198a1e 0x299c3ea804d08ee 0x1ffc63f8e131302 0x732026c7ed024e) (w 0x6dc0f14193974a 0x200c02680570326 0xbe438b87ed0032 0x30cc3a288ab0e76)) (q (w 0x14d40b3886305fe 0x1d9c403880b0a9e 0x20240988c2f0a1e 0x33144c3867b0986) (w 0x203c40888810322 0x4f445840198002 0x1f641018b830ffe 0x178c1f980910466))) (q (q (w 0x1c5c2ff87ed112a 0x29c28782b11866 0x1204310404d801e 0x12ec25c82d111f6) (w 0x1fb43bd863f11fe 0x30cc3b787630bfe 0x64611b8672827b 0x1ffc32683eb00c2)) (q (w 0x16442c380ad035e 0x4c4007804d027a 0x14ac0ef8803185e 0x642ff88070fda) (w 0x19ec6198717101e 0x16e42b78001130e 0x374617404d991a 0x134405889b128e))))) (q (q (q (q (w 0x203c00c85ff100e 0x1360008c330ec6 0x10e431084b911f5 0x166461780a71706) (w 0x1d8c38b8807027a 0x30cc3b785ff166e 0x32341f987ed045e 0xe5426188951012)) (q (w 0x203c00c85ff009a 0x164c01e40ad8002 0x2b440581d1128e 0x1cec02684c31012) (w 0x201c61988ab0ec6 0x642ff86370002 0x1acc1124019901e 0x1363898296807b))) (q (q (w 0xb2056c0cf0449 0x5fc57782970486 0x1c4c01640cf819e 0x90c14c402d809a) (w 0x592016c713005a 0x1f9a09ec5091bbe 0x1bfa0c9c46d0c9e 0x33c4ff840507e6)) (q (w 0x143c3b389870e1e 0x118c14d8962819f 0x6e620889291c52 0x15c20884210015) (w 0x10043ea41d796e6 0x118c25388a28407 0x2e2a117c70b07de 0x233425382378776)))) (q (q (q (w 0x368c3ea425f911e 0x1f5418684048633 0x143c3b38769060a 0x83219ecc2f014e) (w 0x12b446e836988c6 0x136056804c86f7 0x5921c3c26502c9 0xa4c14b824302ea)) (q (w 0x261c387860e8487 0x1fba14bc7ff05d2 0x1904452860308fa 0x263449181df11ba) (w 0x318c36e43a3895a 0x1fb2045c4ad0116 0x16e42b788030746 0x644078881191a))) (q (q (w 0x83434e838c8747 0x2004231847d0a4a 0x76c30d89530152 0x200c403880f0032) (w 0x1d1438b880b0ade 0x201400083a31866 0x11f423b835c8153 0x12b446e8a5707de)) (q (w 0x203c40286410152 0x200c174880b0ade 0x1c3c61987170fda 0x2002054c3a3130e) (w 0x1f543ae833d019e 0x201c09387ff18fe 0x200c4c680a705d2 0x4054865b0fda)))))))) (q (q (q (q (q (q (q (w 0x27e400540cf8032 0x2f7c1da836306de 0x29c323820d97ca 0x644c680a9019e) (w 0x24434c40a98fda 0x21c14b806114ce 0x2634174800f0ffe 0x1c3c61987171006)) (q (w 0x1fbc45240cf930e 0x12b4491847d08ee 0x19044c68811134a 0x31b444c42979006) (w 0x2fdc33787d907e6 0x118c23e8477007a 0x202c30d89531002 0x33c14b86370cb2))) (q (q (w 0x201c40780190c82 0x200c4c688090a52 0x2a44c3870f0fda 0x2c4201403d8002) (w 0x24421286730df2 0x1ffc0438a4b00c2 0x2634174800f1012 0x261c38787ed1006)) (q (w 0x2abc611800a819f 0x22443ec83771002 0x214057804f0092 0x84403a878d02ae) (w 0x1dfc3d28ce90776 0x196c40885750b26 0x33c330880b0a9e 0x1c3c33e803d100a)))) (q (q (q (w 0x309c3a2876f0cf6 0x26341748c33130e 0x6440180a91012 0x4403880f0fda) (w 0x63c1f58810807b 0x18401687d90cb2 0x1da409880a70faa 0x261c38b867b185e)) (q (w 0x201400c880f1866 0x384117402d8ffe 0x26040ac89408093 0x11b443f404f9866) (w 0x2140248800810b 0x1ffc016880b0e82 0xf440787ed0032 0x1054005402d900a))) (q (q (w 0x15c18b843511a6 0x42c3ec404986d6 0x22f4400800307e6 0x23441c288c31b3a) (w 0x343417f804907ae 0x49c02b836b13a2 0xf40008019005a 0x10441b2884c805b)) (q (w 0x200419e88da810b 0x196c61780a7010a 0x440380190ffe 0x284a054c02d007a) (w 0x2a41ce8d0d0092 0x640008127005a 0x254c405402d807a 0x18dc49484630cb2))))) (q (q (q (q (w 0x200430d8dec8093 0x2002024c6370092 0x1f6405b818d0522 0x20441f5818f0ce6) (w 0x29c03380610092 0x201c4078c2f0262 0x1c5c2948019007a 0xb44c3867b1866)) (q (w 0x75c56a40498002 0x1f645b980028153 0x200461780bf019f 0x1243ff80570152) (w 0x42948019007a 0x6e44054049805a 0x2b5461780a70cc2 0x2c461740e1900e))) (q (q (w 0xf12058c0e11002 0x1b6406740e187e6 0x2c402b80a91002 0x261c33d8049100a) (w 0x203c01e802d0a52 0x119a00cc0010032 0x1e04316823f017a 0x261c38787030cf6)) (q (w 0xf64788018805b 0x132421481290f6d 0x15411f862d0f02 0x213c41c8821060a) (w 0x1c3c381867b1002 0x190a024c01b130e 0x2922054c44918aa 0x19c030887508e2)))) (q (q (q (w 0x200424d85510252 0x11c45a140618036 0x1842498bb91442 0x1c0c31684b30962) (w 0xc144c3870f0cf6 0x2a52058c01b1002 0x11241fa834f0e4e 0x1c3c6198763114a)) (q (w 0x1b443ad8729130e 0x1c9c2498bb8819f 0x1ca406786a300c2 0x261c38787030de6) (w 0x33e00d8801060a 0x292c1aa86a300c1 0x18600d8801060a 0x168a085c2ff076d))) (q (q (w 0x26220abc2f30702 0x110409a8a490022 0x13da008c44308e2 0xd5c09480bd0606) (w 0x1c3c379806110ea 0xff42878767130e 0x149209ac01b1002 0x1c3c3798061019e)) (q (w 0x4409a4061930e 0x6c40083bf06ae 0x153c33d8c330e8a 0x1124452850f0ece) (w 0x1292008c9870e1e 0x118c1f981a70156 0x2ae263844d089e 0x69c25284630ad1)))))) (q (q (q (q (q (w 0x13dc2a883bb069a 0x4ec18280ab0252 0x1c0c379801b1002 0x26fa055c4c7130e) (w 0x2c400840cf8b02 0x202c431854f00c2 0xb428786610ece 0x201c40788011006)) (q (w 0x6c70987ff007a 0x201a008c0010032 0x43ff80110156 0xf409380191cae) (w 0x1861fd83c48023 0x1c0c401880f1002 0x6400d80ab930e 0x4a655580188163))) (q (q (w 0x146c28e8aad12d1 0xfcc08584a710c6 0xed41a6849b0892 0x4ec094865b07c6) (w 0x1d9c4c3870f0022 0x203c05886610a1e 0x400c8803007a 0xc70e82ba8163)) (q (w 0x15c330880b01de 0x200401e80110162 0x6472b880f0036 0x460008807024e) (w 0x31c31c40198cba 0xc1c0118d04807b 0xdc40058185186a 0x2a845b98aa3179e)))) (q (q (q (w 0x9ec1e140238a4e 0x1bcc50284d48163 0x25ac18a40c7930e 0xfbc1178463094e) (w 0x396a094c4111302 0x2c1a09ac3db0d0e 0x121c54541598776 0x2e54667418587aa)) (q (w 0xfcc00b41a782ce 0x15c209800a802f 0x14c55c8c0c8523 0xaee17f86ec852f) (w 0xffc13081b51211 0x179c2f1816b02d2 0x139448a82b1066e 0x5ae05f82330a1e))) (q (q (w 0x8046378ad9131d 0x85410986be836b 0xee45ff8bfa8403 0x20cc1bd885084c3) (w 0xbce1a688e085d3 0x2622181c4770dc5 0x2ec0b784d50026 0x250205dc50f0ece)) (q (w 0x27fa0abc3cd02ae 0x230c45e85830bea 0x24a423184db094e 0x176a0b7cad50822) (w 0x8ec098430788fa 0x30bc33d808f04b6 0x8ee4c38b29112e 0x55e619874502ad))))) (q (q (q (q (w 0x3c03686690d05 0xec14089a080db 0x9f44db806d0dde 0x1c4613894b073a) (w 0x1b6118822b036e 0x244c26d888f0341 0x10fc61c41a1930e 0x1d4358425b91ca)) (q (w 0x77a03ac1b7183a 0x10c12d41df8bfe 0x1cc0f040438fba 0x1ce48088ef05a2) (w 0x78647280790015 0xf1c1f7830506f9 0x2602140c46b08ca 0x2c94005431588da))) (q (q (w 0x26444a040f981f2 0x260442e43179cce 0x2e1c65b846d026a 0x363c26f413583d2) (w 0xfcc40085210e56 0x270401485e305a2 0x8cc29785ff12ae 0x143c1588c270d8e)) (q (w 0x13fc34f83108053 0x8bc140880083d3 0x11dc0ab866e8623 0x21ea0abc30712a6) (w 0xcf638283378d8e 0x1bec06083e71441 0xc146ea8c0913ca 0x309c363856f02da)))) (q (q (q (w 0x4e21a7c50f0ece 0x2e1c44743579126 0x27c4294435d9042 0x148c2bf436395aa) (w 0x35ec1cf83050e52 0x281c236888f0912 0xdc64c3891314ce 0x12221bbc7470fbd)) (q (w 0x2f54583437d91ba 0x118c1ea887c8703 0xc3e1878184870b 0xe7e2c984bd17c5) (w 0xe8e3868ad51001 0x2c1c2538237132d 0x8de4c389130872 0x324a1dfccaf1075))) (q (q (w 0x1e9a1e1c9c30c5e 0xf763c286e5029e 0xf7470c84bd0f35 0xe1441643dd9386) (w 0x261c48983dc870b 0x3164298862287bf 0x7021f3c2330bfe 0x153c4a241c188ea)) (q (w 0x5d60ba87d487eb 0x1f520e5c1cb0fa9 0x5fc3ea41c98392 0x60e0c187d482ff) (w 0x1f52110c2210fa9 0x6043ea41c7838e 0x5e60bc87d48303 0x1f5210fc21f0fa9))))))) (q (q (q (q (q (w 0x7d4438421b8436 0xff637087d487ef 0x1f521ffc5890fa9 0x1ccc3ea41e583ca) (w 0x100e4ee87d48803 0x2e02202cbc90fa9 0x7d456f441383ea 0x61e0fa8186882b)) (q (w 0x1f5221acce50fa9 0x32743ea4439994a 0x110e57487d4887f 0x1f52227c73f0fa9) (w 0x2d043ea445995de 0x119e5fc87d488cb 0x1f52238cce10fa9 0x243c3ea44779a3e))) (q (q (w 0x121e66e87d488fb 0x1f52244cb230fa9 0x35243ea44939a9a 0x12c60fa8cb28937) (w 0x1f52259cb9d0fa9 0x7d44fe44bd9bb6 0x131e0fa8c9a898b 0x22da268ce4f0fa9)) (q (w 0x7d454844df83ea 0x139647587d489c3 0x1f5227bc5cd0fa9 0x1a043ea44fd95da) (w 0x144e6be87d48a13 0x1f5228dccf90fa9 0x336c3ea45218f32 0x9ce13987d48a4b)))) (q (q (q (w 0x1f520e1c1c30fa9 0x7d44bc45319332 0x150e56b87d48a77 0x1f522a8c7cd0fa9) (w 0x108c3ea45659952 0x15a64ec87d48847 0x1f522b5c9350fa9 0x29dc3ea45818e62)) (q (w 0x16264a487d48b07 0x1f52161c2c30fa9 0x29343ea45999502 0xdd61ba87d48b37) (w 0x1f522cec59d0fa9 0x25843ea45a396c2 0x176e0fa893e8b9b 0x1f522eec7dd0fa9))) (q (q (w 0x30143ea45f59732 0x13d627a87d48c03 0x652301cd7f0fa9 0xabc3ea419583ea) (w 0x183e43987d4855f 0x1f5230fcca10fa9 0x1c4c3ea462396de 0x18ae6c587d48c4b)) (q (w 0x1f52317c9590fa9 0x2a9c3ea46398ea2 0x87610e87d48c7b 0x1f520dfc1bf0fa9) (w 0x1e43ea40338066 0x5de0bb87d480f3 0x1f52321c88d0fa9 0x107c3ea464d9872))))) (q (q (w 0x15f62be87d4883f 0x1f522d4c5a90fa9 0xac3ea41198232 0xbae17587d48057) (w 0x1f52334c1f50d89 0x4b43ea430d861a 0x13602687d4825b 0x1522340ccf70fa9)) (w 0x5bc3ea41f583ea 0x2df 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,963884131992879242),(8,16644522015),(10,8634085152673193787484),(11,846849522110484114960512827464),(12,16174759967),(13,1761313),(14,1058472920454586482),(16,9150666051479267893455),(17,9187537021628080119922),(20,571966081546338682240187719735),(21,8671005645374336581678),(22,36574249258400280969076767),(23,118208171581585),(24,7674746342559309725830),(25,76170849999845026569764896),(27,4612122900030191558685),(30,8486470661088258187378),(32,8486470661638013788257),(33,4746653365566657112943514168328351),(35,1058472920454709362),(36,5030607102133806601611902011580447),(37,72543814286609952011067406),(38,69521167556555817523879982),(39,2515318406498379772376978660384800),(41,14161666199),(42,63228093358167),(43,14698537099),(45,32703664017738734952550731855446686818573195550823),(46,8855085730906832756774),(48,12618117945200271351839),(50,1058466873409659014),(54,2576034192180425337551266979949396744441413655),(55,9150666050926625734753),(57,1432403508107330042181900375915180327583513747116402656373032150712337),(58,747748126294438480562763456529),(59,66498631664601462463430801),(60,1058472368484212782),(63,842273747042017394),(64,968390482211733654),(66,581901340000777810079151997042),(67,1558374128562061394),(69,512544958775088601273431482390),(70,102816619053134),(74,8633778838071021101103),(76,129208119910446),(77,1396182410777255974),(81,725166959570427995),(82,37783396492986990186659862),(84,940939010611021069652740235324),(85,1117012568717549599),(86,8486470648441726771297),(88,8275507875632336085717309616029727),(93,36574175471404191230189575),(98,8671010164365583343730),(99,34155733464320174276730894),(103,856717076402103849366367985751),(105,1053962173935108211),(106,3691249695),(107,940943844211168035737010921517),(108,1540284404713799735),(109,1558308699096408138),(112,1540347079158325279),(113,9150638968851158327395),(121,1117021915707818015),(124,614090803558139190080999514250),(130,6863013045421697196147),(132,118211393142934),(133,13960339527),(135,465561775549424746444293421530953195708434),(137,995415378242396298),(138,995415378846400626),(139,1558298803491717149),(140,779216205164716078),(141,117661637206151),(142,37782879903088132489469969),(143,61484056442545548688442607980019204146),(144,927794855726546961),(145,98967925956654),(146,9297996768449929895991),(148,7139950463207744752818166036029472),(149,1558357079218675799),(150,97316510761006),(151,12987070831176561827872),(152,157232310509582),(153,136345280888854),(154,58491143595847221928563082456961048608),(155,120410416078894),(158,1058446529827037329),(159,8338914727844826472562),(160,1139528917520367730),(161,10604380193),(162,9298276008122253205596),(164,1121513419297931378),(165,12214525975),(166,12214075423),(167,53332220174353),(171,7869881971920803308756085716557856),(172,114905475383328),(174,222104838832168),(176,5030619483347846497848255376187507),(181,34760233267604642710544415),(183,319903644652941045625292554327209512648736),(184,15089702393262884872232),(185,123708951314577),(186,100616656707630),(187,118210050646062),(188,127004935774254),(190,1058472921126355058),(191,100616522227758),(192,127005875298350),(193,127004801294382),(194,1121523315238363336),(195,8523413684433464639535),(196,8993382433),(197,8523413695980551921847),(198,1117019163707097185),(199,1842002486312034314),(200,15089954598690576482310),(201,337599989490849359727203834295085353582624),(202,71032730763038616022237231),(203,71032915284526946693070962),(204,940939013525543582905609707579),(206,15033565217),(207,1288072926284996619),(208,8523328073703642333216),(209,8634116677870652891271),(210,15503646766),(211,8523287541306391724071),(212,132503030603822),(213,136355549880457),(214,7416487435123968778406),(217,62480003920862672815812206777862651959),(218,61151262878699353175269125449089949710),(220,38219747258896014386414906490118611047),(222,102815948431406),(223,96768634216494),(224,66528171712567),(225,7932924208294592069678),(226,6863013036624194723886),(227,102815813951534),(228,129205167022126),(229,129204093018158),(230,1035891143395065898),(231,100615985537169),(232,9298276037814301646908),(235,8338914727846504489074),(236,60149737269758787654810196241998233606),(237,61151627521332319459823603763085172768),(239,309521584070644009649404862496),(240,71032878224384720595312774),(241,1053944578527281198),(242,12684992558),(243,72543592885088743304986653),(244,3724370105957280796572412520803682689225408584),(249,16711401505),(250,71032915284523648157630511),(252,3288653839),(254,6125438744705404038538038238920710),(255,1360113478899417102),(256,279792282563706816537764642822),(257,1053944579668107310),(258,614085967374930066595136536608),(259,118211594076249),(260,8892172917275247042606),(261,11812552750),(262,8670983142771040370802),(263,8634058125027579314222),(268,1918682085339255078928),(269,97318390079534),(270,132503701921838),(271,97318121644078),(272,132503030800430),(273,4685749180932399450771056817864735),(274,1035928528602734689),(275,2454411749915450809180565459435551),(279,7139990078500473355283763900833824),(282,47832447057951),(283,623992812456807693926334660640),(284,76171182108771461058199608),(285,34458333727990773306359839),(286,34456525915544702910005266),(287,103367400792108542871592982),(288,318540521099832605864570109338141866450950),(289,6789226074075735179378),(290,102816485367922),(291,5755866086190589894703),(293,102816619585650),(294,100617327632498),(295,1017931725836279922),(297,6936818044912748806259),(298,34156139364758386114945066),(299,104580717400720310513917982),(301,8633913992244767219850),(302,2515308503279485165888258095636502),(303,871580820129416288927610495008),(304,8486434630092149088426),(305,7707625170669437038695704552898632),(306,115461137539186),(307,846779546564911218),(309,69823546725036846611693599),(311,9150666051477992169518),(312,134702725243050),(313,1044962121572474926),(317,1837521980254511180),(319,1396146674501828646),(320,479173070185680136428511368532915827367968),(321,1396146674501730326),(322,1396146124410372118),(323,123155772473377),(324,481935193277063238),(326,1008893184392486944),(328,8523382168583599734918),(330,76170591488721168286089246),(331,8338860649461973041266),(336,70730646787499857239875630),(338,544984488280006700),(339,59489078611643519304379446552884011050),(342,15033663521),(343,842273746303639598),(344,3449203),(348,1414163272303001642),(349,846816880670992988658742263895),(350,34760011924705550203838506),(351,172627285393450),(352,109416273159295822887477290),(353,103916399624238),(357,47834057793567),(361,47830903545870),(363,109412029908202684592807978),(369,896306371617738378730550288463),(370,981871590655582346),(371,9298240006267967594703),(372,623991301078208245865556213791),(373,6752319073479763869742),(374,1288059732145463310),(375,100061396860959),(376,931005871429888218022766116918),(377,914293953456300074),(378,118211393020039),(380,111234531356220838533414989),(384,932345737978658951),(385,487304456113845770582258270127587676749896),(387,544997683828957216),(390,129204898291758),(391,9187519000082476818547),(392,32156760565629833649086971817806241650558305427488),(394,4464621025927757422624),(395,5111761499046967536030421218492446),(396,100617126207534),(397,517972787932028935),(403,1540279456911474758),(404,70730646931632093517660294),(405,284757040223115862520848039968),(407,1657386792527667271),(408,13893034119),(411,15975425360018071281711),(412,100066162565254),(413,1058466323519627465),(414,12655011426750351990831),(415,1012735900725291188677219966999),(416,963870386418876447),(418,517973337956999210),(419,72544035606949261717733408),(420,4464621029226963460152),(421,132503030833198),(423,581866276650408881920485548079),(427,1040455769475244167),(428,13355924648407215857675),(430,7140032177226632345205983198953504),(431,827043686533867342118183862342),(433,70730241089736278185074802),(434,118211594494102),(436,7932514332894577295391),(440,20771641887984023668058399041883815968),(442,1058459722624262190),(443,65893172346843405402685472),(444,129205167005742),(445,7932662954980949622815),(446,309519467786268800557179781152),(447,65894464024291018871464051),(448,9150404769023802130464),(449,1751943688910684175),(450,1117015866782564441),(451,945857638117474418),(452,13893214406),(453,12987588814957059964960),(454,1747449987975569480),(455,129208119550066),(457,343),(458,1053968764427460658),(459,1121523314097201198),(460,5030631863655118179298559530901591),(463,114852565058373787259985949),(465,7139967795578696613527864979619872),(467,1504246261309063238),(468,1121499123834781831),(469,48384350765078),(470,12322888955435275247623),(471,62129386946608),(478,113252852039711),(479,846827157241174755388594774071),(480,1098993770350174322),(481,5111721881942952907779604531044384),(482,1540297598853333023),(489,563012631691485213),(490,127008090284239),(491,132505379938511),(492,119854485700695),(493,1585320401054597152),(494,7140032177226853706167307131953184),(495,623996741465716937874679275552),(496,1121523315238363340),(499,62481221061005004897964556338986418231),(500,15033876638),(501,123323420671536547729367072),(502,1080987069898670224),(503,12987016787981905813536),(504,43432857034769),(506,4464621029226292109350),(507,111226488611836796655501359),(510,64685206127272410330783790),(511,8670987641972487200814),(512,129203757473838),(513,11409891374),(514,8375664079362954682414),(516,118211795902578),(517,9150666051479267237934),(518,120410819158130),(519,117112149532786),(520,120410953375858),(521,8670987639222432776239),(522,569508639874070957905364803631),(523,120410684416114),(525,623994324019996184869802205299),(526,981901281160478835),(527,1085494517681938478),(528,968389382498607239),(529,1058470171138678830),(535,3579078221850168524829),(536,111834272426527470155358258),(537,544997683829006368),(538,132503232192558),(539,36574212297355938035589142),(540,837764649587916846),(542,128655343083563),(543,101716235460654),(545,71032730812578761746235438),(546,1035941169899167766),(547,1116954836505059360),(548,190221686366282),(549,1540279456911474710),(550,1540279456911376406),(551,129205166981166),(552,1058472918575366190),(553,8892389116448727556303),(554,569518312424578215683681878046),(556,968374537145081902),(558,972895731106496535),(562,828762947421552686),(563,132505043820590),(564,126037084298727963754987549),(568,96767157788718),(569,12618554848791562485782),(571,15637749806),(572,29319734988390493440786438),(573,1058472915287195762),(574,1044962122311065646),(575,264946674421302480245042307086),(577,1117019166458962054),(579,96768365748270),(580,71032472544640482080079918),(581,1121523315909517519),(582,134152969150578),(585,846779545893888046),(586,1117015867252146208),(587,1585320401323032608),(588,1585320401323098192),(589,842274846687969326),(590,111230030490288337657135151),(591,71032915243979706371031154),(592,37783101309035419481268255),(596,8523409193480704614602),(597,1017933926738837618),(600,8707921672960638025775),(601,9187537021624724111406),(606,102815948218414),(607,37480131907821365445066780),(608,8701777716707368020838010344628256),(609,128658296430691),(610,8486470650642897723439),(611,8670987648569691291695),(612,68009751716821545016410145),(613,8338910223695779127410),(614,139103053766856),(615,9298240006267967611082),(616,9298240006266691870766),(617,463919145969901623),(618,17594266599438),(619,37782916774058281973399612),(620,4612194984015260409898),(621,53332488683552),(622,70730683807090447654183070),(623,8486344547652093501487),(624,71032472508611135305310255),(625,36574175471427284128686112),(626,132506922868782),(628,284755528881373903497283764246),(629,7140032177226189398194071995605024),(630,66526292402226),(631,3579082725447983947798),(632,1121499123901980838),(633,409871001766641678),(634,1035930730847363118),(635,1085496716705226798),(636,103372308143959300899389462),(637,1558308699163549783),(638,132503433453614),(639,117269752542751101043810383),(641,1058470170803527726),(643,37783396492986989851140125),(644,1058470171943985198),(645,66528238829624),(646,103368729011731642826022991),(647,420),(648,9150593986729276547159),(649,1135036313881370670),(650,1121514516997365874),(651,623996741465770981068261556284),(652,9334894774494520754291),(653,1121523315976249390),(656,1040455773166034990),(658,127005405274158),(659,129208120270962),(661,15436898419),(662,15705333875),(664,1085496714893525038),(669,8486470661088258187311),(671,623994323983093671377293148192),(673,581900130816564151433211117614),(680,1062978719843835950),(682,15533140412437671641110),(685,37783396483989687744757812),(686,931039717331005828323848421448),(687,1058472920455176375),(688,127008090218582),(690,1139539913509019694),(691,1040445321497026649),(692,129205167063086),(693,1085494515199189038),(697,486447589735653418),(698,940939013525403961419945697309),(700,977399330868158599),(702,1121525514999652398),(703,58830449360938),(704,127005002620974),(705,932333643283652654),(708,963884131992821806),(710,32156849903345165088026223914710504380701331423263),(716,824257699667869742),(717,8670902060382340440110),(718,8670866033784344625198),(720,1974392),(721,1040455770146414638),(722,117659959279639),(723,13208765039629923311654),(724,72846451511323793389076526),(725,9150643533480057020530),(727,131953543487632),(728,5111781306087596138159009786445856),(729,8855364982672240377944),(730,360331405596942367),(735,8486322015906839584791),(742,8670811988390463815726),(743,113643491678320666228826199),(746,2332729673507765141262236626706442),(747,12987016787981905887309),(748,124252666609715),(749,38386042735230309766233806054984925231),(750,70730646931628243549503534),(751,86447494081182443346591775),(754,63779392602162),(756,118757322833991),(757,134705409581170),(758,7895918098815776399390),(759,424),(760,134155586912370),(761,134155586650226),(762,453139555655469755976649883694),(763,138546586230899),(764,37783396492986990186684445),(765,100617193595030),(768,132502292406318),(769,1135036313881763886),(770,57494912166266088324436146942078353439),(773,921139219441970303187357958226),(774,1139547610090455154),(775,1085494518957006894),(776,136905640812658),(777,139104664330354),(778,57181517660198),(779,563008783400951837),(780,136355885244595),(781,307045703955184262902547406880),(783,1058448726903808046),(785,9334894775041994407982),(786,824250549150687278),(787,1058472921126330575),(789,9150666051479267491886),(790,856757880895007686586643243027),(791,842267148361449518),(792,986406529787338887),(793,12986944724889436946449),(796,571994192503022838055887429655),(797,4612203982418153529399),(798,1040455772629164078),(800,53332421484576),(801,1040434328931033134),(802,1058472913676378155),(803,14361550871),(805,123624987840968476690931730),(806,128655344058414),(807,41210733274188887150868609200074178592),(809,563012083009683516),(810,409868250168680467),(818,213856219643910),(819,13355924648408021327914),(820,71032952232041246001872943),(821,23575750664013640577925126),(822,119303521927200),(823,213310893555784),(824,129204227285038),(825,224851335921670),(826,224853617901608),(827,119857237205085),(828,8486326530504804843567),(829,3514655),(830,3547451),(831,940939013525403965817992208413),(832,5030631862445638813233886274527278),(834,132506587684998),(836,11437526291494759424041),(837,9150666050929377599622),(838,3383583),(841,911198831170329092483483123760),(842,1117015858729320480),(843,3547423),(845,220455571390504),(847,3187015),(851,3186987),(852,17531121683048928624328710),(853,1040453024387555530),(854,37783101309046414865981457),(856,463901001343385614),(857,972895730905047175),(858,9187320821352739422322),(860,963883583713894534),(861,7626493056676983223126425174900808),(864,1135043461982617789),(865,9334894775044209459368),(867,3547447),(868,842273746773524594),(869,4027015218),(870,1396198901371297830),(871,1693419988130209847),(872,3285347),(873,1080987069696835665),(874,5111761499046524597998770563842078),(875,842273747646120104),(876,1288077325875019807),(877,11585118287070851620893),(879,224306009833544),(885,9150566931049000927325),(888,3481935),(889,3514703),(891,8043748798918967836787),(896,12987016787981905428497),(897,3514711),(899,13356005721448725102666),(900,846820507706706249576388157522),(901,12987016787981637378080),(902,1585320400987488288),(903,3514715),(906,129757606928499),(911,74961665925842512922607766),(912,396364600662482975),(914,11476107323),(918,1558298803491651613),(922,6936868843000473018281953585455155),(924,1666456670857748530),(925,3416427),(926,3481963),(928,131955220553809),(929,409872651369660447),(931,563003285842821152),(933,3481969),(934,3383355),(935,131951059410991),(937,3416435),(938,1053962173465280650),(939,3039585),(944,1035927981262946350),(946,7933032297433958342770),(947,3449191),(949,8671010108833265868823),(950,856725237389638850566653927454),(952,563016481593065532),(955,508960090381549647),(957,563016481593196636),(958,9335070416529591173234),(959,563012083009781840),(960,4243215057748501389391),(961,481935743771099215),(963,9298240005718076661856),(967,70730646661362233630933022),(974,9298140877039728304144),(981,15167807602),(1030,8265123180324087021600),(1039,7505070978810781986970028349177906),(1045,72543814282106348826730577),(1047,9298122869238288482336),(1057,70730646958599258543751206),(1071,1008894837888516235),(1073,13208949747138566045766),(1074,932356180050411552),(1076,12322934001327489499206),(1082,463919145969901590),(1083,9150621011627119288416),(1084,7018337710537631101633530939990094),(1085,11437526317885521584175),(1087,436897547735752736),(1089,120409073729670),(1091,76171477238713925323776114),(1093,517972787932479526),(1095,12987052816778924843040),(1100,1751930493697449994),(1101,544999334170386520),(1102,563003285842837578),(1103,3473467),(1106,6174761042),(1107,4612194984015730008106),(1108,481918149437308975),(1109,416),(1111,117581244339748101895807014),(1113,3481959),(1114,563012083009585200),(1116,9150404784419448447030),(1117,126037084298727963822350396),(1118,1058466873409683663),(1119,123705729720470),(1122,127008023109782),(1124,9298212941231439978587),(1125,508963937799495697),(1127,623989487689330235919275655198),(1128,116562259992721),(1129,1035945575932575878),(1130,106393515870362343802937424),(1134,563003285842886688),(1135,846779546565165170),(1136,517972787932512298),(1137,3579064711049474465814),(1138,10738720915),(1140,1288079523354763278),(1142,65893947393870761792094364),(1143,11142315338119512449038),(1144,15032655903),(1146,842271545871089778),(1147,123708951281809),(1148,123705729663121),(1150,1135043461982617785),(1152,4237642543515028428393852329292736487647207468),(1153,13423141001),(1154,9298240006267967348906),(1155,623987672086694262817761796126),(1156,63225878470698),(1158,121504357154906),(1160,309521584070576447957808676896),(1161,3514721),(1163,26391433527334),(1164,3383643),(1165,1017928977057505394),(1167,3416379),(1169,4612122917624860639263),(1170,12550643846),(1171,463901001410535438),(1172,986407080079573106),(1174,1040449725382910154),(1175,3481903),(1177,13960339595),(1179,120407194747014),(1180,14698143878),(1181,3449175),(1184,53332488618016),(1186,544992735355396134),(1187,13872496542763753201720),(1189,3547439),(1190,129207314800841),(1191,108203325485551235583762470),(1192,9150593984536427307062),(1193,307045703955184262902547415072),(1194,3416445),(1197,986407080079843475),(1198,69823509831548701609443443),(1199,12550660230),(1201,544997684231733304),(1202,4612194984015663063088),(1203,563013732679901276),(1205,986407080079450226),(1206,355814610286411807),(1207,1035951070201561121),(1208,3416411),(1210,123157584338977),(1214,563003285641101341),(1216,508960090113040416),(1218,8634112177563386011744),(1219,428),(1221,8633787858466026315806),(1224,9298167939323516395550),(1225,927828387811295254),(1226,120410483581133),(1227,1135030266030686301),(1229,1135039063399211180),(1230,9334998371030180708458),(1231,127007553347719),(1232,124259109585010),(1234,1135026959375073312),(1235,76171477279255118197964914),(1236,118208171532426),(1237,9298212975317508284491),(1239,1918659564040838266886),(1240,13208332681418425950255),(1241,9298275992726473170974),(1242,10551893412126692392977),(1243,11142315338119445266446),(1245,100615985488010),(1248,13651153631026661179442),(1251,4169428079254035374094),(1252,972895727683526770),(1253,1139534964968824946),(1254,3394610782210772688918),(1255,15772434571),(1257,111225640025575111036100625),(1258,10604437536),(1259,123703447691379),(1263,109411771653779054783848495),(1264,132505044328583),(1265,2454386986278150071790719528525839),(1266,11437373171306787553299),(1269,1135030263950172253),(1271,91277847339953085911261201),(1273,123708951281825),(1274,569518312461471699435135221875),(1277,138550948626493),(1279,8486470663288824971398),(1280,13577366650333239574576),(1281,4612194978516896579613),(1283,544988887064903712),(1284,8892371099301170503857),(1285,1540297598853234743),(1287,16644513965),(1288,127008023109834),(1291,118211594215559),(1293,9298140883638408863804),(1294,4612203994514123972650),(1296,47834259308566),(1297,1540284404713701431),(1298,7748434218219788238904),(1299,1843324),(1300,8634112154473709068347),(1302,8670902070828439232627),(1303,106390084357094681826557981),(1304,10671595610),(1306,871585959134110393705056444448),(1307,76171477202630144535748663),(1308,100949475365906288218857546),(1310,2147737614),(1311,517963990832963606),(1312,63473070155292609173970966),(1314,74962256293718162583183475),(1315,1053968764359983142),(1317,1558304301117038671),(1320,87421711704209),(1322,1040449725517127830),(1323,1558314197057232970),(1324,1121520566459342962),(1325,1013413832088191132),(1328,1099002566443196530),(1329,13577312604388663763017),(1330,13577312604388730871887),(1331,12987052816778052313120),(1332,111230030490288337657126959),(1333,126458200187019),(1336,136351656067094),(1338,12987016787981636984849),(1341,138548934877277),(1342,1058459725509836934),(1345,118761685926023),(1347,12322906976431257542726),(1351,8523233532200489115763),(1353,8486488680436113793171),(1356,13208413754460270772294),(1360,1121523315976364201),(1361,1121520564311597170),(1364,616562451916671906465533198450),(1367,8634044614227690414194),(1370,103366957998188231465033759),(1375,108207494967663784778072111),(1376,109412145684615),(1378,106390785351392678063595552),(1379,8634112154473641828406),(1385,517972784979566639),(1386,8338914727845095194738),(1390,119859250954375),(1392,12986944727088460570656),(1393,1040449725516931207),(1397,1116992773749678110),(1400,6936839127603273488371326264623110),(1405,6863013045421294633075),(1406,100616052662407),(1407,10738720791),(1408,118211392823431),(1409,111225787599529900205940815),(1411,53332220182560),(1412,8523382168580378509426),(1414,1121520564580032626),(1417,136354476007629),(1418,9298276030114432434290),(1419,129206576603275),(1421,1121523315976626377),(1422,1139534962686836850),(1423,1121511768487010418),(1428,58827831918639),(1430,76171477238698530349047922),(1432,1630361895557636173),(1434,127008761258150),(1435,14020088509751536082989),(1443,13577920662914648899632),(1446,287),(1448,139100906021032),(1449,623994324019996184319509495980),(1450,972895730904850567),(1451,1135007169977245719),(1454,8338910223695174844530),(1458,136903762043084),(1459,1121523315976560841),(1460,623994323983093688972834766890),(1464,74962256289213462838968352),(1465,1017933924591100018),(1467,8855491084563197567006),(1469,1044962122311327951),(1473,945838393240854617),(1475,9298140911124588765262),(1480,13960339531),(1481,36272091640008665385730100),(1485,1121520566325100658),(1491,1099007517198532722),(1492,127007486197895),(1494,1040455772629557383),(1497,127008023109779),(1499,194075815280699),(1503,12322906976431257542670),(1504,824246153520488583),(1505,68312352552513623454531698),(1506,8043748803866770071667),(1510,7464550728467797728579036809797680),(1511,1058470170803470504),(1512,87421711696006),(1515,10671595654),(1516,1139528365683449910),(1517,886401642377635721902182555727),(1519,8302003222002040750194),(1522,118211392749703),(1523,9150404781668655423511),(1524,103916399558813),(1526,59487983428382150590640564383324520527),(1530,13872514559911175979096),(1536,124807925784691),(1540,3800385095994014294027),(1542,124258908258418),(1545,1121511768352768114),(1547,103366643761299),(1550,91277847448039477437923375),(1552,114852565094406981922807837),(1555,432),(1556,1121523865061097589),(1558,972895730300936330),(1559,2147737622),(1561,413),(1562,1058473471284396146),(1567,824250001945419890),(1571,118208238706823),(1575,1666447868322136114),(1576,16979820577),(1580,11437499272096421175334),(1583,157232310509590),(1585,13892198475),(1588,11585118260682304167978),(1592,11437373169657520111647),(1594,12617969311018801094687),(1595,123155906691105),(1598,1974481),(1599,113260301246479),(1600,11409866798),(1601,16174530593),(1603,824256599485046922),(1605,66526963695648),(1606,1974368),(1608,968375087236792467),(1610,98413471817775),(1612,102816753819818),(1615,103367622153040725921095702),(1621,12618581872588349956151),(1622,1008893736698773562),(1626,29319845682389375690997777),(1629,106390084321065885076029457),(1630,1053962173465280683),(1631,729175),(1634,2072672),(1635,120407194681478),(1636,716141066268942395),(1638,1058472370632253579),(1639,66527433523256),(1641,134154512908402),(1652,13577348635934797389872),(1654,7932937721842857205875),(1655,1117024664621359272),(1656,13355929156955920621615),(1657,9298140884736309698590),(1658,123155906789409),(1664,8043748803868984664179),(1667,981901830581215370),(1670,129207314809039),(1673,136354474958935),(1675,118209782218911),(1681,8855364996965891448886),(1687,8458388799046729633446774136520764),(1688,13356577678601401155626),(1696,13208413754460270772262),(1697,968375087236694151),(1703,8265123242997524987979),(1705,111829881547431942942285874),(1708,1630414672786972714),(1710,129207314800711),(1715,1135036313881682090),(1723,8043618171438351753274),(1725,1824026575072108616),(1729,1837537373954220104),(1735,1842038771873669164),(1737,100617260679191),(1746,13208765039629923311714),(1754,129207784521867),(1756,129206173704365),(1767,11812519982),(1768,113813010128967),(1777,9335110971468507898056),(1778,113259361722383),(1783,8043744286519219970071),(1784,119857371906183),(1789,8634098644228005576842),(1792,9298212975316300472413),(1793,12765628837499559862301),(1794,842273747645841542),(1801,126458200178759),(1802,927827291655487521),(1806,16644489273),(1809,100949475365906288218857486),(1812,69521167673662056447795350),(1815,129206509420683),(1819,1040450825364340943),(1833,1080950779504500769),(1835,10604478497),(1837,8855419053355559501905),(1838,15348200029416728420384),(1840,109412398870107956041179215),(1848,15033679905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5209ec13d0fa9 0x9043ea405b80b6 0x90e12187d48483 0x1f5212dc25b0fa9) (w 0x9843ea41e183c2 0x10e02187d484c3 0x1f522a4cced0fa9 0x6c40044dd89ba)) (q (w 0x29c68988748d07 0x1a1e341813b0272 0x10e021805704b5 0x1a6626387391179) (w 0xb4406b822b1151 0x1a762378a3681af 0xdca350c0d71201 0x61e20981870d72))) (q (q (w 0x15821b9c4fb1001 0x69a2b0c46308de 0x1a0c02741a785fe 0x97c40046a38692) (w 0x1abe00887bc8d4b 0x82c1db816d0b4d 0x17042e183bb0422 0x169e2a785870b22)) (q (w 0x24222e1c0a714e1 0x1d9c2d386b7835e 0x202c3a6850f0e8a 0x203c29587ed100e) (w 0x327c4f18e228b4f 0x1a0c14e81dd1472 0x1d14379870314ca 0x153c02783af0d46)))) (q (q (q (w 0x1d043ff874d130e 0x1fb440388051016 0x203c2d386370ade 0x2d54005404f8cb2) (w 0x254c40084631392 0x1e41ba813b0c36 0x1d9c45741dd900e 0x55e2a7850f02ae)) (q (w 0x1a0a2d3c6370ade 0x7740b685a7128a 0x203c402880b0a9e 0x13c31b8275100e) (w 0x138c3ff404f8d5e 0x13c40388051016 0x138e07582ac83bb 0x77440386870ffd))) (q (q (w 0x196440786af009e 0x77624089a4809f 0x169e40183bb0e8d 0x12044d280eb046d) (w 0x8de02786af100a 0x1d8c4038e1d07cd 0xac461386c71866 0x1fb402788110a1e)) (q (w 0x5bc0ee468784ea 0xdf20b7c0791352 0xdf64008e1308da 0x1abc13a868702de) (w 0x1ffc0278811100a 0x155c0b8416f846e 0xc2400785370d62 0xa0c047822d0ce6))))) (q (q (q (q (w 0x1d9c61386c704fe 0x5c6604816d0a1e 0xae403482310ce5 0x363c0d882d10d62) (w 0xfac0b78c0902e2 0x30cc61387170cfa 0x201440882370ffe 0x13e02787ed100e)) (q (w 0x4ec1ba84d30ffd 0x309a034c8070d06 0x5c6341816f866e 0x1abc403816f00d1) (w 0x2014027868308da 0x17242c2404f901e 0x13a034cd0d06d6 0x59c64041b18cb6))) (q (q (w 0x8c62ec827e845b 0x30cc3b1894718b2 0x14d428e8c270d8e 0x143c3b3854f02da) (w 0x2a13fce1d046f 0x11d44008c471392 0x2a215cc46302a6 0x1dbc40184b70e4a)) (q (w 0x1e944c3870f1866 0x20044d489288153 0xae44fd80a908ea 0x1d8c4b183e708c6) (w 0xac461386c71866 0x387440887ed0a1e 0x1abc03c804f100e 0x6c60d8880b04ea)))) (q (q (q (w 0x6c219bce131415 0x201a0d8c04f0cc2 0x6c413a87ed04fe 0x202c330804e8363) (w 0x195c027c80f0362 0x201c1a787fe8363 0x2bfc63f427f8fda 0x8cc0b68e23050a)) (q (w 0x201c402880b0ffe 0x1bcc61386c70fda 0x1534614434f930e 0xbfc1f985370bca) (w 0xa14053845f08b6 0x143c3b38c270d8e 0x117e06a87bc87cf 0x134e3d281510f19))) (q (q (w 0xdd4401867f1976 0xb9c402880b1022 0x1c5c22f852b0362 0x309c33e8c330ede) (w 0x14d63f689870e1e 0xfbc3a38a3114f5 0x202c40887ff0e82 0x155e6198717100a)) (q (w 0x14d622f81b10a6a 0x5b462c80dd0509 0x131c1198807134a 0x1b1c3f6852b0362) (w 0xf9c40040dd984e 0x316423182810536 0x1d040b689810e8e 0x201c40588110ffe)))))) (q (q (q (q (q (w 0x1b1c61987170466 0x3744c386f3184e 0x15bc29a88050fda 0x200a06ec1b1009e) (w 0x204434182818c76 0x133c1f984a487cf 0x21a405f834d1442 0x1bcc402880b0f7a)) (q (w 0x106c3ff8305130e 0x1fb4341801b07ce 0x37429581b112de 0x261c3818a228837) (w 0x133e40283751c26 0x1a0c00d813b0836 0x131c140441b81ba 0x20441a787ed0a56))) (q (q (w 0x374341813b0362 0x376027865f0836 0xdd440181530331 0x66640887ed05ce) (w 0x1f12117c22f1001 0x4dc2ab4281862e 0x134a1a7c45f0362 0x200c1ba8cbb07a6)) (q (w 0x1fb4402880b1022 0x1c5c22f80dd0362 0x6c42ab834f1866 0x35744d8434f88be) (w 0x1d9c263851d100e 0x106e1a783758a1e 0x202c13f822f0ffd 0x30cc38b880501ba)))) (q (q (q (w 0x14da117c41b069e 0xedc13182ff0b76 0x12b41dd83cf079a 0x2694401816d0e8e) (w 0x1dbc403880b1022 0x106e28787671866 0x20443a087471005 0x2014117841b09a7)) (q (w 0x13c0d8861d069e 0x2a4408422f81ba 0x13c32f822e8153 0x4ec2678e71045f) (w 0xd3e11786830036 0x1a0c06e827f06ea 0x22ea1bac34f045e 0x2cc14244cf8456))) (q (q (w 0x5b425688ab099e 0x1a0a267cc270d8e 0xa9c24c45358166 0xadc52b834d01be) (w 0x30cc38b82850506 0x1c3c61386c71296 0x5b42878767130e 0x200c2678535095a)) (q (w 0x201c402880b1022 0x3740d887ed0d06 0x9fc1ba834f045e 0x8bc34180dd069e) (w 0x200a06ec04f0cbe 0x164426b41b186f6 0x8be2c78587069a 0x9fe0a5846f09d1))))) (q (q (q (q (w 0x13e027865d01b9 0x37653d81210f19 0x1ef2090c02f0f19 0x331c3de42a7826e) (w 0xade02b836b1752 0xd3e3de89a91189 0xcaa1bac31d1c5e 0x203c402880308da)) (q (w 0xe74027852f0933 0x13c07982b71002 0xade02780f306ea 0x201440584330ffd) (w 0xade15b8375901e 0x201440583150ffd 0x10ce4008315901e 0x203a267c4ed1001))) (q (q (w 0x13a634184d789da 0x1140e58a2d0801 0x1fb411984e889db 0xbc240838a89d3) (w 0x97c24c4535900a 0x203c23683151302 0x1d0212fc80b100a 0x200c33b842f0342)) (q (w 0x3f407c41a18f4a 0xa42f188030a3a 0x15bc32d88110bfe 0x143c158880f0466) (w 0x13c07987bd0fda 0x203c11984cf056e 0x1b3a014c4e90fda 0x1d8c32c88110bfe)))) (q (q (q (w 0x203c01487ed0e9a 0xa60148661100a 0x2c7405089cf0015 0x18ac0bc81650b56) (w 0x149c32c840b0aca 0x176a050c029009e 0x149c00e8047018a 0x1a7c00b8ba681f3)) (q (w 0x142c1c687030bfa 0x200c4c3830709b6 0x149c297839d098e 0x1964405831508da) (w 0x28407c8801100a 0x13c01480f30f7a 0x203c13a8e1d04ea 0x183c23d40178cb6))) (q (q (w 0x1eac00540a18a4e 0x144c050840b056f 0x3ac3d240a18a4e 0x2044236897d134a) (w 0x28407c8801100a 0x13c01480f30f7a 0x10be407801704ea 0x269c07e84a30825)) (q (w 0x10bc267c17d032e 0x3cc3de80170142 0xa413a804f0a4e 0x142c3638230802f) (w 0x153461a4231984e 0x149c1188ccf02ce 0x203c402846d1c3a 0x9d402780170d06))))))) (q (q (q (q (q (q (w 0x8c632d80178052 0x8c405084cf002d 0x3cc01487bd0a4e 0x195c00bc04f04ea) (w 0x3ce2718e708053 0x2012118c22d0509 0xc3c027442f89a6 0xa4217430f802e)) (q (w 0x261c3818caa899f 0x15844d245578d06 0xa402788050ac3 0x15941f387ec8acb) (w 0x32ac40043e78052 0x3bc3d245658066 0xa9c11980370b0b 0xa43f688051022))) (q (q (w 0x13c1b58ba90016 0xc3e187803780ae 0x12b4187827f1001 0x9d440288111006) (w 0xf6a01bc0370052 0x118c1dd86990eae 0xdac1ea892d0d56 0x1ef4270893884ff)) (q (w 0x2004263851d02d6 0x20143f6823304fe 0xde027803707ce 0x1ba436f832d06bd) (w 0x1a5c0cf818e82d7 0x3ac3de427f984e 0x1bcc25d816b04fe 0x261c4a087a50852)))) (q (q (q (w 0x1ffc3a08a031302 0x15bc40288111016 0x133c01b80290922 0xa600b865d006e) (w 0x155c014403781e6 0xa600b865f006e 0x200a01bc40f1735 0x22e40288110116)) (q (w 0xdc55483ff05f9 0x108c0058297008e 0x2d9c17384b30c7a 0x1dac61740f38a4e) (w 0x5ae02780290f7a 0x201429382e70ac1 0xa402780170cae 0x26042378800852f))) (q (q (w 0x201440587ff0066 0x5ac02780170cae 0x1d04386430f852e 0xd7e6198717065b) (w 0xc3c07c8801100a 0x13c014816b052e 0x3e600b865f04ea 0x2401b819505f9)) (q (w 0x5ae2db84b0806f 0x94420c816305f6 0x3cc01b849f16ba 0x149c32b82e716ce) (w 0x65673880f881e7 0x654289835708f5 0x13c00b85270cae 0x197c07c813b0052))))) (q (q (q (q (w 0x57c0b54297802e 0xd9c17e85630cd2 0x195c0cb80fd0826 0x58c5a9415f8a4e) (w 0x2d7420c825105f6 0x61a0b1c527093e 0x149c0b180070012 0x57c32f819482c7)) (q (w 0x6c079829702c6 0x13c00b865701f2 0x5c32e802904ea 0x14c5b28456802f) (w 0xa65f2831f0c62 0x1c1a027c6570d5d 0x39c422f40f398c6 0x57e35b85dc81f3))) (q (q (w 0x58e00b8275026e 0x215440d81db1091 0x1d1438b883f10a6 0x195c1ba416b9866) (w 0x58e3f680f902c6 0x3e4092c0eb0249 0x57a0c3c1630fda 0x61c3f6801704ea)) (q (w 0x57e0b18187085e 0x6c28782b10861 0x57c3f684e30466 0x196c07cc01701f2) (w 0x20444eb8a2882bf 0x3e400b827502be 0xb8c40440f98fda 0x204440587ff1006)))) (q (q (q (w 0x16f4678415f900e 0x20242618abf183a 0x1fb413a88071016 0x143c3b38c271296) (w 0x3e400b88ab0e76 0x291424c880081f3 0xdd4297839d054e 0x3e429680010cb6)) (q (w 0x13a20b1c657002e 0x1ef20b1c1630cae 0xcd46c140018002 0x1c2c1f7819f031e) (w 0x20140c287ff14ca 0x1a5c61987450e2e 0x2c6c32f880b184e 0x164c00886d91002))) (q (q (w 0x204440588090f7a 0x1a5c0b180f90a5a 0xcb20c2c017184e 0x20142b28801054e) (w 0x58c07c81270066 0x261c3818c330e2e 0x197c26b4187830a 0x3e40198801031f)) (q (w 0x1fb4119818502c6 0x61e7388185830e 0x61c32f800101f1 0x1fb40928caa8003) (w 0x3e64c387030d06 0x1a0c3f68233031d 0x58c0c2800101f2 0x5c56988088003)))))) (q (q (q (q (q (w 0x1272000c0010fda 0x3e6405878d07a2 0x259c26d842b0c0d 0xc741c483e0824b) (w 0x61671b83d482c7 0x2014407848112a5 0x202c0008637100e 0x1ffc0538c9e830f)) (q (w 0x203c3de80430272 0x5c13a8807100a 0x63e341813b0022 0x1f1c4078aeb0691) (w 0x63a0cac6830f8a 0x65e0c389870e06 0x112a0cac1950f95 0x2ca43048279084e))) (q (q (w 0xa741098d8f0ebe 0x8dc2e78c1d08da 0x18dc4038805101e 0x309c4a58c330ec6) (w 0x1a0c00089870e06 0x61c40487ed032e 0x6820c3c80b002e 0x2014153834f01ce)) (q (w 0x203c0c387ed06ea 0xbfc51141978022 0x281c18a83bb076e 0x261c38181971002) (w 0x65e3578805101e 0x9d429a83630341 0x1abc0c387ed0002 0x201400b89871226)))) (q (q (q (w 0x109435d41db901e 0xbfc2bd83270b76 0xf341da83b7069a 0x281c18a888f0776) (w 0xc1c0ed880108da 0x2024402880f036e 0x1c0c31b87ed0002 0x30cc3b189871226)) (q (w 0x5c0cb88ab0e76 0x33c2d941979016 0x2d74257846d0a82 0x8ac3d2880f1006) (w 0x2c14280e7100a 0x19340b381831272 0x39c44728139014e 0x6c09d8001030e))) (q (q (w 0x1c3c61386c70d06 0x33e00b8197130e 0x294407581a30015 0x27ba0d1c0e7033a) (w 0xd4425f41db842e 0x85e0db89df0af6 0x19bc47780b90705 0x85c2ca85bd04ba)) (q (w 0x333c2858559085a 0x22ac39d8c271296 0x68c3ff87770546 0x18dc40487bd0222) (w 0x2e6341880508da 0x45c225806d1005 0x1b64c3870f0e06 0x245c67885bd0c41))))) (q (q (q (q (w 0x334c13b851d0bfa 0x30cc3b18a25181a 0x8ac0db88ab0e76 0x245c03182008223) (w 0x30413e87ff136e 0x4441f9844b00da 0x2e414387a51652 0x252c341880508da)) (q (w 0x6dc4c38703184e 0x1fb4067880f1012 0x65c00081870022 0x18e32b880b002e) (w 0x2b540d8406d8cc6 0x30636c88008173 0x204400082750172 0x309c34b8529100a))) (q (q (w 0x2b1205cc01700c6 0xa9c021880302a2 0x33e3de801704ea 0x33c21787410745) (w 0x1dbc1cf87a50172 0x9d42948c330e2e 0x202440587ed0002 0x20140318811002e)) (q (w 0x1fb4057808a8173 0x9ac060408b80c6 0x1a5c05c80010116 0xcd436f408b984e) (w 0x2c0c097827f0972 0x22c3ff898107de 0x201440888091016 0x18c61987450e2e)))) (q (q (q (w 0xa9c3a0408b802e 0x2004237870d134a 0x1c5c04587bd0066 0x2e440280631866) (w 0xb3416882188117 0x1dfc45a86530aa6 0x234205cc5050a02 0x5c29483b71736)) (q (w 0xbfc1f98e1318ee 0x51c05c872118ea 0x1b43f68001024e 0x201440888091016) (w 0x6c4c387030d06 0x201c00b80630116 0x2cc23784448173 0x4ec05c87bd0086))) (q (q (w 0x5c13a808b0d06 0x23c40454043900a 0x25c0c1800a8167 0x1ef4073813903c6) (w 0xe7c3d280430166 0x22c09d8c330ede 0x5c404880b0fda 0x10e40280631022)) (q (w 0x1a6c6bd875b0249 0x31a410a821302ba 0x1d1433e825514c6 0x201c6198c27114e) (w 0x2014036861d0002 0x202c03188110b26 0x20243f68043036e 0x12b4518408b802e)))))))) (q (q (q (q (q (q (q (w 0x1b443d2875b024a 0x1ef4291839f18d2 0x1284453876f0cfa 0x14bc0db8c33184e) (w 0x18743f680010116 0x5c404880b00da 0x10c40280631022 0x26bc1858a228117)) (q (w 0x279401d82150426 0x1a0c0b686b104aa 0x261c3818c270d8e 0x175c2138b928167) (w 0x288c1978d7b12ce 0x148c394846f01b2 0x1cec634857b0166 0x1c5c3a2867d0e06))) (q (q (w 0x309c4c388ab114e 0x6dc04586831866 0x204440285930086 0x1fb4000880b1012) (w 0x1b430e801700c6 0xae2031c65b0087 0x200c2ba87a501ce 0x258c23a880115aa)) (q (w 0x429488071c3a 0x202440580430fda 0x443de880f1022 0x309c33e8c330ede) (w 0x5c13a89870e1e 0x22e0d38a0a80db 0x2ce70e809b08ea 0x1b4019c0331002)))) (q (q (q (w 0x309c4c386c70e06 0x9d4008880f0f7a 0x2e6021865f00c6 0x3060a980e704b5) (w 0x1ca067c65f0085 0x1d3c3c6849d19d2 0x1a82039c593036e 0x203c4088e1d046e)) (q (w 0x1cec3b787450002 0x30cc404880b1156 0x1fb413a801700c6 0x2ca000c0cf0172) (w 0x261c61387030d8e 0x1a0c13a806d101e 0x10c32f80630002 0x10e4cf89388003))) (q (q (w 0xe52031c6590001 0x8cc036c80f0bee 0x197400b80630fda 0x198400040b98002) (w 0x6600c87bc819f 0xdf43ff40d98002 0x9d40ee813715aa 0x5c06c80b90a52)) (q (w 0x20142d080631022 0x44600086610002 0x9d456a887b1001 0x309c36380b90a52) (w 0x203c0888017100e 0x1e9409088008173 0x1d1c36d846d00ea 0x203c05c8803134a))))) (q (q (q (q (w 0x1fb4613867d1296 0x5c40480d90222 0x20140318811100e 0x433080010cba) (w 0x63c0b8880e80eb 0x201c03a89870e06 0x1d606780010cba 0x1d43de8033101d)) (q (w 0x1c0c61386c70022 0xce13a8063130e 0x2c1c31083330ab9 0x1cdc1f587ff0ace) (w 0x17fc3448b370cea 0x14bc00085b90466 0x1dbc3b1871700ea 0x6dc63486c71866))) (q (q (w 0x20443f68c270cfa 0xeec02140b980c6 0x159c4d28043960e 0x1b32067c07500c6) (w 0x19d46c78b0902d2 0x12441b880d71002 0x22ac39d86c70ede 0x309c33e81b718d2)) (q (w 0x35e619871707d6 0x35c40184ad1495 0x1d405c80cf0ffe 0x20443f689870e1e) (w 0x1ef44078c8d00c6 0x5c00088090022 0x2cc40740178066 0x309c363807504ea)))) (q (q (q (w 0x5c34189870e06 0xa8c045809a802f 0x261c3818c270d8e 0x18e23789a48067) (w 0x6000865d002d 0x1f642cd81c50d15 0x1f6200bc0010d5e 0x16bc17540758002)) (q (w 0x2c0bf83190872 0x22e09c815101ca 0x1ee43e782a10f89 0x83a04dc0110002) (w 0xbfc0f183b906da 0x21dc4a7853302ce 0x20f44228985107e 0x1d4101806f1082))) (q (q (w 0x5e00b850f0ece 0x198c40086370c35 0x1f1c3e787c50082 0x4400087b90f96) (w 0x17d46404017802e 0x14003817f0632 0x22e073808a8083 0x1f642cd80410d15)) (q (w 0x1a2a00bc001002e 0x5e00b80750406 0x5c059c1a500e9 0xdec4918800802f) (w 0x1ef405cc8111006 0x5c32b852b05ce 0x4f40ad40cf900a 0x22c26884650552)))))) (q (q (q (q (q (w 0x35e2cd86570272 0x33e00b80cf00ea 0x36a06cc657002d 0x2012088c9870e1e) (w 0x2d941b083b502b2 0x15c005895b08c6 0x45e03a80170662 0x45c05cc0b91009)) (q (w 0x130c383411781b2 0x48640588091022 0x234c1a688ab0e76 0x33c03a80d90662) (w 0x291a06cc7bd022e 0x1934084816705fe 0xd340904117819a 0x22ac39d811711a6))) (q (q (w 0xcc406c80cf0cae 0x1ef2067c075002e 0x234c1b580d98172 0x195c268800b0a2a) (w 0x1d400b8331019e 0x15c5b9800a824b 0x4de0df8598824f 0x494294812701b1)) (q (w 0x33c03a86570662 0x160c0ad4125802e 0x33400581390116 0xca2045c3310eca) (w 0x35c045812794d6 0x49403a83311272 0x5e0598017019e 0x39c4045c59b0271)))) (q (q (q (w 0x5c3ec80cf8276 0x29ac12d40d78002 0x39c4092c01b0276 0x137206bc01701ae) (w 0x43ec80cf0036 0x604067864c827b 0x400b87d901ae 0x1abc06bc65f002f)) (q (w 0x54632f86ae828f 0x51c00b865b0331 0x19f4387876f0a56 0x54e61389871866) (w 0x27c507819b070d 0x33340058465187e 0x166c0a9820d0cbe 0x5c03a830d028e))) (q (q (w 0x56632d801682a7 0x35c0ac89fb03a1 0x54c00b81470182 0x2c5ef89328183) (w 0x24e40938765019a 0x1d410180c1028e 0x5e0598153002e 0x5a059c1af045d)) (q (w 0x198404d40c18032 0x4e42c1885e8137 0x44441840d7819a 0x2004469834d031a) (w 0x196400b41118406 0x1a60348016824f 0x1440d483e50105 0xa644818a0f02b6))))) (q (q (q (q (w 0x1194005809d01ca 0x166c08483130116 0x1fca0a3c4ed1a02 0x17e43d641538b62) (w 0x56642288471062 0x20e41fd80b30579 0x265c0ac822510c2 0x13b400580e513f6)) (q (w 0x30403481531002 0x10403a81270a56 0x2ce03a80c10b36 0xc4c04f82fb0e3d) (w 0x3404084800b028e 0x14ac03480170166 0x1d4060859b09da 0x442034c0170cc2))) (q (q (w 0x80c3308939022e 0x30403a801700d2 0x4da034c0170cba 0x5c27e81650696) (w 0xca4557800a8167 0x44620781488213 0x30fc13281750a61 0x1040058465013e)) (q (w 0x2f0a020c59b09ee 0x42400480b301ae 0x80c29486611272 0x1a406080170082) (w 0x2603a81a500ea 0x1a66e785d307f9 0x1f12020c0410f79 0x1f3c3308975044a)))) (q (q (q (w 0x26a045c13b0116 0x1f6400b808b024a 0x22e00880010012 0x4f204dc661019d) (w 0x2cd4034825b0cc2 0x60404d852d08fa 0x6c09d80170116 0x197400080090fb2)) (q (w 0x6043264009802e 0x5c008808b0082 0x197400480010fb2 0x2f0456e4009802e) (w 0x274c037878d002f 0x202c403880f100a 0x19e404e84148083 0x4ac4694069819a))) (q (q (w 0x131c40180691002 0xa034c0090a56 0x22e00280071a02 0x1c3c29584c700d2) (w 0x26e0048075130e 0x1aba04ec8bf0219 0x30c5e8409b8136 0x3063d280b3917e)) (q (w 0x204449c880307a6 0x1bc3f688050cb6 0x26e04d80750d5e 0x26c0648be50235) (w 0xfda04dc0750d5e 0xbfc0b983b30776 0x6dc4708863069a 0x2024403880f0986))))))) (q (q (q (q (q (q (w 0x1d1404d87ed1016 0x2428787671866 0x33e03a806f100a 0x253c07581670209) (w 0x2024403880f0116 0x143c3b3809b1016 0x33e35780cf00ea 0x33406bcc950cf1)) (q (w 0x16541a9857a820b 0x15c23a880315e2 0x4cc005830b006a 0x200406b80a70186) (w 0x202c3f686af020a 0x10f440788071012 0x1cec4c387030136 0xd603a80091156))) (q (q (w 0xc0eb809d0081 0xd400280070192 0x14a40048c330e8a 0x33c03a86af0136) (w 0x1d201ac0750d0a 0xd400380050602 0x1abc5478938806b 0x10c357409b806a)) (q (w 0x201440780350ace 0xe2c0e781a08087 0x1d43f689871226 0xd42b380430d5e) (w 0x33e32c89a4813b 0x10c01a8567013a 0x302021c805101e 0x200c40883fb0a0e)))) (q (q (q (w 0x27601a86af151e 0x189c0b088010fda 0x1d401a80430cb6 0x3040fa817c8183) (w 0x30602180350012 0x200404d865b0139 0x1fb401a852d0042 0x1d406080430043)) (q (w 0x5ca04dc0430cc2 0x204403985931ab2 0x244058809087a 0x252c39d80738fda) (w 0x22ac2f787450ede 0x196c0608c33184e 0x10c33080430136 0x73c1564043901e))) (q (q (w 0x331a060c19d0137 0x1abc09d8afd00ae 0x42600080430fb2 0x1dc2086cafd17ad) (w 0x2744fd87fd1aee 0x434084817d0d06 0x1abc060865b0276 0xd400080430fb2)) (q (w 0x21843758054813b 0x4ec086809d1072 0x4240be865b0d06 0x10c00087d90182) (w 0x30201ac0350d5e 0x1f6401a86af0042 0x1ca010c0010086 0x252c39d80210cb6))))) (q (q (q (q (w 0x22ac2f787450ede 0xd40608c33184e 0x1abc02180010fb2 0x1f640608661101e) (w 0x8600086af0086 0x195c05c40358cae 0x14ac26380210f7a 0xe441da40438012)) (q (w 0x93408880ef09ce 0x15c1b580650016 0x364039c0210662 0x10e01a80750086) (w 0x276032894d0999 0x1ef440282231005 0x201206cc0750fda 0xdac03284a710ca))) (q (q (w 0x10a077c0750662 0x2f3a077c0ef01b2 0x2d9c551803714fa 0x10c07785271542) (w 0x8403a83310012 0x197c73880210cbe 0x29c33c40378042 0x247c15f8c2f0456)) (q (w 0x1fb43de843d1156 0x1d41988009006e 0x20441cf85848087 0x62c02b86570006) (w 0x10c03a852d01b2 0x2014404880b0fda 0x8401b88ab12aa 0x20243f680010476)))) (q (q (q (w 0x197c3de8009006e 0x8432f8e710042 0x1a2001c0210cba 0x261c38780030662) (w 0x11bc239403780ea 0x29c061800b00ae 0x201408280d71002 0x1c0c19880031012)) (q (w 0xdc03a8009130e 0x73c3d240378fda 0x32ec1e9878d0087 0x195c03988111006) (w 0x1fb440587d9100a 0x244c01b80030002 0x3e201bc021130e 0x2024408839f0086))) (q (q (w 0xc00487ed1016 0x30cc40287450ede 0xdc004c075006a 0x24e42d38b16806b) (w 0xcc400188110016 0x8403a8657100a 0xa4423189a4806f 0x24e4001404387aa)) (q (w 0x10c40080630662 0x30c01086570662 0xc03a8805006e 0x8432e8009006a) (w 0x302004c0210cbe 0xd600087d90cbe 0xe01080030012 0x20044ad85490015)))))) (q (q (q (q (q (w 0x1bcc381858d08c6 0x261c2488717160e 0x201c05c85090e9a 0x1ffc40287410a56) (w 0x1fb404c880b0f7a 0x1d4027856f0006 0x1bc438b83108013 0x15bc44f8c331302)) (q (w 0x1ffc40587ed0922 0x26440388050006 0x2014269800900ea 0x17a2004c04f0006) (w 0x16d406380a708c6 0x1ffc3de89931302 0x1d04010c00318fe 0x2401bc80b100a))) (q (q (w 0x3c23c40098006 0x2cc40cf8c2f0262 0x22ac4a0867b0e76 0x6942618987160e) (w 0xc3a088090ffe 0x20143a080210f7a 0xc00480751016 0x200419f8c2e8043)) (q (w 0x2dcc19a81291b06 0x2e43bf86f31226 0x202c4c389811282 0x20143a088090ffe) (w 0xc00488110a52 0x69432b802100ea 0x263de80750022 0x260048003006d)))) (q (q (q (w 0x1d0434a86811001 0x43ec81a50006 0x10bc0758a7a8023 0xc00486570043) (w 0xc3a089410022 0xde1bb87ea8023 0x2bec0c0893913e9 0x13e0018549019a)) (q (w 0x1ffa008c0111009 0x29ea031c003088e 0xfbc6f281cf0cae 0x2406687ff0096) (w 0x18c4c3891300ea 0x1e32008c0030022 0x12e29f86ad039e 0xc3ff846f1301))) (q (q (w 0x201440580111002 0x13414d8b708023 0x1f6400181a5101e 0x844a0404d8002) (w 0xc3a080090cae 0x11bc43f4021809a 0x1fb43a080211002 0x74c21f40218006)) (q (w 0x102026ca0f0566 0x203c61981b90e8a 0x1d40668003100e 0x10601080090022) (w 0x332414c8bb70e15 0x20444ff8a1708c6 0x124432b84111252 0xc3ff87ed019a))))) (q (q (q (q (w 0x18c32b842e80c7 0x4403a80030012 0xc1af40418082 0x24e2020c0411002) (w 0x11fa031c41115c6 0x91c0e7874f1bca 0x2024031880300d3 0x1f643a080cd008e)) (q (w 0xc00087ed0ffe 0x4402080210012 0x11e0018741092a 0x202432b804b1021) (w 0x8400880090046 0x1f643ff87ed0082 0x11c00187410002 0x1ffc03487ec8047))) (q (q (w 0x12e00087d90006 0x24640e7872d0f49 0xfbc65a87170f1a 0x20445e784ad069a) (w 0x149c32b8aa11546 0x84008804b1012 0xc3a087ff0082 0x11c00480010fb2)) (q (w 0x2401188028013 0x13a004c8051016 0x14da008c0031526 0x1d1445985c703f2) (w 0x17bc2a783cb138e 0x203c3c68e130e9a 0xc3f687ff100e 0x1abc00880219002)))) (q (q (q (w 0x30c49b402380ea 0x8c020c8f90192 0x8e35780750012 0xc403805b101d) (w 0x22cc3578075019a 0x23e2023c0230bde 0x201c01088030a1a 0x261c38180030ffe)) (q (w 0x8c023804b9002 0x197c40586af0012 0x54400440238012 0x13e32f8008808f) (w 0x21407e82650099 0x1f6420880cd1c52 0x24e2026c0030002 0x15c454c405b861a))) (q (q (w 0x1bc445985c1074e 0x16c40485ef0e96 0x153c020878d0796 0x1ffc403880f1c26) (w 0x2403a804d0006 0x197c4058023008e 0xc34059404d8012 0x27ec05487ec80b7)) (q (w 0x16e004865b00b6 0x39c00580c9117d 0xb3c152406981ca 0x17f4365889b128e) (w 0x12d460685f10456 0x1e940438a4b07e6 0x203c401880900d2 0x1fb440587ff100e))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c61987630a52 0x16c034c003130e 0x8c023804d00ea 0x4ca011c04f0012) (w 0x20047098139014e 0x232c3c681551a2e 0x1ffc403880f0a9e 0x2bea026c0031016)) (q (w 0x14ec37b89f5004a 0x2202dc003019a 0x11c03a8023009a 0x1d40d28023809e) (w 0x200c6108a26808f 0x1fb40e780410f4a 0x37940da4073901e 0x1cc3a780858f1a))) (q (q (w 0x8c35780750012 0x1d2c4c386f30ffe 0x22ac4aa85ef125e 0x252043c003008e) (w 0x73c020880302fa 0x17143228808812b 0x37941e581db03fe 0x21c04a874f0f1a)) (q (w 0x242f7874b125e 0x8c02386af00ea 0x202c00187ff0fda 0x8e7388009809e) (w 0x1abc09d8afd0d15 0x11e00080090fb2 0x16dc4cd82f70061 0x72c01f858b0cb6)))) (q (q (q (w 0x2bf433889bb008a 0x104025403191f2 0x2400087d90036 0x10403480470d5e) (w 0x4ec35780470062 0xc600080090fb2 0xc4000804d0fb1 0x82018c6af008e)) (q (w 0x8600480310036 0x243ec809b0d5d 0x100432640318002 0xfe47c81811376) (w 0xc4455895500e5 0x11e35780010fb2 0xc3f680950ffd 0x1abc0188047007e))) (q (q (w 0xc600087d90042 0x1bc400180850ffd 0x1d3c2f7874b125e 0x43ec8021034a) (w 0x8a010c80b0062 0x8401a80210cbe 0x189430040098012 0x8e33080088043)) (q (w 0x22018c6590011 0x5fc49c40198032 0x6400481a91b9e 0xd40c68516806b) (w 0x5fc0188bd713f6 0x640d48dcf00ea 0xf241c040358012 0x43f087db0f12))))) (q (q (q (q (w 0x3ac1e1403f8006 0xc0088801100a 0x28d44024011807e 0x30cc01fc0030e2e) (w 0x6401a80310022 0xd61e48a068023 0x11e42a881b0f2e 0x128c5c18a7b09b5)) (q (w 0x140648bc10826 0x14ac0048659044a 0x3ac1ee404b901e 0x261c48988050096) (w 0x1d400180090cb2 0x642025c0190022 0x1b440483eb06b2 0x1fb43ff88110986))) (q (q (w 0x342f7873d0006 0x201440782250062 0x1d402589871226 0x223c5e089968097) (w 0x1964400880f044a 0x261c489805b0012 0x196401f404d80ea 0x20140268c330012)) (q (w 0x4600c80110096 0xfe4028a7b0289 0x6432c8a8f17ae 0x46004801100ea) (w 0x12e3c683c91915 0xfe0048659007d 0x4600486610021 0x1f640e780230339)))) (q (q (q (w 0x44000c0190002 0x1e32008c023007e 0xc3ff88050c66 0x2432e80108047) (w 0x1c5c0e780228023 0x62011c8011866 0x31f4041403f81d6 0x2c4c50785fb00a2)) (q (w 0x7c09c82b302b6 0x38a44ff846104ca 0x334494841101fa 0xc00c80750012) (w 0x204200fc03f0022 0x1364078805145e 0x7c400804f8f4a 0xfc0188c330e2e))) (q (q (w 0x89400b804a803f 0x7c3ff880f100a 0x1984001801900ea 0x18c01140038012) (w 0x6403a80030022 0x29ec23684da802f 0x200400b880f100a 0xc008865900c6)) (q (w 0xe00c80750012 0x196440781dd1009 0x2433080030012 0xc15680010007) (w 0x2432e80090cc2 0x2001c2b50003 0x33a440740098056 0x72410582111016)))))) (q (q (q (q (q (w 0x429585510b22 0x466198745100e 0x32040b38157100d 0x202c407880519ea) (w 0x7242b7863701ea 0x350440340178002 0x202c4078c8102ce 0x22cc00b86030a3a)) (q (w 0x400881c90bde 0x7241b582608023 0x140c295808d0002 0x5e000839d06d6) (w 0x4008852b0af9 0x200405f84ee8033 0x3d42448cf514f6 0x1ef4402802b078e))) (q (q (w 0x5c3ff87d91016 0x6400886570002 0x7ac1d4800a8033 0x14ac46f81010586) (w 0x6432b81030c06 0x4600081c90022 0xeec34a8303160d 0xd3417f82f90762)) (q (w 0x73443183070a9e 0x202c40288070986 0x30cc3a28809101e 0xe742f7873d1166) (w 0x7e07a80008033 0x8e0d780110031 0x1ffc43183a505d9 0x1f643de84c3039a)))) (q (q (q (w 0x22cc6138697101e 0x8c31b816b0bde 0x33d2011c1af0022 0x8e011802b803e) (w 0x202c403822d129d 0x17bc459880f1012 0x2182011c0110046 0xd12018c84f143a)) (q (w 0x198a01fc83d0f0e 0x28742ef40238046 0x280c3d7404b9002 0x1d62028ca1d1032) (w 0xfcc617860b1132 0x10a42bf834d094a 0xfbc0cf851f094e 0x1fac41188511302))) (q (q (w 0x309c34b8c330e2e 0x146028850f0562 0x1f4202dc6570045 0x1a63e38063943a) (w 0x401481010c5d 0x12c2df8c2e80e7 0x309c34b80731002 0x1f2a025c80b035e)) (q (w 0x2024025806980d2 0x16c0d780230022 0xfe01f883e8097 0x25bc039ca1d1021) (w 0x16c025880b1012 0x2025c1af0022 0xb6c0004075848a 0x21616c80008107))))) (q (q (q (q (w 0x2043c1c90001 0x40c000409591ea 0x26e08080008133 0x2054c0ff0001) (w 0xb1400040b381f6 0x30607880008173 0x2061c0e90001 0x3b400040c781ee)) (q (w 0x366163800081af 0x6ea072c2e10001 0x92c00040e78006 0x3ae0de800081d3) (w 0x2076c1c70001 0xb7c00040ef8492 0x3d616e800081e3 0x207bc95f0001))) (q (q (w 0x1b2400040f99236 0x3f6138800081f7 0x207fc4050001 0x2c340004101982e) (w 0x41600186a88207 0x2084c0031959 0x1234000410d8886 0x45e22780008223)) (q (w 0x2092cc990001 0x298400041278dae 0x4de47680008267 0x209ec8df0001) (w 0x2c7c00041458782 0x5262448000828f 0x20a8c4930001 0x2d4400041538936)))) (q (q (q (w 0x56625e800082af 0x20aec9250001 0x1314000416197d2 0x5c626f800082d3) (w 0x20b9cb2d0001 0x94c000418184ce 0x62e2a18000830f 0x20c7c6b50001)) (q (w 0x15a400041918aa2 0x6661bc8000832f 0x2046c08d0001 0x13c4000419b8586) (w 0x686001823c833b 0x20d1c9eb0001 0x93c00041a78a32 0x6d62ce80008363))) (q (q (w 0x20dbc5cd0001 0x220c00041b989ea 0x6f630180008377 0x20dfc2af0001) (w 0x82400041c58996 0x72630f8000838f 0x20e5c6230001 0x87400041cd8c5e)) (q (w 0x5de0bb800083a7 0x20ebc6430001 0x381400041db88a2 0x7d61d4800083c7) (w 0x203fc07f0001 0xc0ec40018d86 0x76600888088007 0x202c028c01f00a1))))))) (q (q (q (q (q (q (w 0x76402d803f00d2 0x6bc011861d0022 0x59201fc02b0096 0x1d042e2404b8806) (w 0x30cc3a2859703aa 0x24456385e680b7 0x412034c0b5011e 0xe601c805b80b6)) (q (w 0x1d82047c28d0fc1 0x1b643ec40918052 0x2440ecc801020b 0x8c01f8c270d2e) (w 0x280c40d403f8f7a 0x142048c8570f62 0x187404780910072 0x4c4007801f0cae))) (q (q (w 0x30bc0348c270d2e 0x1f1201cc50f0562 0x7c40580390daa 0x440118657007e) (w 0x28bc3d040238056 0x12aa015c7e90fd6 0x8d43de40398172 0x121a01fc8010fb2)) (q (w 0x15e44b54051843e 0x15c25589cb012a 0x201436c819280d3 0x309c34b880f0f7a) (w 0x18dc03488010cae 0x1a601180110a52 0x104409f88870015 0x64e00f802a8123)))) (q (q (q (w 0x64c0fcc6d90f79 0x1f8436c87c48327 0x1a5c04888010326 0x14a46198c270e2e) (w 0x1a402b80230022 0x12ac014809480d3 0x4143de402980ae 0xa401f40918d2e)) (q (w 0x8c008852900d2 0x1ffc09488048053 0x202c09f8c330e2e 0x8c008803f0a52) (w 0x232011ce710052 0xa60d7839d0032 0x5fc05c89d50531 0x2e40e1406980de))) (q (q (w 0x210c5ed8167104e 0x22cc41f883d01da 0xf1441341298bde 0x4a407c803907e6) (w 0x205c43b89870e06 0xa403487c5108a 0x8c40580110a52 0x15c19881ba8023)) (q (w 0x607880008053 0x1bc01cc17f1901 0x460118011100a 0x1a615581750339) (w 0x3ac0fa809b0399 0x20ba078c0230022 0x116400081190da6 0x1a400581f502fe))))) (q (q (q (q (w 0x7c06c80990136 0x8c00880f10052 0x26401c81e28003 0x6011800101e2) (w 0x1e4c0fa817f0231 0x26404d83f10016 0xa400087c5102e 0x39c4011801101e2)) (q (w 0x136c240880e8003 0x8e38b804c8023 0x1f3c4278ab51041 0x2004384895108da) (w 0x1360d480dc8053 0x2b1c3f588b90bc1 0x118c22e8c2e81bb 0x101c1dd8b07052a))) (q (q (w 0x18c418f82fd076e 0x20040fc802a81e3 0x309c38b869701e2 0xae00089e11866) (w 0x3c60008659100a 0x250208cc6590001 0x29ec2bf81310742 0x130c40487bd0ffe)) (q (w 0x6bc08c8c270d2e 0x3b404d800b01e2 0x3c64028087003e 0xf5c4f0899505f9) (w 0x4a41c980288253 0x105c20688050016 0x3b40008c0d07e6 0x21c29480f10956)))) (q (q (q (w 0x1964115806c8053 0x38e071884e80db 0x82a014c0b90051 0x429581910b96) (w 0x13ac40240f18052 0x52440080910e46 0x6a411081570016 0x26400f809b0336)) (q (w 0x10d4105412981b2 0x3c4094813f80ea 0x3c60148001002e 0x10d4041802b0015) (w 0x82c04d8099003e 0xae40280010052 0xac026808302c9 0x88400f81d3100a))) (q (q (w 0xae00080290416 0x4015806d01b1 0xfa015c0f10052 0xac09f85290956) (w 0x39c4000802901e2 0xa432e80008053 0xae19884828053 0xa62026c3310015)) (q (w 0x2e40e6817f08e2 0x1b6014809b0416 0x2012078c2c901b1 0x1b40d4811907be) (w 0x26c026801f19ea 0xa4000865d0132 0xa60d780188003 0x373c026c0250ea9)))))) (q (q (q (q (q (w 0x941bf8c2c80db 0x57a08cc0071b9e 0x19aa094c5ef0e7a 0x1124617803b016a) (w 0x19dc05d870111d2 0x1f6440187bd100e 0x30cc38b8c270d2e 0x2d607289870e1e)) (q (w 0x2d405dc67707dd 0x2d6619871701ca 0x200c3de8ae1044d 0x30cc38b87d90ffe) (w 0x202a09fc80b060e 0x348c01b40b5816a 0x6bc0438b68806f 0xa604380288293))) (q (q (w 0xba428f8da50ea9 0x241a0c9c5ef1166 0x64c400419b9366 0x11b415d41938372) (w 0x6e40cd81930eaa 0x7320c9c9870e06 0x193a0cdc1b117ca 0x66c400846d017e)) (q (w 0x21c2948c2f014e 0x74c5f3880083a7 0x30bc053880b0336 0x21c29486370f7a) (w 0x32f2014c6630052 0x11b4043872105fe 0x1a0c3ec880f032a 0x1da014c0010052)))) (q (q (q (w 0x9422483b7094e 0x2c2d782690d26 0x4040c382111902 0x1c3c0cb818b01b2) (w 0x30cc4c380b50e8a 0x161c2c8880f0372 0x14ac0de858f069a 0x61e5f2800880ef)) (q (w 0x404640804d0015 0x74e40781b9016a 0x74c40481931015 0xa4407800100ee) (w 0x64e1dd8b4680ef 0x2546408025076e 0x1d140cb80d90422 0x203c0dc8c33016a))) (q (q (w 0x198c01480770002 0x2540268c80804b 0x2d4331404d81b2 0x403b8025009a) (w 0x96014880f0372 0x28fa03bc0750095 0x1a0c4018195017e 0x203c341846d0fb2)) (q (w 0x19c403b80d8816b 0x1de67a8c7701ca 0x394c0b3854f0c29 0x6f428e811712de) (w 0x48c036407780ee 0x33d463b8189010a 0x2d403b8001009a 0x6e4014880f004a))))) (q (q (q (q (w 0x273c08640258002 0x409f880e8053 0x1c843de406d804a 0x25bc3ff846d060a) (w 0x20da03bc683101e 0xa4042c81517da 0x1f6205ac52b07f6 0x23c012806d00ee)) (q (w 0x36c6f740259ce2 0x20044c38c2f0e1e 0x190413d8a7480db 0x2f43f3866b0ce6) (w 0x4c401d8def016e 0x20040368c5f0db2 0x30cc38b8c270d2e 0x1b632b80248077))) (q (q (w 0x1c1c0d7834d04c1 0x20d441d851f143a 0x17bc39e88371066 0x2d5a03bc52b037a) (w 0x15da047cc5f06f6 0x2ddc4c583bb1722 0x1f1c3e888cf0f92 0x14ac0de85ef0e7a)) (q (w 0x1dc047803a816f 0x46138697016e 0x177a01dc39d00da 0x20046f7834d14ae) (w 0x1a5c053818704c2 0x22ac6138c2f12e2 0x1b400087bd010e 0x14c2bc8a8280ef)))) (q (q (q (w 0x29640d8819b0016 0xf342c98262811f 0x11ac36c87e70fca 0x20443a388dd095a) (w 0x309c4aa86971006 0x187404788011156 0x12a047c5290372 0x1343d5810701ea)) (q (w 0x255413140b78206 0x22ac26d83cd079e 0x26443e888cf16ee 0x14a405b808f0f96) (w 0x40dc803b00ee 0x9603680250c3a 0x39a01dc6550005 0x298c0ea866f0d4e))) (q (q (w 0x28742c989650972 0x20d409783ef033e 0x1a5c40a88371066 0x30cc3a28717184e) (w 0x1b4012842e80ef 0x964028e710002 0x92036c52b0051 0x774407408f8cb2)) (q (w 0x9432e8001011e 0x147c01d4025900a 0x1cf442888571356 0x309c34b819f0bde) (w 0x967388024811f 0x55a05bc3310319 0x36429581bd0332 0x94198842303c6)))))))) (q (q (q (q (q (w 0x14ac014852b010e 0x341c2d440bd8002 0xa4c0a2826d11fa 0x139400582e5013e) (w 0xe746f881570cc6 0x3a40db813d00fe 0x404380bd011a 0xac01240bd804a)) (q (w 0x118c115811e8057 0x147c2a780ad08b2 0x20e44198bed1302 0xac42f788b3102a) (w 0x2b6037880b0a1e 0xb5c0cf865500b5 0x309c34b87ff06aa 0x3440585ef0e7a))) (q (q (w 0x11b40f4405b80de 0xd1c1aa83ef078e 0x1c5c183805b1032 0x30cc40589870de6) (w 0xd540cf803a80b7 0x1a5c02d882101c6 0x342f7873d184e 0x1ef401dc0ad00de)) (q (w 0xfba02dc63702d6 0xec056c81b1c02 0x30cc38b805b062e 0x2f6c407403b9016) (w 0x1a0c404896f0ffe 0x17bc459880b0076 0x11e02388288077 0x20543c880351049)))) (q (q (q (w 0xe341fc8782806b 0x195433986650dbe 0xd54570819f14ce 0x1a5c02380350ffe) (w 0xd66198717184e 0x116408c8221024d 0x1152023c1c7000a 0x3402380350bda)) (q (w 0x8463b82250042 0x94000803b101e 0x13ca006c02b017a 0x67c00180670612) (w 0x205c01686830caa 0x20fc42289851a9e 0x343e2883d1062 0x309c2f786970e7a))) (q (q (w 0x3600080bd0056 0x2c0c081cb0d81 0xe744d08459007a 0x23407481c50266) (w 0x405e8529001a 0x195c0de400d804a 0xae29588090043 0x135417f831b0481)) (q (w 0xa4c0b380a71116 0x59409382a9033a 0xb6034807102b2 0x30cc38b8ac51021) (w 0xca2016c657005a 0x200a01ac3310b12 0x14ac010880b005a 0x125a016c8070056))))) (q (q (q (q (w 0x262c67987d101e6 0xb438b873d0f8e 0x195c61985ef0056 0xae29580211016) (w 0xaa016c01b0069 0x14ac010802d0cba 0x20140008025001a 0x3ac0fa81cc8057)) (q (w 0x2c4316864a805b 0xf1c5708305047e 0x212441a881b1052 0x1bcc38b8c270d2e) (w 0x30cc4c3870f0e06 0xee03b883a806b 0x23a023c37b1045 0xf1c73082890612))) (q (q (w 0x17bc39e851f008e 0x30cc38b80ad0076 0x13ea023c31705d2 0x199202dc813170e) (w 0x2efc27f86550026 0xd54144819f07de 0x1c3c02d83c71302 0xec34b87170de6)) (q (w 0x30cc4c38047006a 0x202c32b8317184e 0x14ac010802b0002 0xeb40014013801a) (w 0x4a001c3550a3e 0x1d0a009c00d0cba 0x1ffc3de83fb06aa 0xd634188091006)))) (q (q (q (w 0x1bcc39e819f0005 0x261c32a85ef0cf6 0x20c441f8d4f102e 0xd400987c5107a) (w 0x429580210056 0x11a44014003801a 0xb244cb83ef0e32 0x4f403f88110f4a)) (q (w 0x3a404680870cae 0x3972009c65d1016 0x1fc16489971a5e 0xf41f9802d027a) (w 0x14a430681c501f2 0xe7407480010026 0xc32e880b011a 0x39c44028025001a))) (q (q (w 0x4e2001c0a90003 0xedc0e4822900fa 0x172c0da80090332 0x644036820b03de) (w 0x26295808700f2 0xf62006c4af00a9 0x200400c8659132e 0x2406185dd035e)) (w 0x4e00081770006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126458870874158),(1,126458871373870),(4,71032878386518155403878446),(6,517967289569173533),(8,136345952157728),(9,614087780985250147735532060704),(10,8634085152673193787484),(11,1058472370967797806),(13,1761313),(14,1058472920454586482),(15,1794205),(16,136904970092590),(17,124528657696335813337677853),(20,1058470171877425198),(22,1121496924006006830),(23,118208171581585),(24,623996741686690534649171370026),(25,1040398040282357815),(27,623994323392716794022311936032),(28,100616723554350),(31,117659959279648),(32,1013430324963827857),(33,623991603198946682674336243744),(36,5030607102133806601611902011580447),(37,98967590617134),(38,579421832480525782656261963822),(39,106394770402116380348047392),(40,92918464438318),(41,14161666199),(42,63228093358167),(43,14698537099),(46,8855085730906832756774),(48,12618117945200271351839),(49,623969536612966538943433883678),(50,1058466873409659014),(52,136901479964718),(55,9150666050926625734753),(57,9297676989236350083114),(58,12148170866),(60,1058472368484212782),(64,968390482211733654),(65,16980091061),(66,59487983443238640430624668910894342234),(67,15771983918),(69,981898530502271091),(70,12281856078),(71,2810212437530023265389119348874583009011163142),(72,1950158704813465632),(74,98415552807026),(76,1794187),(77,1794195),(78,1139539913039536262),(80,9298276035065321242670),(81,725166959570427995),(82,37783396492986990186659862),(84,1794207),(85,1117012568717549599),(89,1302667),(90,487325560367001035260437935800543380922414),(91,1117019165318111329),(92,1466539),(93,106393515609127175525621792),(96,1286283),(97,1302685),(98,8671010164365583343730),(99,1302675),(103,1085487363473997856),(105,1053962173935108211),(106,3691249695),(107,1286291),(108,12617924778),(109,1558308699096408138),(110,7505115550092952816780514607906870),(112,1540347079158325279),(114,16980091037),(116,12282388594),(117,11611234350),(118,11476754478),(119,12282388627),(120,11946770493),(123,1302662),(125,100616455241842),(126,16443154602),(127,1022413883913068590),(128,12617859219),(129,136904365744242),(130,1288129554824822815),(132,123155973718112),(133,13960339527),(135,465561775549424746444293421530953195708434),(136,16375767154),(137,995415378242396298),(138,995415378846400626),(139,15771942958),(141,117661637206151),(142,37782879903088132489469969),(144,109417084915129658790273098),(146,12416622762),(148,76171182126845789864575091),(149,1558357079218675799),(150,97316510761006),(152,157232310509582),(154,58491143595847221928563082456961048608),(155,8043694750227223527580),(158,103366375325810),(160,1139528917520367730),(161,10604380193),(163,136903292002418),(164,623994323614131779301460934702),(165,12214525975),(166,12214075423),(167,53332220174353),(168,103365704048686),(169,101716369686574),(171,16980091048),(172,11611021358),(174,1286278),(175,896344759624742164816830513267),(176,12684951709),(177,136904701567183),(180,1035946124077326383),(183,544992185599582255),(184,1035928529676689455),(185,9298276030114297864306),(186,100616656707630),(187,14429708334),(188,127004935774254),(190,1058472921126355058),(191,100616522227758),(193,127004801294382),(194,127008023150799),(197,71032730812568864195575854),(199,1121495822279688306),(200,129758144512046),(201,13577920662914649956400),(203,15772024878),(204,15771967534),(208,4206091864026900660242),(209,138553498624093),(210,15503646766),(211,1139510772894089331),(212,132503030603822),(213,136355549880457),(214,7416487435123968778406),(217,62480003920862672815812206777862651959),(218,1058455324510470190),(220,126456052146222),(221,14697971846),(222,138554237534254),(223,100615985356846),(224,66528171712567),(225,7932924208294592069678),(226,1017933376915955826),(228,129202750808110),(230,94018043166766),(231,100615985537169),(232,9298276037814301646908),(235,127004264259630),(236,1288147153386209311),(237,129208119345198),(239,309521584070644009649404862496),(240,71032878224376474190790702),(241,100617327558790),(242,12684992558),(243,72543592885088743304986653),(249,16711401505),(254,6125438744705404038538038238920710),(258,614085967374930066595136536608),(259,118211594076249),(261,11812552750),(269,97318390079534),(271,97318121644078),(280,11437746967876500570134),(282,47832447057951),(284,76171182108771461058199608),(289,6789226072424991047726),(299,104580717400720310513917982),(303,7140022271289093693307721685327904),(311,9150666051477992169518),(313,1044962121572474926),(320,623994323614131779300587995166),(321,1396146674501730326),(322,1396146124410372118),(323,123155772473377),(342,15033663521),(344,3449203),(347,124254076059762),(352,109416273159295822887477290),(357,47834057793567),(361,47830903545870),(370,981871590655582346),(371,9298240006267967594703),(375,100061396860959),(376,931005871429888218022766116918),(377,914293953456300074),(378,118211393020039),(390,129204898291758),(394,9150666047629633970208),(404,70730646931632093517660294),(405,284757040223115862520848039968),(408,13893034119),(411,103371644043208278906953783),(412,100066162565254),(413,1058466323519627465),(414,12655011426750351990831),(416,963870386418876447),(421,132503030833198),(430,7140032177226632345205983198953504),(434,118211594494102),(436,7932514332894577295391),(441,1558363126532636763),(450,1117015866782564441),(455,129208119550066),(459,1121523314097201198),(460,5030631863655118179298559530901591),(469,48384350765078),(471,62129386946608),(478,113252852039711),(479,846827157241174755388594774071),(482,1540297598853333023),(490,127008090284239),(500,15033876638),(502,1080987069898670224),(506,4464621029226292109350),(516,118211795902578),(517,9150666051479267237934),(520,120410953375858),(525,343044507361673531910620238909192190418976),(526,981901281160478835),(527,1085494517681938478),(528,968389382498607239),(529,1058470171138678830),(535,9298240000220116664352),(537,9150666047630171815968),(539,36574212297355938035589142),(543,101716235460654),(550,1540279456911376406),(553,8892389116448727556303),(556,968374537145081902),(562,828762947421552686),(563,132505043820590),(571,15637749806),(577,1117019166458962054),(581,1121523315909517519),(588,614085967374745421759193399328),(596,8523409193480704614602),(608,8701777716707368020838010344628256),(609,128658296430691),(612,68009751716821545016410145),(617,9298239996920775581728),(618,17594266599438),(620,4612194984015260409898),(621,53332488683552),(626,132506922868782),(631,3579082725447983947798),(636,103372308143959300899389462),(637,1558308699163549783),(647,420),(648,9150593986729276547159),(653,1121523315976249390),(656,1040455773166034990),(658,127005405274158),(659,129208120270962),(661,15436898419),(662,15705333875),(682,15533140412437671641110),(685,37783396483989687744757812),(687,1058472920455176375),(693,1085494515199189038),(697,486447589735653418),(703,58830449360938),(704,127005002620974),(721,1040455770146414638),(722,117659959279639),(727,131953543487632),(737,136351656894514),(746,2332729673507765141262236626706442),(750,70730646931628243549503534),(757,134705409581170),(759,424),(761,134155586650226),(768,132502292406318),(770,57494912166266088324436146942078353439),(775,1085494518957006894),(776,136905640812658),(777,139104664330354),(779,563008783400951837),(780,136355885244595),(790,856757880895007686586643243027),(796,571994192503022838055887429655),(798,1040455772629164078),(803,14361550871),(819,13355924648408021327914),(821,23575750664013640577925126),(822,119303521927200),(827,119857237205085),(829,3514655),(833,704545),(838,3383583),(846,76171477202630145139728439),(850,871580820129447861405612777504),(857,972895730905047175),(864,1135043461982617789),(867,3547447),(873,1080987069696835665),(876,1288077325875019807),(889,3514703),(891,8043748798918967836787),(897,3514711),(903,3514715),(906,129757606928499),(922,6936868843000473018281953585455155),(925,3416427),(926,3481963),(928,131955220553809),(933,3481969),(935,131951059410991),(937,3416435),(938,1053962173465280650),(944,1035927981262946350),(947,3449191),(950,856725237389638850566653927454),(957,563016481593196636),(958,9335070416529591173234),(960,4243215057748501389391),(967,70730646661362233630933022),(974,9298140877039728304144),(981,15167807602),(1030,8265123180324087021600),(1039,7505070978810781986970028349177906),(1045,72543814282106348826730577),(1084,7018337710537631101633530939990094),(1085,11437526317885521584175),(1095,12987052816778924843040),(1102,563003285842837578),(1106,6174761042),(1109,416),(1113,3481959),(1124,9298212941231439978587),(1130,106393515870362343802937424),(1134,563003285842886688),(1137,3579064711049474465814),(1147,123708951281809),(1154,9298240006267967348906),(1158,121504357154906),(1160,309521584070576447957808676896),(1161,3514721),(1171,463901001410535438),(1177,13960339595),(1181,3449175),(1184,53332488618016),(1189,3547439),(1191,108203325485551235583762470),(1192,9150593984536427307062),(1198,69823509831548701609443443),(1201,544997684231733304),(1205,986407080079450226),(1206,355814610286411807),(1208,3416411),(1216,508960090113040416),(1219,428),(1227,1135030266030686301),(1230,9334998371030180708458),(1231,127007553347719),(1232,124259109585010),(1234,1135026959375073312),(1237,9298212975317508284491),(1241,9298275992726473170974),(1242,10551893412126692392977),(1245,100615985488010),(1248,13651153631026661179442),(1254,3394610782210772688918),(1255,15772434571),(1258,10604437536),(1273,123708951281825),(1274,569518312461471699435135221875),(1280,13577366650333239574576),(1284,8892371099301170503857),(1285,1540297598853234743),(1288,127008023109834),(1293,9298140883638408863804),(1294,4612203994514123972650),(1306,871585959134110393705056444448),(1310,2147737614),(1312,63473070155292609173970966),(1314,74962256293718162583183475),(1315,1053968764359983142),(1322,1040449725517127830),(1325,1013413832088191132),(1332,111230030490288337657126959),(1338,12987016787981636984849),(1341,138548934877277),(1347,12322906976431257542726),(1376,109412145684615),(1406,100616052662407),(1408,118211392823431),(1411,53332220182560),(1418,9298276030114432434290),(1443,13577920662914648899632),(1446,287),(1454,8338910223695174844530),(1460,623994323983093688972834766890),(1464,74962256289213462838968352),(1467,8855491084563197567006),(1469,1044962122311327951),(1475,9298140911124588765262),(1494,1040455772629557383),(1497,127008023109779),(1506,8043748803866770071667),(1510,7464550728467797728579036809797680),(1516,1139528365683449910),(1530,13872514559911175979096),(1536,124807925784691),(1545,1121511768352768114),(1555,432),(1559,2147737622),(1561,413),(1571,118208238706823),(1575,1666447868322136114),(1576,16979820577),(1592,11437373169657520111647),(1595,123155906691105),(1600,11409866798),(1601,16174530593),(1603,824256599485046922),(1608,968375087236792467),(1630,1053962173465280683),(1631,729175),(1634,2072672),(1641,134154512908402),(1655,1117024664621359272),(1658,123155906789409),(1664,8043748803868984664179),(1688,13356577678601401155626),(1697,968375087236694151),(1705,111829881547431942942285874),(1715,1135036313881682090),(1737,100617260679191),(1754,129207784521867),(1756,129206173704365),(1767,11812519982),(1768,113813010128967),(1777,9335110971468507898056),(1778,113259361722383),(1783,8043744286519219970071),(1789,8634098644228005576842),(1793,12765628837499559862301),(1802,927827291655487521),(1806,16644489273),(1835,10604478497),(1837,8855419053355559501905),(1840,109412398870107956041179215),(1848,15033679905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2538828 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x200400cc6590629 0x77c42b402582ee 0x22741df402b90aa 0xfec06e802b06aa) (w 0xd7409a85b91006 0x1c5c49d8801004a 0x2428782b11866 0xfec39a402582ee)) (q (w 0xae40b83051aa6 0x1f8441e8831107e 0x143c49d82b1004a 0xc00488010026) (w 0xca2009c00102ee 0x5dc0dc87551582 0x200c2368780804b 0x30c1cc88071c2a))) (q (q (w 0x1f6201ac0010cb2 0xd40bb88010d3a 0x4c09d80251002 0x400181770012) (w 0x20f40158830806b 0x143c49d82b1006a 0x202409d87d9004a 0x200400180090026)) (q (w 0x282a009c00102ee 0x5dc400850f1276 0xc1442287e10002 0x2d1a015c83d102e) (w 0x6d41db83bb0cb2 0x1c743a589a500f2 0x5dc400846d11aa 0x203c10582110006)))) (q (q (q (w 0x21c3b081c90272 0x1e40da83b70776 0x194201ac8050002 0x5942d68db90226) (w 0x55c06c80750bd6 0x22cc29c884e8077 0x22942f7846d0882 0x2014401881111ba)) (q (w 0x6640b3803b132e 0xd4014851d022e 0x21c03c80c30416 0x4c00081771002) (w 0x2e45ae40358006 0x5dc19480070a52 0xc01a81b90bba 0x223a009c0010026))) (q (q (w 0xee61987170cee 0x21544108e030f69 0x1c3c061803b1072 0xc0bb8801130e) (w 0xac00080350026 0x4c00081771002 0xae06182ac8027 0x9601281c903c1)) (q (w 0x4e000802b0025 0x422012c0250271 0x1ea201ac331016e 0x20a441288131c06) (w 0x205400687a68077 0x202c300815a807b 0xec102803d078e 0x3ec08b89870e1e))))) (q (q (q (q (w 0x2c064817f15fa 0x5dc06180b3018e 0x6fc0844035806a 0x4c0008003006a) (w 0x4ec57e80f6806b 0x4e0008013006a 0xeec32b89971281 0x4a01ac1b5076e)) (q (w 0xbcc1da403b8cae 0x1541dd8833106a 0x6bc0bb88011282 0xec4cb8b5d0bba) (w 0xd429485dd0172 0x30c001801302ee 0xd600080b3018e 0x265c4a0882b09b5))) (q (q (w 0x5dc009865d0cae 0xd400080c30006 0xe000802b100a 0x5dc01ac3310651) (w 0x5dc295802101a6 0x7ac10540218166 0xaa4010813d02ca 0x2cc0638465005a)) (q (w 0x4c00180a900d2 0x2bc26a40018002 0x4e36085f28007 0x2010c2c11011) (w 0x18c3e4402d8cb6 0x2ddc2b9403b8f8e 0x1f243e887bf0f86 0xee01d87ca807b)))) (q (q (q (w 0x362023c14d0f79 0x7c72b40138026 0x59c70e8c7080b7 0x1a0c61386c7022e) (w 0x18e02387bd0fb2 0x20244058073100d 0x16c2ee8661035e 0x4023865b00c6)) (q (w 0x2d7405c85dc80cf 0x395c00f80d700d3 0x14a4023801b00ce 0x196c094406780c6) (w 0x11c000866100b6 0x592033c06300ce 0x14607581cd00a2 0x2d7411580b90461))) (q (q (w 0x309c36387bd017e 0x19c72b801f01ae 0x1a0c3ec80630a52 0x432f80470036) (w 0x13e2033c0a900c7 0x20043aa82ff0296 0x5dc4c387030012 0x2cc2f7873d02be)) (q (w 0x19c00486610cb6 0x27ca004c0630002 0x14a4034406d836a 0x6e401280c700da) (w 0x2403181770002 0xbc43f3400980ce 0x19e19b880e804b 0x1c0c3b18e1d004a)))))) (q (q (q (q (q (w 0x5dc40089871866 0x4330800900c6 0x2004c0010cbe 0xd5446440258cbe) (w 0x2042031c05501b6 0x1ffc40187a50c2e 0x10fc14740699012 0x20c172816502ea)) (q (w 0x6f404380d901ca 0x108c0f180d903e2 0x5c046852b0322 0x21c004830d073a) (w 0x26c04c800a802f 0x1c6004830d00db 0x7ac0a989d50485 0x57409e8e57032e))) (q (q (w 0xc3403880290a56 0x5e00b80870012 0x2a038c17f0015 0x30ba039c4591922) (w 0x261c33d8131001e 0x16c6c98c2e801f 0x2e404d81cd02fe 0x240d7802d0076)) (q (w 0xc442a403b802e 0x27c10382388063 0x1cc0e6829b0516 0x3b400484590386) (w 0xd400440738172 0x1cc01080ed002e 0x17bc39e803b0062 0xb400b880b035e)))) (q (q (q (w 0x840b982b68043 0x5c2948009005a 0x86000866101da 0x84400581931265) (w 0xc600483310416 0x5c01680f103a1 0x8401840358042 0xd40778c330e8a)) (q (w 0x26cc3c740318012 0x18c30b88288077 0x27d40428879011e 0x78c04c80c10f4a) (w 0x30bc00780a70072 0x22cc4c3870f0042 0xec01880ef0bde 0x5c01680350456))) (q (q (w 0x27044d540398012 0x207c05a80db0092 0x6c341805b010a 0x8ac018803b0072) (w 0x1c3c45982b1006a 0x44c385ef0a1e 0x4a018c02d002e 0xc407480139342)) (q (w 0x5c2948009005a 0x9400086610042 0x1c405c8c868003 0x2400080b3018e) (w 0x2cc06380711902 0x15b2000c0010012 0xedc2a3834308ee 0x2022004c1830642))))) (q (q (q (q (w 0x17bc39e80179a62 0x732010c51d035e 0x136440140258816 0xb640487ff1022) (w 0x2442018c65b07d1 0x20444028a7b08da 0x21c18e8cbc806b 0x1f7c30b87a08073)) (q (w 0xee3f287eb0fb6 0x2002024c60f0399 0x4744024035806a 0x20443c688030ffe) (w 0x254419540639012 0x200411a87df0fc2 0x29141ce852f0cb6 0x26c038c7bd0a5a))) (q (q (w 0x21c2968009039a 0x12dc02a40738002 0xd0403bc7c30fa2 0x35c04d80730f4a) (w 0x29144008009039a 0x1ce043852d0002 0x14b4000809b0049 0x35401e4025810e)) (q (w 0x118c3ec81e7198a 0x35c04f87a508b6 0x429081cd012e 0x21c039852d035e) (w 0x18143b64079804a 0x1c3c01280791002 0x21c03989870cf6 0x73406b8e56804b)))) (q (q (q (w 0x21c29680010012 0x2402d80d28013 0x2604380250036 0x21c296809b0091) (w 0x1f82012c0010012 0x2fc31c87a1001a 0x22006c801185e 0x13ec28840498cb2)) (q (w 0x1a3c348855512e2 0x265c3ec86d9017e 0x12433087bd1002 0x18f401c81cd01ae) (w 0x24043852d0002 0x19b400a4039804a 0x35c04f899708b6 0x198429081cd012e))) (q (q (w 0x24043852d0002 0xfc0248039004a 0x6a429281cc804b 0x198467a8c7701ae) (w 0x260008009004a 0x2f643f08a750cd5 0x2fc31c835b0262 0x30bc2bf867b1226)) (q (w 0x26743de8987001e 0x3e400839d0cb6 0x147400780870041 0x2ecc3d5809f1016) (w 0x9bc0e680890136 0x400480b9035e 0x1b643468022801f 0x1e9440087d90f7a))))))) (q (q (q (q (q (q (w 0x7340ae8bb30043 0x3c3308659083e 0x11dc677400f8002 0x10cc011c96b04e6) (w 0x196c007809b039a 0x9a012c0090002 0x6ac3de8c2f014e 0xe60c182730646)) (q (w 0x116c23181e71989 0x57404b809f0f4a 0x40078039039a 0x732012c03f004a) (w 0xb4000809b0046 0x3c04381af1016 0x3e01f80250012 0x183c13985d101fd))) (q (q (w 0x26c0e6803f0047 0x572012c001001e 0x8e000800f0046 0xd9422d843b091d) (w 0x41c172809f0222 0x3c33080ed0046 0x3e01f80250012 0x9bc011c15d1cad)) (q (w 0x14745ae40258002 0x200c3ff80d70cce 0x1cf400d8e571012 0x2e40d780250bde) (w 0x21c004800f00b6 0x19843008c768013 0x395c0ae81830012 0xee2004c001001e)))) (q (q (q (w 0x62c09b8c811802 0x79447b8228801f 0x32040bc8c01032e 0x3c01889050cc6) (w 0x42c0806d02ba 0x160403640258012 0xc6004802d8002 0x29c3a98c4f08c1)) (q (w 0x1ef40ec8c2f1156 0x45c60089870cf6 0x55c01cc0d90456 0x66401880290a3a) (w 0x1182024c009004a 0x118202dc097013e 0x16dc17d841d0672 0x82c08381eb0e2a))) (q (q (w 0xa46408c0100b6 0xc4004815d004a 0xbbc40040498092 0xe43de804900e7) (w 0xc4014851d0012 0x240008581004a 0xe62c0800a804b 0x26c04c840b0015)) (q (w 0x126012852d0002 0x1e606b80c10071 0x4012804900e1 0x164c25b877a80e3) (w 0x1f9c3f287eb0fbe 0x1c43d28077046a 0x203c522880100f2 0x9429680090002))))) (q (q (q (q (w 0x380c40140718092 0x261c38787ff100a 0x40400580c10f4a 0x168c0b280831012) (w 0x181440085210cb6 0x261c387867b0a5a 0x243de81a70002 0x1f601280710092)) (q (w 0x1a203fc16100d1 0x1814400852102ba 0x19ec024852d0002 0x9403889870e1e) (w 0x5743cf408580fa 0x1f4440086170a42 0x1f243e187bf0eda 0x261c387807d010a))) (q (q (w 0x94296804900e2 0x139400540258002 0x2024c0011766 0x198401a407180f2) (w 0x1c400780358592 0x203c03686590092 0x400480250b02 0x16c6008c80801f)) (q (w 0xa40ae84e5020e 0x200c4cb84fa8053 0x12404887108093 0x57401488010cc2) (w 0x9432c800f0062 0x400485810012 0xa6004820a801f 0xd40808467020d)))) (q (q (q (w 0x19640148a0902ba 0x942c0880f005a 0x3c29680010012 0x9632c8024805b) (w 0x304005852101a5 0xc4012806901ae 0x4007852d005a 0x962c08022801f)) (q (w 0x3e00780090002 0x20c2a088f70cc5 0x1d407e80d90be6 0xb60ac8c810096) (w 0x201423685a511c5 0x24cc50883bb1002 0xc63de880f008a 0x13404f864919a5))) (q (q (w 0x196c01880950016 0x76c004858100da 0x1ca018c001001e 0xd63de80451422) (w 0xd402681eb14b5 0xc433180290b5e 0x16040ae802d00da 0x400781db0012)) (q (w 0x364041807e805b 0x87c10d816500ea 0x1b401680090052 0xc6000800f03b6) (w 0x186430983390101 0xfb408a839b0ca2 0x7bc0f6865b0866 0x5940f2813701b2)))))) (q (q (q (q (q (w 0xa42d78c8102f2 0x1b40ae802d0062 0x1a4004800f0002 0x40ed815d00da) (w 0x242c0800f005a 0x2400080250002 0x149c6b3820a804b 0x35c010402d8002)) (q (w 0x1604233800b1766 0x401286590cc2 0x26403140218012 0x1ef4669809f0016) (w 0xd2c0b2807501fa 0x19842b580290352 0x40128659005a 0x3e0108009001e))) (q (q (w 0x3a010c5810001 0x69400480210046 0xda472d40098002 0xf40a4894103ce) (w 0x1b4a007c087035e 0x207441b8a87025a 0x1bcc3a28bcd10a6 0x8444c38c330292)) (q (w 0x148401f4021810e 0x21c296809b039a 0xbfc01040238002 0x14942a2854b0a9a) (w 0x14b432b81830c7a 0x3403b4021810e 0x2ecc007400d9002 0x5743d28997001a)))) (q (q (q (w 0x195c0118021039a 0x24000865f0172 0x36004865f1ce2 0x3e5d980d112b9) (w 0x19ec08280770f3d 0x1b40078801130e 0x4004865702ba 0x1e7c25b8256801f)) (q (w 0x1bda010c7d10f86 0x29c08b8c0100b6 0xdcc6f74023985e 0x22ac617802312e2) (w 0x197c4cb81bd0502 0x35401040238cae 0x8c01d89870e1e 0x195c007806d02ba))) (q (q (w 0x7cc004400f8012 0x40068581001e 0x3e03187bc801b 0x2fc5c389b50f39) (w 0x261c01b89410cf6 0x8636987bd16d2 0x241cb831d007d 0x87c0d640238002)) (q (w 0x116c40083250042 0x44404d8c130c52 0x195c0e68097013e 0x2e40d781db0cbe) (w 0x40bc8009072e 0xfa010c00d0046 0x5941cb80210646 0x86000800901d6))))) (q (q (q (q (w 0xeec2d284ef1009 0x2c49981a30f7a 0x12c0b181e502a2 0x2432f86570b02) (w 0x3a011c0210002 0x7ac0a8800b0132 0x82c00486570436 0x76c004865f0096)) (q (w 0x3401180210002 0x3e00080210b02 0x1c0c180511901 0x395c63b815d0002) (w 0x3e004865f001e 0x14c013807b0b5d 0x60c1908dcf133e 0x1cf400b880a8043))) (q (q (w 0x118c40640238bde 0x494640853d0c6a 0x63c0e6806d0346 0x40c000865f0cae) (w 0x51c04f83f30c22 0x197c00f842e804b 0x51c01280210cae 0x340008009001e)) (q (w 0x41c208803e8043 0x27c01280050042 0x34004800f028e 0x1974004865f1ce2) (w 0x1600081a50012 0xc52004c51d0045 0x9bc400865b0056 0x31c000800b02ee)))) (q (q (q (w 0x9bc03480050166 0x31c0eb81db0016 0x405480c30166 0x75c002400d800a) (w 0x52c142400f8002 0x6bc01140218fb2 0x195c0b2851b0a3a 0x400781db001a)) (q (w 0x24081402381d6 0x3432b81af0046 0xe4000800f03b6 0x1400080b3018e) (w 0xa1c26089868013 0x60c20f8601002a 0x2a006c661132e 0x30c063800d0166))) (q (q (w 0x196432e80a10152 0x44008009001e 0x1ffa000c00502ee 0x25b4000400580d6) (w 0xc3de40098f7a 0x12b44e64003800a 0xef4000400587f6 0xb4c400400d8f7a)) (q (w 0x29c0218646801f 0x201432b833109aa 0x15c0dd40158cbe 0x8c2ea88028047) (w 0x17c0b18801004b 0xcc41ce852f002a 0x5632f88050002 0x5c440080a70009)))))))) (q (q (q (q (q (q (w 0x273c401800b02d2 0x201400a852b05ce 0x204432f865d0002 0x11c00683310cae) (w 0x122c0218804800b 0xcc426a80a70c8e 0x197c0128804802b 0x5402f81631002)) (q (w 0xcc41ce80010a5e 0x291c6e88a00802b 0x287451e81fb03ee 0x540908807069a) (w 0x30cc3a280011016 0x202440888ab0e76 0x11c00680050cba 0x12a433140058cae))) (q (q (w 0x561b5809d00ca 0x1e341f1812b0769 0x1c3c12f8803004b 0x200400a89871226) (w 0x28f402c855f0236 0x11c29780050002 0x9424c4015801a 0x1c3c1ce88011006)) (q (w 0x3c02c8023130e 0x542968bad148a 0x11c00680010a5e 0x18dc486400f800a) (w 0x5624882e700ca 0x2a012c36f1b69 0x200a013c00102d2 0x9c055402980c2)))) (q (q (q (w 0x14ac012806f002a 0xcec6f182e6802b 0x10843598d01080e 0x5629580150236) (w 0x196c00b81fb1479 0x202c2618805129e 0x1d9c4078809100e 0x1bc455873b0a1e)) (q (w 0x1400780150002 0x350a00bc047001a 0x253c4b181670536 0x203c40488071016) (w 0x5c08d86b308c6 0x3c2878767002a 0x3e0028047001a 0x77c40184530d49))) (q (q (w 0x16e44078811100a 0x19644c389130ade 0x2fd440840158cc2 0x2dec231854d101e) (w 0x54296865907aa 0xa200bcc330ec6 0x2eb440788010046 0x261c38180150a5a)) (q (w 0x3c0028047002e 0xbd40054015801a 0x120a00bc16900ae 0x400b8d010cc2) (w 0x340028015001e 0x46c2414017808e 0x3c00a80170cc2 0x1ef4002800d008e))))) (q (q (q (q (w 0x360e0880e800b 0x3e00f8e570009 0x1ffc341810f09f5 0xf1440740159016) (w 0x18b400a88050cbe 0x19ec3ff880307f6 0x261c38787030de6 0x320c002800f0d06)) (q (w 0x39c40024015800a 0xf8c08584c8802f 0x5c40181430d06 0x1ef40078005002a) (w 0x1ffc05d8804800b 0x5619186f6801f 0x2f12007c00f1015 0x19dc02a40178196))) (q (q (w 0x7e40088051006 0xac0024023802e 0x261c489800e804b 0x3c01180f6801f) (w 0x9400280a90186 0xbc4cb8010801f 0x464c38913146a 0x5606380a90029)) (q (w 0x197432c80111009 0x7c002800f0152 0x3e00280a90186 0x12008c0cb0029) (w 0x14580801581ee 0x30c00f400f801e 0x9400780050152 0x203a00fc65b001f)))) (q (q (q (w 0x20440a58803014a 0x197c00740239c3a 0x3600687d8804b 0x311c400801f0045) (w 0x554054801515fa 0x9e0128005001e 0x249c4008011100d 0x1d3c3ec800d1bca)) (q (w 0xfe42ad400d8cc2 0x22943bd82d5075e 0x4e40518a1b0796 0x2044407878d1016) (w 0x1e943a787ff1006 0x198406480c30152 0x54012801f001a 0x140078001004e))) (q (q (w 0x5c0118800801b 0x2cc005808b0152 0x3400280c70152 0x4c2002c025003e) (w 0x14046800100d6 0xcf4033400d969a 0x243ec400f900e 0x1f62004ce710ffe)) (q (w 0x382001c0010006 0x11d44c38a410e06 0x197c70e880f000a 0x6c34187d90b4a) (w 0xe3de80090006 0x15ec28e81af0025 0x261aa85931cc2 0x1ef4001801b0019)))))) (q (q (q (q (q (w 0x1ef41658800801b 0x34002808d0002 0x2a426940038006 0x3632e86570036) (w 0x31400e838f0015 0x2a44d2865916e2 0x1204002801b0006 0x202a005c805101e)) (q (w 0x120400d87ff1302 0x2692008c805101e 0x196400d80138152 0x3440784810022) (w 0x2c1a006c8050006 0x1d02008c80508de 0xc01580110cba 0x46402800d1002))) (q (q (w 0x444078033001d 0x2014006880108de 0x197c006c7d90002 0x55462380f6802b) (w 0x5b42a7805d002f 0x4054817d100e 0x5f200dc80b000a 0x6c400800f0152)) (q (w 0x1ffc00180050002 0x54407800d0fb2 0x29a2007c00d0cc2 0x20446198745002e) (w 0x5e40480010cb6 0x20040a58475086d 0x1ffc0018005002e 0x203c70e800d0fb2)))) (q (q (q (w 0x34330800f002a 0xa4c14d800a801b 0x340748003019a 0x2dc2005c011000a) (w 0x30c14d82ad019e 0x71429389bb0526 0xc05980a90016 0x1204002800d01d2)) (q (w 0x2e4028011101e 0x5ec6fd877d1629 0x3dc07d8293000e 0x1e07480b3019a) (w 0x73c1568019009d 0x261c0a789130f1a 0x120400580071002 0xc4028011101e))) (q (q (w 0x1e002800d0ffe 0x4e40b3815500b9 0x201c2a789bb01f6 0x2cc40580a902fa) (w 0x143ff80010cc2 0x1a005c65f101e 0x104401400f8cb6 0x3c4088a690012)) (q (w 0x202407487ff1016 0x22ac39d8c330e8a 0x1c005865f000a 0x1984000800d0006) (w 0x5b41fa4003800e 0x1f644058807101e 0xe740468046800f 0xca004c0050006))))) (q (q (q (q (w 0x1f62005c80108ea 0xc1ce808d0066 0x197c4078475000a 0x3600486831ce2) (w 0x40068661000d 0xc1ce808d0d06 0x24738865f000a 0x32fc0098804800f)) (q (w 0x58c400865f0cae 0x170a004c003000e 0x10240a08a550456 0x141ce808d030a) (w 0xcc400400d8006 0x14bc32d8385001a 0xc1ce808d0fb2 0x36004880f000a))) (q (q (w 0x118c4d284851009 0x1f641ea81b3030a 0x1d8c002839d011a 0x309c363800b1866) (w 0x2470e880f001a 0xc1ce808d0fb2 0x2a420d4009800a 0x1f640028001100a)) (q (w 0x23432b865d0cbe 0x240038003073a 0x3da005c0050c3a 0x1b1c43d88011602) (w 0x2343ec880f184e 0x201c0008005073a 0xc004800b000e 0x1c0618c508013)))) (q (q (q (w 0xcc407400b8012 0x1a0c65f802b0cbe 0xe7404680090fb2 0x1e0018007000a) (w 0x84c2cf81fd0c7d 0xc2c66981a10bfa 0xeac22683f30126 0x8ac12c80df053e)) (q (w 0x197401082831016 0x1dbc4a586c70e06 0x30cc6138987101e 0x1c403816d02de) (w 0x40a5800b1022 0x23400487d90d06 0x28003073a 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h76 h77 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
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
  have good : Claims4 f s2538828 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4068 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1154 u55 55),Z2083,Z2968⟩,⟨(R Z401 u71 71),(R Z1364 u59 59),(R u12 Z2242 12),Z3382⟩,⟨(R u77 Z663 77),Z1751,Z2448,Z3721⟩,⟨Z961,(R u34 Z1916 34),Z2736,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,Z2117,(R (R Z3092 u59 59) u64 64)⟩,⟨(R u65 Z452 65),Z1403,(R u77 Z2311 77),Z3496⟩,⟨(R u77 Z706 77),Z1791,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩,⟨(R u82 Z1007 82),Z1962,(R Z2776 u50 50),Z3944⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4137,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1264,Z2172,(R (R Z3200 u61 61) u64 64)⟩,⟨Z532,(R u77 Z1479 77),Z2356,Z3575⟩,⟨Z781,(R u98 Z1836 98),Z2636,Z3816⟩,⟨Z1053,Z2015,(R (R Z2880 u55 55) u64 64),Z3970⟩⟩,⟨⟨⟨Z315,Z4167,Z315,Z315⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u12 Z588 12),Z1536,Z2378,Z3642⟩,⟨(R u82 Z907 82),Z1880,Z2680,Z3854⟩,⟨Z1100,Z2045,(R (R Z2933 u59 59) u61 61),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4074 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1177 u95 95) u119 119),Z2093,(R Z2990 u50 50)⟩,⟨Z406,Z1370,Z2254,Z3456⟩,⟨(R u77 Z667 77),Z1765,(R Z2458 u64 64),Z3735⟩,⟨(R Z966 u81 81),(R u98 Z1932 98),(R Z2749 u119 119),Z3901⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4119,(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1234 u96 96),(R u34 Z2128 34),(R u128 Z3109 128)⟩,⟨(R u12 Z513 12),Z1424,Z2330,Z3524⟩,⟨Z729,(R Z1796 u97 97),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨(R u82 Z1011 82),(R Z1982 u55 55),Z2783,Z3950⟩⟩,⟨⟨⟨Z275,Z4153,Z275,Z275⟩,Z1273,(R Z2191 u59 59),(R u128 Z3216 128)⟩,⟨Z555,Z1500,Z2361,Z3589⟩,⟨(R u12 Z788 12),(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3828⟩,⟨Z1064,Z2020,(R u128 Z2899 128),Z3976⟩⟩,⟨⟨Z319,(R u82 Z1322 82),(R u12 Z2227 12),Z3319⟩,⟨(R u77 Z647 77),(R u63 Z1569 63),(R u63 Z2385 63),Z3670⟩,⟨Z922,Z1887,(R Z2696 u114 114),Z3863⟩,⟨(R u82 Z1109 82),Z2055,Z2946,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4078 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,Z2102,Z2995⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2276,Z3463⟩,⟨Z671,(R Z1770 u33 33),(R u128 Z2477 128),Z3741⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z2753,Z3908⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4124,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1247,(R u98 Z2145 98),(R u128 Z3115 128)⟩,⟨(R u12 Z519 12),(R (R Z1445 u76 76) u96 96),Z2335,Z3540⟩,⟨(R Z748 u13 13),(R u34 Z1810 34),Z2598,Z3787⟩,⟨Z1025,(R (R Z2005 u111 111) u119 119),(R Z2800 u114 114),Z3956⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4157,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1282 u81 81),Z2198,(R Z3228 u125 125)⟩,⟨(R Z559 u76 76),Z1509,Z2365,Z3606⟩,⟨Z805,Z1855,Z2653,Z3832⟩,⟨(R Z1072 u81 81),Z2031,(R u128 Z2903 128),Z3980⟩⟩,⟨⟨Z353,(R u82 Z1332 82),Z2231,Z3325⟩,⟨(R u77 Z652 77),(R Z1574 u32 32),(R u63 Z2394 63),Z3684⟩,⟨(R Z940 u17 17),Z1898,Z2706,Z3874⟩,⟨(R u82 Z1120 82),Z2063,(R (R Z2959 u123 123) u125 125),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4108,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1203 u32 32),(R Z2112 u97 97),(R Z3015 u114 114)⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R (R Z2300 u13 13) u61 61),Z3488⟩,⟨(R u77 Z700 77),Z1780,(R u128 Z2481 128),Z3759⟩,⟨(R u82 Z997 82),(R u98 Z1950 98),Z2761,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4131,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1256 u17 17),(R u98 Z2154 98),Z3194⟩,⟨Z528,(R Z1469 u61 61),Z2341,Z3553⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1826 98),(R (R Z2620 u55 55) u59 59),Z3801⟩,⟨Z1043,(R (R (R Z2010 u71 71) u111 111) u119 119),Z2859,Z3964⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,(R u18 Z1290 18),(R Z2218 u111 111),(R u128 (R u127 Z3292 127) 128)⟩,⟨(R Z563 u76 76),Z1532,Z2374,Z3633⟩,⟨(R (R Z826 u76 76) u96 96),Z1868,Z2664,Z3842⟩,⟨(R u18 Z1083 18),Z2041,Z2912,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z396,Z1344,(R u12 Z2236 12),Z3335⟩,⟨(R u77 Z657 77),(R u98 Z1736 98),(R u63 Z2401 63),Z3706⟩,⟨Z950,(R Z1904 u97 97),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z1135,Z2070,(R Z2963 u125 125),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4069 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1155 u55 55),(R Z2088 u33 33),Z2977⟩,⟨(R Z402 u71 71),(R Z1366 u59 59),(R u12 Z2243 12),Z3384⟩,⟨(R u77 Z664 77),Z1754,Z2450,Z3722⟩,⟨Z962,(R u34 Z1917 34),Z2745,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4113,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,(R u34 Z2119 34),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u12 Z460 12),(R u12 Z1404 12),(R u77 Z2320 77),Z3500⟩,⟨(R u77 Z707 77),Z1792,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩,⟨(R u82 Z1008 82),Z1965,(R Z2778 u50 50),Z3945⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4138,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,Z1265,Z2174,(R (R Z3201 u61 61) u64 64)⟩,⟨Z550,(R u77 Z1481 77),Z2357,Z3577⟩,⟨(R u12 Z782 12),(R u98 Z1837 98),(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨Z1057,Z2016,(R (R Z2881 u55 55) u64 64),Z3971⟩⟩,⟨⟨Z316,(R u18 Z1306 18),Z2223,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R u12 Z590 12),(R Z1552 u96 96),Z2379,Z3644⟩,⟨(R u82 Z910 82),Z1881,Z2681,Z3858⟩,⟨(R u82 Z1103 82),Z2046,(R (R Z2934 u59 59) u61 61),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4075 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2094,(R Z2991 u50 50)⟩,⟨(R u1 Z408 1),Z1375,Z2255,Z3458⟩,⟨(R u77 Z668 77),Z1766,(R Z2459 u64 64),Z3737⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),(R (R Z2750 u119 119) u125 125),Z3902⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4120,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1235,(R u34 Z2131 34),(R u128 Z3110 128)⟩,⟨(R u12 Z516 12),Z1429,Z2331,Z3531⟩,⟨Z741,(R u34 Z1800 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u82 Z1012 82),(R Z1983 u55 55),Z2787,Z3951⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,Z1274,(R Z2193 u59 59),(R u128 Z3217 128)⟩,⟨Z556,Z1506,Z2362,Z3591⟩,⟨(R u12 Z790 12),Z1850,(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨Z1065,Z2021,(R u128 Z2900 128),Z3977⟩⟩,⟨⟨Z320,(R u82 Z1323 82),Z2228,Z3321⟩,⟨(R u77 Z648 77),(R u63 Z1571 63),(R u63 Z2388 63),Z3680⟩,⟨Z934,Z1892,(R Z2697 u114 114),Z3866⟩,⟨(R u82 Z1113 82),Z2057,Z2947,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4103,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1186,Z2103,Z2997⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2281,Z3464⟩,⟨(R Z693 u13 13),Z1777,(R u128 Z2478 128),Z3745⟩,⟨(R u18 Z974 18),(R u98 Z1943 98),Z2755,Z3909⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4127,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1248,(R u98 Z2148 98),(R u128 Z3116 128)⟩,⟨(R u12 Z522 12),(R (R Z1446 u76 76) u96 96),Z2337,Z3542⟩,⟨Z749,(R u34 Z1811 34),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z1032,(R (R Z2006 u71 71) u111 111),(R Z2801 u114 114),Z3957⟩⟩,⟨⟨⟨Z302,Z4158,Z302,Z302⟩,(R Z1285 u81 81),Z2200,(R u63 Z3246 63)⟩,⟨(R Z560 u76 76),Z1510,Z2368,Z3613⟩,⟨Z807,Z1860,Z2654,Z3835⟩,⟨(R Z1074 u81 81),Z2032,Z2904,Z4017⟩⟩,⟨⟨Z357,Z1337,(R u12 Z2232 12),Z3327⟩,⟨(R u77 Z653 77),(R u34 Z1719 34),(R u63 Z2396 63),Z3686⟩,⟨(R Z941 u17 17),(R Z1900 u97 97),Z2707,Z3875⟩,⟨(R u82 Z1121 82),Z2064,(R (R Z2960 u123 123) u125 125),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4109,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1211,(R Z2114 u97 97),(R Z3017 u114 114)⟩,⟨(R u65 Z447 65),Z1394,(R (R Z2302 u13 13) u61 61),Z3489⟩,⟨(R u77 Z701 77),Z1781,(R Z2483 u111 111),Z3760⟩,⟨(R u82 Z998 82),Z1955,Z2762,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1259 u17 17),(R u98 Z2157 98),Z3196⟩,⟨Z529,(R (R Z1470 u13 13) u61 61),Z2343,Z3559⟩,⟨Z777,(R u98 Z1827 98),Z2623,Z3803⟩,⟨(R Z1044 u17 17),Z2011,Z2871,Z3965⟩⟩,⟨⟨⟨Z309,Z4163,Z309,Z309⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3293 127) 128)⟩,⟨(R u12 Z569 12),Z1533,Z2375,Z3635⟩,⟨(R (R Z829 u76 76) u96 96),Z1872,Z2665,Z3847⟩,⟨(R u18 Z1087 18),Z2042,Z2920,Z4038⟩⟩,⟨⟨Z398,Z1352,(R u12 Z2239 12),Z3337⟩,⟨(R u77 Z658 77),(R u98 Z1739 98),(R u63 Z2402 63),Z3716⟩,⟨Z951,(R u34 Z1906 34),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z1141,Z2076,(R (R Z2964 u123 123) u125 125),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4070 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,(R Z2089 u33 33),Z2978⟩,⟨(R Z403 u71 71),(R Z1367 u59 59),Z2250,Z3385⟩,⟨(R u77 Z665 77),Z1763,Z2453,Z3724⟩,⟨Z963,(R u34 Z1918 34),(R (R Z2747 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4114,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R u34 Z2122 34),(R (R Z3094 u59 59) u64 64)⟩,⟨(R (R Z509 u66 66) u76 76),(R u12 Z1410 12),(R (R Z2323 u111 111) u125 125),Z3506⟩,⟨Z723,(R Z1794 u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩,⟨(R u82 Z1009 82),Z1971,Z2781,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4139,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,Z1268,Z2179,(R u128 Z3214 128)⟩,⟨Z551,(R u77 Z1490 77),Z2358,Z3578⟩,⟨(R u12 Z784 12),(R u98 Z1839 98),(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨Z1058,Z2018,(R (R Z2883 u55 55) u64 64),Z3972⟩⟩,⟨⟨Z317,(R u82 Z1316 82),Z2224,Z3317⟩,⟨(R u77 Z645 77),(R u63 Z1566 63),Z2380,Z3651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,Z2682,Z3860⟩,⟨(R u82 Z1107 82),Z2047,(R (R Z2935 u59 59) u61 61),Z4045⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4076 u32 32) u96 96),Z88,Z88⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2096,Z2992⟩,⟨(R u1 Z414 1),Z1381,Z2257,Z3460⟩,⟨(R u77 Z669 77),(R Z1768 u33 33),(R Z2460 u64 64),Z3738⟩,⟨(R Z969 u81 81),(R u98 Z1937 98),(R Z2751 u125 125),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,Z1236,(R u34 Z2134 34),Z3113⟩,⟨(R u12 Z517 12),(R (R Z1441 u76 76) u96 96),Z2332,Z3536⟩,⟨(R Z746 u13 13),(R u34 Z1801 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩,⟨Z1021,(R Z1984 u55 55),Z2788,Z3952⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,Z1277,(R Z2195 u59 59),(R u128 Z3219 128)⟩,⟨Z557,Z1507,Z2363,Z3595⟩,⟨Z792,Z1852,Z2647,Z3830⟩,⟨Z1069,Z2025,Z2901,Z3978⟩⟩,⟨⟨Z322,(R u82 Z1325 82),Z2229,Z3323⟩,⟨(R u77 Z650 77),(R u63 Z1572 63),(R u63 Z2390 63),Z3682⟩,⟨Z935,Z1893,(R Z2699 u114 114),Z3868⟩,⟨(R u82 Z1114 82),Z2061,Z2948,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1189,Z2106,Z2998⟩,⟨(R u77 (R u65 Z437 65) 77),(R Z1391 u123 123),(R Z2297 u61 61),Z3465⟩,⟨(R Z694 u13 13),Z1778,Z2479,Z3756⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z2756,Z3912⟩⟩,⟨⟨⟨Z194,Z4128,Z194,Z194⟩,Z1251,(R u98 Z2151 98),(R Z3121 u123 123)⟩,⟨Z524,Z1447,Z2338,Z3543⟩,⟨(R Z750 u13 13),(R u34 Z1813 34),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z1037,(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2804 u114 114),Z3959⟩⟩,⟨⟨⟨Z304,Z4160,Z304,Z304⟩,(R Z1286 u81 81),Z2211,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R Z561 u76 76),Z1519,Z2370,Z3620⟩,⟨Z812,Z1866,Z2655,Z3837⟩,⟨(R u18 Z1077 18),Z2039,(R u128 Z2905 128),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z363,Z1341,(R u12 Z2233 12),Z3328⟩,⟨(R u77 Z654 77),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2398 63),Z3690⟩,⟨Z948,(R Z1901 u97 97),Z2710,Z3878⟩,⟨Z1129,Z2065,(R (R Z2961 u123 123) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4110,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1212,(R Z2115 u97 97),Z3071⟩,⟨(R u77 (R u65 Z449 65) 77),Z1398,Z2307,Z3493⟩,⟨(R u77 Z704 77),Z1789,Z2488,Z3761⟩,⟨(R u82 Z999 82),Z1958,Z2767,Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4135,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1260 u17 17),(R u98 Z2160 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z530,(R (R Z1471 u13 13) u61 61),Z2345,Z3560⟩,⟨(R u12 Z778 12),(R u98 Z1828 98),Z2624,Z3806⟩,⟨Z1051,Z2013,Z2872,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨⟨Z310,Z4164,Z310,Z310⟩,(R u18 Z1297 18),(R Z2220 u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u12 Z575 12),Z1534,Z2376,Z3639⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),(R Z2670 u50 50),Z3848⟩,⟨(R u18 Z1089 18),Z2043,Z2922,Z4039⟩⟩,⟨⟨Z399,Z1355,Z2240,Z3339⟩,⟨(R u77 Z659 77),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2435,Z3718⟩,⟨Z952,(R u34 Z1910 34),(R Z2725 u61 61),Z3883⟩,⟨(R Z1151 u55 55),Z2077,Z2965,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4073 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1176 u71 71) u95 95),Z2091,(R Z2989 u50 50)⟩,⟨(R Z404 u71 71),Z1369,Z2252,Z3439⟩,⟨(R u77 Z666 77),Z1764,(R Z2456 u64 64),Z3733⟩,⟨(R Z964 u81 81),(R u34 Z1922 34),(R (R Z2748 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4115,(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1230 u96 96),(R u34 Z2125 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z512,(R u12 Z1414 12),Z2329,Z3517⟩,⟨Z724,(R Z1795 u97 97),Z2525,Z3771⟩,⟨(R u82 Z1010 82),(R Z1979 u55 55),Z2782,Z3949⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4140,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1271,Z2185,(R u128 Z3215 128)⟩,⟨Z554,(R (R Z1495 u95 95) u125 125),Z2359,Z3579⟩,⟨Z786,(R u98 Z1840 98),(R Z2643 u119 119),Z3827⟩,⟨Z1063,Z2019,(R (R Z2884 u55 55) u64 64),Z3975⟩⟩,⟨⟨Z318,(R u82 Z1319 82),Z2226,Z3318⟩,⟨(R u77 Z646 77),(R u63 Z1568 63),Z2381,Z3661⟩,⟨Z917,Z1886,Z2683,Z3861⟩,⟨(R u82 Z1108 82),Z2052,(R (R Z2938 u59 59) u61 61),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4077 u32 32) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2100,Z2994⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),(R Z2275 u76 76),Z3462⟩,⟨(R u77 Z670 77),(R Z1769 u33 33),(R u128 Z2473 128),Z3739⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R (R Z2752 u119 119) u125 125),Z3906⟩⟩,⟨⟨⟨Z174,Z4123,Z174,Z174⟩,Z1242,(R u34 Z2137 34),(R u128 Z3114 128)⟩,⟨(R u12 Z518 12),(R (R Z1443 u76 76) u96 96),Z2333,Z3539⟩,⟨(R Z747 u13 13),(R u34 Z1802 34),Z2594,Z3786⟩,⟨Z1023,Z1985,Z2789,Z3955⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,Z1280,(R Z2196 u59 59),Z3222⟩,⟨Z558,Z1508,Z2364,Z3596⟩,⟨(R u12 Z795 12),Z1854,Z2652,Z3831⟩,⟨(R Z1070 u81 81),Z2028,(R u128 Z2902 128),Z3979⟩⟩,⟨⟨Z323,(R u82 Z1329 82),(R u12 Z2230 12),Z3324⟩,⟨(R u77 Z651 77),(R u63 Z1573 63),(R u63 Z2392 63),Z3683⟩,⟨Z937,Z1894,Z2700,Z3873⟩,⟨(R u82 Z1115 82),Z2062,Z2958,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1192,Z2109,Z3001⟩,⟨(R u77 (R u65 Z443 65) 77),(R (R Z1392 u95 95) u123 123),(R (R Z2299 u13 13) u61 61),Z3467⟩,⟨(R Z695 u13 13),Z1779,(R u128 Z2480 128),Z3758⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z2757,Z3913⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4129,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1254,(R u98 Z2152 98),Z3177⟩,⟨Z525,Z1452,Z2339,Z3546⟩,⟨(R u77 Z751 77),(R u34 Z1815 34),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z1038,(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2805 u114 114),Z3960⟩⟩,⟨⟨⟨Z307,Z4161,Z307,Z307⟩,Z1288,(R (R Z2217 u111 111) u123 123),(R u128 (R u127 Z3291 127) 128)⟩,⟨(R Z562 u76 76),Z1520,Z2371,Z3632⟩,⟨Z818,Z1867,Z2656,Z3840⟩,⟨(R u18 Z1081 18),Z2040,(R Z2908 u119 119),Z4034⟩⟩,⟨⟨Z395,Z1343,Z2235,Z3333⟩,⟨(R u77 Z656 77),(R u98 Z1735 98),(R u63 Z2399 63),Z3697⟩,⟨Z949,(R Z1903 u97 97),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z1132,Z2067,(R Z2962 u123 123),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4111,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R Z2116 u97 97),Z3086⟩,⟨(R u77 (R u65 Z450 65) 77),(R u12 Z1402 12),(R u77 Z2309 77),Z3495⟩,⟨(R u77 Z705 77),Z1790,Z2499,Z3762⟩,⟨(R u82 Z1000 82),Z1959,Z2768,Z3940⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4136,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1262,Z2170,(R (R Z3199 u61 61) u64 64)⟩,⟨Z531,(R (R Z1473 u13 13) u61 61),Z2354,Z3572⟩,⟨Z779,(R u98 Z1829 98),Z2630,Z3813⟩,⟨Z1052,Z2014,Z2878,Z3969⟩⟩,⟨⟨⟨Z314,Z4165,Z314,Z314⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u12 Z584 12),Z1535,Z2377,Z3641⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),Z2679,Z3849⟩,⟨(R u18 Z1094 18),Z2044,Z2932,Z4040⟩⟩,⟨⟨(R Z400 u71 71),(R Z1363 u59 59),(R u12 Z2241 12),Z3341⟩,⟨(R u77 Z660 77),Z1746,Z2446,Z3719⟩,⟨Z960,(R u34 Z1911 34),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨(R Z1153 u55 55),Z2080,Z2966,(R (R Z4067 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
