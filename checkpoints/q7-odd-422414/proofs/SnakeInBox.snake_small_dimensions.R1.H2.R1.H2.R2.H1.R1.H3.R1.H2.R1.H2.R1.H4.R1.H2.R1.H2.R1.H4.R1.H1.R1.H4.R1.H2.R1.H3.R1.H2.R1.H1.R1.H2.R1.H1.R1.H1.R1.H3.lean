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
private def s2536708 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119861129461846) (lf 155655) (lf 155655)) (lf 11142112670088899674150) (lf 7852499029) (lf 16712114361)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 120410617757850) (lf 3211559)) (node (lf 981871590655615114) (lf 56630151012359) (lf 1013430876934635680) (lf 3260771)) (node (lf 100616656707719) (lf 14832738445) (lf 13429734148749316948012) (lf 117658213859356))) (node (node (node (lf 1140924423) (lf 138553498501216) (lf 1140924423) (lf 1140924423)) (lf 97318524493969) (lf 12617996333166656798742) (lf 16980484317)) (node (lf 30238650327059) (lf 1531963) (lf 68725718556701) (lf 3408183)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 1612345298024710182) (lf 3408241)) (node (lf 7046897705) (lf 53331750412361) (lf 1657386792527921232) (lf 126454441230366))) (node (node (lf 9887797121271134789642) (lf 133603213615283) (lf 6510288983) (lf 3195139)) (node (lf 5973155863) (lf 103366643761306) (lf 9298167940976811344076) (lf 3342663)) (node (lf 53328528793629) (lf 58829174317131) (lf 13282160193960348811304) (lf 3408249)) (node (lf 10994520702001000833034) (lf 132505178595473) (lf 134706483716307) (lf 126456051843126))) (node (node (lf 13892968593) (lf 16443187381) (lf 1794139) (lf 3490065)) (node (lf 50031738740763) (lf 4228341791) (lf 1843297) (lf 3539287)) (node (lf 1482921) (lf 981897982156300426) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 4094009387) (lf 63228026183699) (lf 13724936101522781667380) (lf 1835104)))) (node (node (node (node (lf 1130630) (lf 136353804124246) (lf 1130630) (lf 1130630)) (lf 11879702699) (lf 14295916693) (lf 16711884985)) (node (lf 3422773267) (lf 100617260679318) (lf 68725987057755) (lf 3244331)) (node (lf 1286173) (lf 118211393167559) (lf 194621209362531) (lf 3424615)) (node (lf 127005875364007) (lf 44535523139655) (lf 132507057873069) (lf 128653330300956))) (node (node (node (lf 1138699) (lf 136354877866086) (lf 1138699) (lf 1138699)) (lf 1080961228892078224) (lf 118211661586583) (lf 1139544861982818492)) (node (lf 47832447049751) (lf 32439015923739) (lf 139103322218715) (lf 3359035)) (node (lf 34636696870935) (lf 7047094345) (lf 127558852821158) (lf 3506545)) (node (lf 15637749927) (lf 62127843434513) (lf 16175177961) (lf 136350046027806))) (node (node (lf 95118293082253) (lf 133053390684339) (lf 6510288981) (lf 3293443)) (node (lf 17044376608787) (lf 68723570860085) (lf 9298154428528259072156) (lf 3440975)) (node (lf 2214830097) (lf 58829174300683) (lf 132506789404841) (lf 3219847)) (node (lf 129204361732267) (lf 132506252353681) (lf 134156727894226) (lf 138550679928886))) (node (node (lf 11745353863) (lf 1499191) (lf 50033349713947) (lf 3359007)) (node (lf 85232590957988797898440714) (lf 630857) (lf 12986944728738600517712) (lf 3473755)) (node (lf 30239724216359) (lf 5436448843) (lf 129758144512170) (lf 1179664)) (node (lf 7315365933) (lf 120410953392339) (lf 139104664576213) (lf 1982578)))) (node (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 26941189365777) (lf 14832803989) (lf 68727329366109)) (node (lf 1237015) (lf 3825655849) (lf 68725718605901) (lf 3440943)) (node (lf 121506840682651) (lf 127008023109831) (lf 16242229475) (lf 3342697)) (node (lf 1035923583082487942) (lf 1504253957890457670) (lf 132507057627309) (lf 95668115193886))) (node (node (node (lf 1155211) (lf 138554169589866) (lf 1155211) (lf 1155211)) (lf 63225878454323) (lf 972895731106496662) (lf 2072817)) (node (lf 118209782210711) (lf 11584834533905444192282) (lf 139103053766861) (lf 3547567)) (node (lf 10551960982613844549654) (lf 14564270279) (lf 1908841) (lf 3424627)) (node (lf 1400875) (lf 62128917192721) (lf 1085497268139327664) (lf 1425454))) (node (node (lf 10671497355) (lf 4094107701) (lf 8120967257) (lf 3449251)) (node (lf 32437539397651) (lf 139100906021045) (lf 6510338127) (lf 3244369)) (node (lf 88521357631633) (lf 129206509478091) (lf 136904835670185) (lf 3441021)) (node (lf 129205167055019) (lf 8855446076609772716176) (lf 2007157) (lf 126456320278586))) (node (node (lf 783713206245867654) (lf 11437260579666835947558) (lf 12765570287405265141786) (lf 3490079)) (node (lf 102814874558603) (lf 1745101) (lf 15101305049) (lf 3318163)) (node (lf 56628540203047) (lf 7315628109) (lf 1941613) (lf 126453501706256)) (node (lf 15906218155) (lf 119861130461395) (lf 1135043461982617780) (lf 119860592590926)))) (node (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 62125695688721) (lf 48934106488855) (lf 1711436585662906428)) (node (lf 3691241495) (lf 8120639529) (lf 53332555767837) (lf 3162419)) (node (lf 6936696433977169445004) (lf 963883583378350214) (lf 57731273252903) (lf 3244397)) (node (lf 3288670247) (lf 1712209) (lf 1135037413930401964) (lf 113260301500446))) (node (node (lf 1663115) (lf 11289920813158069854226) (lf 53332287348821) (lf 1974497)) (node (lf 117659959279767) (lf 102816351084699) (lf 123709890863261) (lf 3293509)) (node (lf 87971601793174) (lf 15638143177) (lf 66527500755017) (lf 3277173)) (node (lf 32438747488267) (lf 123709085573321) (lf 1666395641519816786) (lf 113261912113206))) (node (node (lf 11745239175) (lf 12685058227) (lf 123709622509769) (lf 3383707)) (node (lf 32437673615379) (lf 1135011022429913260) (lf 6376087583) (lf 3408215)) (node (lf 123156108132496) (lf 129207314800843) (lf 59930564976683) (lf 3441023)) (node (lf 1053937981860438154) (lf 63228026200147) (lf 68727329415221) (lf 138550948364346))) (node (node (lf 1187857) (lf 101717107957927) (lf 990912328639266970) (lf 3227941)) (node (lf 120407194820747) (lf 56630151028807) (lf 15101304993) (lf 3490145)) (node (lf 10847144912192706764806) (lf 15906480331) (lf 68726792478797) (lf 138548129792016)) (node (lf 15906349229) (lf 6241820755) (lf 1693419988130267192) (lf 131955220676686))))) (node (node (node (node (node (lf 155659) (lf 123159664394326) (lf 155659) (lf 155659)) (lf 1360121175547961386) (lf 14564368595) (lf 136905641107641)) (node (lf 1812127763) (lf 101167352135830) (lf 1810525) (lf 3309863)) (node (lf 981886983952629915) (lf 12027664488512367419398) (lf 1859683) (lf 3309923)) (node (lf 127005875314855) (lf 15906480269) (lf 13429788191944845393964) (lf 119857237147676))) (node (node (node (lf 4899086345) (lf 128658296356966) (lf 4899086345) (lf 4899086345)) (lf 132503030849705) (lf 12617996332616565440534) (lf 16980484285)) (node (lf 47830836371475) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 128108608643271) (lf 3441009)) (node (lf 11879653543) (lf 44535523123217) (lf 1657386792527921200) (lf 128653464518686))) (node (node (lf 86321394720907) (lf 133603213631667) (lf 66526426882121) (lf 3227907)) (node (lf 5973155873) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3244363)) (node (lf 2214846481) (lf 58829979623499) (lf 13282196222757367775272) (lf 3424633)) (node (lf 10994736881380184383498) (lf 123709085556881) (lf 134706483716275) (lf 128655075131446))) (node (node (lf 11745353867) (lf 12685058197) (lf 51133398278219) (lf 3522833)) (node (lf 50031738707987) (lf 4228309039) (lf 53332555800657) (lf 3359067)) (node (lf 1482925) (lf 1053955576194228362) (lf 130307900137643) (lf 86871082516496)) (node (lf 7315234859) (lf 12470404365078758055954) (lf 13724936103172250435636) (lf 1884262)))) (node (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 14832836821) (lf 136904835801273)) (node (lf 5570256915) (lf 1515577) (lf 53332555816989) (lf 3309867)) (node (lf 33537319477275) (lf 127007486189767) (lf 194621209395299) (lf 3457383)) (node (lf 127005338427527) (lf 12322848423588720623686) (lf 139104127639757) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 138553901154406) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 118761685926086) (lf 778303)) (node (lf 47832446984199) (lf 11584834534455804051498) (lf 123709890977949) (lf 3391803)) (node (lf 10551960966121102983190) (lf 7047159881) (lf 1044962122311188646) (lf 3539313)) (node (lf 12416589993) (lf 62128917192781) (lf 132507057856689) (lf 138549069316126))) (node (node (lf 112710479126669) (lf 3825639475) (lf 8120901717) (lf 3326211)) (node (lf 17044376608779) (lf 68723570860077) (lf 9298167940976408625308) (lf 3457359)) (node (lf 6509830173) (lf 58829979607051) (lf 136904835915977) (lf 3375485)) (node (lf 102815948431499) (lf 8855378520966094717072) (lf 134156727894194) (lf 1523770))) (node (node (lf 13892837511) (lf 31339772796967) (lf 12765570287955625001034) (lf 3408159)) (node (lf 87421711769739) (lf 178126521466952) (lf 12986944728738600517664) (lf 3490139)) (node (lf 56628003282983) (lf 6241755211) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 11879686315) (lf 133605092925651) (lf 139104664576181) (lf 2031736)))) (node (node (node (node (lf 1122439) (lf 131956025983066) (lf 1122439) (lf 1122439)) (lf 62125695688749) (lf 1761367) (lf 68727329235005)) (node (lf 2080563219) (lf 66524279136297) (lf 51133398229021) (lf 3457327)) (node (lf 121506572230805) (lf 118211393151111) (lf 16242262243) (lf 3359083)) (node (lf 1035927981128999046) (lf 14027448523) (lf 1135039063399416012) (lf 100066161770526))) (node (node (node (lf 10403029131) (lf 136355548954736) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 118761685827734) (lf 2072801)) (node (lf 118209782145159) (lf 103916399648939) (lf 121510733389981) (lf 3178821)) (node (lf 10551960982613777399830) (lf 15638012103) (lf 66528037642343) (lf 3473779)) (node (lf 32438747504683) (lf 101553310987325458780586000) (lf 1990771) (lf 123156980039726))) (node (node (lf 11745239179) (lf 7852204085) (lf 8120901705) (lf 3482023)) (node (lf 50029725442067) (lf 103916399599773) (lf 6510338079) (lf 3162451)) (node (lf 123705863954589) (lf 113813212455051) (lf 1117020816129196200) (lf 3359103)) (node (lf 129204361715851) (lf 1728595) (lf 68727597867123) (lf 128655343566906))) (node (node (lf 927828394321723526) (lf 11437260579666835947542) (lf 121510733439179) (lf 3522847)) (node (lf 120407060603019) (lf 14228750536) (lf 123709890961569) (lf 3375457)) (node (lf 56628003266567) (lf 7315496973) (lf 68727060930667) (lf 128652524994576)) (node (lf 12685025453) (lf 133055269994707) (lf 2039929) (lf 123159127523406)))) (node (node (node (node (lf 11208417415) (lf 128657893703776) (lf 11208417415) (lf 11208417415)) (lf 62125695672337) (lf 47834326425623) (lf 1711436585126035516)) (node (lf 5838725143) (lf 136901614297269) (lf 68725987057741) (lf 3277107)) (node (lf 8117288054694580748428) (lf 1035941177416278150) (lf 1612345848116297798) (lf 3309933)) (node (lf 3825541159) (lf 53331750412365) (lf 1135039063399170220) (lf 117658348077086))) (node (node (lf 11476885643) (lf 11289920815357093109778) (lf 66526426882133) (lf 138555110064352)) (node (lf 3825475607) (lf 846779546229620890) (lf 139103322218653) (lf 3342661)) (node (lf 1318945) (lf 8560262142083443769480) (lf 66527500754985) (lf 3309941)) (node (lf 58827831894059) (lf 132505178595529) (lf 1666395641519816754) (lf 117659958689846))) (node (node (lf 13892722823) (lf 16443154611) (lf 136904298930391) (lf 3326221)) (node (lf 50029859659795) (lf 1135011022027194524) (lf 6376054863) (lf 3424599)) (node (lf 123156108116112) (lf 120410416439435) (lf 1630362445917470794) (lf 3473791)) (node (lf 1053944578930204810) (lf 63228026216531) (lf 68727597867093) (lf 1687630))) (node (node (lf 10035389081661512712200) (lf 101717107957911) (lf 120960977617050) (lf 3260709)) (node (lf 120409073901723) (lf 56630687899719) (lf 15101272273) (lf 3514795)) (node (lf 100617059377319) (lf 14832771277) (lf 68726792478765) (lf 86871887822876)) (node (lf 15906218125) (lf 7852433491) (lf 1693419988130136120) (lf 133054732320846))))) (node (node (node (node (node (lf 141838208024582) (lf 126458199326806) (lf 141838208024582) (lf 141838208024582)) (lf 1360121175547961382) (lf 14832804051) (lf 16712016089)) (node (lf 3422740499) (lf 828762948696850582) (lf 53332555817045) (lf 3326247)) (node (lf 981886983818403978) (lf 12027736546106405347334) (lf 63229100089443) (lf 3342691)) (node (lf 127004935774343) (lf 8707854109071898132620) (lf 139104396091627) (lf 123155772080156))) (node (node (node (lf 110510650499207) (lf 131956831289446) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 119311441748119) (lf 16980353213)) (node (lf 30238650327047) (lf 33539064487963) (lf 123709890978005) (lf 3506487)) (node (lf 1302559) (lf 4899528713) (lf 127008828350631) (lf 3457393)) (node (lf 12416524455) (lf 62128917192783) (lf 1657386792527724592) (lf 131951999451166))) (node (node (lf 112710479093899) (lf 102266796671155) (lf 8120901719) (lf 3260675)) (node (lf 5973155849) (lf 102816283967642) (lf 9298167940976811344028) (lf 3359055)) (node (lf 6509830175) (lf 58829979639883) (lf 136905372803303) (lf 3449251)) (node (lf 102816082665643) (lf 132506252353737) (lf 134706483585203) (lf 131953610063926))) (node (node (lf 13892837515) (lf 16443220149) (lf 51133398278171) (lf 3244315)) (node (lf 50031738707979) (lf 4228309023) (lf 53332555735073) (lf 3391835)) (node (lf 12081004712) (lf 1053962173263995018) (lf 129207851638955) (lf 100065222246416)) (node (lf 4094042157) (lf 12470512451469814947858) (lf 136905641320661) (lf 1917034)))) (node (node (node (node (lf 2617434119) (lf 123159932829786) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 16443449557) (lf 1121530463204868280)) (node (lf 5570453523) (lf 3825655861) (lf 68725718605909) (lf 3359023)) (node (lf 51129237069837) (lf 127008023060679) (lf 133606435250403) (lf 3178857)) (node (lf 127005875298439) (lf 1504253957957607498) (lf 139104127639725) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 131957099724906) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 972895731106496662) (lf 25636356158)) (node (lf 100615985488007) (lf 11584834534455804051482) (lf 139103053766869) (lf 3522875)) (node (lf 86441664369572614550798358) (lf 5973286921) (lf 127558852591782) (lf 3359091)) (node (lf 15637815465) (lf 53331750395921) (lf 16175177905) (lf 100067235512366))) (node (node (lf 774704907479523466) (lf 4094074931) (lf 66526963769417) (lf 3350935)) (node (lf 32437673631771) (lf 68723570860061) (lf 6510338139) (lf 3490127)) (node (lf 53328528777233) (lf 12175328519691929477130) (lf 136904835915945) (lf 3391869)) (node (lf 129205167038635) (lf 8855446076609906966672) (lf 134156727763122) (lf 113262180548666))) (node (node (lf 13892968583) (lf 31339772796951) (lf 12765570287955625000986) (lf 3440927)) (node (lf 102815008792731) (lf 1679561) (lf 12986944728738600452128) (lf 3539291)) (node (lf 56628540153895) (lf 6241787981) (lf 129758144315562) (lf 119856431841296)) (node (lf 12684992683) (lf 133605361361107) (lf 1117027414004367540) (lf 2064508)))) (node (node (node (node (lf 1237127) (lf 136354072559706) (lf 1237127) (lf 1237127)) (lf 26941189333009) (lf 48934106587207) (lf 1711436585663037532)) (node (lf 5838659603) (lf 8120639543) (lf 68725718605853) (lf 3506479)) (node (lf 121508719730843) (lf 127007486173319) (lf 1892455) (lf 3391851)) (node (lf 1035927981531652230) (lf 13893198023) (lf 1135039063399415980) (lf 102265185058846))) (node (node (node (lf 1269899) (lf 138554572243056) (lf 1269899) (lf 1269899)) (lf 63225610002451) (lf 118211594469526) (lf 2040049)) (node (lf 100066162565254) (lf 103916399648923) (lf 139103053766813) (lf 3195205)) (node (lf 10805829787) (lf 14564335817) (lf 62129454243913) (lf 3506547)) (node (lf 58827026571307) (lf 123709085573325) (lf 64329148424243) (lf 102266795671606))) (node (node (lf 13892722827) (lf 7852236853) (lf 123709622509781) (lf 3514795)) (node (lf 50029725442059) (lf 139100906021037) (lf 6376087639) (lf 3342675)) (node (lf 123705863954577) (lf 129207314784459) (lf 1117024664621220008) (lf 3383707)) (node (lf 129205167022219) (lf 50033618231379) (lf 66528306159701) (lf 131953878499386))) (node (node (lf 927837190414745734) (lf 11437260579666835849238) (lf 120410684874907) (lf 3178789)) (node (lf 120409073885339) (lf 1630279) (lf 15101305041) (lf 3408225)) (node (lf 56628540137479) (lf 14027432139) (lf 62129722712141) (lf 131951059927056)) (node (lf 15906250925) (lf 133055538430163) (lf 66528306077753) (lf 126457662455886)))) (node (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 97318524526737) (lf 12617996333166656897094) (lf 16980549869)) (node (lf 5838659591) (lf 136901614297257) (lf 53332555702301) (lf 3309875)) (node (lf 8117414157133615939732) (lf 1646665) (lf 1612345848116297766) (lf 3285391)) (node (lf 7046766631) (lf 62127843434573) (lf 1974385) (lf 119857371365406))) (node (node (lf 13624369291) (lf 102816619602099) (lf 53332287348809) (lf 3162371)) (node (lf 3825393673) (lf 103366643826858) (lf 139103053717661) (lf 3162439)) (node (lf 2214846493) (lf 1663051) (lf 66528037642313) (lf 3252619)) (node (lf 58827026554891) (lf 132506252353743) (lf 1666395641519685682) (lf 119858981978166))) (node (node (lf 11745353873) (lf 12685090997) (lf 136903762043081) (lf 3375377)) (node (lf 32437673615371) (lf 4228341815) (lf 6376054815) (lf 3473751)) (node (lf 160532187676712) (lf 129206509461643) (lf 1630362445917470762) (lf 3506559)) (node (lf 1417261) (lf 50033618214931) (lf 68727597867061) (lf 1753174))) (node (node (lf 10035389090458612408332) (lf 100617327796375) (lf 120960977551514) (lf 3309861)) (node (lf 120409073868939) (lf 56630687948871) (lf 123709622460577) (lf 3539297)) (node (lf 96218610196615) (lf 15906513101) (lf 68727060930637) (lf 1277980)) (node (lf 1433647) (lf 6241853525) (lf 1693419987324829752) (lf 136353267253326))))) (node (node (node (node (node (lf 1138823) (lf 128657222615126) (lf 1138823) (lf 1138823)) (lf 1360121175480811558) (lf 16443416787) (lf 16712016057)) (node (lf 5570224147) (lf 101167352037526) (lf 53332555817037) (lf 3162411)) (node (lf 981886983952621706) (lf 12027736550504451858438) (lf 194620672491619) (lf 3359079)) (node (lf 100617059360903) (lf 1695823) (lf 132507057873101) (lf 126454307012636))) (node (node (node (lf 109962438189190) (lf 133056342933606) (lf 109962438189190) (lf 109962438189190)) (lf 1080961229026328744) (lf 119311441649815) (lf 139104664395965)) (node (lf 47830836371463) (lf 33539064422427) (lf 123709890977997) (lf 3522871)) (node (lf 18144022454295) (lf 5973352521) (lf 127558852821190) (lf 3482023)) (node (lf 11342766217) (lf 53331750412305) (lf 1657386792259289136) (lf 133051511095326))) (node (node (lf 112711552835723) (lf 133053122248883) (lf 66526963769429) (lf 3285391)) (node (lf 1269787) (lf 1548349) (lf 9298167940976811278492) (lf 3408207)) (node (lf 53328528793617) (lf 50033081278475) (lf 132506789404873) (lf 3187075)) (node (lf 96218878664843) (lf 123709085524113) (lf 133605898215603) (lf 136351656640566))) (node (node (lf 13892968587) (lf 9002857885867424759956) (lf 51133398212635) (lf 3326235)) (node (lf 85231410240267290920763402) (lf 4228243487) (lf 53332287299617) (lf 3440987)) (node (lf 1368103) (lf 1053962173398212746) (lf 129758144512202) (lf 102264245534736)) (node (lf 7315267629) (lf 12470512453668838203410) (lf 136905641320629) (lf 1966192)))) (node (node (node (node (lf 4764917767) (lf 126458467762266) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 16443482325) (lf 2072701)) (node (lf 14228553877) (lf 66524279136309) (lf 51133398294557) (lf 3408175)) (node (lf 51131384569883) (lf 118210990497927) (lf 15705358563) (lf 3309929)) (node (lf 819750800968704134) (lf 1504253957957607494) (lf 130307900154029) (lf 138548935098396))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 118761685926038) (lf 2072825)) (node (lf 118208171532423) (lf 11584834534455803985946) (lf 121510733455517) (lf 3350935)) (node (lf 10551960982613844549658) (lf 14027399367) (lf 127008761233574) (lf 3391859)) (node (lf 15637881001) (lf 62128917192777) (lf 16175145169) (lf 102266258800686))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 6510288969) (lf 3416479)) (node (lf 50029859676187) (lf 103916399665309) (lf 6510338135) (lf 3539279)) (node (lf 6509830161) (lf 120410416455883) (lf 132506789159081) (lf 3416479)) (node (lf 102816082649227) (lf 8855446076609906933904) (lf 133605831098546) (lf 123157785346106))) (node (node (lf 13892968607) (lf 30239992635415) (lf 12765570287955624935450) (lf 3473695)) (node (lf 120407194837147) (lf 1745097) (lf 12986944728738332016672) (lf 3244381)) (node (lf 30239724199943) (lf 7315529805) (lf 129207784521898) (lf 123154966773776)) (node (lf 11611234445) (lf 133605361377491) (lf 1135041812513849524) (lf 117661569302606)))) (node (node (node (node (lf 1368199) (lf 138553095848026) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 48934106587159) (lf 1711436585663037500)) (node (lf 2080563207) (lf 8120639541) (lf 68725987057749) (lf 3522863)) (node (lf 121508719763613) (lf 127008023044231) (lf 57731273482279) (lf 3457387)) (node (lf 1384489) (lf 114363102478534) (lf 1080994218401956012) (lf 1294366))) (node (node (node (lf 1400971) (lf 138555109113976) (lf 1400971) (lf 1400971)) (lf 11289668611578937106450) (lf 1777753) (lf 2040033)) (node (lf 117658348609670) (lf 103916399583387) (lf 123709890928797) (lf 3227973)) (node (lf 10805829783) (lf 15638077641) (lf 62129454243881) (lf 3178869)) (node (lf 58827831877675) (lf 132505178595533) (lf 63228563054643) (lf 1490998))) (node (node (lf 10671497351) (lf 12416622771) (lf 136903762043093) (lf 3547567)) (node (lf 50031738724379) (lf 139100906021021) (lf 6376087631) (lf 3359063)) (node (lf 123705863938193) (lf 120410282221707) (lf 1925227) (lf 3408255)) (node (lf 837765199746654346) (lf 63227757764691) (lf 68727329415253) (lf 136351925076026))) (node (node (lf 927837191354269830) (lf 11437260579116744491030) (lf 120960977617098) (lf 3195173)) (node (lf 102815008776331) (lf 47834058006599) (lf 123709890896033) (lf 3440993)) (node (lf 10847144907794660253702) (lf 14832738507) (lf 62129722712109) (lf 136349106503696)) (node (lf 12684992653) (lf 5973385299) (lf 1693419988130267224) (lf 128656685744206)))) (node (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 132503030849709) (lf 12617996333166656897046) (lf 16980549853)) (node (lf 5838921751) (lf 136351858458792) (lf 68725987057693) (lf 3359031)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 1612345848116068390) (lf 3375473)) (node (lf 7046832169) (lf 44535523155985) (lf 62129722695729) (lf 123155906297886))) (node (node (lf 13624500363) (lf 133602945179827) (lf 66526963769431) (lf 3187075)) (node (lf 5972877321) (lf 103366643826842) (lf 139103053652125) (lf 3211591)) (node (lf 18144022470673) (lf 50033081294923) (lf 66528037642281) (lf 3375481)) (node (lf 58827831861259) (lf 123709085573265) (lf 1666395090623021106) (lf 123157516910646))) (node (node (lf 13892837521) (lf 12416622741) (lf 1117015867454554312) (lf 3408145)) (node (lf 50029859659787) (lf 4228341807) (lf 6375989279) (lf 3490135)) (node (lf 1417385) (lf 129207314768011) (lf 1630362445917274154) (lf 3539327)) (node (lf 3288703019) (lf 63227757748243) (lf 13724918087124272185396) (lf 1785946))) (node (node (lf 10035389090458612408328) (lf 828762948696850582) (lf 990912328639266970) (lf 3326245)) (node (lf 837756402579759242) (lf 47834057990151) (lf 15101272225) (lf 3162467)) (node (lf 127005338443943) (lf 15906611405) (lf 68727060930605) (lf 113260167282716)) (node (lf 26941189349415) (lf 7852466261) (lf 16712114393) (lf 138552290541646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eca41cc3ef0855 0x1ec23d9c76f0432 0xe2a41dc7690432 0xbca41ec3a509a2) (w 0x1d54383483f866a 0x19a63aa86688e0f 0x2072348c7450d21 0xafa420c83308a2)) (q (w 0x1d143a14843818e 0x211e19a845e908b 0x1a32424c50d0a4d 0x1d1437b484b8eaa) (w 0x13bc427c743109b 0x214e29985f690a3 0x4c442ac6690de5 0x21663ae862c90af))) (q (q (w 0x2176338885b8caa 0x1d4c316485f8262 0x218e39f88618cb2 0x1bca432c7550e7d) (w 0x1d543a948678eaa 0x21ae31686f310d3 0x1d54354486d89de 0x1e941d887628d53)) (q (w 0x1c2e329870a90df 0x69414148718a42 0x21a6434873e90e7 0x1a7a43ac86310a5) (w 0xd6423b486590ca 0x21e60d4855490ef 0x2243dc3ef08ed 0x1d5438f487d8072)))) (q (q (q (w 0xbca440c75310ff 0x195c339435386a6 0x1adc39e87188ce7 0x19822c1c2eb0b06) (w 0x1c6639486618df6 0xa0a441c1710401 0x212c38f48858486 0x221e12182bc9097)) (q (w 0x19ba431c8630bf5 0x1ec2444c6930e4e 0xb943cb488b85be 0x2002447c7b7111b) (w 0x4ba448c4cd099e 0xd423e489381c2 0x6bc140489586b6 0x80a44bc1830a5a))) (q (q (w 0x1e443ca88998376 0x4ec22884ee9137 0x227e0c5852c913b 0x8e433a87470d31) (w 0x9842f8423982ba 0x177416486168d33 0x85c29f85a29143 0xcbc19a84328a7f)) (q (w 0x229601c856c9147 0x4c2421c2c71085 0xb940a288a78132 0x22ae12b82449153) (w 0x1f7c3f084a90fd9 0x22be39e86b6915b 0x1514458c1890a51 0x1f9c3d887b70fc6))))) (q (q (q (q (w 0xb5c3e545458fd6 0x1d3c37a48b38fda 0xb5c15f48b58e9a 0x22e60318008916f) (w 0x1be245dc6590e95 0x1c9c36548bd8df6 0x1b3637d86cc8d97 0x194435148bf8d2a)) (q (w 0x230e42a84ec9183 0x1bcc462c7550dc5 0x23263a786aa918f 0x3c400448cb8cd6) (w 0x233e462874a919b 0x19fc175864d0d75 0x234e1dc82f291a3 0x234a46ac311072d))) (q (q (w 0x1d6431648d3894e 0x235e1ad87da8eb3 0x2366258834f08f9 0x2246dc6530d25) (w 0x133c3ee48dd80ca 0xed417948df8fc2 0x1f72471c7db11c3 0x22472c79709ba)) (q (w 0x195435248e781f2 0x23a633882750d4b 0x19b4475c7450db5 0x1b5a477c42111db) (w 0x23c639f86d78eaa 0x1a9633886a504ed 0x18b434987270eb5 0x1a5a479c2050d27)))) (q (q (q (w 0x23ac36446978cae 0x23de0c4828891eb 0x1f1a258c4b105e5 0x23e63df87bb087e) (w 0x1d3247dc6d70de5 0x195433848fd8e9e 0x195437c84ec8ce3 0x23fe25282f28cab)) (q (w 0x19ec11d86470d35 0x191e35982ea8477 0x19360ae864d0cfd 0xb0433fc0350011) (w 0xd6c23e4901838a 0xafc01d82bc9207 0x241e01b82c4920b 0x1f6a484c1cf0011))) (q (q (w 0x3dc004490b91ba 0x243e0e8820c921b 0x15b2488c2e30f61 0xec004491383a2) (w 0x245e2868568922b 0x1b1248cc4a908f5 0x2476379891b8eaa 0x1d3c372491f871e)) (q (w 0x248e365866e9243 0x24960bf85490a59 0x9d410286910d45 0xe5c01c80708d23) (w 0x1a8e477813080e3 0x1ebe3c882e10f5d 0x1ebc17382df0f29 0x1ebe1ad84768f2b)))))) (q (q (q (q (q (w 0x1f9a493c1890a59 0x18dc31c87eb0a66 0x1e5c17387b09253 0x24b628287a29257) (w 0x141440d492f8f4e 0x24ce259811a9263 0x24d63c280cf1019 0xb9c10288890261)) (q (w 0xedc2c885b0926f 0x1d7637d875c9273 0x144a329c6530e49 0x2032392c03d0ada) (w 0x24ee3c28821092a 0x24f60f681f90ad9 0xaba389c7550e25 0x120249fc2cd0376))) (q (q (w 0x1d14398494187a6 0x1d563aa872c8e63 0x11ec240837706c5 0x251608b82da9287) (w 0x1a824a3c7130e95 0x1cb2350c72f0e9e 0xb342dd86191176 0x1cfc2fe472d8466)) (q (w 0x186432887509177 0x2bc00446518e86 0x95c12e82be8e87 0x25263a3863c8ea3) (w 0x252e0ae80050cea 0x17ea4a6c1b5037a 0x11442fd494f8baa 0x254e2e987a892a3)))) (q (q (q (w 0x9ca397c74f0e5d 0x1a8631585bb0d42 0x81a4aac8650bf5 0x254c3d549578376) (w 0x18fc31e800492a7 0x18fe05680088c7b 0x16f2390c8fd0e41 0x21942fe49598ba6)) (q (w 0x1014265495b84ea 0x257607d847a8997 0x224afc3bb05e5 0x195c3564961802a) (w 0x1ab614a89508caf 0x1d2a290c1710a41 0x127c30a46a98d52 0xec01e856e92a3))) (q (q (w 0xdc01c856e92c7 0x16162c2856892cb 0x169c362c87f0d89 0x12b625684b090ff) (w 0x1c5a258c8e70901 0x6ec2af47178e4e 0x259e3a787148e4f 0xaaa4b4c3ed08ed)) (q (w 0x212c101496b8cae 0x1acc3a386d29097 0x25b62e987fe8da7 0x1202469c4a511a5) (w 0x1bc3d8496f86b2 0x186a4b9c8e512e3 0x239c23e49758ae6 0x25e600f890a92ef))))) (q (q (q (q (w 0x25ee3ee84db11ca 0xee41da88ff12ed 0xd644bd839700d6 0x136c3ed88e511be) (w 0x23fe3ee84d50fbe 0x129c17983b9072d 0x239446f8977094a 0x13543ef84db0fb6)) (q (w 0x1f6c472806b0fba 0x23944bc87dd09b6 0x1f8a4bcc7dd09b6 0x14c449485030a4e) (w 0x1c7c38a85a30ab6 0x1a3434786590c9e 0x25cc1ca883b040a 0x2394315806f00be))) (q (q (w 0xcf43ee84db0fb6 0x1fb431c87e70ae6 0x1f940b388df0c66 0x1faa38ac97911fe) (w 0xd6c00448ff852a 0x25e6198831a92e7 0x1f6a4bdc435085e 0xf4004497392e6)) (q (w 0x1164184843292fb 0x25f64be813892ff 0x25da4c0c01710f9 0x260e473813909f2) (w 0x16924c2c3ef0901 0x2c44c149878ae6 0x137c3cb84d10fc2 0x260426b87df002e)))) (q (q (q (w 0x1d1438449838e2a 0x260c00b890a8e13 0x262627f81388e8b 0x238a439c8730321) (w 0x11f2471c7db0772 0xc24179898b894e 0x238c01a839707d2 0x26363ed83e90012)) (q (w 0xbca4c7c0350901 0x129423b4991894e 0x265625384769327 0x1f7c4c6898f0011) (w 0x1e5c26984d90fc2 0x260400b89830e8a 0xb343be47458e2a 0x136446e87969303))) (q (q (w 0xe1c47189930fbe 0x6c00f842c9307 0x1c5447184551306 0x7c21a442d870e) (w 0x102c17949838036 0x1e5c4c184b0932f 0x133426984b18fbe 0x1c5421689838fc2)) (q (w 0x260e4c18714885b 0x1f7c4c9899505e5 0xe5c3cb830909b2 0x260c3a2819500de) (w 0x5c38a842d11aa 0x137c26b84b0885b 0x10b638a842d0fb6 0xe5a258c97f0fb5))))))) (q (q (q (q (q (q (w 0x1f6c47189838612 0x1f6c035890a9327 0x266600f84329217 0x13644cdc90b0f2d) (w 0x267e3ef899d89ae 0x2686216871507d2 0x1f7c03784d90f2d 0x235400b898d032a)) (q (w 0x1d1438a87db11c6 0x1a424c6c9a1085a 0x1fac3f382951076 0x24430683c5078e) (w 0x69c21985ef0676 0xc340b081a50352 0x22e43d88195031e 0x129c25482f308b2))) (q (q (w 0x1edc0b3862b12ee 0x137c3cb89a10e8a 0x263426b87df07de 0x1fb20cac715085a) (w 0x17ec2e983c58c66 0x9c434f86590e7e 0x11f407d87cb0466 0x1fac1798295094e)) (q (w 0x18ac21b845b08b2 0x26843a287b702ce 0xfbc3f484df0f2e 0x10b44c684d70fbe) (w 0x6c00f84330e2a 0x266a0cac715032a 0x1f84268842d89a6 0x10ba0cac1950bdf)))) (q (q (q (w 0xddc23d46918662 0x65643e81948d3f 0x65238ac1630451 0x11641794195802e) (w 0xa1c3db474588aa 0x10d24c6c28b052a 0x242c47249a18626 0x1ac4be49a3870e)) (q (w 0xd3c3ef84d90f2e 0x268c21984ff0e8a 0x10b43f0434f872a 0xa7a1a7c387069e) (w 0x11d44c4442d82be 0x137c3cb84350866 0x135c3ef84d10fc2 0xd3c3ed84db0fba))) (q (q (w 0x25f600c8008869f 0x10ca1a7c039069e 0x15b43f249898e8a 0x6c40dd85711347) (w 0x20ec16682030c2e 0x1df4346874d0f62 0x193c02b80690f96 0x25dc07d80ef0cb2)) (q (w 0x17ec3cb873f0e82 0x1fb43ed85d309be 0x11f41cb898d0fce 0x1fac31c863309f6) (w 0x1fa4219843708b6 0xd3c0ca862b07de 0x136c48544fb886a 0x13ec327c7dd11ca))))) (q (q (q (q (w 0x238c1cb44fb8bde 0x13ee27d899e8d1b 0x228c471c40505e5 0xe5c27d837b086a) (w 0x26224bbc34f0fb6 0x135c3f087df094e 0x25de27d897709a2 0x1f6c3ef84a50d19)) (q (w 0x1f7446f84db09aa 0x13ee1a784fb12ee 0x1e5c47284df0961 0x13ec00c867e8963) (w 0x1a36252899089f7 0x174c46fc6370fd5 0x12c427c813891cb 0x1f7c25284a705e6))) (q (q (w 0x1f7c27d847d09f6 0x17ea1a7c99d069e 0xd3c2f744b1888a 0x1e5c0328742869f) (w 0x1f8426887db09a6 0x11cc4c944fb869e 0xbcc1c383090856 0x13ec2538745094a)) (q (w 0x25de11582c48bdf 0x24439686a10f96 0x14143f246a1869e 0x14bc2b7872d8fc6) (w 0xa542e986a10a06 0x65401b86370fd6 0x10a423983ef0fd2 0x138423088ad0906)))) (q (q (q (w 0x1edc27d84ab0efa 0x1e5c3a180f90162 0xd3c2f787db09be 0x3e401c8480832b) (w 0x137c3cb8743032a 0x6561a785ef0fb6 0xd4239c03908f9 0x6561a78961032a)) (q (w 0x267a1a7c6370fc1 0x1c5c2af4195832a 0x6560ca864e89f7 0x16922f7c3b911c1) (w 0x21cc144464f9096 0x19643a5861a8d43 0x144a486b28cb3 0x9942f8484b85d6))) (q (q (w 0xa224a4c62711c3 0x90c16249898486 0x2346468815c931b 0x131a4c9c3310631) (w 0x13ba262c4c505e2 0x1bec39444c78762 0x267e0d28164933b 0x17224d2c3ef085d)) (q (w 0xd641cb49a7881e 0x1a4634884349353 0x2211dc23b02b9 0x1a7c24049ab8166) (w 0x26b612185ce8d3f 0x218a4d7c74f0cd5 0x21ac27549b18ba6 0x26d649087569367)))))) (q (q (q (q (q (w 0x12244dbc62d08d6 0xd1c42549b9899a 0xcbc29649bb867e 0xf41b1432f866e) (w 0x17b24dec47b08ee 0x16fa2f6c25b0b8a 0x1b8a4dfc5610552 0x156a32cc46b0cb2)) (q (w 0x23ec27746e38ae6 0x26bc37249c18842 0xbac45786d08dcb 0x33c23743b38766) (w 0x71c0b246d1868a 0x62c0bf81c78012 0x96c13282bc915f 0x4bc42a84ee935f))) (q (q (w 0x21442fe49c3874e 0x9a428c53308a2 0x10d2013c0810026 0x18cc16d49c58622) (w 0x11b446384ea938f 0x272e2c585669393 0x172a37cc99d0df1 0xebc2d0499d8486)) (q (w 0x213427549cd8a6a 0x23b409846db8db6 0xe942d0484d883e 0x2a4477812c939f) (w 0x7544c648ef85ca 0x274e1d084ee93a3 0x146a4eac45109d5 0x1d7436f49d78a16)))) (q (q (q (w 0x2766210875d8c5a 0x26ca4edc7570c59 0x12244d949dd893e 0x1d343a7875693bf) (w 0x18543abc62d0e9b 0x1aee35d82ea93c3 0x1baa4f1c2e50f59 0x1d6c316485b90b6)) (q (w 0x1d4c43384e88eb7 0x1b7e37d86de8ea7 0x219e05482e513b1 0x1d36316874d0c35) (w 0x18b415886570ebd 0x1a9e35886a693b3 0x279631682730ebe 0x10ba4f3c09f052a))) (q (q (w 0xe5a4f4c42b003a 0x641cb49eb8732 0x27be16682ac93db 0x27c64f4831b0855) (w 0xa0c4f9c01b0321 0x5844f949f58502 0x17824f9c2810506 0x2a409645e184a6)) (q (w 0x2206440862c93ef 0xbac37f87470d65 0x27e6299851a8d67 0x107a4fdc1ab050d) (w 0x14a24fec6f711d6 0x8fc2e549ff8306 0x1adc1754a018bce 0x14a400f83188d6f))))) (q (q (q (q (w 0x14ba502c5271407 0x21e42974a07862a 0x1d3c4ed48798a4e 0x1d3e15786ab8d56) (w 0xa0a504c265057d 0x38415846038c06 0x26561aa89948563 0xbaa505c0e108dd)) (q (w 0x136431646b98d72 0x283443485fc941b 0x1722434c2e5052a 0x96c2f84a0d8a06) (w 0x160a507c5c90b9e 0x213c2fb41e783ce 0x1d4e3a9862c8b07 0x213e1ee83d51375))) (q (q (w 0x13ba369c6d305d5 0x1bec375491f923e 0x1bee07e84808dd7 0x27c2508c0a904e5) (w 0xfc1b04a1388aa 0xab250ac5690ace 0x278c3c846ab8d56 0x278e063846c8f23)) (q (w 0x26d631689b508d9 0xbf41c54a1781ae 0x286e188842a9433 0x252250ec01f0511) (w 0x134c4544949881e 0x27de17289f69153 0x22723cac7951135 0x133c4e048919122)))) (q (q (q (w 0x227626f89c29137 0x27224e0c4cd13bd 0x192400249c3899a 0x192e32580048c93) (w 0x12320c6410009 0x191400246438c86 0x191633a815c800b 0x57233ac67702b9)) (q (w 0x19ec0ae46778cf2 0x57633e815c8cf3 0x18b2175c6b505d5 0x1ac4331462d8ebe) (w 0x19ee3a386fe8cc7 0x1a1a33ec7470d79 0x1d2432046878e8e 0x19d63a486748c83))) (q (q (w 0x190a175c74905d5 0x1cf433b46438e7a 0x1ac639e86b68cef 0x1235ac71d0e01) (w 0x1c7433c40058e3a 0x192637886488cf3 0x196a35bc6f10d71 0x1abc333465b8d5e)) (q (w 0x1a1635786848ccf 0x17b2325c6af0c95 0x13744fb45ed880e 0x1ae616f893e8d5f) (w 0x227235ec03b0e49 0x137443346f1828e 0x1c0630885a08dff 0x1c76221843b0d6d)))))))) (q (q (q (q (q (q (q (w 0x1d6c392c6cb0721 0x1d1e1a28a188e7b 0x27ba3a4c9210d8d 0x9ec455475f81ae) (w 0x227600b828890cf 0x2342455c345136d 0x76249fc5390a76 0x26de16282bf03da)) (q (w 0x210e30c884308d9 0x269a4e4c8810b49 0x101c2e749a7880a 0x248c09744078b96) (w 0xd924f7c39113bf 0x192a1b2c3970072 0x27de09880a70146 0x286617f82f71095))) (q (q (w 0x1b4250fc8810b41 0xf4c5064a21892a 0x288e42d86d0941b 0x289608f8263011d) (w 0xdc0ec4a278236 0x28ae1e985cc9453 0xbd429881670a59 0x28be42e812c945b)) (q (w 0x277e1d489df0719 0x277a3a6c5730e99 0x15cc4e449df8286 0x28c61e9847a9393) (w 0xc5c21a4a33818e 0x28de3a4846a946b 0x28e62b983450cb1 0x15bc51dc1f10b35)))) (q (q (q (w 0x10ca51fc567147b 0x27c20f4a418122 0x291600b80089487 0x26ea328c6510bf5) (w 0x1c3a523c2ff05ee 0x50c4264a498d6e 0x16e2426c4450136 0x1adc38d4a4b8e5e)) (q (w 0x220f4c1e90b02 0x11d623a803513da 0x16062bf857d11a1 0x168238dc22b0b75) (w 0x31c23e4a4d8ae6 0x28fa528c33d149f 0xf4c2174a3f86b2 0x1b9e39886e694a7))) (q (q (w 0x10d252ac08f0245 0x54c4954a578032 0xf9636983e494b3 0x150252dc3a50ea5) (w 0x140c2df45418342 0x297e1e9846a94bb 0x1852530c2f108bd 0xf4c2154a638ae6)) (q (w 0x299641e846b05ea 0x149a533c3f50855 0x149a534c30d0a8e 0x14345344a6b861a) (w 0x29b62868a0e94d3 0x17f2537c50d0acd 0xfac2e445e18bc2 0x17842fb45e98bd2))))) (q (q (q (q (w 0x29c6186852c8bc3 0xe2a539c5eb0b95 0xf9a53ac36d06d6 0xf9e20e8421010e) (w 0x11f253bc37906c5 0x29ee0798a7986be 0x15062fb85410bf5 0x128a136c26d046d)) (q (w 0x141a251c6b10dde 0xd542b346ef8e06 0x2cc51a4a7d8b0e 0x169c1b881e6946b) (w 0x10ca0f3c5330b42 0xdac2ad4a7f85ea 0xc342154a8186e2 0x22d645a84ea9507))) (q (q (w 0x174c5314a858c32 0x2a1e07d813894c7 0x14a2544c0fd14f1 0x13aa545c52f0666) (w 0x1a644f949fd93fa 0x3d415f49f38be2 0x29bc1bb8a14951b 0x24421a4a8f8a1a)) (q (w 0x2a4e18b84329523 0xb141608259048d 0x29861768a60952b 0x172a096c8c30259) (w 0xb022f5c5eb0482 0x2a5e0ea88c381e2 0x26ea52fc33d14bd 0xbf420e4a99814e)))) (q (q (q (w 0x2a762be85a09537 0xc345334a9f873a 0x2445294a6785de 0x2a8619e847c94a7) (w 0xa021b1c36308f9 0xb540b24aa38486 0x12cc25782f2954b 0x15bc1bf8a3a954f)) (q (w 0x2bc5494a3b8ace 0x2aae05784329553 0x10ca435c86b09d9 0x29242a14aad861e) (w 0x149c00f818e8a87 0x95c1244a498a52 0x634557c289050e 0x161c2b34ab1815a))) (q (q (w 0x117422b82f29567 0x163c01d81d688af 0x29aa55ac5670ade 0x2cc5494a6b8a96) (w 0x125c21c84e8956f 0x102c1bd883e9573 0x2aee1f98476907f 0x2fe03f80bf0261)) (q (w 0xaf24e5c3551395 0x26c44d4abd848e 0xbf41c7489b828a 0x191434381c0957f) (w 0x1d6439885b89583 0x2b1629885269587 0x2b1e27588c708dd 0x1d763ae83db1535)))))) (q (q (q (q (q (w 0x2992301c6030b95 0x11da532c91b118a 0xbca54dc37f06f2 0x90c15f4ac986f6) (w 0x2b361d28a4c9597 0x2b3e2f382410b99 0x27d2568c3f10b91 0x143453549f58486)) (q (w 0x28ec1788aba95a7 0xc442934ad5947e 0x2b66201887695af 0x75a56dc35105e5) (w 0x542194add83e2 0x22570c31315bf 0x93c2f14ae380aa 0x290a2f1c5b90b7e))) (q (q (w 0xd6456a4a438882 0x2b9637c85a495ab 0xc12573caa708f9 0xc1620f841d001e) (w 0x2ba61ae80370add 0xe5a56cc40b15b1 0x17b43144aeb8616 0x2ace1a88ab295db)) (q (w 0xd6443b847508f9 0x2bbe2e9861888eb 0x130a175c2eb0d7d 0x5b428e4af185de) (w 0x2a4098416d8a76 0x1adc39d85de95e7 0x2bde1bb899695eb 0x2bd257cc5310a59)))) (q (q (q (w 0x172257dc25507fe 0x18522f2c3eb0bca 0xe5a57dc61b15f6 0xedc4af4afd86a2) (w 0x257e1dd8982876f 0x8da471c37711c5 0x1adc39d42378d36 0x168437c84ee8d37)) (q (w 0x2bfe21f84ee8e77 0x281a0dfc1bf0ac1 0xc542964a07831a 0x100c1fa4b01831a) (w 0x149c19c88789607 0x160e2c184ee960b 0x169a583c6df0e69 0x1be61d884c70df2))) (q (q (w 0x1072584c3db083d 0x292c36c4b0b87b6 0x2c3624f8a849497 0x2c3e19c81ad0aa9) (w 0x16062ee85db0b01 0x21e22eec0d708d9 0x58c2cd4b118a1a 0x2230ec61d0be2)) (q (w 0xc4c2194b138036 0x2c5e0758008962b 0x15c42b9856d0f85 0x2c6e0e887c29633) (w 0x10d421b82f5123d 0xb1258ec4d1085e 0x11444e04b1f83a2 0x2c8e286856e9643))))) (q (q (q (q (w 0x2c62592c2cd0c35 0x1eb63d685731636 0x26ca58cc1d50589 0x16642d84b1b88a2) (w 0x2ca61678164964f 0x3743254b2b85a6 0x37c3244b2d81b2 0x12dc1794b2f81b6)) (q (w 0x9641624b318972 0x174c2dc4b338582 0x2cde07a82c0966b 0x172259cc48b1385) (w 0xb02206c40d0806 0x18d422f4b3b85ae 0x2cfe0e882c0967b 0x17da5a0c50d0819))) (q (q (w 0x102c4c84b438ba6 0x1a8e04d86a29323 0xfc25a2c17f0a51 0x1b5c45d4b478806) (w 0x13ac463846a9693 0x15a41bc83609697 0x24741c64b4d8ade 0x1a6e34d85e0969f)) (q (w 0x28f6537850d1479 0x179e12085e70b95 0x832506ca0d0dc5 0x13640974b5182fe) (w 0xc2c1794b53819e 0x18242194b5591b2 0x5343bd4b57850e 0x2d6e256847a96b3)))) (q (q (q (w 0x11ea5aec1670a5d 0x11e25afc2f30816 0xd6c1cb883f006a 0x2d8e2e8860c96c3) (w 0x225b2c33d072d 0x2c4c2194b67806e 0x2dae34b820296d3 0xcc45afc69f16bd)) (q (w 0xb6a5b6c435085e 0x2dc60f98b6f84b2 0x2b225b9cb030865 0x2b26240847d080a) (w 0x173c2e4825b0489 0x2dde2bd861696eb 0x173a5bcc3ef0b9d 0x2dee1f785c904b6))) (q (q (w 0xfbc5bd82450b9d 0x2dee0e78a94848b 0xa1a390c72112e9 0x6a40c74b7d8312) (w 0x10ca0c7c5270a5e 0x2dfe18989a10806 0x159a5c0c37f0b35 0x140c56ec56f15ba)) (q (w 0x2e16188852e9707 0xbca5c3c7170ac1 0xc440c74b89861a 0x2e361e985be9717) (w 0x5840d282490505 0x252a5c7caaf0322 0x1d9a0b5c17302d6 0x15c42b64b918432))))))) (q (q (q (q (q (q (w 0xbae17583029727 0x8025cac72f0b79 0x8cc13842018d2e 0xce41998432972f) (w 0x10bc00c89789733 0x28ec23e4979886a 0x2e760fc859a9737 0x2e7e5c78017155d)) (q (w 0x14ba53fc43714fd 0x2d7a5d0c0170032 0x2d7e21a842f061a 0x2e4a5d1c01d0a5d) (w 0x101423e4b938362 0x261a5d2c6fb07e6 0x18fc14347218e42 0x2e9e20283f28c7f))) (q (q (w 0x19425d4c1711031 0xaaa328c5d308a2 0x2eae16e822d0592 0x2eb6320868102f1) (w 0xde62b483790add 0x1eda5d7c3a90b4d 0xe9439d49119222 0xb9c17187928e77)) (q (w 0x2ece4e087de9763 0x13ba5d4cba90f7d 0x2ed61d28b4f969e 0x1da25dbc0a9083d) (w 0x2ee63f08797028e 0x4e24c5c3551315 0x127c2754bbb81da 0x2efe2c48568977b)))) (q (q (q (w 0x1f6a5e0c3a50719 0x2f162d08bc3874a 0xde42b48b9d0581 0x25ae4b5862c973b) (w 0x7045e3c6490d15 0x2f2e45e87349793 0x2f3610680351489 0xb023c8cbb10f21)) (q (w 0x19ec2854bb1979a 0x2f460e28164979f 0x1a662e584070d31 0x18c5e9c0690011) (w 0x2f5e31c87e097ab 0x1ec448682df0f95 0x1f2a16fc189031a 0x1edc0c582dd121a))) (q (q (w 0x1f2a16ec2df1222 0x2a2c18c42df9116 0x2f66286852e9117 0x2f6e3f182fd0fb9) (w 0xaf25eec50d0a51 0x6941064bdf84ba 0xb5455e4be18356 0x2f9620283f097c7)) (q (w 0x2f7a5f3c58d0ad1 0xec43fc4bdf84ae 0x122c3c74be9874e 0x28d44bc4beb8912) (w 0x4161f7810497db 0x2fbe0ad845b053d 0x1e321e2c4950789 0x114440a4bf188a2))))) (q (q (q (q (w 0x18ac1d3891e97e7 0x2fd631787ec923f 0xb7a5fbc8b905bd 0xe325fbcbf700d2) (w 0x1c142844bf99236 0xd141c54bfb8c9a 0x2f4e0e78bd297fb 0x11ac17a87250dd1)) (q (w 0x2ffe0c382888e4b 0x2912600c1350581 0x2fdc13c82c501ee 0x56a522cbd51222) (w 0xa740b282d30c6e 0x12243284c039222 0x1f8445987e90fd6 0xa84145815b0fbe))) (q (q (w 0x29644e34651858e 0x300c14f815f0ca2 0x10cc00c800900a2 0x95c4c483f50806) (w 0xa245fb82b50272 0x300e5ea89110162 0x18dc14f815f138d 0x2444144825714b2)) (q (w 0x14402b800894b3 0x242c1d38b4e980b 0x2d3e31587690fc2 0x2d3a603cbcb0b79) (w 0x2400c8433086e 0x45c23e833d0072 0x4ec6018a5902b6 0xa2415a8c050272)))) (q (q (q (w 0x2f544888bf70162 0x2d3e14e816494b3 0x24440ad865105a6 0x2401c86fb09fe) (w 0x296421784350032 0x262415a8139180a 0x2c4144825717ee 0xa7a27fcbd51222)) (q (w 0x2dcc5f64651835e 0x2966004806b0032 0x2fdc52284ff1801 0x3dc07d8a589803) (w 0x29144c48c010272 0x2fdc5ea89110162 0x296607d82c0948b 0x10d44bec03712f9))) (q (q (w 0x2a9c0904c018162 0x5945f7845d03de 0x174c60341ef853e 0x1fa43f687eb09d6) (w 0x120c25a862b0fc2 0x117c176804f0242 0x13e21b813b02a6 0x13c0ad898b0e89)) (q (w 0x7bc0af829d03b2 0xfd41158257011e 0x100c4c4828909fe 0x25f40048433002e) (w 0x2c409c8037180a 0x24445228c0107a6 0x22027cbf717aa 0x13c07b82b9113a)))))) (q (q (q (q (q (w 0x2fdc48880b1148a 0x28dc1c8404f97aa 0x127c40b41ef8c56 0x1fea22ecbeb0f06) (w 0xdc16044ff92da 0xbf43dc478381ee 0x1b6e36d8b0892db 0x25824bec5050f81)) (q (w 0xe44c247838f06 0xe3c19185a69317 0x1974330891b0e52 0xea4315802300fe) (w 0x197616882bc8047 0x2d32394cbd51221 0x111446f4a3783a2 0x2d362e787e8948b))) (q (q (w 0x29162208a450fc1 0x1fa2515c5d11455 0xbbc2644beb8b9a 0x18e43f34bef85da) (w 0x24ee22e893a97ef 0x223a600c5730f45 0x27a405a47298e52 0xf1c1794c03885e)) (q (w 0x7c40b24c078786 0x302e10f81649813 0xfc2b34c0d8446 0xbb41e74c0f8ad2) (w 0xe9427643cd879a 0x304601b81da879f 0xe2a609c5330b45 0x2cda1c5c41d11ea)))) (q (q (q (w 0x21413648f585ae 0xd14237424b8496 0x2cde07a847a84db 0x155250fc573143d) (w 0x182e30581af0672 0x1e7260ac1bb0ab9 0x52c3bd4c178912 0xce419888489833)) (q (w 0x30762a685289837 0x307e29481af050d 0xbca610c607050d 0x1d6a611c5870a8e) (w 0x1552438c50510e2 0x110440f4337866e 0x11444014c25888a 0xbbc17883ca9007))) (q (q (w 0x309440188088797 0x20261a288309007 0x309e215833313e1 0xa02614c0370419) (w 0x2f543cb4c2b8492 0x30b615082df05c2 0x2292617c43f0f35 0x2c1c2df4c3183a6)) (q (w 0xb02583c3db1612 0xbdc2a14c339212 0x1eee04d87ba8a87 0x2d1a22cc4591321) (w 0x13645054991884a 0x2d1e26e8bb69417 0x2ffa584c4d51611 0x135c3684bb78166))))) (q (q (q (q (w 0x1d1e26b87468da3 0x28825ffc4df025d 0x133c55c4a2189ae 0x224e26c88929573) (w 0x1cea579c4dd15e5 0x110444d473b89a2 0x1d7626b875c9137 0x150a5f6c01517d9)) (q (w 0x1374426454385fa 0x1a8e26e86a2909b 0x27da1c5c4db0715 0x137c39e49f789ba) (w 0x30de26f8abe986b 0x224a521c4cf1485 0x135458542e185c2 0x2bce1728af29127))) (q (q (w 0xf3a585c4d11781 0x13445da43cf89a2 0x296e2688a5a976b 0x277a455c4d71155) (w 0x7c42cb49df89be 0xbf41d3838e9783 0x17c42e54c39899e 0x5452b45f1880e)) (q (w 0x30ee0c38aae94af 0x2ce207fc00701fd 0x120c23d4b3987b6 0x21242868a02987b) (w 0x30fe282851c9407 0x1de2620c8bd09d5 0x1dfa621c7ff074e 0x76a622c761074e)))) (q (q (q (w 0x311e1068c2903e2 0xa0a624c7050a15 0xc6c2194c4b84b2 0x313e00a8286989b) (w 0x25d2586c62b1619 0x71a628c6f511fa 0x15cc2ae41c7847e 0x52c3be4c538fda)) (q (w 0x14a4545855498ab 0x14c417a892698af 0x316e1d2838e98b3 0xbf42998b490841) (w 0x171c2884c5d8c56 0x31860c3800898bf 0x122c5634c638c7e 0x1dbc1d487f2958f))) (q (q (w 0x319e033800898cb 0x166a634c2cd15dd 0x14ba635c56906f2 0x171c240488b9116) (w 0xd142384c6d8a26 0x31c61a2856098df 0xa0a315c62b158d 0x18c43f64ac7809e)) (q (w 0xa6614c88d098e7 0x1d1234cc2430d31 0x7405b48d18972 0x27d40d18aa2803b) (w 0x1c6638c807e93eb 0x1f1a63ac23d02c9 0x14cc2fc4c778ba6 0x31ee1f785c898f3))))))))) (q (q (q (q (q (q (q (q (w 0x192a63ec3ef13d1 0xf3a63fc0cb0192 0x25c3254c5198a2 0x320e07a847c9903) (w 0x31d2642c35f0df5 0x321e16282c105a6 0x90c551801b0505 0x60463a82829913)) (q (w 0xcc44cb4c8b8036 0x2c224cbc42f086a 0xc5c2964c8d888a 0x313a648c50f191f) (w 0xd41624c4f802e 0x2a961688aa49927 0x2264ac23d05b5 0x1cbc2dd4c97989e))) (q (q (w 0x326e0fa85689933 0x8643b14c9d98d6 0x328619e8480993f 0x30f2651c1890501) (w 0x60c63a4c3d87a6 0x2bba652c283050e 0x28ac30c4ca78eae 0x1bac3a58a2b88da)) (q (w 0xa1a654c85910c2 0xbf43cc4cab8166 0x111404f895a995b 0x8cc139495b852a) (w 0x2f7c5f08164995f 0x2d3e14d8b4e9963 0x2672659c2d1057d 0xfc4c24a099412)))) (q (q (q (w 0x1cc43364cb58076 0xd144064cb78b76 0x1b9c2df4cb98fe6 0x32f6048842e9977) (w 0x32fe0ca8b1b0f9d 0x1eea5cbcc2d172d 0x114427447bb8132 0x330e0b889369983)) (q (w 0x22fe10188bf0719 0x2db2100c2010c59 0xce441c4b6d87de 0xd6c61343338666) (w 0x31f441c85230012 0xccc1798af7134e 0xfbc23d869f130a 0x2bde42b83ce8d3f))) (q (q (w 0x1d6a4f7c4df13dd 0x30b43554c27985a 0x15bc62f82c48d57 0x317e37d80fd03aa) (w 0x26725f3c1cd17cd 0x295a662c6990c02 0x5409c4cc787de 0x15a42d68c9c9993)) (q (w 0x332e6458286993b 0x5721c1c3830b35 0x1e5a666c19b04a6 0x20ec3f34ccf85ce) (w 0x1f0c0b8882299a3 0x3052669c2051132 0x90c2e64cd58ae6 0x10b60b1842c99af))))) (q (q (q (q (w 0x1ada66cc3a91391 0x1e0c09c4cdb892e 0x2a761d58a9c8f07 0x31ac64e81f91761) (w 0x26ba5d8c1d10ad2 0x125c35d403b8076 0xd7c2b74c9d8936 0x2c4c0ea89ae99bb)) (q (w 0x90c4428aa30be2 0x274a4d7c699133a 0x126c66d49d3889a 0x5de006817699b7) (w 0x1e6a66fc1b30c99 0xa3c3264ce18f76 0x73c6494ce38526 0x3b40a9878299cb))) (q (q (w 0x33a6048828899cf 0x13b2675c7170ab9 0x1b041834ced8912 0x111c22682ea99df) (w 0x317e1af8c5e99e3 0x27b2589c35b1625 0x73c65849ed86b2 0x5c4c44cf3885a)) (q (w 0x33de06e863c99eb 0x307267cc4ab08f9 0x33ac6134c1d82fe 0x101c1f84cfb8ae6) (w 0xe9c43545cf8b9e 0x23f44908a2a99fb 0x33b61d88cec9457 0x4b267fc0a50c79)))) (q (q (q (w 0x134c61680e10912 0x134e37286d0825b 0x9c2368c85d17fd 0x33da42ec29302d2) (w 0x33de3228bff81b2 0x81c165816f02d2 0x1a5c4ec82ab1756 0x3406616862d0cae)) (q (w 0x147267fc0a119fd 0x6ec4b54d038a16 0xd14505496b985a 0x7ac0fa856c9a0b) (w 0x34260dd82aa9a0f 0x6245be8c2912c1 0x343628285be9a17 0x27fa687c1890a1d))) (q (q (w 0x8fc53949ff835e 0x276c4b3856094e7 0x9741404d118a0a 0xbe428d4d1384b2) (w 0x3456616886085f3 0x30aa393c3450e4d 0x2441434d1782f6 0x346e01c8d069a33)) (q (w 0x13ba5d9cbb30fd9 0x73c461485790ae 0x10fc1d387fc9187 0x81a68ec4eb09da) (w 0x1862444c1311112 0x163c2b64d1f8912 0x217c3cb458f839a 0x13ac21f87769a43)))))) (q (q (q (q (q (w 0x311457f4d1d9a3a 0x310c57f4d238f1a 0x3474691849f106e 0x1dac1d2877495ff) (w 0x1534296476b97d2 0xb040fc8b6e97d3 0x12241d387f09a3b 0x11b2691c4eb09de)) (q (w 0x159a692c6eb082e 0x5c44794adb95b6 0x21646928a2e91e7 0x119420f4d259366) (w 0x21644d98a2f0dbe 0xfc2b18a769a4f 0x34a61af856c94ef 0x1de63bc84890ed9))) (q (q (w 0x204a60bcc170f55 0x2d4a695c78b019e 0x126435d4d2d89a6 0x19cc5a9449d893a) (w 0x34960708d249a5f 0x30aa698c22b0d55 0x18c43f34c2b8306 0x34d606d884a9a67)) (q (w 0x185430c836f03d1 0x59463a8cb283d3 0x1a5662086949967 0x46a12dc25b02c9) (w 0x19ec6814c418096 0x34de0d285289a07 0x39a69cc2330d55 0x1fe2073c6430cca)))) (q (q (q (w 0x16fa332c7f70ae6 0x20423fcc23307b6 0x46a69dc8310912 0x19220fbc2d903ee) (w 0x273a071c0e301ca 0x2b6a072c2f5158a 0x11fa2c5c2f30b16 0xf5c425447f8906)) (q (w 0xac60dd82b0958b 0x11b256dc48b0ef9 0x34f61ed8b09024e 0xd2e06f834b08e1) (w 0x30fa0f5c1eb02c9 0x11a42df4d3f82e2 0x1bb669786ec88d3 0x208c4168c79105d))) (q (q (w 0x1f5463c87d69a5f 0x51c3b04d418fa2 0x327c3d241418282 0x1ea406686b8993f) (w 0x1ae63eb88370f1a 0x1e363ea81bb1059 0x1d8a376c6ed1441 0x1f520a0c14116b2)) (q (w 0x15c432747d59722 0x4fc3c2464f8362 0x110404d8d2696b3 0x30660a28c189723) (w 0x1dda693c4510ff9 0x13b469383a708a2 0x198c05f4d4389d6 0x7c453740bf8ce6))))) (q (q (q (q (w 0x114441b41f19646 0x13ac2448c429a8b 0x12246a24d4789de 0x11044054d499a86) (w 0x351e6a48d469017 0x21026a4cb530f1d 0x13ac2768d27074a 0x19943ff484189c2)) (q (w 0x352e2448a5a9a4f 0x1e2a6a6c14b0efd 0x35366a68a5b0296 0x19963ff86650c35) (w 0xcf41a281f10fc9 0x47c208808e83e3 0xd6456e41198232 0x2114200869a8823))) (q (q (w 0x14cc43a83af06da 0x1a6e43689b30eb2 0x26224d7c50d135d 0x7c4bd4d4f802a) (w 0x283a4bdc287086a 0xe944364d51881a 0x205c5f98d229aa7 0x1de66a18d470ef2)) (q (w 0x20ba691cb050865 0x3cc23c46b98d72 0x348e1888d229aab 0xcdc5338b1311a9) (w 0xc4456b8b0510f2 0x5846154b1398ae 0x215e1d288569857 0x2fe637983a717f1)))) (q (q (q (w 0x22ea6abc3110865 0x356629988bb90c2 0x220610c8881175d 0x27826adc2190df1) (w 0x6b42944d5d8ae6 0x28ec55d45298306 0x311255dc2f106aa 0x204a622cc43093e)) (q (w 0x11043c04d5f92ea 0x240c6863e8f03 0x35366a689b29ac3 0x2db23ebccbf0fad) (w 0x171c2954cbf81f2 0x359661689c09ac7 0x359e058867f0271 0x2b1a0fdc1fb0705))) (q (q (w 0x7f466843838162 0xab661682ac958f 0xaaa157cc2d055d 0x30b43af42ab985a) (w 0x226661688988ebf 0x2ff226dc4db157d 0x13641a54abf89ae 0x136611e8a088697)) (q (w 0x33b24e9c4d113a5 0x9746254a09899a 0x137626e88ee97fb 0x2762477c2e311e5) (w 0x30b466948f3985a 0x13462688af693b3 0x1d3a625c4df10bd 0x133436d474f985a))))))) (q (q (q (q (q (q (w 0x1b6e26b873c899b 0x2bfa26fc4df0da1 0x50c05f44cf899e 0x1b4626a8d3c817f) (w 0x217239ecc2d195d 0xb94508485d85c6 0x9b626b826c9423 0xac226bcc2d1a11)) (q (w 0x135458342b1985a 0x134617384d089ab 0x2aea57fc2e71895 0xe9c1c64abb94fa) (w 0x312e01c8ba4960f 0xfcc20282f106c5 0x312c00443639286 0x295c00c8b72995f))) (q (q (w 0x86429986f896e7 0x1d4e3b5875299a3 0x2c409c8035192d 0x334e2b9881a992f) (w 0x1e82525ca4b0839 0x1b2c26d4cad995a 0x1e3410c877299db 0x144004478d8376)) (q (w 0x34f60a187609a13 0x34f26b4c3d3166d 0xbf44074d3d827a 0x2fea6b5c4211612) (w 0x15cc66a853f1142 0x2fee1d484da8a7f 0x243a635c1f918d5 0x62462b490f82f6)))) (q (q (q (w 0x1600282369adb 0x1e7a11bc4451009 0x5060a0876f16b2 0xbae28e801105d5) (w 0x1fc2fc80c50bed 0x1cac3918663108a 0x318a062c3a9175e 0x2902391c04f00c6)) (q (w 0x1414418480585ea 0x176c25086149483 0x2d665f887848943 0x2c4a5f8c1611a2d) (w 0x2b5c5c28d230352 0xb3406682ac9627 0xd40828a5698c7 0x2c409c80350012))) (q (q (w 0x345e07084de820b 0xc5c3058d630511 0x2452b8a93031a 0x2c464b813901d6) (w 0x2a0e54182f29ac7 0x31a2082cd630209 0x40bc4c69892a 0x633a82390d02)) (q (w 0x81c0f2824d0332 0x6ec44c82b1055e 0x19bc46488db0473 0x1e8a158c0e10cd6) (w 0x11c1c2466b8f2a 0x1dec0a48762808f 0x304410646759a7a 0x1e560278c968d03))))) (q (q (q (q (w 0x262a464c17b1851 0x136a608ccb5179a 0x5143cb4cb5874a 0x1f9c66887689a7b) (w 0x642668c7b10fc6 0x53c3b441a7834e 0x35be5ea8d3c9ac7 0x143c6b8c4d90be1)) (q (w 0x26226b9c24313a2 0x18ea439c24310e6 0x22d468f4d7589c2 0x3cc57348b58912) (w 0x3344684892a9a3f 0x35de684876899a3 0x24ac6688d79829e 0x189c23e4cd188a2))) (q (q (w 0x143c01f899d0b9e 0x189e4e882bf058a 0x193438382f90d75 0x15dc37982530baa) (w 0x13bc42885830aea 0x1f6c28283a50e76 0x25940cb80670fca 0x30cc16282d518ea)) (q (w 0x2401a81cf0a66 0xb0416a8cb285f3 0xbe66b782f88b07 0x1f8a383c48b0999) (w 0x230c00442f985f2 0xbe26b7c2d70e77 0xbe628887e908a2 0xbe4004824319c9)))) (q (q (q (w 0x30b43e58d7519a2 0x90c31342f98fce 0x354c02a87da8c4f 0x1f8c2998d5b0ed2) (w 0x334600487b108a2 0x1df448682d70f05 0x334409d814b1a7a 0x160c0e58cb299a3)) (q (w 0xbe46688d748b07 0xdc59d815a9967 0xbca59dc13900a2 0x1f9a668c30911b2) (w 0x356c6bb4cb39966 0x35de3d887e30a66 0x35ee3ed84831205 0x138405888031aed))) (q (q (w 0x15442b87da9aef 0x14cc2288d5b0ed2 0x35dc04887e30f2e 0x27f242bc2f90f62) (w 0x120423e83d30906 0x1da4299888093fb 0x1443d887e31216 0x216433882e09ab7)) (q (w 0x1f2c3cb87df1aef 0x32ce65982f91ab6 0x356e4d98d531af5 0x21643ed86cd18b5) (w 0x10cc1f482f519a2 0x10dc21f87dd085e 0x35d442b8cb31ab6 0x1446b1485785f2)))))) (q (q (q (q (q (w 0x215e00488571a7a 0x10dc21f842f0fb9 0x1f9c33f885698b7 0x16fa659c06310af) (w 0x122c39787df1462 0x141443589db0906 0x25943ed87e5074a 0x1f8c3be87e900ce)) (q (w 0xb1412185110456 0x73c16082d7039e 0x19c417087ca9463 0x11446ad4d7b90b2) (w 0x28c43cb8d7b0fbe 0x33760e98cdc9463 0xbe46ba8cb31461 0xbe6004803510ae))) (q (q (w 0x11ea518cadb0fbd 0x18c69e4cb3896a 0xbe617c88570012 0x1f943ef8c6f0fb5) (w 0xbe617c87e690af 0x32f2313c6271ae5 0xbe43f54c6f886e 0x1da461c890a85f3)) (q (w 0x13ac37980511236 0x32f63ef87e30916 0x2f6c1d383450715 0x1f741ed80650fb6) (w 0x19626adc0510ed2 0xb1c459833d0912 0x15a454b856f0ae2 0x1f9232cc2a103aa)))) (q (q (q (w 0x32f43be86591ab6 0x1f7c3ee83db087e 0x117232cc5110fd2 0xbf43fd445d8c62) (w 0x1e5c31386589167 0xbbc2018c4c8c4f 0x21cc32cc97907ea 0x1e5c03180b100ca)) (q (w 0x2efc64a46278c4e 0x7542c282c50582 0x24ac22e8b1a8b0b 0x19c3ed445d824a) (w 0x11443154c4d868a 0x1df43f280cf189a 0x2c6a2c2c5110b0a 0xbe422e858515b6))) (q (q (w 0x2704639445d8c4e 0xbe422881251256 0x1c6c15d45858c4e 0x22d437982c70eaa) (w 0x174c228848909d6 0x1f946b785050fda 0x16140e787e30fd2 0x14444b242bb88ba)) (q (w 0x35ca15dc2bb08bb 0x1f7c17c82bb0c62 0x16161ed8d0c8577 0x35c215dc2bb0011) (w 0xb140e8850f0c62 0x30b43e546278486 0x108445988268c57 0x35943f6471b9612))))) (q (q (q (q (w 0xbe431887cb08a2 0x88c46442bb8576 0x22ce19e89ea904f 0x22d6111817b0419) (w 0x2e9215dc2bb0fbd 0x232652c8009007e 0x292c00482fd11ad 0x120c59b847d07a6)) (q (w 0xb1c5868a850efa 0x1f94282892b1192 0x2e1a464c7dd0fd2 0x16e445a87330362) (w 0x11f41e98165067a 0x120c59b82d3059e 0xb1c5868a850efa 0x1f9428288c91866))) (q (q (w 0x120c6b447338fd2 0x27744d98ac30efa 0x1cd424186549193 0x1da42dd847d074e) (w 0x266c028822b0072 0x24ac00481250706 0x59441380088cab 0x2c343be82d3059e)) (q (w 0x1ccc32a8c33058e 0xbe43f285051192 0x2e9232ac7e90fc6 0x317c004473386be) (w 0x1fa42e982bb0caa 0x56a32ac7ed08a2 0x18c432a4735822e 0xd7c004465585f2)))) (q (q (q (w 0x2b0c28287e51193 0x120c23d847d07a6 0x30b43f185d31366 0x1fa422887ed0f96) (w 0xbe431882bb0caa 0x235e6b980088cab 0x1b7c20e8bdb12e5 0x2f6c3ed497390b2)) (q (w 0x1f74315897293d7 0xfbc3ee843f11ae 0x195423d847d07a6 0x120c58d42bb8576) (w 0x235c31542bb8576 0xbe431886550576 0x19561db83968577 0x25ce3f6849f0ef9))) (q (q (w 0xd8215dc67f0575 0x9b43cc43938726 0x35e469e4a4b8f46 0x141463842bb8576) (w 0x2b6e4d384c0950b 0x2962586c2bb0fd5 0xf7c5624a59806e 0xd6456489a8958b)) (q (w 0x2e1e12e827e9637 0x922626c6991911 0x5840af8285194a 0x268264ac5550c16) (w 0xb125bfcb7f07ea 0x3f45d24cbd839e 0x26f41ab8476974b 0x90c07b890686af)))))))) (q (q (q (q (q (q (q (w 0x26f41af84769ab7 0x30ae4ff8c2a9acb 0x2e926b4c3d312b1 0x27c6704d7186b6) (w 0x35ce58f87b099c3 0x269c50788e31475 0x35d607d878291c7 0x26f25e9cbd30589)) (q (w 0x29e24dec2f107da 0x2e2441c4a7981f2 0x27c42868b749af3 0x35f666480089af7) (w 0x21821bec37d0acd 0x23fc3db4d7f832a 0x357e6af88109b03 0x1e5c3f18cc30f6d))) (q (q (w 0x6456f4cc3832a 0x654070846c95bf 0x36161e988aa9b07 0x2c863f58b210fc1) (w 0x2c42198adf0635 0x1f8422888ba9b0f 0x36260ca8d810fd6 0x216a6c5c1450f49)) (q (w 0x1e5a42dc26d032a 0x25d209ec77d027a 0x1d2c2af826d054e 0x216443087170dd6) (w 0x6542b98c2d184e 0x34143d24d8d868a 0x34c46544d059026 0x1322654c195185a)))) (q (q (q (w 0x2a3c286837f134e 0xbb417784c09a63 0xe9c5fc84ec9b1f 0x30b45904bf9832a) (w 0x53c3f04d918fbe 0x22ac1e989e89b27 0x364c3b480510012 0x18d43ef87e51b22)) (q (w 0x18e461684830fb6 0xc6c2e38a1c9b23 0xdfc1bb8a8f0ace 0x10bc21984050982) (w 0x330250ecd8f0162 0x1446be4cc1832a 0xe9c3b481511afb 0x22f423680c71982))) (q (q (w 0xf4c4ed88591242 0x18d450e87eb1af6 0x36443ef87db0fc2 0x13141508c2d0906) (w 0x1fb40ca86391b1e 0x1f8467e8768943b 0x81a67ec1950fb6 0x1a4e0ca81710d26)) (q (w 0x2a3c286837f15b5 0x6546168d7695b7 0x34f450e87971aef 0x1f7c31c8a1d0fc2) (w 0x2fce5f989b2943b 0x1f6c3f38d8d0fc9 0x28e26bdc483143a 0x2fbc6c34a39832a))))) (q (q (q (q (w 0x4e456f8b169b23 0x2c5e0588d9102a6 0x2afa6c8cd7b0fbd 0x1d2c215891b05ea) (w 0xe9451c897507a6 0xb3406b8ca89473 0x364e50e87e69953 0x32a62418ca90ef9)) (q (w 0x191c5e7cbcf02d9 0x1f8c598831d0b02 0x15f42ed8a8f0f6e 0x120c30d86190ae2) (w 0x276c47e85570b66 0x65461687590e12 0x29b452f8a3c9b2b 0x2f3c3264a5f832a))) (q (q (w 0x17e41ff86bb0c8e 0x14cc54f8d811ab2 0x2cc418e8a5f0fc6 0x365416482cb0f6e) (w 0x1f6c2ab85b30906 0x1c7c4ed89211b22 0x1d6438488610e7e 0x12dc6c98c2d143a)) (q (w 0x2a7e0ca8ca90972 0x54c54f8105162d 0x4166548a1d0542 0x27e254fc0e10f2d) (w 0x10ac50782f50a06 0x297c6c187e307a6 0x12dc25c81050f2e 0x36442418d931952)))) (q (q (q (w 0x1d6438489db1242 0x1fac0ca8c2d143a 0x1f841d28cc0820b 0x216445e87e70fb6) (w 0x4143f58195185a 0x4163ef8a1d0906 0x2b4c6988b3115b5 0x2d9a52fc1051af6)) (q (w 0x28243b44ad39992 0x5443f387e1162f 0x22f42b68ad30276 0x31c235833d10b2) (w 0x24844f883d308da 0xdfc0ca8c2d13b6 0x120c4f884050982 0x18dc6c784c51af6))) (q (q (w 0x287650e810514be 0x120c1e98d830f2d 0x18dc6c78a1d13e2 0x30b452f89db1242) (w 0x9b2082c195020a 0x1342467c975119e 0x1e92268c1450132 0x4143ef4a1d9802)) (q (w 0x297e0ca8a64820b 0x21aa082c1050fd9 0x13c40824a65832a 0x102c6c7845e979f) (w 0x2072600cbcf020a 0x296c3f34ca999a6 0x10dc61684830c6a 0x2f3c60087db0fc2)))))) (q (q (q (q (q (w 0x296c6c54105820a 0x20b25e7c1951366 0xd143714c019a0a 0x143c6c28a0e9983) (w 0x17743c44cd39062 0x17760ca8c2d1156 0x1e2621780b116e9 0x30b44ed89210bb9)) (q (w 0x18cc08245dd832a 0x36044f287b69a0b 0x27544174d7b832a 0x216445588bd1036) (w 0x2fcc40649d5832a 0x22ac3f24bf3832a 0x361624187df1b07 0x1e126c8c6310209))) (q (q (w 0x35c17a878b107a 0x1b341e9826d0856 0x276c42c85dd1242 0x35e0ca8345185a) (w 0x1f922eecaa91acd 0x120c3ed87df01ae 0x360a06bcd911a0a 0x297c3794d678906)) (q (w 0xf4c6b34a5f879e 0x1f6c25f84bd1506 0x41406b87df185a 0x12f66c287da81af) (w 0x143c3c483d3185a 0x1f8206bc2a101ae 0x282c3cf44bf9832 0x22f4420881b1972)))) (q (q (q (w 0x30b44ed88591242 0x1f823c4c483032a 0x34143c488419a7a 0x35e3ef8d9101ae) (w 0x1f82310c621151d 0x17a426144bb8976 0x17a6547850d06fe 0x2bc23c4c6331019)) (q (w 0x2b7c17c4a0b85da 0x1e92547c1950c62 0x2ab2578c799074a 0x285c3c24aad8166) (w 0xf4c3198195185a 0x282a50bc48313e2 0x4143108a170c66 0x1e2408284bb01ae))) (q (q (w 0x14cc6c44789820a 0x13843f187eb0fce 0x1e243188621151e 0x35e616810501ae) (w 0x35a310cd630fc1 0x63a06bc1050c5e 0xc3454584330036 0x117a50bc50d0f13)) (q (w 0x6546a64a8f9416 0x102c2788a8e9833 0x12ee08284bb01ae 0x10dc3f38a5b0fb5) (w 0x364406b8c2d0906 0x35e082862f0976 0x27ca082c2df1155 0x1e5a25dc99d0486))))) (q (q (q (q (w 0x1f6c3f2877d1446 0x18e426249f3832a 0x1f9c3a687e49447 0x35223a6c1950fda) (w 0x1e3c41887ab09a6 0x33c46744d38ffe 0x1f9c3f2877d0f2e 0x1e0a269c4d30fb6)) (q (w 0x1ca43a682c7121a 0x27ca2eec5dd1552 0x134a467c4830e52 0x24141638ce51256) (w 0x233c55b82430012 0x35c51187cb0bba 0x131427884f90906 0x11b4063878289a7))) (q (q (w 0x276c3a68921058e 0x325a2eec1950e52 0x177628785dd0d32 0x26742f8803b0011) (w 0x233c1218c4d11ae 0x143c4f883d30bba 0x288c3e58bef09a6 0x13c427c848301ae)) (q (w 0x30143b4403b898a 0x4f43be814909a7 0x1d5c332403b8076 0x174450645dd832a) (w 0x276c6ae88ab12ce 0x35c3e54699868a 0x1d5e2028a128e9b 0x21ce4c4899910e5)))) (q (q (q (w 0x754467cadf0011 0xddc3a6856d1333 0x34c43ab84c906fe 0x13c401d8bef098a) (w 0x1a6201dc7df098a 0x25dc13944c9832a 0xd141d488be8d33 0x2b1c3f287e70ed2)) (q (w 0x356c0044757832a 0x1dc40b8876492ef 0x1f8c34987b68ee3 0x18dc01d49f3999e) (w 0xd145fc403b898a 0x1f4c3b387cf098b 0x2d9c16047678f9a 0x2cf2506caa90ece))) (q (q (w 0x1f7a509cd8f0816 0x120c0a88a13141a 0x44408b813b01ae 0x2f42506c03b0c72) (w 0x18ac3eb4a238482 0x2a3e00a8a928c57 0x120c547873b0c55 0x18e408b813b01ae)) (q (w 0x2752315c6350076 0x90c60187db07a6 0x35c24187cb057e 0x18d408881170276) (w 0x2834495803b0c72 0x18ac4958bf30c56 0x18e409d84830c6a 0x44631c8a13141a))))))) (q (q (q (q (q (q (w 0x33f2315c09915fd 0x288c15f49d5911e 0x120c4ea4a0d8582 0x224eac63917aa) (w 0x6245db8aa319e6 0x1d344ea8a138486 0x30a400449d58c6a 0xb4c167816502fe)) (q (w 0x288e11280590e76 0x275601d874d13aa 0x2f544ea8a231771 0x275601d86390e9a) (w 0x1d9e24186390ecd 0x28a4162822b13c9 0xb4c3db891111fe 0x1e0c66489770122))) (q (q (w 0x25de0ca80ed0272 0x65443086f31a8d 0x1f94262876890c3 0x21843f044c58fb6) (w 0x18e431a89771256 0x44401d80d70ece 0x120c3eb476793aa 0x35c31c89d505be)) (q (w 0x3b46be42df8c6a 0x10c02481d88faf 0x10cc1e987248093 0x2c82392c195085e) (w 0xb7c3eb892b0c72 0x275401d81110ece 0x11341cd83e490c3 0x21ac57f83f7010e)))) (q (q (q (w 0x208441b88ab1366 0x21843ff88310f56 0x18e42d984830826 0xb7c3eb892b0f62) (w 0x275401d81110ece 0x2cc4c442df832a 0x24545654767831a 0x18d416f4861910e)) (q (w 0x1f5c6b142df8fbe 0x34f401d811105be 0xb7c06b87cb17ae 0x189c62688cc8223) (w 0x189e4478d8285bf 0x1f2c5ea82df0fb6 0xf4c01d80d70906 0x44428789a7141e))) (q (q (w 0x1f3408287d285bf 0x24441e984bc820b 0xf4c16f81050976 0x269c06b8483141e) (w 0x180a082c1110a1e 0x4466c382430162 0x41216fc9910c05 0x2a0a082c7df0c6a)) (q (w 0x12ee25b84b911a2 0x276c15f892113c5 0x12f60ca85dd058e 0x12f2301caa91171) (w 0xf4c24185c71b06 0x5fc59588c2897b 0x2cc41868a8b16d2 0x1ca454184bd09e2))))) (q (q (q (q (w 0x12e425b8a1309e2 0x12f648884bc89e3 0x1d9c00480f1120d 0x13c425d85c7097a) (w 0x23443c48b308977 0x218225ec4bb09e2 0x12f43b3899d1292 0x13243f344bb8976)) (q (w 0x13263f687e5097b 0x4143e584bb0c75 0x20b225dc0d70076 0x251c4ba44f1874a) (w 0x208440d881d1982 0x1dd402980088f13 0x20b23e6ca5f17f2 0x1f341a287a315ee))) (q (q (w 0xb1c3c48d3d032a 0x10bc4f480910e76 0x180c28186370906 0x153413381648f9b) (w 0x227c08981c50c0e 0x1cec15f82bd062e 0x22089c5c10b8e 0x73c457854d1922)) (q (w 0xb3c16982c502ca 0x44e2e38113022a 0x180c3ed888f0f99 0x227a133c7cb0226) (w 0x1dac58e45c1862e 0x2d4405a8d3d0442 0xacc03181650f12 0x1cec00482c705a6)))) (q (q (q (w 0x18142e687db0b82 0x2b3c28182670bfe 0x120c31b87cb0226 0x6243008aa284cf) (w 0x1f2c089826719ae 0x99e0bf8be88227 0x180618b818b0a5d 0x1cec1698c1d02c9)) (q (w 0x1f2c08985e70c02 0xec25d810501ae 0x180e46682c08227 0x76460180510ead) (w 0x1f360d889110f62 0x180c3e681cb0011 0x1f2c3ed89e910c2 0x35c082803b0226))) (q (q (w 0x1c4c63887e48c07 0x4ec3f084eb0de6 0x3c416081190362 0x65421b85030012) (w 0xe3c1a284f08e27 0x1f6a278c1950722 0x2b3c31b84830e26 0x180c52b84570702)) (q (w 0x35c01d84bb0f96 0x1f0c268882c8c07 0x1c4e46682be89a3 0x13aa3e6cca91041) (w 0xd142ad87cd1a7a 0x231438b86f30fca 0x31c076846d0dd2 0x10dc3ed82bf032a)))))) (q (q (q (q (q (w 0xf4c2e3871315be 0x18dc28187cb0c06 0x35c082803b0976 0x134452546038906) (w 0x28e43f344d184da 0x1e24374c7ed0fca 0x1c4e24187db0a06 0x90c5a781830501)) (q (w 0x2402887528fa7 0xbd42784753832a 0x1bcc48d80b5086a 0x1f92278c19509d6) (w 0x13c41e98b4b068a 0x1e240ca87531a7a 0xb1c38984370fb6 0xb3c0b287d31222))) (q (q (w 0x140c3e5860305a6 0x35c082803b0c6e 0x13c608984bb0906 0x13c418b81850a59) (w 0xb3c16981650a9a 0x12ec06b87cb0c06 0x1d9c43044f18076 0xd1463288be8c07)) (q (w 0x1c4e0ca881b103a 0xb043a9c1b10ead 0x1ec4076878302a2 0x171469b860c8eaf) (w 0x72c0b2854d1806 0x233415f82c10012 0x1f2c3ed87570bce 0x2da429741cb9222)))) (q (q (q (w 0x180c0e58007062e 0x1ba43f041cb8f96 0x18dc3ed81cb058e 0x229c3d241cb8906) (w 0x1f822e2c1950f8a 0x24443ed8603979e 0x1f6c3ab8861086e 0x1342374c8611222)) (q (w 0x1f8469e84eb118e 0x10dc3ed80c701da 0x1a5410144d1832a 0xb0456381b10e26) (w 0x180c0ca813b02a2 0x1ec43ed84d10232 0x120c37487671222 0x10dc2f383810c6e))) (q (q (w 0x23f430c87ec8233 0x14ac0b382050d1e 0x1724563854d0ba2 0x109c4c8805102ca) (w 0x1ec42f381390012 0x17144ba87e4884f 0x1bd433988fd0fda 0x1f8469e84eb0dfa)) (q (w 0x65421b8911084e 0x90c16f89ac884f 0x15340c2852a85bf 0xb7c213831702ca) (w 0xb1c08a82d3022e 0x1f2c2f381cb0232 0x44c27889a70982 0x35c24184bb0c6e))))) (q (q (q (q (w 0x44e3ef81050076 0x1f6c673888f0991 0x1f2c241873b189a 0xec08281130a1e) (w 0x1604416411981ae 0x65c30d8619105e 0x59447e88ab063a 0x276c2ee8cd31662)) (q (w 0xb4c4a4899d0e52 0xf4c24182c7059e 0x65428789a7141e 0x24ac26487da830b) (w 0x61467384830232 0x35c08281130f96 0x41431d41198076 0x18dc08cc7df0232))) (q (q (w 0x65e44784bc830b 0x20820e5cbcf1035 0x72c0cb883514b6 0x189a0cbc88f086e) (w 0x2f540cb89f107a6 0x44c0c287db1b1e 0x360a0cbc483020a 0x109e4f881cb87a6)) (q (w 0x109c2ff81cb0b91 0x1f6c0cb89110a1e 0x6146c781190906 0x242416241978226) (w 0x90c5db8861022a 0xb143a987da8397 0x69c07881170102 0x2a8c4fa800910c2)))) (q (q (q (w 0x90c4398cc50166 0x143c0e5892b0f62 0x1f2c0cb811105be 0x35c01d81050232) (w 0x13041c0837b1b1e 0x44c28789a7030a 0x171c51b40d78fbe 0x1cec46182bd13d2)) (q (w 0x171c601410583a2 0x4545ce82c50396 0x18e43a28bd5020a 0x35c0e8803b0972) (w 0xdfc1bb8912820b 0x101420589f08223 0x2b6c08884c10227 0x1d3406b81051b1e))) (q (q (w 0x238c4688a16820b 0x24434c41158a1a 0x1edc09c88ff15a6 0x3c41b0411781da) (w 0x14742818a3b173a 0x1edc49481b102e2 0x13e408b89f30fc6 0x1d343ac88c10e12)) (q (w 0x35c31c81150972 0x41448887b10076 0x233446b4105832a 0x26bc4688b31155a) (w 0x1d3406b803b020a 0x44c22f88ce8077 0xdfc1bb856d03aa 0x363c3a681130982)))))))))) (q (q (q (q (q (q (w 0xee06b803b15b6 0x416202840f19ad 0x210a08ac6370075 0x45e0ca892111fa) (w 0x46641281710f89 0x120c3f38a5b0fc1 0x26643ed84371222 0x1d3408886350ada)) (q (w 0x13041bb837f0076 0x363c06b8adb0226 0x26ac4424185822a 0x1d342c781d5169e) (w 0x13041bf83770ada 0x2b6c6c7803b0226 0xee0c280d7022a 0x23a409840d78c66))) (q (q (w 0x34b43f24113832a 0x18c401d41158efa 0x1f9c2288a5a830b 0x1f6c24187eb0fc2) (w 0x616394818501ae 0x6120cbc1951369 0x220c2c03b0c5e 0x24144ce850f0ece)) (q (w 0x1d3412186250c3e 0x1f820d3c1850076 0x117c43980b305f2 0x17a42618111032a) (w 0x18c408280d71416 0x6143a681a70076 0x21840598cf481af 0x6143a680d705ae)))) (q (q (q (w 0xee01d862f0076 0x1d7a06bc4ff0ff9 0x299a082cc690d52 0x4c2088cb3111a2) (w 0x65420e4131832a 0x69e0ca84ee830b 0x4ba0e5c19509d5 0x654095412f832a)) (q (w 0x4ce0ca81328257 0x11b216fc19508dd 0x6542354381832a 0x10760ca84ec8817) (w 0x1082213c19509d1 0x6542114421832a 0x107e0ca841e8847 0xe32235c19508e1))) (q (q (w 0x6541c7438d832a 0xe460ca8390871f 0x24da236c19510bd 0x6544d9446f832a) (w 0x12ee0ca84c688e3 0x214225ec1951361 0x6544f244c1832a 0x131e0ca89e68987)) (q (w 0x18b2264c19510c5 0x6543ac44d1832a 0x13ae0ca89da89d3 0x1d6a276c19510b1) (w 0x65447944ef832a 0xf9e0ca83e689e3 0x29d227fc195145d 0x65468a452b832a))))) (q (q (q (q (w 0xc160ca83048b1f 0x287a2e2c19510d9 0x65443845dd832a 0x17fe0ca8ac28bd3) (w 0x22fa301c19510e9 0x6544f04619832a 0x189e0ca8ca68c3f 0x1aaa316c1950df1)) (q (w 0x65466c468f832a 0x1a660ca8c268d2b 0x25aa354c19519f5 0x6544e446ab832a) (w 0x1be60ca8a2a8dd3 0x3442389c1951a01 0x654100474d832a 0x1d4e0ca8d248403))) (q (q (w 0x34823abc19511dd 0x6543a74759832a 0x1d6e0ca8d428e9f 0x2e4205fc195017d) (w 0x65469c475f832a 0x1a6e0ca869a8ecf 0x35723c1c1951ab1 0x6544404789832a)) (q (w 0x1f5e0ca88888fa7 0x2c1a412c1951ad5 0x6545de4843832a 0x1de60ca877890a3) (w 0x277242cc1951175 0x65415d485f832a 0x215e0ca88568577 0xbe238dc1950e35)))) (q (q (q (w 0x6546a942f9832a 0x21ae0ca89fc90c7 0x2c32436c1951695 0x1b7c2104195832a) (w 0x1eec670879290e3 0x21ce0a9877c8f77 0x108a43ac1430ed1 0xbf4211488191da)) (q (w 0x64e00b8192910b 0xe3a444c01516e5 0x215420e4805900a 0x4462558110913f) (w 0x1126224844f0d75 0x1862227c2f5071d 0x1ec230cc3450376 0x229e10782191a16))) (q (q (w 0x6ac4ff890f0a25 0x2df4144842d18ea 0x2cc58a48af8312 0x11e2c880469177) (w 0x16461cd84870839 0x4ba45fc48312e9 0x3d464348c3819a 0x231e0d58bf0918b)) (q (w 0x69a05bc007016d 0x238e33488d78de6 0x212a474c131074a 0x10721fcc3f90116) (w 0x3dc59d48ef923a 0x3b40a8813891e7 0x13b445e842691ff 0x19cc2684905887e)))))) (q (q (q (q (q (w 0x2c6248ac133120f 0x23f4275493781ee 0x7ec0fc8122928f 0x6ec27841fb8b36) (w 0x69c48e838e9293 0xdd41c9491d874a 0xcd419889a88727 0x333c10c82028663)) (q (w 0x122c3f0496b824a 0x4e447f81550efa 0x215c3a4839092ef 0xe42094c3870252) (w 0x108c36e87498d96 0x215a094c12910af 0x2eea42bc2fd068a 0x1f2c1e2877d02a6))) (q (q (w 0x11840948797185a 0x18bc3f549918122 0x1fb41c5843f1333 0x26443f08489074e) (w 0x215c17e8557068a 0x269e02b890c9323 0x1f2c4c8876912ee 0xd140948797185a)) (q (w 0x24417e84610aae 0xbf41a281ef10ae 0x7be07d847c8253 0x24dc3f4822b09a9) (w 0x2442818a4513a2 0x274439987df0fba 0x2c4056890d0012 0x2c452287dc89ab)))) (q (q (q (w 0x18e43198b9c90af 0x2b400481d5121a 0x1224205493789aa 0x15bc311833d0fda) (w 0x248449b87e1181e 0x135442b8b090db2 0xb0439987df07b6 0x244e881d50fd2)) (q (w 0x2c405687dd121a 0x110448f44d58122 0x242c02b8bdb0ed2 0x1a82399c4130012) (w 0x335c3f44857913a 0x9844e18b3907a6 0x6940b284410296 0xe0c3ee82830512))) (q (q (w 0x31c26a81cd0572 0x1f7c076877d0916 0x1be437a414b81f6 0x2ce40e587ed0fd2) (w 0x6940b2844105aa 0xa0c14482c717be 0x2ce20d2c48b057a 0x90c3f482618882)) (q (w 0x1df406384d5034a 0x52c07d87df01da 0x53402b87688297 0x1f7409a8794834b) (w 0x3b43be81a50296 0x2c243ef414b921a 0x223c630892a913b 0x25de0368c66926f))))) (q (q (w 0x264617a892717b5 0x8843f383a90ed1 0x1f940e8890f116a 0x1f2c1c8838f068a) (w 0x26b6447892b185a 0x1b244758d190845 0x2a8c3f483db135a 0x1f2c447892b02f6)) (w 0x9ad985a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(2,17531416866987303042629638),(14,117661100130455),(17,34155069318474330930413585),(19,62871522110316105037914252),(29,1094496220117393614),(35,72845898136035275971076235),(36,8633859946850014077069),(39,118209916428351),(56,62871780463815627174445190),(91,117658348609675),(95,130869503854050786733711377),(98,299616552525263429225190522897),(107,9298276038911934242894),(113,1824007880823758854),(114,911193692718559914615343013959),(115,17530531315172179787726854),(127,837756402579759239),(130,37783396492986988307562525),(136,8929264586899236511901),(137,18740416487081880051769366),(138,579403089887133719754122199071),(139,1032498516613678037151657975890),(140,8855473083357954695207),(148,32342566113845914941120575),(149,1288047087694594070),(150,309514329630138465305336471574),(151,1288063580436160538),(152,1288063580436160534),(153,1288063580369010710),(158,10604478497),(160,1008893188419747873),(165,71031291808889184772169791),(174,222104838832168),(181,31131758528153741401669642),(182,13208413748962376736809),(187,10847144907794660253719),(194,1540279456911474758),(199,8523413684433464967302),(201,126456052383911),(202,1117019163707097185),(203,414381199000584218),(210,716146564296613917),(211,1585320401054597152),(223,13355924648406880313355),(227,73448995856160252103032966),(229,1585320401323098144),(243,61147003124512628533347499552801423432),(244,7707625169460437423097580949741640),(245,98967926169768),(247,990912328102273183),(248,8966158046450628026443),(251,5111711970866114490478215791067284),(253,623994324093756131316914692244),(256,279249568330498086),(283,1035945570160394329),(284,3501628076212217737214886807221999398434365466),(285,34456525915544702910005266),(290,8966135553749580988598),(293,1378133375638200343),(301,134702188298408),(304,34760196392146285420060698),(307,1121523314097250473),(310,12765628834750780792858),(332,36573105438660073663922220),(341,1414163272303001642),(342,1414163272303001626),(343,1414163272302936090),(344,47688366808428672603910637177824206879),(349,9150620989088540336225),(366,1040423333815083071),(367,1558296054712582170),(368,1288079525166710815),(373,59485062437019035034756677438475403335),(380,9150666050926625734753),(386,846849518089030855946956030024),(407,127007620407462),(408,1058466323519627465),(409,1094502817254269129),(411,1117024664621293736),(421,12765628834200420605963),(423,2039904),(425,954876934080757899),(427,8634067138824709456011),(433,73148646149317541103878282),(434,8634058125577939419334),(444,129207784546474),(446,1058470171273437386),(448,1558296054712647706),(449,968374537145278527),(453,26599578134329822517215302),(454,183623811194954),(455,183623811194950),(456,183623744045126),(457,119860794843274),(473,29017319088589939268976656),(475,132505379938511),(482,123701299994653),(485,1080981022584717456),(486,1080987069898670224),(487,12987016787981905813536),(498,34457559077345613054541842),(499,846853145309220565352855535686),(508,28110587807869520008265734),(515,133605831123122),(517,1558296054712647754),(518,133605831155925),(520,71032730817082911062605962),(526,1585320401323032608),(527,1540279456911474710),(528,1540279456911376406),(529,1540278906820018198),(531,1585320401323098192),(534,16644513965),(548,224306882355276),(551,183631797157967),(555,136903762043084),(556,1013431426891849943),(558,133056679428235),(564,111829881506892948152139803),(565,1558295504352788506),(566,34087008198678),(567,1771099121151472033814),(568,436899747295903776),(569,120960977158283),(570,1058466873409667279),(575,986403780672307293),(590,1837521980522823709),(592,14020088512500382474269),(593,37480131907821365445066780),(598,139103053766856),(600,1693419988130127928),(605,12987016787981636993041),(606,4612231017210124419128),(607,123155906789409),(608,36574175471427284195803168),(609,279253966913945622),(610,70729761154585853885636640),(611,544983387828838450),(612,544999332492329016),(613,9298167940976341516444),(614,284755528881373903497283764246),(615,7140032177226189398194071995605024),(616,3539006),(617,1302544),(618,1058448729051488407),(619,11585037196439035723823),(620,8966135536155247419546),(621,1504258906229702735),(622,26599578080272879938953242),(623,355818457570467866),(628,3440702),(629,3407934),(630,3506238),(631,3473470),(632,32438948806682),(637,1914089222441615402),(639,279240771163602966),(656,13208332681418425950255),(660,1040455771018895529),(661,1504253408134668358),(671,4237642543515028428393852329292736487647207468),(672,931039717331005828323848421448),(673,297137346941367964621597106216),(674,8338468814851498491950),(704,37783396502006285545832488),(705,9334894775043940892811),(706,111829881547431942942285874),(709,9335110971468507898056),(711,3383355),(712,12986944727088460570656),(736,1044962121572802695),(738,436897547735777312),(743,1094498968896454834),(750,4612194984016132833342),(752,931043344219167655751412547668),(753,921139219441970303187357958226),(754,1121529913046393045),(755,1121529913046163637),(756,4243233078742872473638),(757,1139544311555645621),(758,136355885244595),(759,123709286916303),(760,9298276039463032750258),(767,522480785270915134),(768,1040455773166362759),(769,4464634545523806371902),(773,131957033476281),(780,264946674421302481895047954479),(782,9150688574425945243852),(783,563013732344234046),(784,15033565217),(787,4612231017210392854588),(789,355814610286411807),(790,34155991763778151360233489),(798,213856219643910),(799,828762947891486858),(800,216055242899462),(801,218254266155014),(802,213308745809960),(803,213310893555784),(804,222652312666118),(805,224851335921670),(806,224853617901608),(807,71635164107590729787113519),(808,136355079725236),(809,3481969),(810,1085484072322023622),(811,3547451),(812,73148498570861901555875974),(813,3350797),(814,1139513522210095274),(816,3514641),(817,3547409),(818,940910601039015841510602686524),(819,3350811),(820,3383583),(821,91282533294896197566595102),(824,3514655),(825,3547423),(826,86871888756769),(827,218256548134952),(828,220455571390504),(829,3187043),(830,3187015),(831,1269894),(832,8633913992795529773222),(834,3350823),(835,3186987),(838,123709890977992),(839,32989308665882),(840,118211594494102),(841,463904850170994730),(842,37783101309046415067316241),(843,3547439),(844,3473467),(845,2515318406800869481697668424515616),(847,1094502817254269082),(848,8486326530506415587462),(849,3247018808627530301471),(850,10588710351726105116694),(851,3547447),(852,4612194984015730008106),(853,481918149437308975),(854,1693419988130209847),(855,10551929453568162258970),(856,218258695880776),(857,195168951697480),(858,3285347),(859,222656742391880),(860,6369300612288459074867893543829551),(861,224306009833544),(862,1090000867430719627),(866,3023183),(869,3481935),(870,3514703),(872,7018560508610361091499881717309471),(873,186372858675272),(875,3383639),(877,409871001766641726),(879,3514711),(881,13356005721448725102666),(882,2842911),(883,3039579),(884,4612194984014522073136),(885,3514715),(886,309517351944682999927913308189),(887,222108463186019),(888,29319698108430187871027217),(892,1032515441575152628765896966170),(893,986403780672577675),(895,396364600662482975),(896,111225787617547597250273360),(899,284755528844466903997535723542),(900,3449191),(901,3481959),(905,37781108826483329887191071),(906,1080963428250878096),(907,3481963),(908,13614057440758265421832),(909,846824135369716858559388114966),(910,1824024375511933004),(912,37783101309053563100954672),(913,968374536943951935),(914,65289927034732198289334346),(915,109411771653779054783848495),(916,1491007),(918,128658296430691),(919,3416435),(920,3449203),(921,69519101314006697913081888),(922,1008927825250754704),(925,846779546028187782),(926,11437499272096421175318),(929,118208171532426),(930,123709622509772),(931,100949254004974105169363023),(932,233651523108934),(934,4243233078743140909098),(935,32989308600346),(936,102816753819802),(937,240188176272914178472988114975),(938,3383667),(939,56628540211247),(940,86865579606038),(941,106394622638968621897580576),(942,34760417753075723381891134),(943,3579078225698660548639),(947,517946946456313882),(949,1080977169931051089),(952,8486322008206566809616),(956,871585959134110393705056444448),(960,963856088674541596),(961,4464621029226359275576),(964,4612208498113751253054),(966,594281947880267333963476230187),(968,100067236364351),(970,968374535937318975),(982,500184299868538469886584078382),(983,990912328639307915),(985,8264925050529462878257),(989,117659959279639),(998,9298240005718076661856),(1001,4169432578454475628561),(1002,8855274904080005603375),(1003,18740084387141758124023830),(1020,111829881506892948957519927),(1025,136354475982937),(1026,12323397936960361848855),(1028,9298212923638247186507),(1029,1135024762163830873),(1042,846820508149126327687409426454),(1043,1085468127255666827),(1052,1094495120471548102),(1053,95667176218673),(1054,12322934001327489499206),(1055,14832836817),(1056,15033679905),(1057,1504255607157899281),(1058,3449209),(1059,1117015867454554321),(1060,1094503917638443206),(1061,3099395317538511470598),(1062,4464503924089430466577),(1063,27506272503543844001349638),(1064,12987070831177165439005),(1065,13872496542763753201752),(1066,2892063),(1067,1035928531555958934),(1068,544992735422562360),(1069,3948017612972643303450),(1070,11437526291494759424041),(1071,4612122915973915475997),(1072,1094478076094898310),(1073,4169401058206027333664),(1074,3088695),(1075,102266997989527),(1076,4464580490232643117087),(1077,542278793642921171429886263318),(1078,29319845736440270149992480),(1079,8855148803293056737310),(1080,1932092624492609558),(1081,123705863954460),(1082,9663946783),(1083,1058466873409683663),(1084,9150666051479267770566),(1085,1094495670428688586),(1086,1663110),(1087,1508768004556062768),(1088,1292580927314640918),(1089,91277699689437103546294314),(1090,12618036865013211848726),(1091,1094478076094898346),(1092,133055538454663),(1093,8523413693231168536710),(1094,10603716663),(1095,12215107647),(1096,106393515870362343802937424),(1097,12618090910408166268998),(1098,120960977592459),(1099,1040440377856114857),(1100,1360145915297792047),(1101,436896997980028959),(1102,12618554794363924963350),(1103,1292586425543950368),(1104,14020088512500382261301),(1105,118211527385238),(1106,129758144053387),(1107,8523224524998146662417),(1108,157236672782367),(1109,3948017612972844769342),(1110,121504357154906),(1111,74962330080673014796902550),(1112,1044962122311065775),(1113,113812741693515),(1114,1085468127255675049),(1115,1139513522008596634),(1116,11745353862),(1117,972895730905047175),(1118,3514721),(1119,14020520860263969022012),(1120,3449143),(1121,10551816865776501252125),(1122,8080516178031825715357),(1123,8929061901823307538601),(1124,129207314768006),(1125,2580767),(1126,102814874558598),(1127,14497276042),(1128,1013431426757615773),(1129,1013431426891784399),(1130,1040449725382910154),(1131,1855536378696826912),(1132,1139531116141191322),(1133,3481903),(1134,13892837510),(1135,1843320),(1136,1135043461982617789),(1137,1292586425275514912),(1138,123703447691379),(1139,120407194820742),(1140,279803768576604372315140251670),(1141,3449175),(1142,2810143),(1143,1508759207657734176),(1144,3088727),(1145,9335061410428572844171),(1146,1139531114798727325),(1147,1040432131183337622),(1148,9150593984536427307062),(1149,2892119),(1150,3416445),(1151,842260552030011537),(1152,846779546028318854),(1153,990912328437547147),(1154,4464548965584940433470),(1155,2351166),(1156,102816082649222),(1157,1302606),(1158,102815008776326),(1159,8670811988390934077609),(1160,12215238719),(1161,1062978718233223343),(1162,34086941048854),(1163,1094504467595583658),(1164,1139534415481421978),(1165,3383631),(1166,4169401058206027399200),(1167,29319698108434588065071121),(1168,3416411),(1169,2744607),(1170,1085494517078286505),(1171,1044962120432017583),(1172,15100354663),(1173,11678236735),(1174,8633787858466026315806),(1175,8929278060856559296542),(1176,8634085096041432768608),(1177,66196252509633430609363084),(1178,8265123215508995563547),(1179,91819825250367),(1180,8892375592454766067885),(1181,1135030266030686301),(1182,129206173802669),(1183,36573880323514957748928556),(1184,120410080493651),(1185,8634062630277010899082),(1186,9298154412583192723617),(1187,3121214),(1188,481917599077490714),(1189,1918659564040838266886),(1190,32340684347767820887670790),(1191,13872496542212319518776),(1192,14020088509751603503133),(1193,9298275992726473170974),(1194,1400686012351053880),(1195,11142315339769518088230),(1196,13651153631026661179442),(1197,4464580488031875031078),(1198,990912328639144095),(1199,1085485721589465289),(1200,1237130),(1201,129207784136843),(1202,15772434571),(1203,3416427),(1204,1094495670428672202),(1205,11142342353119804121105),(1206,7600878270131204579382),(1207,1058466323049865370),(1208,13892837422),(1209,138548934877277),(1210,14020088508102268911676),(1211,1695919),(1212,1035946125889749142),(1213,69521167673662056447795350),(1214,8486321992267675230262),(1215,1013428127551529110),(1216,85770296074299),(1217,968388282987135177),(1218,1094495120404332698),(1219,13577366650333239574576),(1220,1094477526070509718),(1221,1094495120403939467),(1222,1094477526070542490),(1223,120410617757835),(1224,8560253121138547875911),(1225,977398780709625990),(1226,1058469622188753101),(1227,995413729243398294),(1228,2072696),(1229,639006),(1230,1099011914909311159),(1231,101716906573991),(1232,968389382498336903),(1233,129755929460842),(1234,1094495120471548054),(1235,102815008776337),(1236,1058466322915647686),(1237,118209782145162),(1238,455613017402479661937876058175),(1243,8633918497494601515146),(1244,4612122917624525439038),(1245,27506161805062804009533446),(1246,8966171583096624423118),(1247,7505387856700126030729720984199195),(1248,4612122917624927993888),(1249,29319845736440270149648410),(1250,1040449725517127830),(1251,1013413832088191132),(1253,1139539913509396685),(1254,13577312604388663763017),(1255,13577312604388730871887),(1257,12987052816778052313120),(1259,108211921663782136115421254),(1260,91282533493058972573630511),(1263,34155069322977379661070353),(1268,118761685926023),(1269,126458200178759),(1270,1058466322915647623),(1271,23879015370797896138219546),(1272,8486475169637500305608),(1275,123623216985053249566662666),(1276,13208413754460270772294),(1277,824256049930616982),(1280,1121529913046130869),(1281,73450914556265487358607560),(1282,8560329705974331457736),(1283,1040455772629557383),(1284,106390084321065885076029457),(1286,8965964399368870363290),(1287,9298276039463033012434),(1288,11437373169657520209951),(1290,8707921672962785788108),(1292,26297235985448724523532298),(1293,1040450275608510671),(1294,8855491084563197567006),(1296,104576695564619044209549341),(1298,66498742218954119836770444),(1299,8117522243524672831628),(1302,127000640020519),(1304,119857237205085),(1305,120960976576539),(1306,1040449725516931207),(1307,71032730812578761746538634),(1309,9298240006267967611082),(1310,76171292834334579537576138),(1311,76171182131347190535807180),(1312,9298212923639857995875),(1313,1540284404713799735),(1314,729175),(1315,27506272508047443628711954),(1316,8560329705972183711912),(1318,13577366650333239771216),(1319,120960977551387),(1320,120960976511003),(1321,118761684885527),(1322,66498742345067554189582476),(1323,14430126215),(1324,986391685037809803),(1325,4169401060405654708286),(1326,1666456664415027250),(1328,136354476007629),(1329,114852565094406983399596124),(1330,436899746759032864),(1331,8929264583050610270409),(1332,8966203116541158547657),(1333,1121523315976626377),(1334,76171477315286115515269330),(1335,1094504467595583690),(1336,1044962121573015718),(1337,1139544311555612853),(1339,130305953980587),(1340,1058466873409265803),(1341,1058466873409249419),(1342,1085496717980950733),(1343,118207567044679),(1344,1630361895557636173),(1346,109412029908202684592807978),(1347,986391133470056598),(1348,1058466873409495179),(1350,986391685037965469),(1352,118211594469399),(1353,1040450275608019079),(1354,1089973926376063130),(1355,1058449279075721355),(1356,1845914700889494800027447644577810),(1357,130306826453197),(1358,13577366650333038387277),(1359,86867525984283),(1360,120960977158219),(1361,1094477526137757862),(1362,139100906021032),(1363,121510733349021),(1364,1040450275608092807),(1365,972895730300870791),(1366,972895730502393991),(1367,1089973376687325334),(1368,8929264565456209174663),(1369,1085496717980852429),(1370,71032730754029767500349595),(1371,1040450275608289415),(1372,12987070831177098764368),(1373,76171255918323485374070989),(1374,8929070911221921120426),(1375,12322906976431257542726),(1376,17531343052985563827470346),(1378,34759827421229969580310534),(1379,131951059410991),(1380,986403230916870298),(1381,1094478076094898330),(1382,111225787599529900205940815),(1383,1121529911972421813),(1384,9003105606939157643476),(1386,623994928667413969166757707983),(1387,1044962122311327951),(1388,1058466323519676623),(1390,8670987639222433071242),(1391,14497276039),(1392,118761685901447),(1393,13892722822),(1394,1589832798117167152),(1395,986399382491603098),(1396,129207784562827),(1397,1040445877025063113),(1398,76473708738656327737770163),(1399,14020088512500852293692),(1400,8855364983771751915550),(1401,1288077325875019807),(1402,36272091640008665385730100),(1404,127006881923177),(1405,7707625170669437038695704552898632),(1406,1058460275534569670),(1407,355810211233259542),(1408,1044962121035997319),(1409,133055538471123),(1410,9150666051479267909830),(1412,12618090910408166268950),(1413,1504264404458922058),(1415,1117024664621359281),(1416,74962367014719950362837190),(1417,74962330121229603585056975),(1419,106390785351392678063595552),(1421,8670956116774760267930),(1423,1058448728716075162),(1425,1094503917571096746),(1426,14020088505352482938909),(1427,623994626214584615929455706284),(1428,851283145454321821),(1429,103916399558813),(1430,1842004685268148230),(1431,1824007878944710662),(1432,123709890822301),(1433,102816485294234),(1434,13651153631026661310546),(1435,990912328639144093),(1436,284755528844466903997535723546),(1439,1058449279075868826),(1440,1094503917571219669),(1441,13872514559911175979096),(1442,1044962122311000233),(1443,12617969311018801094687),(1444,1544801199621603384),(1446,124258908258418),(1448,1040428282691272873),(1449,10551947471814962438173),(1450,76473081472792229632860314),(1451,9187446931491174793366),(1452,1117015863359905820),(1453,1139531116342476954),(1454,127008761233447),(1455,8523382168583801094294),(1456,8080651300866537078923),(1457,1121523865061097589),(1458,114363102445643),(1459,1400966),(1460,972895730300936330),(1461,1950092726733496362),(1462,1094495120403939478),(1463,1135011021960085660),(1464,1135011021960126620),(1466,1094498968359354550),(1467,14020088509751536091181),(1468,1094498968963571890),(1469,8929066404873044705419),(1470,1040432681274695830),(1471,8929206034605582499975),(1472,1135039063399309484),(1473,8670879544034477555811),(1474,1040455773166624934),(1475,6973693518111768363158),(1476,1040449725651321031),(1477,69823804979453883109982342),(1478,1666447868322136114),(1479,73148498426729119146492038),(1481,129206173147179),(1482,1878064824006098994),(1483,11437499272096421175334),(1484,128107534688406),(1485,76171182131347190535766170),(1486,76171182131347188388020378),(1487,8929260061856581927062),(1488,15503999111),(1489,1040455769877831815),(1490,8929210537655118815371),(1491,133055739773139),(1492,8486511180284925698087),(1493,11585118260682304167978),(1494,30829600828698431366184966),(1495,13577312602188029493265),(1496,9298240006267967332527),(1497,9298140851200600817696),(1498,4169401058206027431968),(1499,968374537145409671),(1500,123155906691105),(1503,1085496717980573866),(1504,1080994218401956011),(1505,113257281757265),(1506,13577731441903123890273),(1507,164378196393990),(1508,17531121683048928624328710),(1509,3039585),(1510,96768768688283),(1513,842270998598508698),(1514,1433759),(1515,1974368),(1516,1094503917571063974),(1517,126458199138375),(1518,1094503917638443174),(1519,102816753819818),(1520,101716571013289),(1521,76473487157030168680571050),(1522,121510666354899),(1523,1139539913509134509),(1525,134154512908402),(1526,968389382431498375),(1530,2039932),(1531,1843312),(1533,12322934004626561294353),(1534,103916131229846),(1535,1751932692720738310),(1536,7018308004812538888719964559761467),(1537,972895731106365598),(1538,1302673),(1539,123709286916241),(1540,130304208887976),(1541,1085466478122492072),(1542,132503232192687),(1543,129758144512139),(1544,8966104026350548803723),(1545,13577348635934797389872),(1546,13355929156955920621615),(1547,9298140884736309698590),(1548,72543149938050993176117310),(1549,1094503917571219657),(1550,1121523315976298665),(1551,8523413676186255278230),(1552,1121524412602171542),(1553,8892398125847945208020),(1554,136354474958935),(1556,96768768655499),(1557,8929264587446643253417),(1558,516155),(1559,7895918098815776399390),(1560,129758144094347),(1561,846779546028163206),(1562,355825057190625311),(1563,12322888959833724805151),(1564,12322888965331752706065),(1565,8929061901823173116039),(1566,120406858768467),(1567,13208386729564038815782),(1568,66498483964537087903039633),(1569,9298086833846011830353),(1570,76169927396920719559073873),(1571,8744810635517526139046),(1572,224308023345251),(1573,8929210537654111912075),(1574,76171477315281164759916679),(1575,12349530247),(1576,309519165923789313519502458912),(1577,13356577678601401155626),(1578,10469777441),(1579,9150666051479267508390),(1580,1040432130981437511),(1581,945838393240854617),(1582,2454451367623817491130021256298518),(1583,1058472370967634059),(1584,100617059360906),(1585,11585118260681968443421),(1586,8265069165717538734161),(1589,76171182140359338062487722),(1590,8634098664021563957402),(1591,118211593576471),(1592,13355924648408021327914),(1593,1974396),(1594,842273747646120104),(1595,9150404784419448447030),(1596,13872496542763753201720),(1597,1099011914909573335),(1598,1094495120471548039),(1599,1841989291971141638),(1600,1841989291568414730),(1601,990912328102273181),(1602,1058466323049701515),(1603,6899906535768945041562),(1604,1094477526137757831),(1605,6899911046515666509959),(1606,12618117945200271351830),(1607,1044962121572728967),(1609,102816283967627),(1610,41210976806738123073608851340905463958),(1612,1878064824006230066),(1613,1058470169125691562),(1614,1837537373954220104),(1615,8855148803289835233310),(1616,120410617364555),(1617,1040432681274720431),(1618,8523238036351483216022),(1621,968375087236694151),(1622,8486430102296889712670),(1623,8929210537654111912070),(1624,842274846889312426),(1625,1139531116342124698),(1626,12322934004627232448591),(1627,1292596872448065586),(1628,8265123242997524987979),(1629,1562812299193499698),(1630,842270998598467723),(1631,8966104026349407748235),(1632,109412398870107956041179215),(1633,69519949954279140380377110),(1634,9298253512116429856951),(1635,133605361377415),(1636,87971601793159),(1637,6899911046515666370695),(1638,1819518574713471015),(1639,10603716655),(1640,76472638732920062094139546),(1642,109412398870107956040917039),(1645,1824026575072108616),(1646,1058470171944280203),(1647,15089702393262884872232),(1649,1842038771873669164),(1652,100617260679191),(1653,1914089222441812010),(1654,1914086472320417871),(1655,15053002578592818323462),(1656,299610809242095478857383075846),(1659,17833574498879822037737478),(1660,1013430326238879898),(1663,1751930493697449994),(1665,117581244339748101895807014),(1667,129206173704365),(1668,10671497350),(1669,1040432681274704047),(1670,13651108587333000773682),(1671,1053967119656804519),(1673,103916131229862),(1675,3357663239874520809503),(1677,129204495949963),(1678,76171071234684124352708762),(1679,986399382491603083),(1681,74962256293718162583183510),(1683,9298240005716868702286),(1684,1062978719373934731),(1685,8855419025868774957083),(1687,931005871798913197877985361976),(1689,2072688),(1690,225330477396380492665574211590),(1693,9298212975316300472413),(1694,10603995169),(1695,108203104088588605979025455),(1696,931005871798895159290219675704),(1698,1135043453861503065),(1701,37783101264017017608462398),(1703,1094477526070509703),(1704,9298276039463033053394),(1706,8117553796212875042955),(1707,1040450275608486038),(1711,940906974040123966614305194044),(1712,1040432681274564746),(1713,9664471073),(1714,8117553796213143863435),(1716,13651540942794041221170),(1718,74962256293718160435437736),(1719,1139513521807270022),(1720,8929210537655454359691),(1721,1058448728715903022),(1722,986391685037818015),(1723,50031738748959),(1724,73450766923757856256327884),(1725,1116992767307169814),(1727,3383358),(1728,16644489273),(1733,1080950779504500769),(1734,37783101309053563839307835)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536708,get4 s2536708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f6c4c881ad1a15 0x223c49587dd135a 0x26b64bb892a9323 0x1f6a4d7c06d0011) (w 0x312a4c8c991135a 0x2a8c00a800901fa 0x1f2c4c887df02f6 0xa1c495888f185a)) (q (w 0x2646447892b02f6 0xbd42d286c5071d 0x1da449385710752 0x83c0d685111226) (w 0x243c4b2803900a6 0x22d43f380670fb6 0x24ac61687cb039e 0xfec4254913911e))) (q (q (w 0x16941b980210116 0x1f403f85bf0b76 0x198c397871f0256 0x1b3c363891b0ce6) (w 0x1c843f640218286 0x30cc2418625058e 0xe341a287df08fa 0x50c28280230042)) (q (w 0xe43b487e30752 0x83c1108529006a 0xa40bd8797041a 0x22d43f380670fb6) (w 0x24ac61687cb039e 0x244c3f28513111e 0x8ac04880b30012 0x1fa44c88281050e)))) (q (q (q (w 0x30b43e5817b1546 0x832010c88f1256 0x321c619827d16e2 0x1c44782c50b06) (w 0x24ac61687cb039e 0x2dc46144023806a 0x8e01080228257 0x9f463a8d1b0419)) (q (w 0x25ec3ee4373839e 0x11aa294c3d307b6 0xd1429485bf0dce 0x1f7c2b787e50a0a) (w 0xe1c06380fd007a 0x8ac5be85110fc6 0x73c3f480230506 0x223c4958c2d0f96))) (q (q (w 0x14a465d8a208c4b 0x1f8c28283870f2e 0x14a6447892b16fa 0x1f9c373c6350fd5) (w 0x11f4241897515de 0x30c43f282c70fda 0x1c6198c7503f2 0x223c2c187e90506)) (q (w 0x24ac61687cb0042 0x1c863aa874b0072 0x16fc1e9897b1895 0x141429487df0e42) (w 0x1df40fc8c310fca 0x160c6438c330fda 0x1f8c00383870c4a 0xa0c63a822b16fa))))) (q (q (q (q (w 0x24ac0e787e90046 0x30b43e58021111e 0x841218c928043 0x24ac61687cb039e) (w 0xf6c0944021911e 0x4a601089368047 0x1f72010c02112c1 0x4a414345298046)) (q (w 0x1f6a010c88f0042 0x4a6495802100da 0x1b9c2f982bb17ad 0x1c8616388be8c4b) (w 0x24ac03381290011 0xa22010c0210fb6 0x4a6447892b18c2 0x22bc6108019124d))) (q (q (w 0x1f841d4889a917f 0x1e5c31a86370fce 0x108447884b09137 0x226c3f584450ba6) (w 0x223c12187e90516 0x8404d8c2d0f96 0x3174699489b8f2e 0x1e5c04d828b088a)) (q (w 0x226c3f689990042 0x1643ed89eb0ed2 0x24ac45f87e300da 0x4a400482790486) (w 0x104c61687cb111e 0x31cc3f3489b8042 0x17f42fd85330ba6 0x1fb22fdc0210516)))) (q (q (q (w 0x182401048f18ba6 0x1d5468687e48c13 0x17ec0d5873f121e 0xf4c30487eb053e) (w 0x1f7456f8a57086e 0x1fa445f87e31136 0x90c11e82790012 0x30b43e581290456)) (q (w 0x4a6010888f1256 0x30cc25484ab05b5 0x14a22fdc47d0ea2 0x1f842fd87df0cb2) (w 0x1f2c45787e30576 0xd4003888f185a 0x24ac03387db0072 0x8421687eb0252))) (q (q (w 0x11743f245298fd2 0x24ac0948529115e 0x117661687cb111e 0x30cc64382790255) (w 0xa742c18007058a 0x24ac0e7898d08ba 0x4a401a888f0042 0x592094cc2d0f96)) (q (w 0x7cc0b2412b97be 0x1f2c33f82c484f3 0x223c094827b185a 0x8609480150042) (w 0x840e789610251 0x864958c2d0f96 0x12243f0849510e5 0x8c5d287de8253)))))) (q (q (q (q (q (w 0x1f9405680090826 0x30b43e5872909aa 0x1f8a011c7e90042 0x144c011827d1116) (w 0x242c01b898d058a 0x135420980650072 0x2461687cb121a 0x8e0108729015a)) (q (w 0x261c13dc6c50719 0x1f6c3b48ac70752 0x7b40b2445d8fce 0x2634565818317fa) (w 0x6429644d59312 0x60c0d78c4b0012 0x104c652875102ca 0x8c01080fb09aa))) (q (q (w 0x14b2294cc2d0f96 0x313c00c842d0c0e 0x13542948caf002e 0x30b43e580fb0826) (w 0x32ba294c0210046 0xb545ce45fb81f6 0xd8c0e68bbf0582 0x104c2fd800700d6)) (q (w 0x8461687cb01f6 0x271a2fdc5290a22 0x8f439987e102a6 0x14a409c813b058a) (w 0x3ec00380230bf6 0x18260108c2d0f96 0x5c30482b30511 0x182661687cb0046)))) (q (q (q (w 0x1b244758a450309 0x257419e83d30722 0x8461687cb03de 0x1fac2e980c490e7) (w 0x153c2a887e7158e 0x13dc346833b0a62 0x18cc3f6887309e6 0xafc63a87330fc2)) (q (w 0x27ac3b487b10c12 0x1a400c80131216 0x104c003806b00ae 0x3ec01181390276) (w 0x14a40108c2d0f96 0x104c65785fb0fd2 0x8461687cb01f6 0x26341058856818b))) (q (q (w 0x14a406282431312 0x8c61687cb01f6 0x3163ef87290042 0xea41d38bd70fcd) (w 0x274192884a89ef 0x1114646807b0716 0x4340698493091e 0x1f840a9877d01aa)) (q (w 0x31c09c813b1122 0x23ac379840b08d6 0x1b2448d86631242 0x841c686cf0d8e) (w 0xf6c23080230826 0x45a03dc4f7018a 0x4a42e989590456 0xf6c01086330fda))))) (q (q (q (q (w 0x1cbc61687cb018a 0xe041e2877c81ab 0x35409c80c701da 0x8c0108c2d0f96) (w 0x35649080c507b6 0x1f2c394814b0271 0x26ea08bc021185a 0x52e0628485012a)) (q (w 0x175434e824b0b79 0x30b44dd8649129e 0x52c1c0424b868e 0x2114584824b0106) (w 0x1bdc17b82ff0dae 0x4ec448891f0de6 0x3543f0843f022e 0xf6c23080230826))) (q (q (w 0x13dc06283450fca 0x1ee397892100f6 0x3143db809f1919 0x1fc05e84b081ab) (w 0x1f9c646883b0ba6 0x18cc31c88af0fda 0x1f2c09d88910fc2 0x11840118413185a)) (q (w 0x1e42f985b3018a 0x95c328407f81aa 0xb746b082890a5a 0x35403f813901ee) (w 0x1b641c782f513d6 0x1d0437a865f0d8e 0x30b43e584f700f6 0x17cc01184130042)))) (q (q (q (w 0x269c09c407b870e 0x1fe0108c2d0f96 0x1fa05ec1890a5d 0xbdc125407f8046) (w 0x1b5c3aa88451126 0x21b40e586f30dee 0x2ce424580d3013a 0x1f84222877d0e0e)) (q (w 0x8409d815502a2 0x1fe03f80c507b6 0x1ee03f807b0ed1 0x1ec03fc90b0041) (w 0x1fe1c3807e80f7 0x3b43be81a504c1 0x30b43e580c7121a 0x270a04ec0c50042))) (q (q (w 0x52c04ac09501ce 0x1b5c1c68b09068e 0x247c37982f71236 0xe9c2208109034e) (w 0x2c02b876902b6 0xf6c0108125185a 0x34e09d87e1018a 0x122417f80950999)) (q (w 0x23cc22087ed123e 0x23fc3b480750052 0x49461687cb0212 0x4ec3ed80c507b6) (w 0x8401187e10272 0x4e4684815a812b 0x34c04a80210046 0x1fc3ed809d0272))))))) (q (q (q (q (q (q (w 0x1fe3f080230042 0x1fc04acbd50041 0x54c68e856c80ff 0x2409c8039006e) (w 0x8461687cb121a 0x1fac31b807e813b 0xb7426a407b80f6 0x2624121802110ae)) (q (w 0x8c61687cb1222 0x8e03d87e9012a 0x267a03dc3450719 0x2b2c14181ed04ba) (w 0x1fe1218989131a 0x8204acc2d0f96 0x1e5439440c5826a 0x1d1427e804681a7))) (q (q (w 0xd1422e872509e6 0x4a465280390f62 0x19640c185830fda 0x1d40588287012a) (w 0x266c1c38723189e 0x3140aa8125009e 0x8c3ee80d30fbe 0x11e0108c2d0f96)) (q (w 0x160c023809d0fc9 0xa1c1c186590306 0x313c03a80b1012a 0x13c4cd83870e46) (w 0x34c0628155024a 0x30b43e580230fba 0x13e423e40478042 0x313c03a8039008e)))) (q (q (q (w 0x494391899b070e 0x34c0628155009e 0x1ca401080230fba 0x8409b80d2808f) (w 0x329204ac0230fba 0x196424484c5127a 0x11c3f0813b0fbe 0x266c1c38c05189e)) (q (w 0x30b43e5804f01a6 0x8409280230fba 0x27439a847c813b 0xe401b87ed0582) (w 0x1c8c1c38c4f00ea 0x25409a899b180a 0x1f2c027824301a6 0x49401187dd185a))) (q (q (w 0x27602387290042 0x30141c388f300e9 0x494391899b189e 0x8401187dd009e) (w 0x2540238c2d0f96 0x2442023c729013a 0x1f74023838317a6 0x30b43e580210046)) (q (w 0x8c3ee80d3026a 0xf6c0cb40218042 0x26c44081328047 0x13e1ed846a808f) (w 0x11aa03ac505105d 0xddc1b040958dca 0x31610287b0813b 0x34e3678673025d))))) (q (q (q (q (w 0x107a06ac2d50581 0x27c3db40e791da 0x34e069838c822f 0x256070809505c1) (w 0x27643e887570f69 0x4d61ed83808253 0x108a09bc8cb055d 0xdd450a414b87b6)) (q (w 0x1cc427441518ace 0x120c20e41538b76 0x56e6bf871e82ab 0xbec28d41a58b4e) (w 0x111404d841e8497 0x9860a1846c84bb 0x185a16ec6df09d9 0x2e5427542fb928e))) (q (q (w 0x11ac1a58d34864b 0xbdc4908491091a 0x30d427588ab05fe 0x25d217bc3db068a) (w 0x13ec2774361928e 0xe0625c8c4086eb 0x210a1c1c3cb144d 0x58c113438b868a)) (q (w 0x1c5c27743c582c2 0xbee2b982fa8797 0x2d440d6844f0a59 0x64c106440b82fe) (w 0x113e1d8841c8327 0x11aa22ec3a5034d 0x1b34276448b8b6e 0xdd61a28374891f)))) (q (q (q (w 0x4bc09880a518fd 0x124e2448a648923 0xf421bbc377072d 0x234c197852d0b5e) (w 0xdec004805b002e 0x236c27744b1872e 0x81c3c687d4898b 0xb1426284d5840a)) (q (w 0x1ec41dd832f02ce 0x2c8c3c88ac918da 0x19402a8035031e 0xe5c2588007006e) (w 0x12c64fc87e28777 0xb345928b93055d 0x10e421e86ba855f 0x13de247874689e7))) (q (q (w 0x299227cc441034d 0x21c427644fb893e 0x174c30f44fd85fa 0x30a402982288a53) (w 0x154601a89608a9f 0x15822c1c02109d5 0x2a43db43cb8796 0x16de0a287e08ac3)) (q (w 0x13c22dec5d30b75 0x88c5a845fb8466 0x33446581328c13 0xcd41e8465198c6) (w 0xd740e9856e866b 0x9ee13d85a487a3 0xe4a32cc4b51905 0xe9426043938072)))))) (q (q (q (q (q (w 0x2a44408af28983 0x208458587fe8cbf 0x11f426584808cc7 0x8404887588997) (w 0x22d4605820c8d3b 0x14140a946c7847a 0x1b261d286e882a7 0x1fdc3fa85850fdd)) (q (w 0x206236bc7f10ff6 0x206236cc7a1028a 0x30f420f46e59262 0x1ba627488eb08e2) (w 0x1f720a5c2fd0295 0x13b237ac7e9113a 0x1c1e43886f78042 0x1bdc36f8a450de9))) (q (q (w 0x2c404882430fba 0x3dc05882431896 0x305c3cf40f792c2 0x1e5c57f87da8deb) (w 0x8404884fe8e47 0x3dc34e47298f2e 0x3de31b80f71082 0x1cce3b58c651039)) (q (w 0x1e844978c990b05 0x258c5ce47418f4e 0x1d560e885688e8f 0x1eaa3acc8550395) (w 0x1dae3ec878f1186 0x1d4a170c90705c1 0xea41c747538912 0x1e3e19e86e28f1b)))) (q (q (q (w 0xc8e18f83230b41 0x1e46092888d1229 0x11043cac09f0841 0x5940bd86808f4f) (w 0x1ecc237879e8d03 0x5c0c8446f903a 0x3de07b82868323 0x324a3d9c3d30309)) (q (w 0x1f461218009006e 0x353a3eac14f0b89 0x1f463e887d9802e 0x1f743f485850fbd) (w 0x1fa22c2c7e50fc6 0x54e3f287e302a6 0x2f8a15bc2b71799 0x165e5e0859702c6))) (q (q (w 0x69a3fdc43f0395 0x3dc1404843887e 0xbbc1f48b5a81ef 0x1ece17e87b28503) (w 0x21160c0829d01ed 0x12fa038c05500e1 0x29441c848559966 0x21c616b8a8c90db)) (q (w 0x4c2439c1cd177d 0xb8c441488185ce 0xe060ab83809107 0xd5a445cc2d1185) (w 0x1ebc6b243578f5e 0x1f5e17387d68f5f 0x1862447c9cb1575 0x30b43284619985a))))) (q (q (q (q (w 0x164e2cb85928ca3 0x1d7a038c00700e1 0xb940894597828a 0xb9617284908227) (w 0xac20a9c02102a5 0x8408a42b1985a 0x124644684c4822b 0x229211ccc2d0471)) (q (w 0xaea262c1c90b12 0xb8c34942bb8be6 0xb9e17388e885c7 0x32522c4c0211af5) (w 0x38411c43398672 0x16660fc85988473 0x32f2349c2fd0cbd 0xa543c9475f81fa))) (q (q (w 0x22160548884911b 0x22448caa10719 0x32fc21a889b862e 0xc5c582489d87de) (w 0xb2c5bb48a59552 0x222c0668136915f 0x230e2e884c8917f 0x171440584fb0f01)) (q (w 0x202e2478bfa8f03 0x11c2465cd7f0de5 0x1bda474c5c5188a 0x28c408a48ed8ce2) (w 0x4563ef87e10fb6 0x48a479c0990f79 0xce08381030066 0x1322081c1f70239)))) (q (q (q (w 0x6b45a84123852a 0x7240c941f7968a 0x23fe0d189fa8393 0x4ba487c035020d) (w 0x202440b4911920e 0x1ffc41a86631013 0x20d61d38a648cc7 0x1f9a446c88d0f51)) (q (w 0x1f6c3f187eb0982 0x218c41949138fc2 0x238e471812e922b 0x1f7c3ed8d170f95) (w 0x248624487fe923f 0x482260c2950981 0x472090c031121e 0x24843f840338066))) (q (q (w 0x5942628d0e823b 0x295c0048c29104e 0x172411f863b181a 0x18c42e186390b9a) (w 0x173617e8184898b 0x248623e8ba70901 0xd642f788d312d1 0x30242b7492b9352)) (q (w 0xe1c485492f8ace 0x114c14b82989263 0xa5e2be857f0896 0x1404607809d0acd) (w 0x112e1ad8d1e8533 0x31ca229c1950fc1 0x2a43d0457f8912 0x2f0c3f349378f82)))))))) (q (q (q (q (q (q (q (w 0x23ee47d8184928f 0x21ec1f789e91191 0x2d1c4b6893690f7 0x614656841f030a) (w 0x69c1d08c9c9193 0xe44af49378396 0x25a63198840929f 0x13ba082c2330209)) (q (w 0x14144fc47498e92 0xe404e496d85fa 0x25d60dd874e813b 0x26463f387830fc5) (w 0x203a4cdc80b0fc5 0x2054408880112da 0x267e3a28a6692db 0x207a175c2eb0a35))) (q (q (w 0xea48ac7fd122a 0x6e417149a7930a 0xda41b7855a935b 0x6840cd851c86df) (w 0x686483888a8337 0x1eac3d283b109f5 0x241e667877d0342 0x241c3c281a10f3d)) (q (w 0x1e1603c8141199e 0xcac19687190b4d 0x113c086807c865b 0x1c661d88661117a) (w 0x1f0a483cc1f18ad 0x10fc2e2497d92fa 0xe9c676866e9363 0x6ec44149b38262)))) (q (q (q (w 0x2b6419882f29107 0x134433988a8936b 0x13424e4c7b70042 0x846bf49cb8042) (w 0x2756366839093a3 0x2db24ecc5b31529 0x2f6c3a447438e86 0x2e8400447498042)) (q (w 0xcf4485874913b7 0x278617187b693bb 0x15bc56e81b10fb2 0x14bc3f18bd50f62) (w 0x277400480170032 0x1b3461c8bd693bb 0x146c49487e093c7 0x13a436687091872))) (q (q (w 0x14343f18bdb09da 0x242c00389dd0a06 0x1f7402b87690042 0x13b44f187e693cb) (w 0x278e01087dd1016 0x644f18bd90fc5 0x30143b488e7002e 0x25944ee49e79216)) (q (w 0x128457d49dd8a1a 0x1b0c2b8877d0d62 0x22b41a6856d0956 0xe8c01480370fc2) (w 0x173400483a7073e 0x1b7c1e98483071e 0x120423e874b0d9a 0x1d2419e8d7f09da))))) (q (q (q (q (w 0x27944ee87e317b6 0x155c2d987dd13ce 0x30143b484610042 0x262c3a1439f9216) (w 0xe7c1f78a5711ce 0xcf44dc8bd6873f 0x2eca1d1c7df0042 0x161c3a287e1029e)) (q (w 0x18c43f683a30ada 0xb8c3ab81b1158e 0x1ec400b8bd90fc6 0x15c3b480690042) (w 0x542198437073e 0x53e52b83d30032 0x1f821d1c3a315b9 0x26443f5845b1a96))) (q (q (w 0x843ef83a30fce 0x26444cc43a3886e 0xa2c1d187ed18e6 0x262442b863f0b8e) (w 0x10dc1e9814f0f6e 0x1c010843314ae 0x5c00c8bd9002a 0x278c4858069073e)) (q (w 0x1f8c02b890b0ed2 0x53e00b801917b2 0x3841d1c68b0385 0x1e440ef80df165e) (w 0x1f82250c2e30eae 0x26243e545878b2e 0x128409987b701c2 0x165e01084d10ce6)))) (q (q (q (w 0x542ab800b0136 0x1ec43ee814f0f2e 0x5c00c8bd90fc6 0x1f642b0463f8fbe) (w 0x840a3891f1366 0x2fda0a3c7db0ed2 0x108a358c0211336 0x1ac43f0474385ba)) (q (w 0x1b43b487db028e 0x1f8c3ee863f00b2 0x1e5c00b801917b2 0x24a44344147829e) (w 0x50c48f87d90f6e 0x8402c806d0ed2 0x1f7c0a787970fc6 0x10cc22d87eb086e))) (q (q (w 0x645ec8147002a 0x264250463f802e 0x18e44c844a18fbe 0x1f2c17085970176) (w 0x1ec425087b71312 0x2c01085570c7e 0x1f7c0a787970fc6 0x10cc22d87eb086e)) (q (w 0x645ec8147002a 0x171c58f40bb802e 0x31c07087cb146e 0x1b43b487db0de2) (w 0x1e5c003802100b2 0x10dc52b87df029e 0x1f840a380150866 0x244a170c0190176)))))) (q (q (q (q (q (w 0x2ecc31786311b02 0x5421984371082 0x53c01080bb0fc2 0x645ec87d9028e) (w 0x15fc4a344a1802e 0x38442088e31386 0x53c3cb84a10f96 0x5421984370fbe)) (q (w 0x1f840a38a5707a6 0x128601080190176 0x38404a88b311c5 0x15fe1d88d32812b) (w 0x81c10281df0385 0x2cbc37e868b0d2e 0x15fc47181a701be 0x1f643db81711766))) (q (q (w 0x1da45dc80950f96 0xb843d884a100b6 0x10dc1e980bb0fc2 0x1f7c0a3843314ae) (w 0x5400580210aae 0x2f640a787970fc6 0x2c6a04ac0170032 0x10dc19888e3018e)) (q (w 0x299205dc9a90732 0xe641ac847d0906 0x8449587e11352 0x31c22088e2828f) (w 0x2ec41c87dd028e 0x24ac4d487e10732 0x640a787970042 0x110435140bb812a)))) (q (q (q (w 0x1f740a787970042 0x2f6404a8cc713d6 0xb8605d80170032 0x1204250c33d0e91) (w 0xb742e6457f998e 0x12ac07f45978042 0xcf43db84771312 0x15fc06389ef09ba)) (q (w 0x54010859707a6 0x1f743cb87e3002e 0x275a07fc7e1198e 0xcec32385310cf6) (w 0xe641b483270d1a 0x1b2c19e84db08ee 0x19b433789ef0e12 0xfdc2bf8131018e))) (q (q (w 0x155c2d983d3082e 0x1f743cb80130042 0x3fc21b87e10fc6 0x1f6c66389eb05c2) (w 0x2f640a780950176 0x11a07fc0170032 0x11f2193c7970042 0x1f7419380c70942)) (q (w 0x12ac0d0877c864f 0x1edc4c487cb064e 0xb843f080ff0cbe 0x8405d87db13d6) (w 0x1f740a78797002a 0x645ec8095198e 0x12ac09e40bb802e 0xe6424784da81ff))))) (q (q (q (q (w 0x4ca170c0210a02 0x1b7433986cb10da 0x10dc04d84210dc2 0x1f6c4f580ff05c2) (w 0x1f743cb80211256 0x210409d8bd90fc6 0x53c04a8cc70176 0x1f6a05dc0170032)) (q (w 0xcf44b7814f8e92 0xb8605d867f0902 0xe6c27389f709e5 0x1b3436f84db0b9a) (w 0x1f6c26884ed0ce6 0x1f8401487970042 0x1d2c1d68afa864f 0xaec6bf8a6508e2))) (q (q (w 0x51c17a865f0f6e 0x1da45dc856d0ae2 0x1f843f6832700aa 0x120c25584b5063a) (w 0xdc01c8a7b15ce 0x19fc17083d30012 0x1e5c05d80210b66 0xb8628a8413073e)) (q (w 0x1edc3e881a10f95 0x19d40a382f50cbe 0xe7c3cb802100aa 0x12041e982e10efa) (w 0x33402341478072 0x11e3be87970042 0x26343db813d0cbd 0x51c4f580470f96)))) (q (q (q (w 0xdc01c848107a6 0x1454209839f0f2e 0x11e05d800905c2 0x11a0a3c0210341) (w 0x22023c0bb0cfe 0x1f8c28681a192ca 0x2102023c0bb008e 0x11ec048846d01fe)) (q (w 0xe7c3cb802116da 0x19fc02387dd07de 0x2d44bc40478176 0x1f941a2874885c3) (w 0xc0442543278fbe 0xf841ec8c710056 0x9b41c8836f063e 0xd1403d88ab0a0a))) (q (q (w 0x1bac27787170d96 0xef4563407b89da 0x14cc69f439f877e 0x159c327856e875b) (w 0x149c3028b04877b 0x2d0460d82f287c3 0x12864e888d687ef 0x171226ec6391081)) (q (w 0x47a273c02108a2 0x10c512452784c6 0x165e1d387d48aff 0x22302c0ef1991) (w 0x2b1c4c3463f80b6 0x1b43d8464f8fce 0x25ac03587968d17 0x6ec01084ef11b6))))))) (q (q (q (q (q (q (w 0x24413046a38fca 0x25241648cf68d63 0x18c411587ed0d56 0x85435882110512) (w 0x1f9c03587971132 0x13bc46d800b0d46 0x8463f280210f96 0x8440c681810321)) (q (w 0x24345876903fa 0x64605d8aae8303 0x240c08015002e 0x8442687688303) (w 0x18dc2c3421187b6 0x1f443f482110fd6 0x60448587970042 0x1f7c3ee863f070e))) (q (q (w 0x19d448887968423 0x248406380f501f6 0x8410883590fa2 0x1e5a108c63f0302) (w 0x3d407d8675025e 0x17644564215818e 0x105c2f481cb02d6 0x35fc379846d0836)) (q (w 0x19d20b5c48307be 0x1e5c0b586210956 0x11ec03584610042 0x1d341e981b5037a) (w 0x8ac19e85bf02a6 0x19c410a89b71242 0x1414275872f0dee 0x242898a070fc6)))) (q (q (q (w 0x843d887d10fd2 0x1f943ee863f0302 0x28c099416b8422 0xd2c0028089042b) (w 0x17fc127806b0f2e 0x5ac2c287df07b6 0x1cbc50387e30a0a 0x1bdc27586710dd6)) (q (w 0x843e887e90a26 0xa84004800b04d2 0x1f943ee863f0302 0x1b6004806d0422) (w 0x1b2044c60701ed 0x1b7c20f416b800e 0xc4c00b8b568303 0x846003806d0166))) (q (q (w 0x1f843b484bb0fcd 0xb2605989a0849f 0x16c2189c2430b9d 0x8321a5c37b06fe) (w 0xdee0c381c5043e 0xdfe58f8b6f167d 0xb022c2c1610e29 0x245c5918623007a)) (q (w 0x161e17a865e807b 0x2e8a2eccd5113d1 0x634483401b8036 0x188e63585688c0f) (w 0x191433d82e30a11 0x335444c8213042e 0x17743d2463f8376 0x8fc2e7467b8f56))))) (q (q (q (q (w 0x1a8e3628bae8b9f 0x1042358c43f10a1 0x264440441192ca 0x13fc043846a8d8b) (w 0x1b7627686eb01b6 0xcf424188ef0719 0x11da378c48108f6 0x19a419e86f302aa)) (q (w 0x1bc4063812f01a6 0x55614a827481a7 0x1e52378c3a509f5 0x10641c74715888a) (w 0x1e5643183a50e93 0x1f560c381890575 0x68e0d681a30a59 0x32c21dac3b515f9))) (q (q (w 0x4ac651483983e6 0x8343638609043e 0x20e415e412b8312 0x20e60c4820d1946) (w 0xcf43b480c713bd 0x7cc683821d167e 0x174c3f580f71962 0x1e5c275872f0b76)) (q (w 0x8ac4bb8bd50fb6 0x183c5d885031072 0x1f9c0c4820d0042 0x21fa275c1d10256) (w 0xea4296838d0a62 0x240419e87690032 0x31d40f98d07043a 0x1f6c106820f0356)))) (q (q (q (w 0x4ac3f3818912ee 0x248c20541ab83a2 0x1da433a83a90262 0x14c1b987ed05ae) (w 0x154400484eb167e 0x6ac5be8c4f0122 0x2f543f487db0f2e 0x1f9c010824312ee)) (q (w 0x74441c81d10256 0x341c2d682288257 0x2f840c4820d0ada 0x2401c80531946) (w 0x6ac0e980088357 0x21620d5c8f7002a 0x258455743738042 0x2abc05b812b0312))) (q (q (w 0x13ae0958189024a 0x22e22a8c48f0f19 0x4ac27587971562 0x6bc0e344eb8f62) (w 0x624685820d1742 0x5940fa89169073 0x8fc41c81ad03d6 0x6ac0c48bdd0a1a)) (q (w 0xe42d5856a835b 0x180464d80090a9e 0x6b446381891162 0x174c65b41f58256) (w 0x50c3f587ed0262 0x14c31a86310ed2 0x1e5c04880090a9e 0x95c5ea8aaf189e)))))) (q (q (q (q (q (w 0x8ac0c4802102ca 0x4ac0d687e90356 0x148c30584308a9f 0x153c0b182488863) (w 0x231c0d581f50a06 0x2aba0fac12b035a 0x6240fa81d31356 0x2aba0fac1ad0256)) (q (w 0x13ac0fa8d0b10ce 0x62409581ab035a 0xdc4ed412b8f62 0x11b20d5c12b0a26) (w 0x84031879710ea 0x7dc62b82250122 0x6ac106812b0a26 0x2e8400487b10312))) (q (q (w 0x1e320d6c12b0a26 0x1f6c3b481f58d46 0x1514004806700a6 0x145413481ad0be6) (w 0x2f417a88b10a62 0x83c09585131742 0x1ec40c481ab041a 0x1f7404d8260835b)) (q (w 0x1f6c0378b850f2e 0x8743f3876903ea 0x23dc12b8165181a 0x7dc10781ad16fa) (w 0x14c417a81ab041a 0x8428988b1017a 0x1be09587b10312 0x108205ec9770f61)))) (q (q (q (w 0x1bb43be41ab98b2 0x269c3f687df0242 0x2dc0a186310d3e 0x26340b28d1304be) (w 0x30a401b8039043e 0x1da4010879700e6 0x6b600a867f0fb6 0x110c21d83410d75)) (q (w 0x13c442c83cb165a 0x171c00584c50fba 0x20e40d881c70a06 0x8ac12b8c0d041a) (w 0x6b44c488f70f96 0x1f940108531035e 0x1e5c05e87db0256 0x1ec40c4806f17aa))) (q (q (w 0x4520d6c28b0fd6 0x269c4c281210c72 0x97c47b80b70286 0x26340b2823f1a26) (w 0xdc01c8035043e 0x6403988271852 0x1e5c09581ad124e 0x1ec40c4806f17aa)) (q (w 0x3032039c769017a 0x4866518d0b047e 0x1ec4090863500e5 0x24143f0407380de) (w 0x18bc24187eb0c66 0x1f7435487ed0c52 0x170c2e3843103da 0x249c3e58c470d02))))) (q (q (q (q (w 0x643ec88f70a06 0x6c400480151742 0x624010820d1852 0x1bc09587e50f62) (w 0x56c5d741218fce 0x1da43f380210a62 0x249c17a855082b7 0x1ec4010820f02b6)) (q (w 0x2f43ed80730fce 0x1f640ed415b8ed2 0x30a4090800902c6 0x1bc095815b041a) (w 0x1f9c1d487b10312 0x1da405e87db00e6 0x1f7c254847c8243 0x261c0708bb90fda))) (q (q (w 0x19cc38f81330262 0x1f9420586cf1236 0x1f6c1d487970256 0x8403987e7114e) (w 0x8245be867f0122 0xe455187cb1a16 0x2f540908c4f0012 0x1da405e818900de)) (q (w 0x33e43ef415b8f62 0x194413d877d03e2 0x1f9431987ed0ae6 0x11b20d6c7cb0fce) (w 0x56c0b281ad1772 0x8fc048867f0072 0x313c00488a70456 0x4846518b7d1546)))) (q (q (q (w 0x1e5c03987e70752 0x8405e87db17aa 0x1bc09587b10312 0x14c4d540738ed2) (w 0x594037823f11ee 0x1cc3d8821d0442 0x216436f81aa8243 0x4843ee844509da)) (q (w 0x244145829b0fd6 0x59411f88f71946 0x1ec4010821d0442 0x22090c07300de) (w 0x1cc0908c2900b2 0x4ca039c7b10312 0x1aaa090c2b101c2 0x1c1a085c9490216))) (q (q (w 0xcf44df415b888a 0x11f439082c08313 0x1b8c2ae833d0362 0xb3431341ab8ae6) (w 0x71e2e982fa835b 0x300a0edc48f157d 0x141466041ed87ea 0x826402813083e3)) (q (w 0xc9210ec2cd0d1d 0x8cc313876708ca 0x2f643f442578ba6 0x1214243864684bf) (w 0x9ee0dd871284c3 0x1c5c119822d0c7d 0x1344277827b0d2e 0xb365bc87e88563))))))))) (q (q (q (q (q (q (q (q (w 0x2052205c3f710f5 0x108421183db088a 0x2ea4054846e8847 0x4dc44544318f7e) (w 0x1a3209bc0cd027e 0x1f7209fc03b0666 0x7f403943338866 0x11be352813088cb)) (q (w 0x156c45586110bfd 0xd1401084ef0e2e 0x1f940e387e6890f 0x26c3ee41c78fda) (w 0xf6c2e985fe898b 0x36e06d821489d7 0xe3210ac4b10fcd 0x2a9c6aa44b1948e))) (q (q (w 0x19c038454586b6 0x1a3446980650612 0x245c3f4454f912a 0xfbe1f787e88aa3) (w 0x1fa2124c5b30491 0x9043f4423f847e 0x15ae2e587e88483 0x1fa22d5c5c90fd1)) (q (w 0x16cc289450d8a1a 0x170e2e187e88a27 0x91a2e3c5c70fd1 0x16cc1fa42478b66) (w 0xfae1f587e887eb 0xfca1f6c3ed0fd1 0x90c3f443f38b66 0x17262d986bc8487)))) (q (q (q (w 0x14422e5c9850fd1 0x283c3f445118b66 0x18fe53687e88c23 0x1fa2328ca690fd1) (w 0x101c3f446819092 0x17962f287e8880f 0x2ac2347ca6f0fd1 0x2b443f4469f8b66)) (q (w 0x1a9658887e88d47 0x2b52206c40d0fd1 0x9143f446bd8b66 0x1b3e2d98aae848b) (w 0x1fa2376ca3d0fd1 0x16cc5bd45e78bce 0x1c862d98b9e8e0f 0x1fa22f8c5f10fd1))) (q (q (w 0x31f43f448279406 0x212663d87e89073 0x1fa2426cc890fd1 0x221c3f44851933a) (w 0x219e55187e890b3 0x1fa2434cacf0fd1 0x331c3f4486d96ea 0x136626c87e890ff)) (q (w 0x1fa2443c9a50fd1 0x17ac3f448a796da 0x22c666287e88bd7 0x1fa2459ca010fd1) (w 0x1be43f448b994e6 0x231e59187e88df3 0x223a46bc5b31625 0x16cc38d488f8b66))))) (q (q (q (q (w 0x23be2d98b8e8e37 0x2dfa444c5b31111 0x16cc19c48f78b66 0x240662687e88673) (w 0x30aa483cc110fd1 0x16cc6b849178b66 0xee01d87e8923f 0x1fa2491c9bd0fd1)) (q (w 0x35e43f44927941a 0x35e2d980d69257 0xd8a4b0c98d0fd1 0x16cc55e43638b66) (w 0xeee1dd87e892ef 0x164a4bccacb0fd1 0x1f443f445938b66 0x1b5e2d986d68fa3))) (q (q (w 0x1fa20a9c5b302a5 0x21843f4407f80fe 0x26162d98b0290c3 0x1d0244ec89d0fd1) (w 0x1f643f447418b66 0x24862d989208fb3 0x1fa243dc87b0fd1 0x16cc4cf4989934e)) (q (w 0xf601e87e89317 0x1fa22e7c5cf0fd1 0x11c3f443f787ee 0x25604a87e8808f) (w 0x1fa24c6c5b31875 0xc4c3f445d98bb2 0x2ee05d87e88627 0x1ba088c5b30221)))) (q (q (q (w 0x16cc0f6406f8b66 0x102e20587e883db 0x31209fc13f0fd1 0x2a143ed40c59076) (w 0x216a2d9c7e30fbe 0x250a24ac021092a 0x20d43ed47e987de 0x216e0a4877c906b)) (q (w 0x33aa4c8c3750f71 0x1fdc4ccc4ef0a0a 0x1f0a4cdc0210fea 0x41c08f49919322) (w 0x26762998c3e820f 0x267e3db823302a5 0x1f8c3f28d3f0f6d 0x269611989489343))) (q (q (w 0x2c22461c8c317d5 0x8ac5f542dd85ba 0xcce17a8332934f 0x826334891b0411) (w 0x2ec24d9cbb11491 0x7140c949b98a1a 0xeac21349bd82be 0x9cc0bb8270884f)) (q (w 0x1f846028d6282ef 0x26fe62a87e084e7 0x270e2838ccd0b75 0x1e3428c852d0fc5) (w 0x1a5c3668531018a 0x8426884ed034a 0xea43d8859d158e 0x5c00c80c58ed2)))))) (q (q (q (q (q (w 0x696485805717aa 0xe342b885591345 0x1c7c36682030b4a 0x13446bf84ed0d2e) (w 0x1ec42ce8ac70042 0xdc02887690752 0x2f540d280090072 0x246442a41a59216)) (q (w 0x39e07381308a33 0x150242ac5d1134d 0xca4125470f8e1e 0xc161ed83048497) (w 0x12f24d1c2f50f19 0xb7440b8815052a 0x290c3f049a7813e 0x1ec24ebc7df07b6))) (q (q (w 0xf6c19249dd97aa 0x71e0e387ea93bf 0xc924c0c9810fd9 0xf6c3b380230c26) (w 0x15cc4cc46138466 0x27962558b3693c7 0x23da4c6c0b31319 0x2b8c5dc48f78166)) (q (w 0x27be5a4841e93cf 0xd4e4a783530ca9 0x253e21288bb15c5 0x2104236c02108d9) (w 0x1e5c1cb80910bde 0x4ec08d867493e7 0x253c01a80310d3a 0x244f984050812)))) (q (q (q (w 0x21f234ec4251176 0x1a7634e84251176 0x293c27f487d80da 0x2dc43e494f8042) (w 0x10a400e469d8d3a 0x26c43f5401d8d3a 0x26043e544298fc2 0x19ec1d8879e8d3b)) (q (w 0x19ee3d187630f4a 0x2d205cc01d0171 0x2e4212801d15c2 0x2d64e48796803b) (w 0x761c3890b0039 0x220a05cc15b0fd5 0x20643e7881d0432 0x1a5c3df881b0ede))) (q (q (w 0xea0adc4d114ca 0x7fc4b543f587ea 0x327c33541198232 0x10965b584d083ff) (w 0x134601089a70f6d 0x15aa0aac09f02a9 0x1ea2335c55d0a06 0x12c41c747638c6a)) (q (w 0x1e7c0a087fa8963 0xa6c64580f68283 0x434020429b82c6 0x1984338807d025e) (w 0x15d435d865b09da 0xcb41fe85a50aee 0x2fc39540418432 0x86425d841d0082))))) (q (q (q (q (w 0x746ab40419196 0x2fe22b807d9436 0x102a086cad90ca9 0x29f442482f3081e) (w 0x432196c50d0ca2 0x4361ac807d0622 0x2ec2205c45b00f9 0x7dc0b2440f8c5e)) (q (w 0x26e40e885eb17ce 0xed43a244bb8a1a 0x1f441f88d4876b 0x169654b80088aef) (w 0x17ae0c38cdd0011 0xa6e14d884502c9 0x2da417783f10c7d 0x18e431b83e10d4a))) (q (q (w 0x18cc003825f0a1a 0xf844b28b688ca3 0x196e286825f0c72 0x1a8c30e820b0ad1) (w 0x18dc2aa82ed05de 0x97c34081a90c72 0x196c328850d031e 0x1a94177863e8417)) (q (w 0x96c5df858d0c6e 0x6a428685ab169a 0x96e2a8825f0d02 0x59431b8bbf0d49) (w 0x143417783eb0b9e 0x96c12f86810352 0x18742b5458d8416 0x308c219854b04fa)))) (q (q (q (w 0x96c2c683f105e6 0x14342a8837907ee 0x96e105868104be 0x308c2aa82ed0dd9) (w 0x8fc45988b9080e 0x96c01f868f125e 0x97c34081a90a1a 0x194400441a98416)) (q (w 0x18dc31f41a98352 0xbcc18683f10c66 0x82e0d4850d06f2 0x7c004835d104d) (w 0x166c0af8c570aaa 0xfac31c801f8a1a 0x6a41bc88c70aa2 0x18dc286820b05de))) (q (q (w 0x9f44d9886c84b7 0x57c2178c570aaa 0x154431c859b003e 0x6a41bc83f7118e) (w 0x1434105840705de 0x7e319825b0c6e 0x18dc31f889b07e1 0x1a3c01f86330352)) (q (w 0xe5450a403f803e 0x1434347803f05e2 0x18e4376403f8352 0xfc2b1863305e2) (w 0xc5c0d0401f803e 0x143431b863f07e2 0x7e00f86330352 0x320201fc0df025d))))))) (q (q (q (q (q (q (w 0x2ca449341a98126 0x8439683ca8417 0x7cc113425b8aae 0x2ec2874227804e) (w 0x17c40408b0f0a5a 0x222400b80130032 0x3d407882b50012 0x89c0b0815f05b2)) (q (w 0x116c02582ed03fa 0x2ee31c863302ae 0x29540b083c5004d 0x7f40ab86390176) (w 0x9e02582f105da 0x140205dcb870579 0xdf44f6425f8956 0x2213eca3f06b2))) (q (q (w 0xbc60ea81cd1916 0x172a1aec3e905e5 0xd744cb437986b2 0x7260af81c886bb) (w 0x50e3b481430f2d 0xbd418886ff0fb9 0x21ec4ca874486fb 0x14345d0439587de)) (q (w 0x10d20d0c50d0342 0x2a4c18b83e10b8e 0x146c19085f687c3 0x8424743f18a72) (w 0x8ac2e8856a87ef 0x10ec4dd86da891f 0x13e228dc0210886 0x33fc1304539874e)))) (q (q (q (w 0x11c433883a1007e 0x152e01084ed0b8a 0x138c130832103b5 0x31d432e44e38042) (w 0x2e64538455582ca 0x1543a283348ac7 0xe3a19ac3970856 0x7543a3458d87ee)) (q (w 0x17160fe86a08b57 0x19222e7c9551421 0x284413b8ccd02ea 0x26a20bac0210152) (w 0x1b3425845878b0e 0x2972276c02109da 0xe64276461d87a6 0x840b8815489db))) (q (q (w 0x132601084c88c7f 0x80a102c0210409 0x8410342038042 0x4c60108130840f) (w 0x4ca097c021025d 0x8413a41338042 0x9c6010827084eb 0x11c213bc02104ed)) (q (w 0x8425e44718042 0x194601089c0897b 0x131a261c0210985 0x8461a44c78042) (w 0x19760108a5a8cb7 0x13ba274c02109d1 0x8445544ef8042 0x1a0601089f68cc3))))) (q (q (q (q (w 0x1d7227fc02109fd 0x845a9468f8042 0x177601085dc8d43 0x17fa2f4c0210bd1) (w 0x8453245ff8042 0x180e01086028d4b 0x187a376c02112b5 0x84313461f8042)) (q (w 0x1a5601086948c4f 0x137a36dc0210db5 0x843a644df8042 0x80601082008e57) (w 0x1e0a34dc0210d35 0x843c447478042 0x1d7601087d28e9b 0x30623b7c02110bd))) (q (q (w 0x8443147838042 0x1f3e0108bb28f13 0x8a0cbc021032d 0x8448240238042) (w 0x135601084d48fa7 0x13f2294c0210a51 0x8417b44fd8042 0xbee01082fa85ef)) (q (w 0xdd21e5c0210795 0x8427d43758042 0x13de01084f689f7 0x1d4a374c0210dd1) (w 0x843b547538042 0x1e0601087808ed7 0xc9240ec02111d1 0x8440543258042)))) (q (q (q (w 0x209e01088e29017 0x48a41fc0211229 0x8403d41238042 0xef601083bc80f7) (w 0x34a2cbc0210b2d 0x8436e40d38042 0x1bc601086f08dbb 0xac2090c0210241)) (q (w 0x8436442b18042 0x95e01082568d93 0x11ba422c0211221 0x840ed446f8042) (w 0x13ae01084ea83b7 0x26c23cac0210f29 0x8406d48498042 0x10a6010842881b7))) (q (q (w 0x109233dc0210cf5 0x8441a44258042 0x8260108208906b 0x6b242fc02113c5) (w 0x843a141ad8042 0x56e010815a8e87 0xd82249c0210925 0x844cc43618042)) (q (w 0x21b601088c290c7 0x264243ec02112ad 0x840e3489b8042 0x5de0108176838f) (w 0x39a309c0210c25 0x840aa40e78042 0x106010804082ab 0xb7201fc021007d)))))) (q (q (q (q (q (w 0x844ef42dd8042 0x132442a84c28043 0x22ae1648bec90ab 0xf21fac3f517c9) (w 0x53438c403d83aa 0x6bc1248284829b 0x1f820d7c33702c2 0x1da43f287970082)) (q (w 0x1df40dd81368083 0x1da43f287970f96 0x2d54185844b0d3a 0x15403287d1118e) (w 0x12041f68655006e 0x4de1ad80670f62 0x51e3e581470ef9 0x4dc31242858f2e))) (q (q (w 0x11042384137800e 0x172c3ee847d0906 0x1f9219bc7e106b6 0xd8432b874b055e) (w 0x1a7406689cb13a2 0x12ac25488ad0efa 0x11f4241846109c2 0x1f2c032879706b6)) (q (w 0x4de09b87e70fa2 0x4dc3f08145066d 0x1c209bc0650f2e 0xd409b41458616) (w 0x59c5c28920826f 0x1ec409b803510fa 0xd6c03389cb0d2e 0x1f2c09b85130fca)))) (q (q (q (w 0xd4c2018b60855f 0xaba19bc31100fa 0xabe09b8337123e 0x21d409880910e41) (w 0x19c37b86710f2e 0xabc02a813700ca 0x57c2a9893886a7 0xb041628b6f16e2)) (q (w 0x74553803706ba 0x1bec31a847d12be 0xabc1a9891f01fa 0x2482157c13706b6) (w 0x25942888337006a 0xabe09b835b055e 0xcde02a80650ce9 0xa1619b80650509))) (q (q (w 0x151417683090669 0x228c1cb433586b6 0xcd400e88ee866f 0xd6c4908137000e) (w 0x13521a9c0f3026e 0xd6c490435d80aa 0x135614280f3026e 0xa0c08f82590491)) (q (w 0x144c56b860b02b2 0x100c53d85ef003a 0xcd402a803100ca 0x135403e857711aa) (w 0xa14079806706a6 0x566157813706b6 0x1da402083b10fc1 0x279c020c7e70f62))))) (q (q (q (q (w 0x194014854f00aa 0x15dc0038c5f055e 0xd6c23e8137123e 0x566033815901fa) (w 0x742568cd1066d 0x2484240847d0502 0xd40ac813706b6 0x1f2c3b387b6826f)) (q (w 0x1efc227876482b3 0x10c43cf42498f8a 0x1545dc42598f62 0x12ac44a428180ca) (w 0x19402a86750502 0x1a3446981448503 0x1d5c3d0414580ce 0x1eda142c793193e))) (q (q (w 0xa141e982f50cbe 0x1f7431c848100e2 0x19c3d8813706b6 0x514469828100aa) (w 0x234c4c180651206 0x1c61ad89030d1a 0xe5c1cc89d902b5 0xfa401b80550caa)) (q (w 0x120c2bb851112ca 0x1c41ad85cb08fa 0x4dc03387b10502 0x1540148040828b) (w 0x2594038828100ca 0xd6c2e580670a22 0x1ae434e86268083 0x19c4241876b0c6a)))) (q (q (q (w 0x27644e586570dee 0x3344184844b0082 0x15dc2888965028a 0x19c3d8813708fa) (w 0x172c1408065006e 0x1dc2020c3e906b6 0x1541ae8c9f0232 0x104240411980ca)) (q (w 0x2a40a0404186b6 0x195c0c286b911f2 0x272c3a186df117a 0x1ed20a0c7dd0dee) (w 0x7fa0a2c7650f0a 0x18d40a284910cbe 0xbd4185844b0282 0x15403387b10776))) (q (q (w 0x1f74038828100ca 0xf4c0208921026e 0xd6c240847d0906 0x23e432f87968283) (w 0x195417a8635030a 0x1b7c34b81290232 0x19c3d886f71396 0x1f74038828100ca)) (q (w 0x10141e981370082 0x4661ad848108fa 0x4641dd8b550281 0x1044908067026e) (w 0xd6c240847d080a 0x21ac073879e8233 0xa0431787bb184a 0x19409b87dd00e2)))))))) (q (q (q (q (q (q (q (w 0xd6c24083d30082 0x1f141b087c281cf 0xb0405482c70f92 0x11c20a0c03708da) (w 0xbd431a865f11f2 0x1c414081410caa 0x120c1e980410fba 0x39c08c847d080a)) (q (w 0x39e09b835b0902 0x1efc08cc0a908d9 0x1f74038828101ce 0x21ba073c1370082) (w 0x11c4352843f0ec6 0x19402a80e70f3e 0x1043ee80710502 0x39e1ad847d0906))) (q (q (w 0x1f1c47c88fb0ff5 0x19542c382f50c6a 0x39c3cb87dd076e 0xf4c23e8483080a) (w 0xa0403880410902 0x5061ad813700ca 0x161c5798399113d 0xec410c8ae4828b)) (q (w 0x5143b287c50492 0x15c43ee87b10282 0x39c01b856d0f2e 0x12041e9847d0906) (w 0x19414080710082 0xd6c09b806700aa 0x9641db85868283 0x231c3cb81410f7e)))) (q (q (q (w 0x24841e9840501ce 0x1043ee848108fa 0xdc032828100e2 0x19c09b835b00aa) (w 0x1dec27d87aa8083 0xd402040718f3e 0x69a073c0090083 0xfbc23d41379886)) (q (w 0x5161fb86628283 0x2f220adca7f071d 0xd14638855b03c6 0x7fe426886083c7) (w 0x130c37b85b50301 0x48e14a809f0246 0x80438f85170b45 0x11143a3418193a2))) (q (q (w 0x1f9c5fd87688433 0x23b409942498fc6 0xa0604d846c84b3 0x64600a81870321) (w 0x22d436380bb02c9 0x144205dc18706f6 0x1f643198bb108ca 0x6440e880150176)) (q (w 0x64636f86f68177 0xab20dfc349037d 0x8a142c2ab0056 0xe9406942ad8906) (w 0xc2e2b98374855f 0xcd617e89d50ded 0x26d20e9c1d31a51 0x16ea19bc07d14c2))))) (q (q (q (q (w 0xdac35243498a2e 0x1bdc366839b071a 0x24e049864886a7 0x1f2a1adc3010721) (w 0xe321aec7df01c2 0x111c323436188ce 0x19c401f8cff0a96 0xc5c297436b8dee)) (q (w 0x6e44a5437b831a 0x234451341b98366 0x5243c543b788aa 0x4143be43bb8eea) (w 0xfde32086be820b 0x101625e8c6f0e79 0x572218c09104e9 0xe2c3f2444b99b6))) (q (q (w 0x1f7c3f08769012a 0x10cc4c284348717 0x36041b987ea889f 0x1884296845b0a62) (w 0x2aa421b8057002e 0xad46ba4465862e 0x63434f81390512 0x2bc09d844f08ca)) (q (w 0x6941dd42b5862e 0x4e431080ed0c72 0xeee057813b00ae 0x1f7c3f283a90c31) (w 0x242c3e587690fce 0x18e43d88465958e 0xeec02b862100d2 0x10d41f781a10777)))) (q (q (q (w 0xad615a80af062e 0x6c444483550add 0x1a5c31c8ac70406 0x10d631087451396) (w 0x5c05786cf0251 0x2b1c54380690f62 0x272c34b80af0c72 0x1a43d88511086a)) (q (w 0x188409d80191556 0x4a644482b500ae 0xeea21ac85b0ed1 0x184204ac129012a) (w 0xe5422d84550a1e 0x25444383ef08b2 0x4a402b86210c66 0x210404ac0af056a))) (q (q (w 0x24ca07fc09501fe 0xf143d8808f004e 0x115431c808100b2 0x4f40a187450096) (w 0x25409d80ff0a02 0x12c293838081ff 0x210400980fe8253 0x7b409f40ff812a)) (q (w 0xc3c012833b15c2 0x140425b8b31155a 0x25409d88410286 0x9604a813d01fe) (w 0xf14013808f0701 0x115404080590f62 0x18e40a1804b11a2 0x4ec42080250e8a)))))) (q (q (q (q (q (w 0x4e0098095027a 0xe6421982f50b19 0x1cb424340258026 0x144c00d87df0fca) (w 0x17fc2e987ea804f 0x9401381510a06 0xfa41f5840903f6 0x1f6c3f689e907a6)) (q (w 0xf2459884550c66 0xf1c60383c3077e 0x4ec09e81430c6e 0x2544208013012a) (w 0xd5a012c0090027 0x10c08d857f0812 0x940798a7b0286 0x4f4420813b0956))) (q (q (w 0x20600988e6804f 0x240a480510ed1 0x11ca04ac0130efa 0x20404a80090956) (w 0x14431040818026 0x9c0408025012b 0x14441d483bc804f 0x1f6c01c84651316)) (q (w 0x1943d8883b0076 0x1da43f3800900c6 0x140421a8b310026 0x18e09d87450c72) (w 0x240758045076d 0x4c09d84b90a02 0xe0a022c43500c6 0x19401884f50c72)))) (q (q (q (w 0x11409d802501d6 0x1161398027086a 0x1df43f581ad0fd9 0x14401240638f96) (w 0x5440e34045808a 0x7ec08d82c70b92 0x300c1f584090066 0x11409e80270276)) (q (w 0x71c09087e48067 0x14543cb87cb0fbe 0x10bc4f8893d0122 0xb1c131840905b2) (w 0x14c08f811b0f62 0xcc134890f0726 0x18cc25b86370086 0x114013813b027a))) (q (q (w 0x1d1460383c70792 0x1140a180250786 0x1961f5842a8067 0xce02280331081) (w 0x50a040c0451081 0xcc04080eb877e 0x742154033808a 0x1ec2040c97f0612)) (q (w 0x31c2fd40f380c2 0x5840af82d881ff 0x1540838061044e 0x48617684b90096) (w 0x1d1428080811661 0x4f431986390242 0x9c09d81431082 0x1f8a09fc033008a))))) (q (q (q (q (w 0x5262e985f71252 0x120c3ef8d8d1801 0x30c2808d411a5e 0x1bac39f8149086e) (w 0x4ec2e986f713a2 0x4a404740c38c72 0x1d14025890f0236 0x30c01d850108aa)) (q (w 0x18cc3f687db004e 0x50c09e813b0066 0x1143f5813f1082 0x30e2bf811a811f) (w 0x1d140258009121e 0x4c01d850108aa 0x4ec019813f004e 0x1144208143027a))) (q (q (w 0x120c2b885288253 0x52421b85010532 0x4a428889d10e7e 0x18cc3f687eb011e) (w 0x114013813b1082 0x2102047c13f0066 0x11404781298c6e 0xec088813c811f)) (q (w 0x114013813b0a02 0x4fe047807d0066 0x30a0a4c2250f61 0x1cc6c04035806a) (w 0xe140fc859482a3 0x54425e801f06ce 0xd4083807703fa 0x234402586390242)))) (q (q (q (w 0x1fb43f5843708aa 0x18dc319813f0e8a 0x23c420813d0286 0x4ec01380450066) (w 0x120c31340138026 0x115446880c2804f 0x102460340338086 0xfd201ac5010236)) (q (w 0x2cc425584b70102 0x1ec3f24035806a 0xec28887e30ade 0xc3404e80370fb6) (w 0x10ac2418b310102 0xcc01a89e50fbe 0x4c09d80f10086 0x210409e80250286))) (q (q (w 0xefc2c687da806f 0xbd401b85010732 0x10c01980350856 0x4ec09e814301e2) (w 0x4e01288410026 0x4c012c1a50fcd 0x4e00982730c72 0x1f6c4a3815b0f11)) (q (w 0x1bdc36680130fc2 0x13940f2861a8067 0x1adc2d085a302ba 0xd62ed8a9d0b02) (w 0xd41d787010fa5 0x1cfc149828f0bee 0x27441b988fd0e3e 0x65a01ac43f0b06))))))) (q (q (q (q (w 0xd3201bc4ff14a6 0x13fa021c6430d86 0xb41e5404586d6 0x8cc13b404b8056) (w 0x1ee10f87b080ef 0x1ec2040c1c50f61 0x2d43f0408f84ce 0x82c1698926813b)) (q (w 0x192c624824a816b 0x12ec3d840c3909e 0xc1433e826081e3 0x128436f8893063e) (w 0x1e72083c6f708e2 0x1e6c3d087990d1e 0xe8436983e68237 0x23ac365852b092e))) (q (q (w 0x13a427784710942 0x4fe04f84fc8243 0x2e5a0a8c9171ad9 0x56e29885fd10ca) (w 0x30da03bc0a900ed 0x87c4de4161874a 0x6b61d784a0834b 0x1f9c3b489a30189)) (q (w 0x8140b386f70d9a 0x272c34b87b1158e 0x49c1568500818b 0x4ec4498743086e) (w 0x7161ed86f70dbe 0x13da0f6c6730261 0x2bc403841fb874a 0x82e67f84e280e3)))) (q (q (w 0xd9210fc35d1089 0x59c43e422586ee 0x59c0ad42278a5e 0x1f45c28ad7086e) (w 0x92e03e87dc82b7 0xed2131c437087e 0x1f7a133c07d0622 0x121425842999aee)) (w 0xab600987dd074a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(2,17531416866987303042629638),(9,1761313),(13,127008760848519),(14,14161666199),(15,1058472921126355058),(16,522480784801194034),(17,517964540790104090),(18,1966239),(19,995364245246730300),(25,8855446079908441407601),(26,309521583996820999609073983521),(27,65289926773522866186215450),(29,995415378846400626),(30,9335110974215608688754),(31,1288079523354763275),(32,14698537099),(33,32039854976035745423245318),(34,20106541055307373028807192243696033818),(35,15772377202),(36,8633859946850014077069),(37,58830448975883),(39,12765664862997775466522),(49,9298276008122253205596),(50,972895731307823218),(54,117661637206154),(55,127005874872366),(56,5111761499046524597998770563842078),(57,15503646766),(58,9150638968851158327395),(59,93695994163116321102151711),(61,132503030833198),(62,127008090284239),(63,842273745968218226),(64,102815948431406),(68,1121524412870746278),(71,1121523314097201198),(73,1823974893058867206),(74,123155973759009),(78,15033876638),(90,6899870505871676227698),(91,117658348609675),(92,136345280888854),(93,1058469619772547207),(94,1695790),(95,1121523315238363340),(97,32702370422052108271164855555639993704510256136198),(98,131953073455183),(105,66196436693305054948753439),(106,1139513521673158810),(107,9298276019114752237646),(109,1288079527045750803),(113,1824007880823758854),(114,911193692718559914615343013959),(115,14698537094),(117,1013424829016293409),(120,8855495628299160141870),(121,13892722734),(123,1121499123901980838),(127,698121168120897578),(129,623988277582909994478114914452),(130,47152719195987748139262007),(131,284757040223115862520848039968),(133,3947868971642803986461),(134,8892389116448727556303),(136,8523409193480435769459),(137,2066283055127843823638),(138,70730425570698807533109279),(139,12214525975),(140,47832447057951),(141,569518312424578215683681878046),(142,9298140911124588765262),(144,2535583480105187805648709883576352),(145,544998782736719927),(148,16711401505),(149,129208119910446),(150,309514329630138465305336471574),(151,157232310509594),(152,157232310509590),(153,157232243359766),(154,12765664863547799822362),(155,871585957584250580057897762848),(158,10604478497),(159,463919145969901623),(160,990912328974418034),(161,10604380193),(162,76171182126842491329691772),(163,102265050628127),(164,132503030603822),(165,103367400792108542871592982),(166,129661463554705191426285585),(167,126458200178762),(168,614090803558139171936910303347),(169,1053968764427460658),(170,1396182410777255974),(172,837769593967050778),(173,4685796232328693161147684136353847),(174,222104838832168),(176,100949475365906288218857503),(181,117661637206151),(182,13208413748962376736809),(186,51509958133631061579194132508788801546),(187,767611684168065468537604784168),(192,34156139364758386114945066),(194,1540279456911474758),(196,7505387883296789250697935456788507),(199,8523413684433464967302),(200,343),(201,8486322025807343861928),(202,1117019163707097185),(203,50583642456090),(205,1612345298024603689),(208,15772475506),(209,127006882013353),(210,8892366574258851537069),(211,1585320401054597152),(212,224852208443402),(213,7708211984171665776226566818062434),(214,508960090112991264),(215,5030631863352111817015977063923827),(220,17833574512392270791196678),(223,13355924648407215857675),(226,557135886064202096774431907871),(227,9298276037814301646908),(228,8671005642625155195053),(229,1585320401323098144),(233,1062978719373975691),(237,481935193277063238),(241,60149737269758787654810196241998233606),(243,61147003124512628533347499552801423432),(244,7707625169460437423097580949741640),(245,98967926169768),(246,238046415151126),(247,990912328102273183),(248,896306371617738378730550288463),(250,4169432578455012507665),(251,1040455770481967273),(253,34156102471269142070222927),(255,846779546632380530),(256,26391433527334),(257,166029477404714),(258,166029477404710),(259,166029410254886),(260,124829560836968210466340895),(261,17780392067639157665472765989098807306),(264,136903090692231),(266,13208949747138566045766),(268,544997684231725112),(270,562982392370012186),(271,119859249938463),(274,8634071641874446803142),(275,91282422794588931121176623),(283,1035945570160394329),(284,52178324404540922302229504235372142623),(285,34456525915544702910005266),(287,100617462112370),(288,102816485367922),(289,102816619585650),(290,8338914727845095194738),(291,100067639189619),(292,12323506031602050981967),(293,127008090218582),(295,12987588814957059964960),(299,37783396492986988374745143),(300,2080587798),(301,1035891143395065898),(302,1540297598853333023),(303,8302021240248908120221),(304,1747449987975569480),(305,1040445321497026649),(307,1058472921126330575),(310,12765628834750780792858),(312,1396146674501828646),(313,15033688097),(314,1396146674501730326),(315,1396146124410372118),(316,103915929870504),(317,37782879731931553494065183),(318,76171182131347190535807111),(320,5838733343),(322,1414163272303001611),(331,4612231016112022298681),(332,119850727112735),(333,1121499123834781831),(341,1414163272303001642),(342,826978101976125372004879835154),(343,66196436765371994835517471),(344,37783101309035419481268255),(347,851283145722814619),(349,1035928528602734689),(356,968389382498607239),(358,1017933926738837618),(366,517963990832963606),(367,1558296054712582170),(368,69521167673662056313372806),(369,56628540203050),(370,15090724712026558685213),(371,279803768576604364068803043350),(373,7261360160768925175141195976376392),(376,8670811988941159620775),(379,37783175096029308653264927),(380,9150666050926625734753),(381,563013732679901244),(389,4612194984015260409898),(393,8338910223695779127410),(401,1657386792527667271),(402,63779392602162),(403,1053968771273375823),(406,8892389116448727556210),(407,127007620407462),(408,1058466323519627465),(409,118757322833991),(410,56630687948874),(411,74962071826276326244540623),(412,5030631863352923613366808732680307),(420,111829918476949987696984103),(421,1085495068377850032),(423,2039904),(425,53331616178208),(427,1053963273782313099),(429,1504258905692782599),(430,119859249930267),(432,12322843926036474355739),(433,70730241085243671794761843),(434,8634058125577939419334),(439,1630361895557537869),(441,66527433523256),(442,486447589735653418),(444,8670956121173276180594),(445,1040455773166428295),(446,8523328116583991533599),(447,76170997447705630625464474),(453,100953571061030450631688271),(454,183623811194954),(455,183623811194950),(456,183623744045126),(463,1013424829015400495),(465,14905446625006609326090),(470,886401642377635721902182293551),(473,29017319088589939268976656),(485,58830449360938),(486,1080987069898670224),(487,12987016787981905813536),(488,1058470171138973835),(496,72544072541012140537995378),(498,34457559077345613054541842),(501,118211795902578),(502,120410819158130),(503,120410953375858),(504,113652235457531251960594505),(505,117661972979827),(507,179771359182854),(508,28110587807869520008265734),(514,6288079354822128305727094372368439),(515,124259109585010),(517,1121523315909517519),(518,124259378307186),(519,9187559541825710022831),(520,8670987648569691291822),(526,1585320401323032608),(527,1540279456911474710),(528,1540279456911376406),(529,103372308143959300899389462),(530,3221610538),(531,12987016787981905887309),(532,1117015858729320480),(534,16644513965),(536,1396198901371297830),(548,224306882355276),(549,37782510950181812616658984),(551,981902929555538035),(553,1117019166458962054),(555,136903762043084),(556,1013431426891849943),(558,12987016787981637378080),(564,111829881506892948152139803),(565,1558295504352788506),(566,2147737622),(567,2029367048982287867926),(568,53332488683552),(570,1058466873409667279),(575,986403780672307293),(581,104576326593708772664172570),(583,124252666609715),(585,563003285842821152),(586,4612167953620597448730),(590,1837521980522823709),(592,53332220182560),(593,37480131907821365445066780),(600,100948663637102303665315858),(607,123155906789409),(608,36574175471427284128686112),(609,30790016974870),(610,14361550871),(611,66526292402226),(612,66528238829624),(613,76170591763467142023053466),(614,284755528881373903497283764246),(615,7140032177226189398194071995605024),(616,76171477202666979987226711),(617,1302544),(619,11585037196439035723823),(620,8338770595064497520754),(621,1504258906229702735),(622,16174530593),(623,43432857034778),(627,66526963695648),(628,420),(629,4612231017210795745367),(630,7711148898211076890642),(631,424),(632,32438948806682),(633,1837521980254511180),(636,1585320400987488288),(638,463919145969901590),(639,17594266632214),(646,129208120270962),(648,15436898419),(649,15705333875),(652,9335038905074752634913),(653,299608995853370561062601113606),(656,13208332681418425950255),(660,563016481593196636),(661,1504253408134668358),(668,12986944724889436946449),(671,4237642543515028428393852329292736487647207468),(672,931039717331005828323848421448),(673,297137346941367964621597106216),(680,1062978720179241074),(682,9334894775044209459368),(688,100061396852759),(689,1040449724912812182),(693,134155586650226),(699,1040453024387555530),(705,416),(706,131953543487632),(708,136351656067094),(709,9335110971468507898056),(710,5369356358),(711,3383355),(712,12986944727088460570656),(713,72544293987523164351414387),(715,53332220174353),(716,1135037413930401981),(722,1058449279075721350),(725,9298240006267967332491),(729,109416273159295822887477290),(731,15032655903),(734,13651153631026661310514),(736,1044962121572802695),(737,134705409581170),(738,8486326530504804843567),(739,124808731189362),(741,986406529451376754),(742,12618036865563303231567),(743,299616551602849651702133833759),(748,76171477238713925323776114),(750,563012083009781840),(752,931043344219167655751412547668),(753,921139219441970303187357958226),(754,1121520566459342962),(755,1121520564580032626),(756,517972787932479526),(757,8670987648568080588967),(758,136355885244595),(760,9298276030114096889970),(765,517946396431958042),(767,63779392733266),(768,1040455773166362759),(769,544999334170386520),(770,986376289995956359),(771,74962256293718160435232903),(772,1085494515534741673),(776,9298276030116244635762),(777,37783175023969513712836634),(782,1666456670857748530),(783,68727262249052),(784,15033565217),(785,9298240006267967348906),(786,132506587684998),(787,563016481593065532),(789,355814610286411807),(790,34155991763778151360233489),(798,213856219643910),(799,11437526317885521584175),(802,213308745809960),(803,213310893555784),(804,222652312666118),(805,224851335921670),(806,224853617901608),(807,111230030490288337657135151),(808,563003285842886688),(809,3481969),(811,3547451),(812,1139531115805499549),(813,43435675926559),(814,508960090381549647),(816,481935743771099215),(818,940910601039015841510602686524),(819,3350811),(820,3383583),(821,109416789487935323655462954),(824,3514655),(825,3547423),(827,218256548134952),(828,220455571390504),(829,623994323983093655983325249566),(831,1269894),(832,15090724729618744729610),(834,3350823),(835,3186987),(837,13892640814),(838,123709890977992),(839,4243215057748501389391),(840,118211594494102),(841,31133049957884130555592735),(842,4612194984014454849553),(843,3547439),(844,3473467),(845,307045703955184262902547415072),(846,138550948626493),(847,8523233532200489115763),(848,1288079523354763293),(849,9003029041347177382002),(850,53332488618016),(851,3547447),(852,4612194984015730008106),(853,481918149437308975),(854,1693419988130209847),(855,10551929453568162258970),(856,106390084357094681826557981),(857,195168951697480),(858,3285347),(861,224306009833544),(862,623994324019996184869802205299),(866,1288059733152104479),(867,72844680538322124993282214),(868,4612194984015663063088),(869,3481935),(870,3514703),(872,7018560508610361091499881717309471),(875,7505070978810781986970028349177906),(876,1035951070201561121),(877,50033081270342),(878,409868250168680467),(879,3514711),(881,13356005721448725102666),(882,8634112177563386011744),(883,1974392),(884,66194370657973198062354454),(885,3514715),(886,544992735355396134),(887,222108463186019),(888,4612194978516896579613),(890,9298167939323516395550),(891,428),(892,1032495794575179479632694444058),(895,396364600662482975),(899,6899902034917157068915),(900,3449191),(901,3481959),(903,1000369195234265582234898202696),(905,37781108826483329887191071),(906,1540297598853234743),(907,3481963),(909,846820507706404471567714803734),(910,1824024375511933004),(912,8486340044054076768371),(913,927828387811295254),(914,65289927034732198289334346),(915,109411771653779054783848495),(916,86871552294938),(917,517972787932512298),(918,128658296430691),(919,3416435),(920,3449203),(921,1080987069696835665),(922,1008927825250754704),(925,846779546028187782),(926,11437499272096421175318),(928,70730646661362233630933022),(929,47834259308566),(931,544997684231733304),(932,12322825909438941618199),(934,563013732679901276),(935,32989308600346),(936,102816753819802),(937,37782510941182860168790047),(938,1062978719843836079),(939,56628540211247),(940,1292586425544015904),(941,106394622638968621897580576),(942,508963937799495697),(943,986391134678147211),(947,517946946456313882),(951,563003285641101341),(956,871585959134110393705056444448),(960,9298122869238288482336),(961,8855364982672240377944),(964,508960090113040416),(966,1504264403250888721),(967,13356357008817132494946),(968,30238650351638),(970,100949475338879192359239703),(979,1540284404713701431),(982,500184299868538469886584078382),(983,990912328639283339),(985,12618523262569463603279),(989,117659959279639),(998,9298240005718076661856),(999,1135026959375073312),(1000,12550856818),(1002,824254950284402785),(1003,1734183115005916078102),(1004,102816619225202),(1012,70730241089747271422132338),(1020,111829881506892948957519927),(1021,12987052816778924843040),(1025,136354475982937),(1026,12323397936960361848855),(1028,9298212975317508284491),(1029,508963388580814865),(1038,76169927396920719559032864),(1042,846820508149126327687409426454),(1043,3579064711049474465818),(1050,927794855726546961),(1052,986407080079450226),(1054,12322934001327489499206),(1055,74962256262181963698995232),(1056,15033679905),(1057,12987052816778589241376),(1058,2147737626),(1059,1117015867454554321),(1060,544988887064903712),(1061,3099395317538511470598),(1062,842274297670066290),(1064,1099002566443196530),(1065,13872496542763753201752),(1066,63473070155292609173970966),(1067,1035928531555958934),(1068,846779546565165170),(1070,11437526291494759424041),(1071,4612203994514123972650),(1073,517973337956999210),(1075,842274297670320242),(1076,1121511768487010418),(1078,7748434218219788238904),(1080,1139531114798792861),(1081,1085496717980688557),(1082,9663946783),(1083,1058466873409683663),(1084,9150666051479267770566),(1085,8670960626972531286130),(1086,1360145915297783846),(1087,120410952753266),(1088,1288055334098952214),(1089,91277847448039477437923375),(1090,103366957998188231465033759),(1091,986407080079573106),(1092,119861196939379),(1093,1288061931168718877),(1094,1116992773749678110),(1095,8670987648570161209459),(1096,12323415953562860650575),(1099,1040440377856114857),(1100,1360145915297792047),(1101,70729761325728686972256298),(1102,8523382168580378509426),(1104,14020088512500382261301),(1106,74962256293718162582790279),(1107,986406526230118514),(1108,157236672782367),(1109,118211594346631),(1110,121504357154906),(1111,14020088509751536082989),(1112,9298176929482153582706),(1114,1085468127255675049),(1115,1139513522008596634),(1117,972895730905047175),(1118,3514721),(1119,2213875024315052974109),(1120,3449143),(1122,8080516178031825715357),(1124,846820507706706249576388157522),(1126,102814874558598),(1127,14497276042),(1129,1013431426891784399),(1130,1040449725382910154),(1131,74962256293718162583183475),(1132,1139531116141191322),(1133,3481903),(1134,13892837510),(1135,1843320),(1136,1135043461982617789),(1138,123703447691379),(1139,120407194820742),(1142,287),(1144,138546586230899),(1145,981884780364947479),(1146,1139531114798727325),(1147,8043748803868984664179),(1148,9150593984536427307062),(1151,100617193595030),(1152,76171477238698530349047922),(1155,8080642274973436698738),(1156,102816082649222),(1158,102815008776326),(1161,74962256289213462838968352),(1163,8523413677836462268531),(1164,1139534415481421978),(1165,3383631),(1166,4169401058206027399200),(1168,986405979695562867),(1169,8634067138824910782578),(1170,1085494517078286505),(1171,6936818041063652671602),(1173,69823546729544850863652978),(1174,8633787858466026315806),(1176,1695903),(1178,8265123215508995563547),(1179,123323420671523352985853984),(1181,1135030266030686301),(1182,129206173802669),(1183,36573880323514957748928556),(1184,120410080493651),(1185,8634062630277010899082),(1186,9298154412583192723617),(1187,131955220553809),(1188,481917599077490714),(1190,32340684347767820887670790),(1191,8117553791803418992662),(1192,14020088509751603503133),(1193,9298275992726473170974),(1196,13651153631026661179442),(1198,990912328639144095),(1200,842273747041992818),(1201,129207784136843),(1202,15772434571),(1203,3416427),(1204,16979836961),(1206,59487983428382150590640564383324520527),(1207,1058466323049865370),(1208,13892837422),(1209,138548934877277),(1210,481918149437284378),(1211,6936818044912748806259),(1212,846779546565034098),(1213,69521167673662056447795350),(1214,8634112154473641828406),(1219,13577366650333239574576),(1220,8154429267762761384050),(1222,7932937721842857205875),(1223,120410617757835),(1225,977398780709625990),(1226,1058469622188753101),(1229,70730646877534465519370282),(1230,108203325485551235583762470),(1231,8634112154473709068347),(1232,108207494967663784778072111),(1234,4243233054552609906714),(1236,1058466322915647686),(1237,118209782145162),(1238,463903200903553035),(1239,13892968586),(1242,1058466323519627468),(1243,8633918497494601515146),(1247,15033663521),(1249,67133519155187911042231414372339908647),(1250,1040449725517127830),(1251,1013413832088191132),(1253,432),(1254,13577312604388663763017),(1255,13577312604388730871887),(1256,413),(1257,12987052816778052313120),(1259,12618581872588349956151),(1260,842273197286178931),(1261,15503999114),(1262,1302574),(1264,100062470725674),(1266,1013430326775996573),(1268,118761685926023),(1269,126458200178759),(1271,36573843362474465589395478),(1276,13208413754460270772294),(1282,8560329705974331457736),(1283,1040455772629557383),(1284,106390084321065885076029457),(1288,11437373169657520209951),(1292,26297235985448724523532298),(1294,8855491084563197567006),(1302,127000640020519),(1305,120960976576539),(1306,1040449725516931207),(1307,71032730812578761746538634),(1309,9298240006267967611082),(1312,9298212923639857995875),(1313,1540284404713799735),(1318,13577366650333239771216),(1323,14430126215),(1324,986391685037809803),(1328,136354476007629),(1329,114852565094406983399596124),(1333,1121523315976626377),(1339,130305953980587),(1340,1058466873409265803),(1341,1058466873409249419),(1342,1085496717980950733),(1343,118207567044679),(1344,1630361895557636173),(1348,1058466873409495179),(1352,118211594469399),(1356,1845914700889494800027447644577810),(1357,130306826453197),(1359,86867525984283),(1362,139100906021032),(1363,121510733349021),(1364,1040450275608092807),(1369,1085496717980852429),(1370,71032730754029767500349595),(1371,1040450275608289415),(1372,12987070831177098764368),(1376,17531343052985563827470346),(1378,34759827421229969580310534),(1379,131951059410991),(1382,111225787599529900205940815),(1387,1044962122311327951),(1391,14497276039),(1395,986399382491603098),(1396,129207784562827),(1397,1040445877025063113),(1398,76473708738656327737770163),(1399,14020088512500852293692),(1400,8855364983771751915550),(1401,1288077325875019807),(1402,36272091640008665385730100),(1404,127006881923177),(1405,7707625170669437038695704552898632),(1407,355810211233259542),(1408,1044962121035997319),(1410,9150666051479267909830),(1413,1504264404458922058),(1419,106390785351392678063595552),(1426,14020088505352482938909),(1427,623994626214584615929455706284),(1429,103916399558813),(1430,1842004685268148230),(1431,1824007878944710662),(1432,123709890822301),(1433,102816485294234),(1434,13651153631026661310546),(1439,1058449279075868826),(1441,13872514559911175979096),(1443,12617969311018801094687),(1446,124258908258418),(1448,1040428282691272873),(1452,1117015863359905820),(1454,127008761233447),(1455,8523382168583801094294),(1457,1121523865061097589),(1458,114363102445643),(1459,1400966),(1464,1135011021960126620),(1472,1135039063399309484),(1473,8670879544034477555811),(1476,1040449725651321031),(1477,69823804979453883109982342),(1478,1666447868322136114),(1483,11437499272096421175334),(1484,128107534688406),(1485,76171182131347190535766170),(1488,15503999111),(1493,11585118260682304167978),(1494,30829600828698431366184966),(1495,13577312602188029493265),(1496,9298240006267967332527),(1498,4169401058206027431968),(1499,968374537145409671),(1500,123155906691105),(1503,1085496717980573866),(1506,13577731441903123890273),(1507,164378196393990),(1508,17531121683048928624328710),(1509,3039585),(1510,96768768688283),(1515,1974368),(1519,102816753819818),(1520,101716571013289),(1525,134154512908402),(1530,2039932),(1535,1751932692720738310),(1538,1302673),(1539,123709286916241),(1542,132503232192687),(1543,129758144512139),(1545,13577348635934797389872),(1546,13355929156955920621615),(1550,1121523315976298665),(1559,7895918098815776399390),(1560,129758144094347),(1561,846779546028163206),(1569,9298086833846011830353),(1575,12349530247),(1576,309519165923789313519502458912),(1577,13356577678601401155626),(1579,9150666051479267508390),(1581,945838393240854617),(1583,1058472370967634059),(1590,8634098664021563957402),(1593,1974396),(1594,842273747646120104),(1595,9150404784419448447030),(1596,13872496542763753201720),(1599,1841989291971141638),(1601,990912328102273181),(1602,1058466323049701515),(1606,12618117945200271351830),(1607,1044962121572728967),(1614,1837537373954220104),(1616,120410617364555),(1621,968375087236694151),(1624,842274846889312426),(1625,1139531116342124698),(1626,12322934004627232448591),(1628,8265123242997524987979),(1632,109412398870107956041179215),(1633,69519949954279140380377110),(1637,6899911046515666370695),(1645,1824026575072108616),(1646,1058470171944280203),(1647,15089702393262884872232),(1649,1842038771873669164),(1652,100617260679191),(1655,15053002578592818323462),(1656,299610809242095478857383075846),(1663,1751930493697449994),(1665,117581244339748101895807014),(1668,10671497350),(1681,74962256293718162583183510),(1683,9298240005716868702286),(1685,8855419025868774957083),(1693,9298212975316300472413),(1694,10603995169),(1698,1135043453861503065),(1711,940906974040123966614305194044),(1716,13651540942794041221170),(1719,1139513521807270022),(1721,1058448728715903022),(1728,16644489273),(1733,1080950779504500769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536708 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad637b86df04b9 0x1f7c00987dd07b6 0x210216cc7eb043e 0x87c16c8125003e) (w 0x9a411c8072803f 0x272c32b86970a2a 0xc1605487908473 0x7c3f282390f6e)) (q (w 0x1f743ef835d0f96 0x7e16c821f0026 0x8e61cd849b0839 0x1c3a184c449126d) (w 0x174c0f4430f99b6 0x11c435287ed088e 0x11f44e98483096a 0x163c06386f30e96))) (q (q (w 0x1f2c2ab8845028e 0x272188c7db0fd6 0xc4400f433b80de 0x17fa188c59d0fc2) (w 0x141c18385d507ae 0x2cb438286c10d76 0x1b344e98391001e 0xd4c2c786f70de6)) (q (w 0xcec3ed884515fe 0x14540928311067a 0x1f843f587cb0aae 0x36424b8a188623) (w 0xd4c238812101ba 0x11b219dc7db108a 0x10fc19d434d8ac2 0x18c419687ed0fba)))) (q (q (q (w 0x1f2c00f84610622 0x1e22188c7e10fd6 0x1f843f5832d88a2 0xc463ed83110fce) (w 0xc44020833700d9 0x276092809d003e 0xc4634688d315d5 0x7423a8639035d)) (q (w 0x39c0c68b0110ee 0xc1a00ec3590622 0x3c59686c10136 0xcf41c68391063e) (w 0x31c25586cd08fa 0x2bfc42281470dee 0x1f2c04e801f0a2a 0x1a7457741478fb6))) (q (q (w 0x120c25584a9115a 0x220d7c4e108c2 0x140c4ca87af0c02 0x174c4ac85bb07a6) (w 0x1cc40d786330fda 0x2742c784e90e96 0x1edc11987eb003e 0x8cc2c441af8f96)) (q (w 0x6bc3ee87b70152 0x1f2c0a387b100de 0x6be04d8afe828f 0x253a0a3c1470341) (w 0x1f7403687b70152 0xd6402082670622 0x27600f809d028e 0x1d0c20f843b1431))))) (q (q (q (q (w 0x37406c847b07a6 0x1b7c3388133018e 0xe7444841478dee 0x19c40998147018e) (w 0x2720a3c6f70d9a 0x51a133c1251082 0x1f9c3ed87cb0136 0x99c09e84ab0c72)) (q (w 0x1f743f58125003e 0xc12183c09d0026 0x7423e87b7018e 0x4c3ee830706b2) (w 0x99c092813d0956 0x7c023801f013a 0x6640068bac803b 0xdc4072852a813b))) (q (q (w 0x226404e887c81cb 0x211457f80dd01b2 0x1f6c28a826900de 0x24da04ec9cb0d2e) (w 0x8e44e986bb088e 0x2e5c0ce817684cf 0x99c3428ce30bf2 0x8cc2e988af04f6)) (q (w 0x2743db8c7302ef 0x1cfc3a584e91182 0x1f943ed89d10de6 0x145400e87cb0fd6) (w 0x9ee44584a2833b 0x1e241e7844701ca 0x1edc0bb819d0fce 0x118428a89d3013a)))) (q (q (q (w 0x1fac3e58513003e 0x1bcc3ed87e10fca 0x27443a5873f0e3e 0x230437b86cd0ce2) (w 0x494420801d09d2 0x5de341817881cb 0x1042898a070011 0x1fac6c0815a82f3)) (q (w 0x36042e7415b8f6e 0x10fc31887ed0ba6 0x1edc119815b0fba 0x7c072851302f2) (w 0x1f8400e87eb0f96 0x2b1406e812e82b7 0xbd42108185014e 0x10a41d783ab044e))) (q (q (w 0x1b7c3f587e1087e 0x494420806f0dee 0x272c33986970a26 0x1da037c7e50fce) (w 0x1bc3db837d16ba 0x1f744e5843f0d4e 0x1fac3f0815b11ae 0x7428980e50f96)) (q (w 0xfbc4d589c480df 0x31c0a040e58082 0x24423884ff0906 0x1f41f78437138a) (w 0xe8424c884a82b7 0xd4c06480cb014e 0x211457f884908e2 0x32e1ab80088193)))))) (q (q (q (q (q (w 0x24421b87591101 0x12bc25986911256 0x28d40658483154e 0x1744335417987de) (w 0x6160db88af0af6 0x67627f80c70dd1 0xc1e0548227887e 0x5e434e88bf0ef9)) (q (w 0x1f8400f806f0c62 0x743f287cb0376 0x10042a0417980e6 0x1cfc5ff84a30e1a) (w 0xe8419d8471014e 0x11b44e88353108a 0x1f74214843f0192 0x118428a859d02f2))) (q (q (w 0x1fac3e5806f003e 0x32603987db0fc2 0x10a406983ef0fb9 0x7c03780c9128e) (w 0x2eb2064c7db0fc2 0x108406e80d905fe 0x93400040d38266 0x49c4ba894903ca)) (q (w 0x80c103819901a6 0x272c33886df0d2e 0x4c3ee843f0dee 0x1bc28a87db0192) (w 0x6ec13487e10fd6 0x743f287cb00e6 0x104072806c8003 0x7c03780010193)))) (q (q (q (w 0x294050864a8003 0x2a0413d40d388da 0x1f9c3c483cf088e 0x34c13387ed0c62) (w 0x11841228503037e 0x19c43db87e50f96 0x274c2c189670dee 0x3964e886f30fb6)) (q (w 0x3940bcc1190fb9 0x4940008d3d0f6e 0x1f8400f801d00de 0xc1c3ee40e58fd6) (w 0x1f843f5806f02b6 0x7c07280010f6e 0x6ec28183ca837f 0x16c3d8833d031e))) (q (q (w 0x1f941e08061072e 0x1464063879080b7 0x2d1c1e980a9003e 0x1f7421f86f70dbe) (w 0x1edc3f587e10026 0x7960928001037e 0x17d4457844b0c29 0x1fb42b980350646)) (q (w 0xa3c02d87e703ca 0x2d1c1e988550526 0x1bfc38f874b0dbe 0x1bc4e886f706fa) (w 0x39400e87e50f96 0x1f8421f81251772 0x4c3ee80a90fd6 0x600087b7037e))))) (q (q (q (q (w 0x743e5809d0fc9 0x129c22c892a806b 0xfbc51a80cb094a 0x19240cc817680b7) (w 0x364053887d0406 0x211457f869701ba 0x6ec02d87dd1396 0x1f2c3f280730fb6)) (q (w 0x7400f8515006a 0x315a01ac2690002 0x1f9443e8167122e 0x272c3d886970f96) (w 0x74289863902a2 0xb2c29f405b8002 0x194c38b874b0e9e 0x51c34c89d1024e))) (q (q (w 0x1f6c3f387ed0376 0x1f2c3f587e500e6 0x4f425586390c66 0xd400987dd00b6) (w 0x7400f8515024a 0x10403640358002 0x16c064803480df 0x2642c44035803e)) (q (w 0x1edc3e5823300b7 0x264236409d806a 0x39601a87b70193 0x19143c882ff17fd) (w 0x1da40cf821b0f1a 0xe6460385dd130e 0x1a6436586530152 0x11dc281878e828f)))) (q (q (q (w 0x2d1c17a83d3160a 0x1f6a0a8c4370dfe 0x51e3f28923028e 0x14040a38041135d) (w 0x1b7c3a588a102a2 0x1bdc3d889d10e2e 0x1f9c15885730d32 0x1f2c3f587e50fda)) (q (w 0x4f425586390c66 0x4c3ee87b7013a 0x401a80e50276 0x6092801f003a) (w 0x79a00fc3d30311 0xd638f8447089a 0xf3c4e9844703cd 0x7a204ec3a50f12))) (q (q (w 0x124c3288447089a 0x3964e8874b0912 0x16820a3c9cd1939 0xd720a8c36f0aea) (w 0x24a0bbc0c708fa 0x78427f815d012e 0x156c431802f054e 0x94427487090336)) (q (w 0x24e4d48298805f 0x12842d0837119e1 0x24c1cc84290d4a 0x85428e82f50022) (w 0x1f8c3f587e70a66 0x13a438489d10e3e 0x1042008c7db0fc2 0x13c2049c35d00c2))))))) (q (q (q (q (q (q (w 0x6c43ef835d0916 0x159c2b4833d06b2 0x25e37b86eb0f96 0xec43b48093025d) (w 0x4404b85710b42 0x14443f0809d0fb6 0x1fac3f385330f96 0x274438f86f30fc6)) (q (w 0x463986f70ce2 0x463f686330aae 0x12d4659801f02ed 0x31c1ae80cd0efa) (w 0x259c27487310f96 0x1f9400fc12f0b06 0x1bdc33887ed0e5a 0x11ea008c0010022))) (q (q (w 0x16ec1e982a5004e 0x13a439885d30bfe 0x35a423d4027818e 0x14a430b8483054a) (w 0x1eda049c0c70ba6 0x192c069800b032a 0x15c404b87db04ce 0x37406c80270126)) (q (w 0x443f587cb0a22 0x1cc44e8874b0de6 0x17da013c00109d2 0x125c165893f08a2) (w 0x14a430b88a10936 0x1d2c39f85d30f96 0x9c097409793a2 0x442e980e50fbe)))) (q (q (q (w 0x155c37b86710fd6 0x24a013cbd70b3a 0x1d2c3e5835d052e 0x24e274873113a2) (w 0x31e404980c109fd 0x1f8c01387e70c06 0x1cfc3f580110ba6 0x189a013c00113a2)) (q (w 0x24e06e82a507f2 0x72c2fb8497127d 0x24c27f809118b6 0x25c15d85790016) (w 0x22bc39f86f30fc6 0x8c44e8874b0ba6 0x267c5eb83d30f96 0x1c2439f83f10fca))) (q (q (w 0x1cb42ff87e309d2 0x27442e9802702a6 0x43e587eb0022 0x31e42b9802e8127) (w 0x1f9404987e7038e 0x1cfc4b380270e5a 0x1f8c3e589d10b06 0x442e9860f0002)) (q (w 0xd841e740118fd6 0xa2c3a34027874a 0xfbc443897b086e 0xfbc1648008805f) (w 0x120c43d40938082 0x25e22e83cf086e 0x120c0bbc39908e9 0x192a0c4c7fb1086))))) (q (q (q (q (w 0x65615d82670016 0xda02cc0590f61 0xde2448651086e 0xe441b4802d0085) (w 0x592021c0a709b6 0xa0c143823f02f6 0x65406987b68333 0x11a0cac7ed04ce)) (q (w 0x1a920cdc21f0022 0xd64e88789006a 0xf4c3ee843f0b99 0x65425a8cb30282) (w 0x33406e80d90efa 0x1bcc3f187cb018e 0x4bc37b86df13a2 0x19c4008821f0fd6))) (q (q (w 0x9120cac0010dee 0x1b43db40938126 0x10fc0ce80a9037f 0x1f6c02080930fba) (w 0x4410f87eb032a 0x6560cd80010a1e 0x33423d84ab0ef9 0xbc3f340cd818e)) (q (w 0x33427f80910c72 0x1f8c3e583ef048a 0x67614087dc805f 0xf4c12e402f805e) (w 0x3363f080cd03cb 0x1f7406686af037d 0x1f8401780410126 0x1bdc33886df032a)))) (q (q (q (w 0x1fac10f819b0a1e 0x4600080110f96 0x36c0a580a70a35 0x1b7c338868f05fa) (w 0x16dc008402f8dee 0x20a40a588148127 0x7141fe84ec819b 0xbf401180db0d1e)) (q (w 0x1f7441488150ffa 0x8e00986f70ce2 0x52e00983350fb9 0x17343a184431531) (w 0x36c246814b08c6 0xbf437b86710dbe 0x17820cac0130fba 0xb7c1ea833f0e3a))) (q (q (w 0x1bac4e8873f032e 0x1ad439c87030dee 0x1c7423185cc8337 0x1c0c0cd852b0296) (w 0xbf437b86df0d9a 0x52a0cdc0130fba 0x106c099414b868a 0xba41b681e6837f)) (q (w 0x27e40308b8283cf 0x4ca030c39705ea 0x30c26d41e9882e 0x52c27e8347014e) (w 0x13a438486f70d9a 0x30e00987dd07ba 0x52e0a5819b0a15 0x4c3ee81e90185)))))) (q (q (q (q (q (w 0x1bac16f81970ce2 0x10dc3d940c38dee 0xe6419e825f08ee 0x1f7409d84db066a) (w 0x1bdc36f86cd0026 0x654061419b8956 0x1f9c10a85330296 0xbc27486390e12)) (q (w 0x1fac3ee87df06ba 0x27ac3ed80930fc6 0x30e00080110026 0x1f6c061819b0fc5) (w 0x494008813d0002 0xf6c12e40c38126 0x65643a80108297 0x1404281840d0c21))) (q (q (w 0xf4c0df8483042a 0x18419e846b05be 0x65431983bf00aa 0x19c406187dd0276) (w 0x13a438486f70dd6 0xb6431c87e70026 0x24c3f1835d0fd6 0x15600080110fbe)) (q (w 0xc741ea83430765 0x120c598819705be 0x18637b86eb09c2 0x103430185d10d45) (w 0x29340308501086e 0x1e431983bf0fda 0x15428787e50286 0xb6431c87e70a66)))) (q (q (q (w 0x1f7c1ae89d10e3e 0x1fac00987dd0276 0x1f8c0928011027a 0x30c1c380930002) (w 0x1b46c0821880ab 0x15402086390fce 0x4c3ee80930186 0x43f180110fd6)) (q (w 0x4c202ac6350023 0x246c37e8673100a 0x63464740618de6 0x1b343ca846c80f3) (w 0x20e406540938dee 0xf3c04b84370906 0x1ec2061c3ef0f12 0x6a423640cb920e))) (q (q (w 0x10cc1f48b888263 0x2be41b94195885e 0xf4c4b7419782ce 0x6a622287fc8337) (w 0x7b20dfc6b30a0d 0x69c07086fd11e6 0x6e407f40e1904e 0xf4c1ef825312de)) (q (w 0x16fc2dd816f02d2 0x130c460873100ee 0x3fe054823309d2 0x8145d78a2d0f19) (w 0x192438289c28373 0xaac06c8b2d0366 0x8cc3b384d7050a 0x272c32b84e90e62))))) (q (q (q (q (w 0xf4c23f41e982de 0x16ec1fd83e283db 0xeac57d42038b7e 0xcf423e84830d4a) (w 0x259c4e8874b0abe 0xbea10cc5730b06 0xaa415381b702ea 0x37427488c10432)) (q (w 0x1ba421e822701b2 0x20aa06cc0c70152 0x13fa06ec80f006e 0x111c17541758132) (w 0x866052846c836f 0x79e1d581e70d49 0xc0a0d6c44d0359 0x2a405280a107ee))) (q (q (w 0x77c32483a28437 0x29417187570056 0x1c7c0f3421f8142 0xb458541e793a2) (w 0x9bc43e402d825e 0x8c60dd82e2844f 0x1bba072c5d301c9 0x38e30987f901c6)) (q (w 0x1e2211fc8030941 0x1ccc11f4251887e 0x94e4528008847f 0x3e607c835f1241) (w 0x9ee57886f50d49 0x141c3828ce30809 0x16ec16583d30fba 0x174c12b89590042)))) (q (q (q (w 0x272c35382330a2a 0x1f72010c4e90e62 0x191a04bc097196a 0x6b434d844703ce) (w 0x95e353863e83cf 0x14241e542818dc2 0x336c1c482fd0e06 0x212421f87fb0242)) (q (w 0xa1e37b88bd13a6 0x2c92090c6510241 0x1f72149c573093e 0x24ea14bc4f9048a) (w 0x72c250848302ee 0xf2a0bbc6f7117a 0x1cc42df83d31942 0x165c3bf41cb89d2))) (q (q (w 0x1d6a152c76116b2 0x20741528d45093e 0x17e2152c6f7117a 0x8cc2e98b970692) (w 0x48e22281228557 0x1ec216cc5330dd9 0x7443d8417b82f6 0x61e0c387b083a3)) (q (w 0x1ec20c5c18b0f61 0x1a43d8417d82fa 0x83610687b080d3 0x75a111c2230f61) (w 0x7f40ec41d783fa 0x73e0e787b083b3 0x1ec202ec05d0f61 0x14c3d8406780ce)))))))) (q (q (q (q (q (q (q (w 0x5fe0bf87b080a7 0x2ad2110c2210f61 0x24943d842df83fa 0xbee38387b085d3) (w 0x1c820c7c1fd031d 0x7f45c542ff83fa 0xc1e5a887b08607 0x1ec2188cc0d0f61)) (q (w 0x2f843d8431f979a 0xcee51b87b0866f 0x1ec219fcbb70f61 0x32c43d843439862) (w 0xd260fe8410868f 0x1ec21a9c8b50f61 0x33743d843579866 0xdae39d87b086d3))) (q (q (w 0x1ec21b6c9270f61 0x7f44db436f983a 0xdf630087b086ef 0x1ec2024c1fd0091) (w 0x7f442b43818b82 0xe2659f87b08707 0x1ec21c9c7550f61 0x64c3d8439587a2)) (q (w 0xe6e30487b08327 0x1ec21cec75f0f61 0x1b1c3d842b7856e 0x7de0fb87b08743) (w 0x1ec21d1cbb10f61 0x35bc3d8437f86fe 0xebe3ea87b08753 0x1ec21d9c9090f61)))) (q (q (q (w 0x103c3d841a5834a 0xede2f587b0876b 0x1ec205ac0b50f61 0x7f406241c98392) (w 0x74e0e987b0818b 0x1ec205dc0bb0f61 0x26343d841998332 0xeee00987dc83fb)) (q (w 0x187443b43bd89b6 0x8ac35543c18692 0x19720c2c2cb030a 0x61429f42cb8906) (w 0x1df430280088787 0xf16241849f14f2 0x92e21b84410495 0x1f720cbc2f5032d))) (q (q (w 0x443cb43c78312 0xf4602f87688793 0x15a42b885a10762 0xb8c4b843d58a66) (w 0x163c38f83d50362 0x1f2c3f187e10fce 0xf563f585110792 0xd43668cb50775)) (q (w 0x1f9c4a387db0dee 0x183c2ab87e30fc2 0xd631887eb07aa 0x13a40f387091a05) (w 0x79e30785570a66 0x5c40f386ed0775 0x1f843f3853312e2 0xf2401a87e30fd6))))) (q (q (q (q (w 0x1f9c26087da806b 0x79e01a87e30fc2 0x1f6c37b86cd0779 0x79c3f187e1128e) (w 0xd631887eb006a 0xde20f3c4510f9d 0x11443e7817701de 0x274439f87e10556)) (q (w 0x13a439889cb0d4e 0x9a46c087cb0fda 0x10fc0c487ce82ef 0x274437981770fba) (w 0xd43f087e30792 0x27ac21f812082ef 0x27741e441218fba 0xb8c29d8cde8557))) (q (q (w 0x8b432583010a3e 0x1a9c1388275010a 0x5c427487091396 0x6cc171422d935a) (w 0x99c155822d19c6 0x5dc3ed89d10de6 0x1f2c3f187e10fda 0x4fc3ed4035806a)) (q (w 0x4fe3f183bb12e2 0x272a0bbc2a905c5 0x8b61dd81b384ae 0xf243f181b3027d) (w 0x1f8401a83bb087e 0x123c13840358fd6 0x274439f8c79172e 0x147428189cb0d4e)))) (q (q (q (w 0x13a4384853302e2 0x220d9cd81027f 0x27ac38a406980d2 0x1f2c0d987e284af) (w 0xd20d9c2ab04d2 0x1fac0d987e70c72 0x1f6a0d9c62f006b 0x1f8c3f087e7196a)) (q (w 0x2d8a154c6f70d9a 0xf4c28f83250a62 0x244219842f05ea 0x1c244e586a704ee) (w 0x3243cb437989d2 0x9f613e80e68193 0x3221dec9710191 0x30413b43d593ba))) (q (q (w 0x1f8c3e78171172e 0x14440d983490466 0xf5e4e586a70f96 0x32d414583790fb9) (w 0x5c43c48b97086e 0x8cc3f187e70fb6 0x1bdc36689cb0d4e 0xf543f087cb07ae)) (q (w 0x2a7c3094379806a 0xf563f683bb0fbe 0x1d0c51d83d308ed 0x1e5c41e80a9067a) (w 0x1bdc36687e10fce 0xf5435e87db05fa 0x1b643e583bb0026 0xf561bc85110366)))))) (q (q (q (q (q (w 0x27ac37b86df0f4d 0xf541ebc7e112e2 0xf761bc83bb0026 0x1f7c30980c70271) (w 0x9dc04885110692 0x1f2c11987e302e2 0x1fb415489cb0d4e 0xde41dd813b0366)) (q (w 0xd431b83d507ba 0xde613d879e8553 0xf421eac2a9008d 0x1f9c3f687df1412) (w 0x1f7a1e8c9d10de6 0xf763f689470926 0x6cc3f083d507a2 0xf4601a86370192))) (q (q (w 0x17431043df9082 0x4c1eb83de87c7 0x1be21ebc3d10776 0x9da0bbc22b02ee) (w 0x12242c18177013e 0x5de4e586a702e2 0xb8a04fc09f0775 0x272c35382770546)) (q (w 0x1f7c0bb809f02e2 0xeec3f187e10fda 0xf4415481b30f96 0xd431b83d507ae) (w 0x1f7c1ae8036813f 0x45c22084cc82ef 0x6ce02f8620822f 0xd601a8635013d)))) (q (q (q (w 0x1da204fc1190f2d 0x1e5a151c973106a 0x10fc08342a992e2 0x41e3f587e10fbe) (w 0x1f843f3832d0fb5 0x9443ed432d8fd6 0x9463f587e10fce 0x131c3ee43d18fba)) (q (w 0xf5e26387ea87ab 0xf7e3e582330776 0x1f846028451049d 0x1e240c4810687cf) (w 0x1f843f5843f04a2 0x1bcc1f341078fce 0x743cb87eb0b1e 0x94a0c4c7cb006a))) (q (q (w 0x16ec3ef850314f2 0x18cc3f685d30042 0x1fac11985570222 0x1e5c3e584e90e62) (w 0xf540c48035003a 0x763e587eb0466 0x8742418a330fbd 0x1fb4031810512b2)) (q (w 0x1fac0c482330c66 0x1df43e584e90e62 0x1ab200ec3df003a 0x1cfc31887ed0ba6) (w 0x1fac00e87cb0b1e 0x7600e86390fc2 0x9da010c0ef15cd 0x682031c0ab02de))))) (q (q (q (q (w 0x18bc00ec035003a 0x4161be80088157 0x2102088c9db0069 0x303c088416f87c6) (w 0x7405586350b36 0x258c16f81048223 0x29f41aa888f1736 0x41605580350222)) (q (w 0x17ec2df80c71281 0x44627487310466 0x6c42b281898f96 0x148c215421d8a06) (w 0xa2c2e883d30c1a 0x8cc39e85bb0b7e 0x1cc44e586a70a06 0x24408287cb09d2))) (q (q (w 0xd400e8457032a 0x15b40d88188832b 0x1594088418986b2 0x362a088c5030362) (w 0x15b419e87e11616 0x1f2c04f87db0222 0x624088c6f70d9a 0x1a60e980690a06)) (q (w 0x1041ac81d70ad9 0x20f420a845c8313 0x1bcc3f087e70fb6 0x16fc37b86cd13a2) (w 0x74e27487310466 0xf1441e84150cb9 0x1f843f687e70fb6 0x8cc2df81d30276)))) (q (q (q (w 0x75c2b6833d0f96 0x1a40c4811101f2 0x1bdc27486cd0e62 0x1f7408285030156) (w 0x18d4055859b032a 0x8742b64069803a 0x4460348355020a 0x1cc42df82330f95)) (q (w 0x44454d83d309d2 0x1a603481050a06 0x1f82082c971013d 0x5dc3f6411187ba) (w 0x4143ee87970fc2 0xe6407041058156 0x1f446a87e1086e 0x412070c03504d2))) (q (q (w 0x3cc310897100d2 0x6260558110820b 0xeec37b86df13ad 0x1a40828189032b) (w 0x1f8412587ce820b 0x1f7a0e9c0ab006a 0x1cc403187ed01c6 0xeec4e584e90d4e)) (q (w 0x74c071c7cb0466 0x2ac01a85150aae 0x414071818903a7 0x2ac01a85150aae) (w 0x1a600e863500d2 0x104071c68b0011 0xd440708796820b 0x7401a80bf13ba))))))) (q (q (q (q (q (q (w 0x1f7205fc7cb020a 0x1f7c24480bf022e 0x2ac13487e10fda 0x2f2c0d340bf820a) (w 0x15dc21b83990782 0x3861ac807d11aa 0x16fc03588e70335 0x13a407f87310f2e)) (q (w 0x3fe11983490a06 0x1f2c11980e10fba 0xd405f81d30fc2 0x1aec190838e817f) (w 0x19cc01680d281c3 0x45e37b86cd1396 0x6fa0cdcaa90011 0xf4c3ee85bf087a))) (q (q (w 0x1e5c077847b0336 0x126c53d80e1022e 0xff436687310906 0x13a4352877d086e) (w 0x251c37887890dee 0x1f843f687e70fb6 0x1f2c11985150aae 0x62405f80ab006a)) (q (w 0x2fe00e8635017e 0xeec3e580ff01c5 0x7a2070c041017e 0x1dc5088791054e) (w 0x8cc3cb80a90e26 0x197203bc9cb0d4e 0x10241f940ff8882 0x3fc241847b0206)))) (q (q (q (w 0x4ec034816301de 0x1dc3ed87e10026 0x3843e580ab0fda 0xd428a80bf0776) (w 0x192c2be84f280d3 0xa1430d878301a2 0x1a744b9877d02b2 0x195c0b7806300d2)) (q (w 0x27444e5874b0d4e 0x1f843f687e70466 0xeec05582690f96 0x7431a80e1017e) (w 0x18c0ca80be80c7 0x1da200ec01d0c6e 0x1f7c09683b101e6 0x18e3f087ed0fce))) (q (q (w 0x682034c3950011 0xf2200ec035003a 0x51c1e740358c5e 0x1e5c3f28573022e) (w 0x1f843f687e70fb6 0x274438f86f30fc6 0x741de803500ef 0x27441140ab9082)) (q (w 0x206c416882f0fee 0x2764e8871f0de6 0xf3c2df833d03d9 0x1f6c3f2872d0dc6) (w 0x1bcc3f087ed0fce 0x259c274873113a2 0x277405540bf8b06 0x267a068c6330157))))) (q (q (q (q (w 0x9a406887ed11ca 0x2ae3e580ab003a 0x1f6c3ef81f10fc9 0x3463f187ed0fce) (w 0x2684441859f1829 0x1f8c3f387e50e5a 0x272c34b87cb04d2 0x160c4b384e90e12)) (q (w 0xcb2055c0ab003a 0x2ac00086330552 0x10dc079824e81c3 0x18bc07040ef80fa) (w 0x3fe31783de81c3 0x43cb40e181c2 0x34c1958c9c8003 0x273c22e83cf005a))) (q (q (w 0x1bcc3f080ef0fb6 0x272c33989d10e3e 0x18dc3f386f70d9a 0x15cc0088af30fba) (w 0x1fb43f387e50f2e 0x272c33980e10156 0xf5a069c9dd003a 0x210406940e18c6e)) (q (w 0x18dc00080aa81df 0x8cc070400181de 0x41f183bb0f96 0x2fd4008400181a6) (w 0x1f9c3f287970562 0x2ae00e80010f96 0x274437983e70fd5 0x34e319862f0156)))) (q (q (q (w 0x1f9c3b483b10c9d 0x1c7c3f08c0501c3 0x34c3f680ab13a2 0x3be000801d0fca) (w 0x119c1e984790fbd 0x31c53189590906 0x3bc46f8103867a 0x6ec4d285730abe)) (q (w 0x1d2c3f387e50fda 0x259c274873113a2 0x8cc00e80010b06 0x3fc069c0d30f96) (w 0x67c2a187a681df 0x2f1436483411572 0x15cc1dd87db128e 0x1bcc070805f0fce))) (q (q (w 0x1bdc36f89d10e3e 0x157c08187eb069e 0x8cc0dd89a50ae6 0x1f9c3f280ab0fda) (w 0x1cc44e8874b0f96 0x42c1896709d2 0x607780d3003a 0x1d3423883ff0bbd)) (q (w 0x2ae1f1879680bf 0xf9c1e440d38022 0x3863f586f7117a 0xd0425140ef82de) (w 0x3fe0dd87270abe 0x100407f859f1131 0x1a5c1b984c90a7a 0xa542c189671396)))))) (q (q (q (q (q (w 0x4240d987db0cba 0x10fc30787e50f2e 0x17da07fc3bb0fc2 0x17441008c150b3e) (w 0x2d345f5826b0a06 0x259c4e8873f10da 0x40e11581bb0b06 0x40c1e98227083d)) (q (w 0x10fc07f877d0216 0x272c34b83bb0fc2 0x1fac3f286f70dbe 0x400887cb01de) (w 0x18bc3f3801d01c2 0x5da077c63b01c3 0x36403140ff848a 0x3fc3ee80a90d5e))) (q (q (w 0x1f2c134812500ee 0x1fb43f287e70002 0x19cc3f1850f0fc2 0x1de00e80e11396) (w 0xaa40888947052d 0x143c4e886f300ee 0x38400e800104d2 0x26403140778fc2)) (q (w 0x1f72031c0e10f96 0x4031815b15e6 0x272c33980770fc2 0x125c19586ba80c7) (w 0xf3c5668239022e 0x1f9c03187db0f12 0x1bcc3f087ed0fca 0x7407089d10e3e)))) (q (q (q (w 0x18c4ee879680c7 0x1de0798bb880c7 0x18c05585b700c5 0x336c39c805e80c7) (w 0x85c109815d0cf2 0x195c0c089cd1756 0x27444e586a90e3e 0x3bc2f980010fc6)) (q (w 0x3843f685730fc2 0x1f2c03181bb0fce 0x82055c01d0fca 0x122466d87df063a) (w 0x1df419e873900be 0x2eac2af87030d6a 0x259c3cb85090526 0xac4354874b0cae))) (q (q (w 0x15cc4e889cb0b06 0x405585150376 0x1f9c07785f30f96 0x3843f6801d0fca) (w 0x2bd202fc0630fc2 0x336c3a6842707f6 0x110452187a70646 0x2eac17185090e06)) (q (w 0x1bcc38f86570dbe 0x27444e586f70d52 0x18c0dd805f0776 0x1f943f687e10ae6) (w 0x3843e580010fce 0x17e07785f3003a 0x65c38a40638c66 0x36040aa84450157))))) (q (q (q (q (w 0x38631b82aa81b3 0x18dc02f40ef80be 0x360409f83c280bf 0x1c7c00087eb0fda) (w 0x1f9c2c189670e96 0x7403189d10fca 0x17c07787cb04d2 0x17e03580e68003)) (q (w 0x54a031c6310001 0x8cc077c7eb11e2 0x18d400e80630f96 0x18e400040ff8002) (w 0x15602a87968207 0x4843ed41098002 0x9a40f38971048a 0x7408480ff0a1e))) (q (q (w 0x1f8437380630fda 0x3fe00086390002 0x1f9407f82310f95 0x1faa07fc7e3003a) (w 0x1f8c07f80d3045a 0x34e08180010c6a 0x12842fb83290a81 0x1c4413387db04c6)) (q (w 0x174c42e88af0c9a 0x1454000859d0466 0x1d2c39f86f301a6 0x6ec5d586a713a2) (w 0x1fb43e589cb0cae 0x17c3e740ff80c6 0x17e069806304c6 0x338c44e81690861)))) (q (q (q (w 0xa1c0c287dd0c9a 0x259c353874b08c2 0x195c0dd8bab0b06 0x274437982671396) (w 0xf94045826c8207 0x1224223843f0cc2 0x274c08187df0f9e 0x3fc02f87db0472)) (q (w 0x1bac4e886f301a6 0x18c3f687cb0dee 0x443cb87eb17ae 0xaac00e80010fca) (w 0x9a406c87ea803b 0x1b7c4e586a701a6 0x7600e83bb0dee 0x1a9c14a80ab02a9))) (q (q (w 0x17e37b86df1396 0x600086350039 0x1d4c3ee401d8f6e 0x1fb43ef835d006e) (w 0x22031c7e10f96 0x1cb4371408b80ce 0x1f9c055c7e50fda 0x36631b83c881a7)) (q (w 0x1e5a07fc9310791 0x39a081c7cb0532 0x3fc00e81098422 0x3fc31b88410206) (w 0x10dc3e740ff9262 0x9ca081c07d01ce 0x7f4004410b8c6e 0x1bdc36681610fba))))))))) (q (q (q (q (q (q (q (q (w 0x14443f1806306d2 0x1f9c3cb87db0fc2 0x7401a80ff0256 0x1b2c3798096822f) (w 0x1f9c3e5869913a2 0x1f8c3f080ff0fb6 0xf7408b801d0256 0xd601a80ff0fc2)) (q (w 0x24c04884370665 0x1e5c39187890b1a 0x251c04bc0ff0fb6 0x3fc01a87e70fc2) (w 0x27340988c9c806b 0xb400f87ed0ae6 0x1c7c35286710d9a 0x1f8c396858f0dee))) (q (q (w 0x1f943ed87e700e6 0x25c3cb80ff128e 0x743f387e1128e 0x7e07f80350f96) (w 0x30c3ee874908d9 0x1e2403186cd117a 0x251c3ed87e70dee 0x18bc00f80ff0fc2)) (q (w 0xca008c7970022 0x3fc00e80110162 0x1f6c22087888023 0x1f9c00887dd01fe) (w 0x28d447340118fc2 0x7e05883ef114e 0x1f6c3f1880b0ed1 0xce02e87dd01fe)))) (q (q (q (w 0xd63f881a90e35 0xbf406682371049 0x4201ac423006a 0x364008405d81c2) (w 0x4631b801080c7 0x1fac299875d09a5 0x3fc3f387db0fc6 0x44031805d012f)) (q (w 0x3360dc876880c7 0x18c1e48c05158e 0x194c37b86cd0fb6 0x3fc02e84ef11b6) (w 0x2104008c0110fce 0x44009803280bb 0xce1e480970792 0x1f6a031cc050791))) (q (q (w 0x236c36580ff019a 0x1cc56384ef0ca6 0x18c00087b70066 0x18dc02e40018fce) (w 0x44000810b0002 0xaea008c6390003 0x154000403380b2 0x17611c830880ab)) (q (w 0x152031c7790fc1 0xe9c424409793ba 0x20bc3fb8773019b 0xaec05682fe81b3) (w 0x25c00e87e10fd6 0x1a7c684409780aa 0x25e04b801d00aa 0x3863b483a709cd))))) (q (q (q (q (w 0x25c07f87db0fd6 0x32343ef40978fc2 0x431c80968217 0x30140088620812f) (w 0x25e04b801180aa 0x1f6c3f085390ed1 0x18d404b411781fe 0x301408b40978002)) (q (w 0x45e3ee89d10de6 0x1f8415d805701c1 0x15400e87db0fd6 0x386000863901fe) (w 0x38404b801f022d 0x1f8200ec055003a 0x431887eb03ce 0x440008639003a))) (q (q (w 0xa84000c0010c6a 0x1f9c60987ea8023 0x7444ec831f041e 0x428883930ae2) (w 0x11c4e8871f0fc6 0x27ac21b8208803b 0x169c0fa862d0e3e 0x251c5dc8769041e)) (q (w 0x1a2c02c820d0fb6 0x1f8c29982f9075e 0x1f9c3cb87eb0fc2 0x7600081d1003a) (w 0x400e85110769 0x6dc250401d808e 0x5441cb83990852 0x6b4299833d05ea)))) (q (q (q (w 0x1f8c396825b042a 0x1f943f587e70fc2 0x1c5c38589d10e3e 0x18a200fc38709de) (w 0x32cc46c85ed0b26 0x3d416b8871096a 0x7400f40478002 0xb9424e401f8362)) (q (w 0x1f6c3be89d3079e 0x1edc3f387970fc2 0x19cc4e886f30fd6 0xcf432c40559396) (w 0x183c04e825b00aa 0x29dc57640978002 0x196443884b51966 0x38600080f505ae))) (q (q (w 0x6c400e801f012d 0x12fc02380e0803f 0x1da200fc01d003e 0x3cc107812f029a) (w 0x1f8c4ce8167041a 0x1f943f387970fc2 0x1c2c37b87eb0efa 0x272c33984bf09de)) (q (w 0x11c25f8054808f 0x400e801f11ea 0x20a442f8836803f 0x1f3443140479066) (w 0x7c31d40559032 0x1fd43788786803f 0x33fc39b409790be 0x31c1e984ff0bc6)))))) (q (q (q (q (q (w 0xf2c19e847d08ee 0xb4282848307fa 0x1ffc4158789079e 0x19cc4e886f30f92) (w 0x1cc427786cb1396 0x25e04b80e189d2 0x7a07fc9d90001 0x217c3d541178c5e)) (q (w 0x20aa092c7a10243 0x1a2c1d9412b8a0a 0x4943d2412d8002 0x15602a881a824b) (w 0x2098c23d0001 0xb44000413f8482 0x5361678000828f 0x20a8c1cd0001))) (q (q (w 0x744000415383aa 0x3f607e800082ab 0x207ac0f50001 0xae400040fb81f6) (w 0x3b6076800082b3 0x20adc2bd0001 0xb0c00041618582 0x5be15f800082d3)) (q (w 0x20bbc2d70001 0x440e14181858a 0x62600881c0830b 0x2074c01101d1) (w 0x20400041958486 0x65e0e780008103 0x20cdc2b30001 0xb4c000419f85aa)))) (q (q (q (w 0x6a64868000834f 0x20d9ca890001 0xbec00041b78bce 0x6ee0088bc88373) (w 0x20dfc33b0001 0x2f7c00041c18ea2 0x73663a80008387 0x20e7cc850001)) (q (w 0x214400041d18f5a 0x7560088ac083a7 0x20ebc8590001 0x21a400041e990ce) (w 0x7d662f800083db 0x20fecccb0001 0x22c4000420189b2 0x84e1a380008413))) (q (q (w 0x210bcaa50001 0x2cac000421d919a 0x8b64808000844f 0x2118c3570001) (w 0xdb4000423386d6 0x8f61bb8000846f 0x2120cc830001 0x25dc000424392c2)) (q (w 0x92e1c48000848b 0x2127cd730001 0x2314000425392ba 0x7be0f7800084b7) (w 0x2131c3930001 0x1f44000426b92f2 0x9ce1ce800084db 0x2142c2b70001))))) (q (q (q (q (w 0xe8400040f781ee 0x1fe03f8000850f 0x211dc0110475 0x1f64000429390e6) (w 0xf601e8000852b 0x2002c0110009 0xdfc00042978746 0x22604480008533)) (q (w 0x2150c3130001 0x2ccc00041ab8356 0xaa652c8000854f 0x2155c3a90001) (w 0xecc00042b1909a 0x6960d280008567 0x215bc9e50001 0xa6c00040f181e2))) (q (q (w 0x2d605a80008537 0x215cc2f10001 0x169400042bd8cb2 0x35606a8000857f) (w 0x2160c5550001 0x440f142c38b56 0x7fe0ff800083c7 0x87a000c8b70001)) (q (w 0x743f240118022 0xcf42418240843f 0x15cc4cd855f079e 0x2744379809701c2) (w 0x4943f384ef0e2e 0x7410f811700aa 0x4b40d8801f0be6 0xcf415e87ec80ab)))) (q (q (q (w 0x12fc36c872b10be 0x6c402a87e70fca 0x25f42df4055803a 0x2160508085010e) (w 0x3fc043c0c71089 0x25c038879e812f 0x18bc08280ff01ea 0x6aa02ac01f00aa)) (q (w 0x1b643f680f50a0a 0x1543f387e5097e 0x1d2c38b801f0c5e 0x7e00e89d109de) (w 0x15616681590fd1 0x1c63ee809f0f6d 0x1bcc3ed80c30fc1 0x7c03887e713a2))) (q (q (w 0x8fa00fc841020a 0x25e17c833f00b2 0x16fa04fc19f0581 0x1cc44a183d30e5a) (w 0x4bc3cb40c389d2 0x38606389cb0ce6 0x1c04b822b0186 0x41413687e105f2)) (q (w 0x3da04bc01d003e 0xaca061c29d02f6 0x7c04b80810536 0x164399878081ef) (w 0x30c004833f013e 0x30c12d815b04e6 0x7c04b80f70212 0x42406a80be813f))))))) (q (q (q (q (q (q (w 0x38406181cd0456 0x25c04f80f7003a 0x31c26f409f803e 0x208208bc181017f) (w 0x73405f80d50356 0x13bc3a58717022e 0x1fcc40d86e513a2 0x743f3809f0f3e)) (q (w 0x25c07b81090186 0xa54004401d803e 0x7c00e819504e6 0x22143fe401d9082) (w 0x23e421f87a91052 0x2cd200fc7dd1192 0x10dc2508c430e5a 0xf4c02c87eb15be))) (q (q (w 0x250c00484e90e62 0x25e318819702aa 0x16e204fc1490545 0x2fe4be87c918ee) (w 0x1bdc36f8097003d 0x1f84096894307a6 0x25e0aa8197003a 0x72061c6af0f2d)) (q (w 0x38404b40d58c62 0x1a2c0c8801e812f 0x2d341e987e10012 0x143c04b82cd032e) (w 0x8ac07740f782aa 0x72a08bc6310213 0x20a2092c81b0dca 0x2904415407580ea)))) (q (q (q (w 0x1fca03ac0750ba6 0x1efc3cf88190d26 0xf4c3ee8191003e 0x24345894300aa) (w 0x143c07b8159012e 0x1f8200fc155032e 0x16b418f4055813e 0x74288826301fe)) (q (w 0x30c3db4097803e 0x133c3f040c38ce6 0x21fc3ee80c30dfa 0x52411182170012) (w 0x9cc06380f5050a 0x2207bc15b0302 0x8340be817b83ea 0x3dc09f831102ca))) (q (q (w 0x740d280bd012e 0x3f40714097803e 0x59207bc01f01fe 0x1f8407b809f028e) (w 0xc7c11180f5034a 0x27e00e801f01fe 0x7404f811702b5 0x272a04fc097003e)) (q (w 0x31c061c7dd0186 0x3de2878181059a 0x263c1e982b50f2d 0x2406580390fba) (w 0x594106817d0fd6 0x27c07b813f0622 0x740d2801f012e 0x18d400e401f9082))))) (q (q (q (q (w 0x14441db401f803e 0x5541278243050e 0x540c3827e812f 0x85c16d81c30012) (w 0xc7c03d81cd02b6 0xd4c12d809701fa 0x1a2c229409782aa 0x7c00e8635013f)) (q (w 0x256421b813681ef 0x8ac3f58adf024a 0x1bcc159833f00b2 0x18d4274873113a2) (w 0x250c1e981b10c62 0x65c1b18097032e 0x16f44104117812e 0x8341d7822b0dca))) (q (q (w 0x18c408b87eb0302 0x25c31a84e90e62 0x65410085f0822f 0x152092c6350c62) (w 0x5bc0f58631029a 0x1ec11181cd0302 0x25c2878125022e 0x7c00e80f71082)) (q (w 0x61c00a828880ab 0x15418f81590566 0xb1c0ad401f803e 0x35415287e080f7) (w 0x3d425f801f0292 0x18d402a80fd01c6 0x1c5c068401d803a 0x1a843be401f89de)))) (q (q (q (w 0x272c33987df0f2e 0x1a2c118405582ee 0x164155409780aa 0x25a068c4bf1772) (w 0x11204bc0d1003a 0x1f7c3cb80270b22 0x274437987b70fb6 0x1f9c0d686f70d9a)) (q (w 0x13fa022c097003a 0xb401383cf0416 0x1f1c41f87fd102a 0x1b3402288330f52) (w 0x1bdc04e86730de6 0x183c00e89cb13a2 0x362a022c155012e 0x1f6c36c87df03f6))) (q (q (w 0x7402283bb0fca 0x1163f08155012e 0x740bb84bf00a9 0x11631d804502c2) (w 0x11202ac963037d 0x25b4409404581c2 0xf6c02a80978fe2 0x2104022409d8a22)) (q (w 0x27443798026808b 0x112013c6f70d9a 0x1b740f140458c5e 0x191c343818881a3) (w 0x1b2424b89cd03be 0xf3c016885f0ae6 0x204c40788110472 0x1bcc4e586730fe2)))))) (q (q (q (q (q (w 0x1bdc36689d10e3e 0x356693899a805b 0x175c0ea853705d5 0x187c28281e104aa) (w 0x1fd469387f70cca 0x144414b80270756 0x13bc38589d10e96 0x37e06f84890926)) (q (w 0x7402280bd0221 0x38e31880459082 0x7407181e70fd5 0x1163f080450c6a) (w 0x20c4404850501a1 0xfc27787171056 0x112068c9cb0ce6 0x1a2c03440459082))) (q (q (w 0x25940df40e38a22 0x7428880e301ef 0x112071c04504da 0xd14585409f813e) (w 0x1fdc69d83ce822f 0x36606c8806824b 0x1fc43b680cd1001 0x9841ec8660819b)) (q (w 0x1b74325863d0d76 0xd142c8803f13a6 0x19cc06c80cd0fb6 0x3364e886f31396) (w 0x22240668c2f0235 0x2ee415d80330016 0x11400e87eb0066 0x1b6a005c09f01c6)))) (q (q (q (w 0x1b7401f81e30602 0x32e43f9802f0776 0x203440d881f0dca 0x1c5c005879f1032) (w 0x27c4e584ef0ce6 0x114136801d01c6 0x18bc31a82968017 0x1bcc58b87ec8067)) (q (w 0x27e31780f313a2 0x6c416380c702d1 0x1f9c04f87de819b 0x7400580770c6a) (w 0x32d440340778fc2 0x1bdc36688230fee 0xb60168816813f 0x35401b89cd01bd))) (q (q (w 0x1c7c20987ff1a4e 0xc04068403793a2 0xdc1d28cc103b6 0xb427787170a0a) (w 0xde4e886f3024a 0xdc3fa802701b9 0x4d201bc27b005a 0x3541158665019a)) (q (w 0x45c3f786d7023a 0x1d2c36686eb0e62 0x13a401b809f005a 0x18bc13d89d10dee) (w 0xcc03b801d0fce 0x78a016c00b0a22 0xde1a2850506b6 0xb600586350059))))) (q (q (q (q (w 0x1e5c17e83450cb5 0x1f9436c87df0fb6 0xfc01b409f8776 0x13bc33886cd0e2e) (w 0x32e43f986f70dba 0x1e7c40c880d1036 0xcc03b809f005a 0x9b4005801d0a22)) (q (w 0x3fa005c9dd008a 0x4aa00ec68b0566 0x5bc11581cb12b2 0x1f9402381c7058e) (w 0x18cc31c84e90e62 0x6c40aa894307a6 0x2c0dc801d01fe 0x12941f6847a803b))) (q (q (w 0x143c0e78008805b 0x246422c89e90c22 0x2c01683ef0282 0xa5c2e382b6805b) (w 0x8340f983110532 0x18cc0fa8009002e 0x554127824b054e 0x57c0c940338016)) (q (w 0x11f425589c716e2 0xde0c082a70072 0x8c2022c6cb0491 0xacc0048633006e) (w 0x23842b540378016 0x1b7c22288c8808f 0xf4c3f587dd0dee 0xcc01b80071286)))) (q (q (q (w 0x7600e8105005a 0x14443198639052d 0x1de2d987e4806f 0x1e8a04fc6330015) (w 0x71a066c7a10242 0x42401b816f058e 0x18e40058037013e 0x74444d40d18016)) (q (w 0x3661a687dc81ab 0x3563de80d50f91 0x35206ec19b008d 0x3740b7822b00b6) (w 0x6c43f385d907d6 0x4b4159819706ce 0x3440aa850f013e 0x5e406a405b803a))) (q (q (w 0x27c0d8805b0fce 0x55400e812d06ce 0x28741ba405b832e 0x1e8c3d587990f3a) (w 0x27c096805b01ab 0x18e40aa81b1003a 0x2a4406c405b8016 0xbb418d879708da)) (q (w 0x2403383430b36 0x171c0e4820d002e 0x16c0c08633052e 0xb8206fc0d10016) (w 0x1143ed40e394ae 0x1f743cb8af30cde 0x2f43db822101c6 0x171c06f81f302ca)))))))) (q (q (q (q (q (q (w 0xa9c0058633052e 0x34402d81610302 0x1b740ef81ba808b 0x15cc1a283751826) (w 0x1f943ed803f0432 0x1c7c3ef87e30fda 0x1f9c37b867113a2 0x18cc3cb80bd0f6e)) (q (w 0x1fac00e800b008a 0x1e92022c00b0c72 0xdc005405b819a 0x1e5c0ba87b6806f) (w 0x852022c045018e 0x55418f40cd93d6 0x11e023815a81a3 0xcc06fc0f50279))) (q (q (w 0x332019c045006e 0x18e400984ef0e16 0x1fac05e80f70a06 0xce01980450016) (w 0x50a01bc2210285 0xaca066c04501e6 0xc9c3ed40e380b2 0x3340228013003a)) (q (w 0xc143cb401d8066 0xeec3db801d018e 0x760058637008a 0x72019c2570fd5) (w 0x18dc005401d93ba 0x1df424a87ec808b 0x3363f287db0fbe 0x2ec136851100d1)))) (q (q (q (w 0x2592034c01d0016 0x90c079c0090a22 0x55400e800b0176 0x41607e800881ef) (w 0x3dc00e800b0176 0x84c3948198822f 0x75c09e80d103e6 0x45c02a8511043a)) (q (w 0x55400e800b0176 0x15607b80c700d2 0x8c41638633038d 0x74136868b0016) (w 0x18e4005863700aa 0x1d419240698016 0xcfc1e9822b0b7e 0x65c15986331286))) (q (q (w 0xb427487310016 0x18cc0774075803a 0xb403a81810456 0xd8c116402d8016) (w 0x740cb809f0566 0x154034802d0a1e 0x248401c836280eb 0xb403a82430177)) (q (w 0xb600e805500d2 0x1d601688890565 0x654135840701b9 0x154287801d00ea) (w 0x1c5c03b4075813e 0x7415081b109de 0x1a401680750a1e 0x7c121407580aa))))) (q (q (q (q (w 0x1a40168075013e 0x2c31b801d00aa 0x13fa00fc00b0c72 0xacc0c380df19d2) (w 0x16c00f8159018e 0x15400e81b1013e 0xb40968076805b 0x1540d884ef0e2e)) (q (w 0xb41168008805b 0x154287801d013e 0xb60058639032e 0x71a02dc68b0cfd) (w 0xb402a809f00f6 0x16e02d801e80d3 0x7a03ac9530e81 0x1a41158075010e))) (q (q (w 0x202203bc055013e 0x274027802312b2 0xeec06f80970dae 0x16c03a80770026) (w 0x1c2c39880690456 0x1bdc27784e90dd6 0x15400f80c70016 0x101c023401f813e)) (q (w 0x7404f801f032a 0x18e401680550a1e 0x1a543b4400b8016 0x2774022800a803b) (w 0x7e62987e48017 0x6c4011c4ef0e2e 0xaca016c24f0a06 0x116289800b1742)))) (q (q (q (w 0xc2c3ef4047849e 0x1563f287db0fda 0xacc071838b0fb5 0x1bdc1e886cd0fd2) (w 0x11c096824f032e 0x2e84281802280b7 0x93c0d882b30fce 0x8e02d800b0c66)) (q (w 0x534000802d0be1 0x8c3f3816f027a 0x112000c181008e 0x541f0402382aa) (w 0x18cc06c80d4805b 0x18cc02a404587a2 0xb40228bb90fce 0x2e8407185c71286))) (q (q (w 0x65c01180090d16 0x400581b102aa 0x11606787de805b 0xc1a023c02d01fd) (w 0x172c0384037806e 0x2940dd805480b7 0x11b43db87e70142 0x774078805b0f2e)) (q (w 0x19c01c8029033e 0x2c106818b0012 0x11c016816103e6 0x16e08a879680ab) (w 0x31b405e86330556 0x68c00c80090072 0x5940fb80f1060e 0x11c000813f00aa)))))) (q (q (q (q (w 0x1fb2034c02d0016 0x1f943f387db003a 0x2f4107822100d2 0x3c402a8165060e) (w 0xb40238001027e 0xdc0b2401d8016 0x58400e813d034e 0x40168047027e)) (q (w 0x1bcc35840018016 0x19a43f6877d0fc2 0x4643d4401d95e6 0x1df402280cc805b) (w 0xbdc3ed40378f2e 0x1163cb87e50fbe 0x3fa023c0e31771 0x1143f640558046))) (q (q (w 0x18c431c801c808b 0x23e43b787be803b 0x2d43be801d0f92 0x1f743cb86310c72) (w 0x1a600c82e8803b 0x1a400e802d0f8d 0x2c3f487dd0566 0x55409681970002)) (q (w 0xe14179401d80aa 0x151c2d485af009a 0xfac159838100b2 0x2c0a6826517d6) (w 0xaca016c1970102 0xec016816500d2 0x5bc04080010016 0x5540cb836700aa)))) (q (q (q (w 0xcbc2cc85b0805b 0xba4034831905da 0x5940bf85490446 0x740168037029a) (w 0x4005863102de 0x76096808102aa 0x66c0048069046d 0x72016c1970016)) (q (w 0x15431c802d008e 0x200c4f7401d8002 0xd2c2988d810f76 0x11f426587dd07a6) (w 0xe402d80cb0902 0x4f40c5800900ce 0x7e40d3820d0aa2 0xa9c0b283110fd6))) (w 0x18c400e839b02c2 0x2c00080550c72 0xec0e10003 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116992773750472750),(2,1992482575180009390086),(5,1884206),(8,32040334496790677406572567),(9,1761313),(13,127008760848519),(14,1116992773749588000),(15,13356577745122257289258),(16,986399382491619485),(17,11476557870),(18,1966239),(19,4169401059855294529563),(23,36574249258400280969076767),(25,103372308198056930239504439),(26,6937198172229635205747202488721430),(30,1139539913844285554),(31,1288079523354763275),(32,14698537099),(33,454634856566628982002629350539288587198482),(34,76170960693846113145217111),(36,8633846428353745231919),(37,58830448975883),(39,12765664862997775466522),(41,9731924014),(42,100065893834798),(44,9731891246),(46,15054128499941815476256),(47,1040398040282357815),(48,106695673542748772845748255),(49,871585959134137421904051568672),(50,972895731307823218),(51,13892673582),(54,117661637206154),(55,120410886234295),(56,117659959279648),(57,15503646766),(60,1044962121572868231),(62,127008090284239),(63,100615649935474),(64,11611234350),(66,916146359717950851494646571027),(67,10402136095),(68,136904835522726),(69,13892632622),(71,1121523314097201198),(73,4169401057656271274015),(74,123155973759009),(85,109417084888105854285258826),(91,117658348609675),(92,136345280888854),(93,8634062632476034154611),(95,7505115550092952816780514607906870),(97,963870386418876442),(98,131951059656751),(100,10603651104),(105,109417084915129658790273098),(107,9298276019114752237646),(109,1288079527045750803),(112,10604470304),(114,309521584070644009649404862496),(115,14698537094),(116,10404368996933625331722),(117,1013424829016293409),(118,10671595675),(120,1080993118688264238),(121,129208052400243),(122,14698127515),(124,8670956120620299018355),(125,14698143899),(126,14698111115),(127,100066967896179),(129,76170849999871420150849568),(130,14698111110),(131,7140022271289093693307721685327904),(132,9298276034515498852467),(133,12618554797664271786006),(134,8892389116448727556303),(136,9298240000220116664352),(137,2066283055127843823638),(145,66528171712567),(148,16711401505),(151,157232310509594),(152,12282405043),(153,157232243359766),(158,10604478497),(161,10604380193),(162,76171182126842491329691772),(165,12618117945200271351839),(166,12685058205),(167,126458200178762),(168,15772000427),(169,15771984011),(174,222104838832168),(176,12617859226),(181,117661637206151),(182,13208413748962376736809),(183,12617924762),(188,117651435421727),(189,129208053096582),(192,11946770586),(194,1342130966025822218),(197,127004801294382),(199,8523413684433464639535),(202,12282388594),(206,14361559071),(208,15772475506),(211,12684992669),(212,10671579270),(213,940943845723931660218104897634),(215,391856601444909087),(217,129207382007947),(219,136904365744242),(224,12416622746),(226,557135886064202096774431907871),(227,9298276037814301646908),(233,134155586691186),(236,1053936882281431087),(242,1540347079158325279),(244,101167352037490),(246,136903292002418),(247,120960977551519),(248,896306371617738378730550288463),(254,828762948294066311),(255,103366442541170),(257,916177787546131378791088799762),(258,166029477404710),(259,166029410254886),(260,1135031363327942770),(262,96768433111086),(264,136903090692231),(269,23576710133417695275835402),(270,10537361542),(274,8634071641874446803142),(275,12684951709),(281,103364630200366),(285,4206091864026900660242),(286,1053940179675463727),(288,120960977551517),(290,846776797584769139),(291,100067639189619),(296,9150666047629633970208),(297,120960977617055),(300,2080587798),(301,986388935117963421),(302,1540297598853333023),(303,8302021240248908120221),(307,123323420671536547729367072),(310,1499250),(312,1396146674501828646),(314,1396146674501730326),(315,1396146124410372118),(316,103915929870504),(318,9298240006267967594703),(320,12655011426750351990831),(329,132506923581613),(339,12148097178),(340,120409141010571),(342,826978101976125372004879835154),(343,66196436765371994835517471),(344,101167351783538),(345,11476713518),(347,123709756686493),(348,1058447079784145063),(350,139102919409821),(351,129205234016390),(353,1135039063265132683),(356,968389382498607239),(357,995357646566129743),(364,4464621029226292109350),(366,517963990832963606),(369,56628540203050),(371,279803768576604364068803043350),(380,9150666050926625734753),(385,69823804979453883109654575),(391,62476251402708054973642869016728633416),(402,63779392602162),(408,1058466323519627465),(410,56630687948874),(411,101716235460654),(412,5030631863352923613366808732680307),(432,12322843926036474355739),(433,70730241085243671794761843),(434,8634058125577939419334),(439,1121523315976249390),(444,623994323614131779300587995166),(445,1040455773166428295),(449,1035928531555762223),(454,183623811194954),(456,183623744045126),(463,1013424829015400495),(470,886401642377635721902182293551),(477,704545),(483,871580820129447861405612777504),(486,1080987069898670224),(487,12987016787981905813536),(503,120410953375858),(504,113652235457531251960594505),(505,117661972979827),(508,28110587807869520008265734),(517,1121523315909517519),(530,3221610538),(534,16644513965),(551,981902929555538035),(553,1117019166458962054),(555,136903762043084),(564,111829881506892948152139803),(566,2147737622),(567,2029367048982287867926),(568,53332488683552),(592,53332220182560),(600,100948663637102303665315858),(607,123155906789409),(610,14361550871),(612,66528238829624),(613,76170591763467142023053466),(615,7140032177226189398194071995605024),(616,76171477202666979987226711),(617,1302544),(622,16174530593),(628,420),(629,4612231017210795745367),(631,424),(646,129208120270962),(648,15436898419),(649,15705333875),(656,13208332681418425950255),(689,1040449724912812182),(705,416),(706,131953543487632),(709,9335110971468507898056),(710,5369356358),(715,53332220174353),(731,15032655903),(737,134705409581170),(738,8486326530504804843567),(739,124808731189362),(754,1121520566459342962),(756,517972787932479526),(767,63779392733266),(771,74962256293718160435232903),(785,9298240006267967348906),(786,132506587684998),(787,563016481593065532),(789,355814610286411807),(799,11437526317885521584175),(804,222652312666118),(805,224851335921670),(806,224853617901608),(818,940910601039015841510602686524),(819,3350811),(820,3383583),(824,3514655),(827,218256548134952),(829,623994323983093655983325249566),(831,1269894),(832,15090724729618744729610),(837,13892640814),(843,3547439),(850,53332488618016),(866,1288059733152104479),(870,3514703),(872,7018560508610361091499881717309471),(876,1035951070201561121),(879,3514711),(885,3514715),(887,222108463186019),(891,428),(900,3449191),(901,3481959),(907,3481963),(913,927828387811295254),(914,65289927034732198289334346),(918,128658296430691),(919,3416435),(920,3449203),(922,1008927825250754704),(929,47834259308566),(931,544997684231733304),(956,871585959134110393705056444448),(964,508960090113040416),(968,30238650351638),(989,117659959279639),(999,1135026959375073312),(1003,1734183115005916078102),(1021,12987052816778924843040),(1025,136354475982937),(1038,76169927396920719559032864),(1043,3579064711049474465818),(1056,15033679905),(1058,2147737626),(1059,1117015867454554321),(1065,13872496542763753201752),(1066,63473070155292609173970966),(1071,4612203994514123972650),(1084,9150666051479267770566),(1088,1288055334098952214),(1094,1116992773749678110),(1099,1040440377856114857),(1108,157236672782367),(1109,118211594346631),(1117,972895730905047175),(1118,3514721),(1120,3449143),(1127,14497276042),(1131,74962256293718162583183475),(1134,13892837510),(1142,287),(1147,8043748803868984664179),(1151,100617193595030),(1161,74962256289213462838968352),(1166,4169401058206027399200),(1168,986405979695562867),(1174,8633787858466026315806),(1176,1695903),(1178,8265123215508995563547),(1181,1135030266030686301),(1182,129206173802669),(1185,8634062630277010899082),(1186,9298154412583192723617),(1187,131955220553809),(1190,32340684347767820887670790),(1192,14020088509751603503133),(1193,9298275992726473170974),(1196,13651153631026661179442),(1203,3416427),(1204,16979836961),(1214,8634112154473641828406),(1220,8154429267762761384050),(1225,977398780709625990),(1230,108203325485551235583762470),(1232,108207494967663784778072111),(1242,1058466323519627468),(1247,15033663521),(1250,1040449725517127830),(1253,432),(1256,413),(1257,12987052816778052313120),(1262,1302574),(1264,100062470725674),(1269,126458200178759),(1282,8560329705974331457736),(1283,1040455772629557383),(1313,1540284404713799735),(1328,136354476007629),(1329,114852565094406983399596124),(1333,1121523315976626377),(1340,1058466873409265803),(1343,118207567044679),(1364,1040450275608092807),(1369,1085496717980852429),(1371,1040450275608289415),(1387,1044962122311327951),(1391,14497276039),(1396,129207784562827),(1407,355810211233259542),(1413,1504264404458922058),(1427,623994626214584615929455706284),(1431,1824007878944710662),(1441,13872514559911175979096),(1455,8523382168583801094294),(1458,114363102445643),(1459,1400966),(1464,1135011021960126620),(1472,1135039063399309484),(1478,1666447868322136114),(1484,128107534688406),(1488,15503999111),(1498,4169401058206027431968),(1500,123155906691105),(1503,1085496717980573866),(1507,164378196393990),(1538,1302673),(1569,9298086833846011830353),(1575,12349530247),(1576,309519165923789313519502458912),(1590,8634098664021563957402),(1593,1974396),(1595,9150404784419448447030),(1596,13872496542763753201720),(1599,1841989291971141638),(1621,968375087236694151),(1633,69519949954279140380377110),(1655,15053002578592818323462),(1668,10671497350),(1681,74962256293718162583183510),(1685,8855419025868774957083),(1711,940906974040123966614305194044),(1728,16644489273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536708 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4f410e80590285 0x2c0398001003a 0x1ee462887be8003 0x763e287c30f92) (w 0x357c49a80271a55 0xb1c3328145025e 0x27443a586f70ce2 0x431783791276)) (q (w 0x18dc0438378804f 0x15404581050c5e 0x7cc122402d8002 0x6404782290b0a) (w 0xde0c5820d00b2 0xdc01681290001 0x8e000800b0046 0x23c159831700e1))) (q (q (w 0x2c000808102ca 0x115c4c48384805b 0xcdc2e1860d1326 0x16541b7808f0a9a) (w 0x58431781a7044e 0x14c1e680310072 0x60400480670c6e 0x171c53540378016)) (q (w 0x2c032842b05e6 0x1794179403b88ae 0xe1401d8525061a 0x11ba01dc00b1312) (w 0x2814298867b0f76 0x132c24182ed003a 0x9c1158c6d08fa 0x7e410681670076)))) (q (q (q (w 0xf3401b82db16e2 0x19c02980390062 0x431b862f0012 0x584163818101e2) (w 0x76011800b005a 0x64106808f04f1 0xb40b0801d0316 0x8ca00ec00b0002)) (q (w 0x38400e4027834e 0x1574281836e803b 0xdc01381b102ca 0x1c5c02c821d0016) (w 0x1fb43f3857309de 0x7409e8bb90fca 0x3c400086370c5e 0x1f9a00ec00b0046))) (q (q (w 0x3c42778717003e 0x2c31782a70362 0x400e81b70a06 0x3d4088401f8046) (w 0x19fc345862f0c6e 0x30a013c001003e 0x1c013810107de 0x7b400f80c70cfe)) (q (w 0x21040118001003a 0x431a80010c6e 0x64ee800b00e6 0x42a005c9e10fc5) (w 0x1b7c3cb87eb0152 0x763db83bb0dee 0x462368011025d 0x1e5c2ab87e30f6e))))) (q (q (q (q (w 0x400fc6f70ce2 0x1edc1d687e48047 0x13bc38587e30fd6 0x9e00080230fce) (w 0x23043f1863f0fd5 0x1edc1dd800109d2 0x80a013c62f004e 0x192c0f8822f0daa)) (q (w 0x294054821b129a 0x14dc0de846d010a 0x5c442f85e90a6a 0x1fb43f289a10e5a) (w 0x1edc277870b0fc6 0x1e5c2c1872f12ce 0x401387e7003e 0xb8c0d88180803f))) (q (q (w 0x1f8c0b882770456 0xeec05484e91182 0x7c3cb80010f6e 0x42016c631004f) (w 0x9c2008c6f70ce2 0x572018c22f051e 0x6d4282864902da 0x4404280a5037a)) (q (w 0x13bc385846d05c6 0x23040b880310e62 0x43f187eb09d2 0x3c44682748023) (w 0xc411a82e3129a 0x5c40b685210b76 0x254c3d487a3125a 0x13bc38580110f42)))) (q (q (q (w 0x427487311182 0x185c1b883f88023 0x234002824d0c4e 0x5cc00785e8800b) (w 0x11b4097804b000a 0x16ec3a586f70ce2 0x1c2c1f884e90e62 0x164e8873f09de)) (q (w 0x25f43e38c770f86 0x1f043c980bf0f92 0x8c27487310022 0x9c31a802d0002) (w 0x612013c02709ba 0x42015c02b178e 0x18c4011801f0c6a 0xc0a008c7b7003e))) (q (q (w 0x1eda00fc0011742 0x54c2b640238192 0x18ac000402d86be 0xde3ed80318f2e) (w 0x81410381df0055 0xee21b87248057 0xf4c2df826f0055 0x1f7400f89c50a06)) (q (w 0x28405480a5025e 0x19c434b87310122 0x1bdc4e584e908da 0x5e2015c5570002) (w 0xdc0158513003e 0x463db87970022 0x241e784830365 0x7e1d28ab700c2)))))) (q (q (q (q (q (w 0x117c63f831d19dd 0x3c19e82bd0efa 0xb9c48e8bb5104e 0xabc1f4801f086e) (w 0x18bc28a8001074a 0xce403c401f8fba 0x240c680b3156e 0x1f6c00f87e08057)) (q (w 0x4431782510fce 0x1b341b087de803f 0xe9437b88450d4a 0x1f9c00f87e10fb6) (w 0x16340488a7e803f 0xde1d28aff0f12 0xb40b081f91701 0xb60d980fd02a6))) (q (q (w 0x240c6808900f1 0x1f8404987da808f 0x11c025c7dd0fce 0x4400f863b005a) (w 0xaa00fc01f0222 0xb6319802d0c6e 0x1f7400081af0fb5 0xb600f8011005a)) (q (w 0x7040c1815102c9 0x11e14182890302 0xac2dd85030585 0x31c39880470456) (w 0x21142e984e90122 0x43f687eb0e46 0x4400f86370c66 0x141c34087048057)))) (q (q (q (w 0x1fac3ef84eb007e 0x1f7437b86710fda 0x18cc31b802d0056 0x1e5c28a8557003e) (w 0x1f6c01b87e0803f 0x18cc015c0010fce 0x214c0608c78805b 0x1fb43f587230ba6)) (q (w 0x274439f87e30fce 0x40158637005a 0x18dc025802b803e 0xbc0518042805b) (w 0x1f7439189eb108a 0x1b343f187db0fd6 0x4015802d0dee 0x7e3cb801f0aae))) (q (q (w 0x1f6c3f080370095 0x18dc015c7e70002 0xbe319802a805b 0x55c08f804902c1) (w 0xb1c241810f0efa 0xbc3f681c714c6 0x3144e880c70e96 0x1f6c3f287eb108a)) (q (w 0xb4015801f0002 0x1600285fe803f 0x7e3cb801f0fcd 0xf4c5af402b8c6a) (w 0xb6023822b12b2 0x1f7421f830f0ff5 0x31c3ef89d3005a 0x22f439f87310122))))) (q (q (q (q (w 0x13a457f884501ca 0x1fb42e986f713a2 0x155c28a87e10fd6 0xb6000859d0c62) (w 0x1f3c1a284890075 0x81a017c7ed0fbe 0x344a883910ab2 0xa432580e9001e)) (q (w 0xdec01784610012 0x27443a586f70d9a 0x2bfc42280830122 0x1fb43f289cb0d2e) (w 0xa41b1400d8cce 0x343ee80450d02 0x1fac3f682670ba6 0x22f433885130fc2))) (q (q (w 0xb442280c70dee 0x4400f86310056 0x1f6c00f86390002 0xa2c22884c8801b) (w 0x18e431287e103fa 0x1fac2e985110526 0x3e3ed8aff0122 0x3c3f2872d0009)) (q (w 0x1f8c3f58c730ba6 0x400f801104d2 0x163cb802b001a 0x84423681030989) (w 0x3631b87e10c5e 0x3428882c30011 0x14108862f0c6a 0x40c3f0400d8022)))) (q (q (q (w 0x84423684c50816 0x8ac23487de801f 0x24406385c50356 0x1bdc338846d025e) (w 0x13a439889d10e96 0x1cb400fc58312ce 0x43f3800f01a6 0x1fb42c189670422)) (q (w 0x1400686350fca 0x2e32006c62f0022 0x11c4e285030456 0x22f4083400f9a46) (w 0x2cbc37740298dee 0x1fac3f687df09d6 0x29c07380290c66 0x31c007816b0fba))) (q (q (w 0x19c43988091025e 0x3437b84e908da 0x1400885570a2a 0x144c46b819c801f) (w 0x3e0068005001e 0x22014c14b0fbd 0x9f2015c51115d2 0x23dc1f483310b16)) (q (w 0xac0b582c91176 0x7c055402b8a22 0x1cb43f086330fda 0x160c4b387e50fce) (w 0x3c015800105f2 0x7e0088005001a 0x1d1c0b3828b1955 0x1f943f187e7133a))))))) (q (q (q (q (q (q (w 0x5ac45d84370fd6 0x13a4384802b003e 0x340088005001e 0x1f7c08683c6801f) (w 0x1fac3f687e101ca 0x1bdc45e85570b3a 0x1fb200fc6390c62 0x10dc29887eb1686)) (q (w 0x144c318807d15ae 0xae4e8873f003e 0x1fac3ee80e70051 0x1b7c00f8513140e) (w 0x34008802b0dee 0x23da00fc005001e 0x2ba400488bb136a 0x2ba403640298a22))) (q (q (w 0x7c2888ab30052 0xa60078011000a 0x2405981090705 0x114a015c0410c62) (w 0x401588f70c72 0x14006801f001e 0x114a014c0290022 0x7c014863902d6)) (q (w 0x340028011001e 0xcf449040058f2e 0x4c3f08b0b001b 0x1f6c3f38133018e) (w 0x3e37b86cd0ce2 0x12008c1230fd5 0x18dc2db401f92d2 0x141dd8011000a)))) (q (q (q (w 0xb2c23e40118f6e 0x2c2c2c6833d0832 0x12fc3f080f5128e 0x1b343f387db001e) (w 0x12007c3bb0dee 0x225c1134029827a 0x8ac1c8816f05ea 0xf4c1208959067a)) (q (w 0x3d415b84ab0fd6 0x1cc400780290c6e 0x1fb437b84e90d9a 0x4400f80050fb6) (w 0x12c421c86d0801f 0x1f6c1dd8947055a 0x9743f540118fce 0x36c00887e10c6e))) (q (q (w 0x1b3433887df07b6 0xeec37b86eb0dbe 0x1426e8005001e 0x3d40068334801f) (w 0x4c36c84bf0fb6 0xe343ed400d8776 0xcf4201825f0732 0x3d415b892107e6)) (q (w 0x3437b86cd0052 0x3c00280130276 0x1b7c04d8034801b 0x18dc00983bb0dee) (w 0x14007800d1082 0x3e4208004801b 0xbbc004831510f1 0x9041ac851307e6))))) (q (q (q (q (w 0xa431b82b70956 0x3402080050026 0x1bc0134011801e 0x4c008802901ea) (w 0xe5a008c00d000a 0x6c42b28425073e 0x140c2df822b0302 0x63a00fc4e90e62)) (q (w 0x7c28940279742 0xbd43c880c7004e 0x43ef83db0e86 0x441dd87b70152) (w 0x7e0078005001a 0x3417a80eb0389 0x225a013c0050776 0x140c0b285bf0456))) (q (q (w 0x14bc0c181648057 0x69c0a680270056 0x1cc4009816b057e 0x7c3ef83db09d2) (w 0x34008800f0052 0xd9200fc0050776 0x9c43c82ed0772 0x4400f85130fbe)) (q (w 0x7e006800f0c6e 0x1431b80110039 0x5ac079401d801e 0x89428040278026) (w 0x49c5b2804e8053 0xbd4014843705ba 0x1bac09d83bf038a 0x9c0a183bb0dee)))) (q (q (q (w 0x34007801d0fbe 0x160088005003e 0x1e5c0028639001d 0x91c0b181d8800b) (w 0x12006c23d01fe 0x3b44df400f804a 0x7631a800e8023 0x3a00fcb6701fd)) (q (w 0xf4c12940278c62 0x11c436f84831486 0x18c426887b70dee 0x1594010881c8053) (w 0x2aa42b18ba1086e 0x18c40058017015e 0x3fc0d8800100ae 0x200c014400b800a))) (q (q (w 0x7c002800b0fba 0x113a005c01d001e 0x1342010c0af0032 0x8431887dd1006) (w 0x3c002801d0016 0x1c000800d003e 0x2512005c7e1003e 0xaa41af8a79127a)) (q (w 0x4e402380090262 0x1dda006c17b0162 0x35c62183a712b2 0x13a419284a10e62) (w 0xa241e984370456 0x15c00b88ab15be 0x18d40588631001a 0x36005800f000a)))))) (q (q (q (q (q (w 0x15942a4825b099d 0x645d0852d0fba 0x1bdc45e814f002e 0x15c490833d004e) (w 0x18d400680f90012 0x36005800f000a 0x1bdc45e8d090ef1 0x3c00286350c62)) (q (w 0x18c43bc4017801a 0x5c02b86f7117a 0x3c0028635001a 0x1cd40f7400d8fc2) (w 0x4e402880390552 0x5e05d80b10012 0x10b45cc88ff164d 0x2984423845f053e))) (q (q (w 0xfa40988c4f0c6a 0x250c1b1823d119e 0x9c00b8007015a 0x2c00780050002) (w 0x22f40314007801a 0x74005cc050dee 0x3c0038631000a 0x1c46e8004800f)) (q (w 0x1e002800700d6 0x3ec31a86310015 0x2e002800f000e 0x1ac00281a9000d) (w 0x22003c00b000a 0x4ec09c8015012a 0x140088005000e 0x18e40124007800e)))) (q (q (q (w 0x244a002c007000a 0x21043178d810342 0x44a003c631000a 0x1edc3f1809902e2) (w 0x18cc003400b8f2e 0x2400d8606800f 0x14318850d007a 0x244c14582b08013)) (q (w 0x36002884108a6 0x4bc04880c700fd 0x3e00280011102 0x18c400486330019) (w 0x3a003c62f000e 0x140d0400991da 0x77c326805c801b 0x19a466187d70de6))) (q (q (w 0xa44146809902e2 0x1fb43f1800b1152 0x1e5c3f087b70fb6 0x3400380011082) (w 0x8ec0018184801f 0x230433b82770d12 0x330c33687d703be 0x26414686c502e2)) (q (w 0x1edc3f1800b0522 0x3400080050f2e 0xa0401940038aae 0x1edc31b87eb0fc6) (w 0x3c00180130776 0x592001c001001a 0x60c1328623177e 0x8240f481ff0572))))) (q (q (q (w 0x2e002850d03a6 0x3600180090f2d 0x26c05c400f9082 0x1c005879713d6) (w 0x18dc00183bb0026 0x1eda001c00d001e 0x1e42087db0062 0x1bdc42a86df03c9)) (q (w 0x36043f58005088a 0xeec3db87bb0c6e 0x1e5c00380230026 0x1c0098008800f) (w 0x2dc11e40098f2e 0x140ca800100fe 0x1f7404d82588017 0x2400580c70f2e))) (q (q (w 0x94001c003000e 0x1a004c639000f 0x165c26940078c6a 0x1f8400387eb08a2) (w 0xe00487db0006 0x1f8c3f5817105b1 0x8a003c7b70fce 0x1eda004c00504da)) (q (w 0x1114002826d00be 0xeec42086370fd6 0x18e4003400b8012 0x9b41dd80010016) (w 0x244208637000a 0x31262 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h73 h76 h95 h96 h97 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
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
  have good : Claims4 f s2536708 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1151 u55 55),(R u34 Z2134 34),(R u128 Z3110 128)⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R Z666 u73 73),Z1765,(R Z2483 u111 111),Z3771⟩,⟨Z951,(R u98 Z1949 98),(R Z2776 u50 50),Z3950⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4140,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1214,(R Z2195 u59 59),(R u128 Z3217 128)⟩,⟨Z524,Z1447,Z2348,Z3574⟩,⟨Z722,(R u34 Z1801 34),(R (R Z2620 u55 55) u59 59),Z3827⟩,⟨(R u18 Z985 18),Z2016,(R (R Z2880 u55 55) u64 64),Z3975⟩⟩,⟨⟨(R Z272 u2 2),Z1268,(R u12 Z2230 12),Z3319⟩,⟨(R u12 Z575 12),(R (R Z1497 u95 95) u125 125),Z2376,Z3651⟩,⟨Z781,Z1855,(R Z2670 u50 50),Z3859⟩,⟨(R Z1044 u17 17),Z2047,Z2946,Z4044⟩⟩,⟨⟨(R u71 Z336 71),(R u82 Z1329 82),Z2276,Z3397⟩,⟨Z634,(R u63 Z1569 63),Z2435,Z3724⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u18 Z1081 18),Z2083,(R Z2990 u50 50),(R (R Z4070 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4122,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u71 Z1158 71),(R u98 Z2152 98),(R u128 Z3116 128)⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2332,Z3521⟩,⟨Z671,Z1777,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3787⟩,⟨Z961,Z1959,Z2783,Z3956⟩⟩,⟨⟨⟨Z194,Z4156,Z194,Z194⟩,(R Z1234 u96 96),Z2211,(R Z3228 u125 125)⟩,⟨Z531,Z1464,Z2358,Z3589⟩,⟨Z736,(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨(R u82 Z1000 82),Z2021,(R u128 Z2896 128),Z3979⟩⟩,⟨⟨Z287,(R (R Z1286 u73 73) u81 81),(R u12 Z2236 12),Z3325⟩,⟨Z619,Z1507,Z2380,Z3683⟩,⟨(R u12 Z788 12),Z1868,Z2680,Z3868⟩,⟨Z1053,Z2057,(R (R Z2959 u123 123) u125 125),Z4049⟩⟩,⟨⟨(R u71 Z343 71),Z1341,Z2294,Z3460⟩,⟨Z643,(R u34 Z1719 34),(R Z2456 u64 64),Z3738⟩,⟨Z922,(R u34 Z1906 34),(R (R Z2748 u119 119) u125 125),(R (R Z3903 u32 32) u96 96)⟩,⟨(R u18 Z1094 18),Z2091,Z2997,(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1185,(R u98 Z2161 98),Z3194⟩,⟨Z512,(R u12 Z1402 12),Z2337,Z3539⟩,⟨Z701,Z1789,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3800⟩,⟨(R Z966 u81 81),(R (R Z1984 u7 7) u55 55),Z2795,Z3963⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4161,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1242,(R Z2220 u123 123),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z557,(R Z1473 u61 61),Z2363,Z3620⟩,⟨(R Z749 u7 7),(R u98 Z1827 98),Z2647,Z3837⟩,⟨Z1023,Z2031,(R Z2908 u119 119),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z328 71),(R u18 Z1299 18),(R u12 Z2242 12),Z3333⟩,⟨Z624,Z1533,(R u63 Z2390 63),Z3691⟩,⟨Z805,Z1881,Z2693,Z3876⟩,⟨Z1064,Z2063,Z2965,Z4059⟩⟩,⟨⟨(R u71 Z347 71),(R Z1363 u59 59),(R Z2302 u61 61),Z3465⟩,⟨Z652,(R u98 Z1739 98),(R u128 Z2473 128),Z3756⟩,⟨Z935,(R u34 Z1922 34),Z2753,Z3912⟩,⟨(R u82 Z1109 82),(R (R Z2112 u73 73) u97 97),(R Z3017 u114 114),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1192,Z2179,(R (R Z3200 u61 61) u64 64)⟩,⟨(R u12 Z518 12),(R u12 Z1414 12),Z2342,Z3553⟩,⟨Z718,(R Z1794 u97 97),Z2604,Z3813⟩,⟨(R u18 Z971 18),Z2011,(R Z2804 u114 114),Z3969⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1259 u17 17),Z2224,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R (R Z561 u73 73) u76 76),Z1490,Z2370,Z3639⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1839 98),Z2655,Z3847⟩,⟨Z1037,Z2042,(R (R Z2933 u59 59) u61 61),Z4038⟩⟩,⟨⟨(R u71 Z332 71),(R u82 Z1319 82),Z2254,Z3341⟩,⟨Z630,(R Z1548 u96 96),(R u63 Z2398 63),Z3718⟩,⟨(R (R Z828 u76 76) u96 96),Z1892,Z2710,Z3883⟩,⟨(R Z1072 u81 81),Z2070,Z2972,Z4064⟩⟩,⟨⟨Z353,Z1369,(R Z2324 u111 111),Z3491⟩,⟨Z659,Z1752,(R u128 Z2477 128),Z3762⟩,⟨(R Z941 u17 17),(R u98 Z1937 98),Z2761,Z3917⟩,⟨(R u82 Z1120 82),(R u34 Z2122 34),(R (R Z3093 u59 59) u64 64),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4115,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z1153 u7 7) u55 55),(R u98 Z2145 98),Z3113⟩,⟨(R u1 Z417 1),(R (R Z1390 u95 95) u123 123),Z2329,Z3505⟩,⟨(R Z667 u73 73),(R Z1768 u33 33),Z2488,Z3773⟩,⟨Z952,(R u98 Z1950 98),(R Z2778 u50 50),Z3951⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4153,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1215,(R Z2196 u59 59),(R u128 Z3218 128)⟩,⟨Z525,Z1452,Z2354,Z3575⟩,⟨Z723,(R u34 Z1802 34),Z2623,Z3828⟩,⟨(R u82 Z997 82),Z2018,(R (R Z2881 u55 55) u64 64),Z3976⟩⟩,⟨⟨Z275,Z1274,Z2231,Z3321⟩,⟨(R u12 Z584 12),(R Z1498 u125 125),Z2377,Z3665⟩,⟨(R u12 Z782 12),Z1860,(R Z2671 u50 50),Z3860⟩,⟨(R Z1048 u17 17),Z2052,Z2947,Z4045⟩⟩,⟨⟨(R u71 Z340 71),(R u82 Z1331 82),Z2281,Z3399⟩,⟨Z637,(R u63 Z1571 63),Z2446,Z3733⟩,⟨(R u82 Z910 82),(R Z1901 u97 97),Z2736,Z3897⟩,⟨(R u18 Z1083 18),(R Z2086 u33 33),(R Z2991 u50 50),(R (R Z4073 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4123,Z88,Z88⟩,(R u71 Z1167 71),(R u98 Z2154 98),Z3117⟩,⟨(R u1 Z424 1),Z1394,Z2333,Z3524⟩,⟨Z674,Z1778,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3789⟩,⟨Z962,(R Z1979 u55 55),Z2787,Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4157,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R (R Z2217 u111 111) u123 123),(R u63 Z3246 63)⟩,⟨Z532,(R Z1469 u61 61),Z2359,Z3591⟩,⟨(R Z746 u7 7),(R u34 Z1813 34),(R Z2644 u123 123),Z3832⟩,⟨(R u82 Z1007 82),Z2025,Z2898,Z3980⟩⟩,⟨⟨Z288,(R u18 Z1290 18),(R u12 Z2239 12),Z3327⟩,⟨Z620,Z1509,Z2381,Z3684⟩,⟨(R u12 Z790 12),Z1872,Z2681,Z3873⟩,⟨Z1057,Z2060,(R (R Z2960 u123 123) u125 125),(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z344 71),Z1343,(R Z2297 u61 61),Z3462⟩,⟨Z646,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2458 u64 64),Z3739⟩,⟨Z924,(R u34 Z1910 34),(R Z2749 u119 119),Z3906⟩,⟨(R u82 Z1103 82),Z2093,Z2998,(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4129,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1186,Z2170,Z3196⟩,⟨(R u12 Z513 12),Z1403,Z2338,Z3540⟩,⟨Z704,Z1790,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3801⟩,⟨(R Z967 u81 81),(R u71 Z1988 71),(R Z2800 u114 114),Z3964⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4163,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R (R Z2221 u111 111) u123 123),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z558,Z1478,Z2364,Z3632⟩,⟨(R Z750 u7 7),(R u98 Z1828 98),Z2652,Z3839⟩,⟨Z1025,Z2033,Z2912,Z4025⟩⟩,⟨⟨(R u71 Z329 71),(R u18 Z1303 18),(R u12 Z2243 12),Z3335⟩,⟨Z625,Z1534,(R u63 Z2392 63),Z3697⟩,⟨Z807,Z1882,(R Z2697 u114 114),Z3880⟩,⟨Z1065,Z2064,Z2966,Z4060⟩⟩,⟨⟨(R u71 Z348 71),(R Z1364 u59 59),Z2307,Z3467⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2474,Z3758⟩,⟨Z936,(R u34 Z1924 34),Z2755,Z3913⟩,⟨(R u82 Z1113 82),(R (R Z2114 u73 73) u97 97),Z3071,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1198,Z2185,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u12 Z519 12),Z1424,Z2343,Z3559⟩,⟨Z719,(R Z1795 u97 97),(R (R Z2615 u55 55) u59 59),Z3816⟩,⟨(R u18 Z972 18),Z2013,(R Z2805 u114 114),Z3970⟩⟩,⟨⟨(R u65 Z237 65),(R Z1260 u17 17),Z2226,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R u12 Z571 12),(R Z1494 u95 95),Z2371,Z3641⟩,⟨Z777,Z1850,Z2656,Z3848⟩,⟨Z1038,Z2043,(R (R Z2934 u59 59) u61 61),Z4039⟩⟩,⟨⟨(R u71 Z333 71),(R u82 Z1323 82),Z2255,Z3380⟩,⟨Z631,(R Z1552 u96 96),(R u63 Z2399 63),Z3719⟩,⟨(R (R Z829 u76 76) u96 96),Z1893,(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨(R Z1074 u81 81),Z2076,Z2977,(R (R Z4067 u32 32) u96 96)⟩⟩,⟨⟨(R Z375 u7 7),Z1370,(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨Z660,Z1754,(R u128 Z2478 128),Z3763⟩,⟨Z948,(R u98 Z1942 98),Z2762,Z3940⟩,⟨(R u82 Z1121 82),(R u34 Z2125 34),(R (R Z3094 u59 59) u64 64),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4118,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1154 u7 7) u55 55),(R u98 Z2148 98),(R u128 Z3114 128)⟩,⟨(R u1 Z420 1),(R Z1391 u123 123),Z2330,Z3506⟩,⟨(R Z669 u73 73),(R Z1769 u33 33),Z2499,Z3774⟩,⟨Z953,Z1955,Z2781,Z3952⟩⟩,⟨⟨⟨Z174,Z4154,Z174,Z174⟩,Z1218,Z2200,(R u128 Z3219 128)⟩,⟨Z529,Z1453,Z2356,Z3578⟩,⟨Z724,(R u34 Z1803 34),Z2636,Z3829⟩,⟨(R u82 Z998 82),Z2019,(R (R Z2883 u55 55) u64 64),Z3977⟩⟩,⟨⟨Z282,(R (R Z1282 u73 73) u81 81),(R u12 Z2233 12),Z3323⟩,⟨(R u12 Z585 12),(R (R Z1499 u95 95) u125 125),Z2378,Z3680⟩,⟨(R u12 Z784 12),Z1866,Z2678,Z3861⟩,⟨Z1051,Z2054,Z2948,Z4046⟩⟩,⟨⟨(R u71 Z341 71),(R u82 Z1332 82),Z2283,Z3445⟩,⟨Z638,(R u63 Z1572 63),Z2450,Z3735⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1903 u97 97),Z2745,Z3901⟩,⟨(R u18 Z1087 18),(R Z2088 u33 33),Z2994,(R (R Z4074 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),(R Z3121 u123 123)⟩,⟨(R u1 Z426 1),(R u12 Z1397 12),Z2335,Z3536⟩,⟨Z680,Z1780,Z2525,Z3793⟩,⟨Z963,(R (R Z1982 u7 7) u55 55),Z2788,Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4158,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,(R Z2218 u111 111),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z555,(R Z1470 u61 61),Z2361,Z3596⟩,⟨Z747,(R u34 Z1814 34),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u82 Z1009 82),Z2026,(R u128 Z2900 128),Z4017⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1293 18),Z2240,Z3328⟩,⟨Z621,Z1510,(R u63 Z2385 63),Z3686⟩,⟨Z792,(R Z1877 u33 33),Z2682,Z3874⟩,⟨Z1058,Z2061,(R (R Z2961 u123 123) u125 125),Z4053⟩⟩,⟨⟨(R u71 Z345 71),Z1344,(R Z2299 u61 61),Z3463⟩,⟨Z647,(R u98 Z1735 98),(R Z2459 u64 64),Z3741⟩,⟨Z926,(R u34 Z1916 34),(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨(R u82 Z1107 82),Z2096,(R Z3015 u114 114),(R (R Z4078 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1188,Z2172,(R (R Z3198 u61 61) u64 64)⟩,⟨(R u12 Z516 12),(R u12 Z1404 12),Z2339,Z3542⟩,⟨Z707,Z1791,Z2594,Z3803⟩,⟨(R Z969 u81 81),(R u71 Z1997 71),(R Z2801 u114 114),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4164,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1251,(R (R Z2222 u111 111) u123 123),(R u128 (R u127 Z3295 127) 128)⟩,⟨(R (R Z559 u73 73) u76 76),Z1479,Z2365,Z3633⟩,⟨(R u71 Z752 71),(R u98 Z1836 98),Z2653,Z3840⟩,⟨Z1027,Z2039,Z2922,Z4034⟩⟩,⟨⟨(R u71 Z330 71),(R u18 Z1306 18),Z2250,Z3337⟩,⟨Z627,Z1535,(R u63 Z2394 63),Z3706⟩,⟨Z812,Z1886,(R Z2699 u114 114),Z3881⟩,⟨Z1069,Z2065,Z2968,Z4061⟩⟩,⟨⟨(R u71 Z349 71),(R Z1366 u59 59),Z2320,Z3488⟩,⟨Z654,Z1746,(R u128 Z2475 128),Z3759⟩,⟨Z937,(R u98 Z1932 98),Z2756,Z3914⟩,⟨(R u82 Z1115 82),(R (R Z2115 u73 73) u97 97),Z3086,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1211,(R Z2191 u59 59),(R u128 Z3214 128)⟩,⟨(R u12 Z521 12),Z1429,Z2344,Z3560⟩,⟨Z720,Z1799,(R (R Z2616 u55 55) u59 59),Z3823⟩,⟨(R u18 Z974 18),Z2014,Z2859,Z3971⟩⟩,⟨⟨(R u65 Z238 65),Z1262,Z2228,Z3317⟩,⟨(R u12 Z573 12),(R (R Z1495 u95 95) u125 125),Z2374,Z3642⟩,⟨(R u12 Z778 12),Z1852,Z2664,Z3854⟩,⟨Z1039,Z2045,(R (R Z2935 u59 59) u61 61),Z4040⟩⟩,⟨⟨(R u71 Z334 71),(R u82 Z1325 82),Z2257,Z3392⟩,⟨Z632,(R u63 Z1566 63),(R u63 Z2401 63),Z3721⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1894,(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z1076,Z2077,Z2978,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨(R Z377 u7 7),Z1381,(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨Z664,Z1763,Z2479,Z3764⟩,⟨Z949,(R u98 Z1943 98),Z2767,(R (R Z3946 u32 32) u96 96)⟩,⟨Z1129,(R u34 Z2128 34),(R (R Z3096 u59 59) u64 64),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4119,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1155 u7 7) u55 55),(R u98 Z2151 98),(R u128 Z3115 128)⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2331,Z3517⟩,⟨(R Z670 u73 73),(R Z1770 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3784⟩,⟨Z960,Z1958,Z2782,Z3955⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4155,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1230 u96 96),Z2205,Z3222⟩,⟨Z530,Z1455,Z2357,Z3579⟩,⟨Z725,(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨(R u82 Z999 82),Z2020,(R (R Z2884 u55 55) u64 64),Z3978⟩⟩,⟨⟨Z283,(R (R Z1285 u73 73) u81 81),Z2235,Z3324⟩,⟨Z618,Z1500,Z2379,Z3682⟩,⟨Z786,Z1867,Z2679,Z3866⟩,⟨Z1052,Z2055,Z2958,Z4048⟩⟩,⟨⟨(R u71 Z342 71),Z1337,Z2285,Z3449⟩,⟨Z639,(R u63 Z1573 63),Z2453,Z3737⟩,⟨Z917,(R Z1904 u97 97),(R (R Z2747 u119 119) u125 125),Z3902⟩,⟨(R u18 Z1089 18),(R Z2089 u33 33),Z2995,(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4127,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u98 Z2160 98),Z3177⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1398,Z2336,Z3538⟩,⟨Z681,Z1781,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3799⟩,⟨(R Z964 u81 81),(R (R Z1983 u7 7) u55 55),Z2789,Z3960⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,(R (R Z2219 u111 111) u123 123),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z556,(R Z1471 u61 61),Z2362,Z3613⟩,⟨(R Z748 u7 7),(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R u82 Z1011 82),Z2028,(R u128 Z2902 128),Z4018⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),(R u12 Z2241 12),Z3331⟩,⟨Z622,Z1532,(R u63 Z2388 63),Z3688⟩,⟨(R u12 Z795 12),Z1880,Z2692,Z3875⟩,⟨Z1063,Z2062,(R (R Z2964 u123 123) u125 125),Z4056⟩⟩,⟨⟨(R u71 Z346 71),Z1355,(R Z2300 u61 61),Z3464⟩,⟨Z648,(R u98 Z1736 98),(R Z2460 u64 64),Z3745⟩,⟨Z934,(R u34 Z1917 34),(R (R Z2752 u119 119) u125 125),Z3909⟩,⟨(R u82 Z1108 82),Z2102,(R Z3016 u114 114),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1189,Z2174,(R (R Z3199 u61 61) u64 64)⟩,⟨(R u12 Z517 12),(R u12 Z1410 12),Z2341,Z3543⟩,⟨Z713,Z1792,Z2598,Z3806⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),(R Z2802 u114 114),(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4167,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1256 u17 17),Z2223,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R (R Z560 u73 73) u76 76),Z1481,Z2368,Z3635⟩,⟨(R u71 Z755 71),(R u98 Z1837 98),Z2654,Z3842⟩,⟨Z1032,Z2040,Z2932,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z331 71),(R u82 Z1316 82),Z2252,Z3339⟩,⟨Z628,Z1536,(R u63 Z2396 63),Z3716⟩,⟨Z818,Z1887,Z2700,Z3882⟩,⟨(R Z1070 u81 81),Z2067,Z2971,Z4063⟩⟩,⟨⟨(R u71 Z352 71),(R Z1367 u59 59),(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨Z658,Z1751,Z2476,Z3760⟩,⟨(R Z940 u17 17),(R u98 Z1936 98),Z2757,Z3916⟩,⟨(R u82 Z1119 82),(R u34 Z2119 34),(R (R Z3092 u59 59) u64 64),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1212,(R Z2193 u59 59),(R u128 Z3215 128)⟩,⟨(R u12 Z522 12),(R (R Z1446 u76 76) u96 96),Z2345,Z3572⟩,⟨Z721,(R u34 Z1800 34),(R (R Z2619 u55 55) u59 59),Z3826⟩,⟨(R u18 Z983 18),Z2015,Z2872,Z3972⟩⟩,⟨⟨(R u65 Z239 65),Z1265,Z2229,Z3318⟩,⟨(R u12 Z574 12),(R (R Z1496 u95 95) u125 125),Z2375,Z3644⟩,⟨Z779,Z1854,Z2665,Z3858⟩,⟨Z1043,Z2046,(R (R Z2938 u59 59) u61 61),Z4041⟩⟩,⟨⟨(R u71 Z335 71),(R u82 Z1328 82),(R Z2275 u76 76),Z3393⟩,⟨Z633,(R u63 Z1568 63),(R u63 Z2402 63),Z3722⟩,⟨(R u82 Z906 82),Z1898,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨(R u18 Z1077 18),Z2080,(R Z2989 u50 50),(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨(R Z378 u7 7),(R Z1388 u95 95),(R Z2327 u125 125),Z3496⟩,⟨(R Z665 u73 73),Z1764,(R u128 Z2480 128),Z3765⟩,⟨Z950,(R u98 Z1948 98),Z2768,Z3949⟩,⟨Z1130,(R u34 Z2131 34),(R u128 Z3109 128),Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
