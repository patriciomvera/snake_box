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
private def s2538828 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 11437260579666835947542) (lf 68725718605901) (lf 3522875)) (node (lf 1269787) (lf 1745097) (lf 1612345848116297766) (lf 3441009)) (node (lf 123705863938193) (lf 15906611405) (lf 1657386792527921232) (lf 138549069316126)) (node (lf 11611234445) (lf 14832836821) (lf 16980484285) (lf 138554572243056))) (node (node (lf 13892968607) (lf 8120639541) (lf 121510733389981) (lf 3440975)) (node (lf 12550643867) (lf 127008023109831) (lf 66528037642281) (lf 3449251)) (node (lf 10847144912192706764806) (lf 62128917192783) (lf 134156727763122) (lf 126456320278586)) (node (lf 26941189365777) (lf 118761685926038) (lf 3195139) (lf 26941189365777))) (node (node (lf 1237141) (lf 103916399648939) (lf 6376087631) (lf 3490139)) (node (lf 121508719730829) (lf 14564335817) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 12416524455) (lf 123709085573265) (lf 139104664576181) (lf 123159127523406)) (node (lf 1378133375436881971) (lf 8120967257) (lf 3522841) (lf 1378133375436881971))) (node (node (lf 3691241495) (lf 103916399665309) (lf 15101272225) (lf 3457383)) (node (lf 10805829783) (lf 129207314784459) (lf 68727060930605) (lf 113260167282716)) (node (lf 10994736881380184383498) (lf 14430150867) (lf 16712016089) (lf 136354072559706)) (node (lf 4094107701) (lf 12765570287955624935450) (lf 3309867) (lf 4094107701)))) (node (node (node (lf 13423149193) (lf 101717107859607) (lf 53332555767837) (lf 3195205)) (node (lf 32437539397643) (lf 47834058006599) (lf 127008828350631) (lf 3539313)) (node (lf 1482921) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 117659958689846)) (node (lf 12684992653) (lf 16443416725) (lf 1139544861982818492) (lf 12684992653))) (node (node (lf 13825851550) (lf 136351858475188) (lf 139103322218653) (lf 3244369)) (node (lf 14698143899) (lf 1646665) (lf 132506789404873) (lf 3375485)) (node (lf 127005875364007) (lf 62127843418129) (lf 68727597867123) (lf 1687630)) (node (lf 97318524526737) (lf 53332287348821) (lf 3293443) (lf 97318524526737))) (node (node (lf 1269911) (lf 103366643826842) (lf 6375989279) (lf 3408225)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 130307900137643) (lf 1179664)) (node (lf 15637815465) (lf 123709085524113) (lf 1117027414004367540) (lf 133054732320846)) (node (lf 12282405043) (lf 123709622509769) (lf 3440927) (lf 12282405043))) (node (node (lf 30238650327047) (lf 139100906021021) (lf 194620672491619) (lf 3309929)) (node (lf 2214846493) (lf 128657491853515) (lf 132507057873101) (lf 136349911810076)) (node (lf 129205167055019) (lf 133605361377491) (lf 1121530463204868280) (lf 131956428636256)) (node (lf 12685058227) (lf 990912328639266970) (lf 3506479) (lf 12685058227)))) (node (node (node (lf 15944059559947) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3162439)) (node (lf 50029859659787) (lf 56630151012359) (lf 127008761233574) (lf 3473779)) (node (lf 30239724216359) (lf 14027448523) (lf 63228563054643) (lf 128655075131446)) (node (lf 1360121175547961386) (lf 48934106587159) (lf 2072817) (lf 1360121175547961386))) (node (node (lf 10035389090458612408328) (lf 33539064487979) (lf 9298167940976811278492) (lf 3408215)) (node (lf 33537319477275) (lf 4899528713) (lf 128108608430249) (lf 3506557)) (node (lf 126456052433063) (lf 101553310987325458780586000) (lf 68727329415221) (lf 1884262)) (node (lf 132503030849681) (lf 6510288983) (lf 3449251) (lf 132503030849681))) (node (node (lf 1728667) (lf 1548349) (lf 12986944728738600517664) (lf 3539297)) (node (lf 18144022454295) (lf 50033081278475) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 32438747504683) (lf 63227757764691) (lf 66528306077753) (lf 123159664394326)) (node (lf 12550856883) (lf 1117015867454554312) (lf 3178789) (lf 12550856883))) (node (node (lf 12282224791) (lf 4228341807) (lf 15705358563) (lf 3441003)) (node (lf 53328528793617) (lf 6241787981) (lf 130307900154029) (lf 113260301500446)) (node (lf 3288703019) (lf 5973385299) (lf 1711436585663037532) (lf 131956831289446)) (node (lf 16443187381) (lf 120410617757850) (lf 3309875) (lf 16443187381)))) (node (node (node (lf 112161729937549) (lf 66524279136309) (lf 123709890977949) (lf 3244363)) (node (lf 10404369013426366930954) (lf 12027736550504451858438) (lf 62129454243881) (lf 3252619)) (node (lf 56628540203047) (lf 1712209) (lf 1666395090623021106) (lf 1523770)) (node (lf 11879702695) (lf 12617996333166656897046) (lf 1974497) (lf 11879702695))) (node (node (lf 14026940553) (lf 11584834534455804051498) (lf 6510338135) (lf 3539287)) (node (lf 121506840682651) (lf 14027399367) (lf 1925227) (lf 3441023)) (node (lf 7046766631) (lf 123709085573321) (lf 13724936101522781667380) (lf 2031736)) (node (lf 32439284441139) (lf 6510288981) (lf 3383707) (lf 32439284441139))) (node (node (lf 14295474325) (lf 68723570860077) (lf 15101305049) (lf 3342691)) (node (lf 10551960982613844549658) (lf 12175328513094859710474) (lf 68727060930667) (lf 86871887822876)) (node (lf 58827831894059) (lf 1522279351986061395) (lf 1693419987324829752) (lf 123159932829786)) (node (lf 1482805) (lf 51133398212635) (lf 3326245) (lf 1482805))) (node (node (lf 3825393673) (lf 4228243487) (lf 57731273482311) (lf 3244397)) (node (lf 6509830161) (lf 14832738507) (lf 1135037413930401964) (lf 126454441230366)) (node (lf 7315267629) (lf 7852499029) (lf 16980549869) (lf 131957099724906)) (node (lf 31339772796967) (lf 68725987057755) (lf 3522871) (lf 31339772796967))))) (node (node (node (node (lf 2617434119) (lf 11437260579666835849238) (lf 51133398229021) (lf 3350935)) (node (lf 17044376608779) (lf 1745101) (lf 1612345848116068390) (lf 3457393)) (node (lf 123156108116112) (lf 8707854109071898132620) (lf 1657386792527921200) (lf 1425454)) (node (lf 15906218155) (lf 16443449557) (lf 16980353213) (lf 138555109113976))) (node (node (lf 11678236816) (lf 8120639529) (lf 139103053766813) (lf 3457359)) (node (lf 14698127515) (lf 117661570236615) (lf 13282160193960348811304) (lf 3539321)) (node (lf 100617059377319) (lf 53331750412305) (lf 1099011914909499570) (lf 131953878499386)) (node (lf 62125695688749) (lf 118761685827734) (lf 3227907) (lf 62125695688749))) (node (node (lf 1269909) (lf 102816351084699) (lf 6376087583) (lf 3244381)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 1630362445917274154) (lf 86871082516496)) (node (lf 11342766217) (lf 132505178595473) (lf 134706483601589) (lf 126457662455886)) (node (lf 1378164161762459699) (lf 8120901705) (lf 3244315) (lf 1378164161762459699))) (node (node (lf 5838725143) (lf 139100906021045) (lf 1013430876934635680) (lf 3506535)) (node (lf 10671579287) (lf 129207314800843) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 102816082665643) (lf 133605361361107) (lf 16712016057) (lf 138553095848026)) (node (lf 7852204085) (lf 12765570287405265141786) (lf 3359023) (lf 7852204085)))) (node (node (node (lf 2885902347) (lf 828762948696850582) (lf 68725987057741) (lf 3227973)) (node (lf 50029725442059) (lf 56630687899719) (lf 127558852821190) (lf 3359091)) (node (lf 1482925) (lf 1504253957957607498) (lf 1990771) (lf 119858981978166)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 778303) (lf 15906349229))) (node (node (lf 1187857) (lf 136351858475176) (lf 9298167940976811344076) (lf 3162451)) (node (lf 120409073901723) (lf 5436416071) (lf 132506789404841) (lf 3391869)) (node (lf 100067236446375) (lf 62128917192777) (lf 66528306159701) (lf 1753174)) (node (lf 132503030849709) (lf 66526426882133) (lf 3326211) (lf 132503030849709))) (node (node (lf 1466519) (lf 103366643761306) (lf 1843297) (lf 3440993)) (node (lf 8117414155484147122316) (lf 58829174317131) (lf 129207851638955) (lf 113259361976336)) (node (lf 15637881001) (lf 132505178546321) (lf 1135041812513849524) (lf 136353267253326)) (node (lf 133602945179827) (lf 136904298930391) (lf 3473695) (lf 133602945179827))) (node (node (lf 47830836371463) (lf 1135011022429913260) (lf 194621209362531) (lf 3342697)) (node (lf 53328528793629) (lf 128657491869899) (lf 132507057873069) (lf 138548935098396)) (node (lf 102266259734699) (lf 14698602707) (lf 2072701) (lf 136354475212896)) (node (lf 16443154611) (lf 120960977617050) (lf 3522863) (lf 16443154611)))) (node (node (node (lf 24740957921293) (lf 100617260679318) (lf 123709890978005) (lf 3211591)) (node (lf 50031738740763) (lf 56630687883271) (lf 1908841) (lf 3506547)) (node (lf 56628003282983) (lf 14027448519) (lf 1666395641519816786) (lf 131953610063926)) (node (lf 1360121175547961382) (lf 48934106488855) (lf 2072801) (lf 1360121175547961382))) (node (node (lf 11879456909) (lf 33539064487963) (lf 9298154428528259072156) (lf 3424599)) (node (lf 33537051025429) (lf 5973352521) (lf 132506789159081) (lf 3359103)) (node (lf 1384489) (lf 123709085573325) (lf 68727597867093) (lf 1917034)) (node (lf 132503030800529) (lf 66526426882121) (lf 3482023) (lf 132503030800529))) (node (node (lf 1728691) (lf 33539064504349) (lf 12986944728738600452128) (lf 3162467)) (node (lf 34636696870935) (lf 58829174300683) (lf 129758144315562) (lf 131951059927056)) (node (lf 58827026571307) (lf 63228026200147) (lf 1693419988130267224) (lf 126458199326806)) (node (lf 133603213631667) (lf 1794139) (lf 3195173) (lf 133603213631667))) (node (node (lf 14429708439) (lf 4228341791) (lf 16242229475) (lf 3457387)) (node (lf 2214830097) (lf 7315529805) (lf 1135039063399416012) (lf 117658348077086)) (node (lf 4094009387) (lf 7852433491) (lf 1711436585663037500) (lf 133056342933606)) (node (lf 12685058197) (lf 1810525) (lf 3359031) (lf 12685058197)))) (node (node (node (lf 11745353873) (lf 3825655849) (lf 139103053766869) (lf 3342667)) (node (lf 10671595675) (lf 118211393167559) (lf 66527500755017) (lf 3375481)) (node (lf 56628003266567) (lf 53331750412365) (lf 134706483585203) (lf 113262180548666)) (node (lf 11745452199) (lf 12617996333166656798742) (lf 138555110064352) (lf 11745452199))) (node (node (lf 11879587985) (lf 11584834534455804051482) (lf 6510338127) (lf 3359067)) (node (lf 121508719730843) (lf 14564270279) (lf 59930565173323) (lf 3473791)) (node (lf 7046832169) (lf 132505178595529) (lf 136905641320661) (lf 2064508)) (node (lf 63225610018867) (lf 8120901717) (lf 3408145) (lf 63225610018867))) (node (node (lf 116560313417877) (lf 68723570860061) (lf 123709890961569) (lf 3359079)) (node (lf 10551960982613844549654) (lf 12175328519691929477130) (lf 62129722712141) (lf 100066027552796)) (node (lf 58827026554891) (lf 1522279352254496851) (lf 16712114393) (lf 126458467762266)) (node (lf 3825639475) (lf 50033349713947) (lf 3211559) (lf 3825639475))) (node (node (lf 5973155863) (lf 630857) (lf 57731273482279) (lf 3309933)) (node (lf 88521357631633) (lf 15906480331) (lf 1135039063399170220) (lf 128653464518686)) (node (lf 7315365933) (lf 14564368595) (lf 16980549853) (lf 136355146301546)) (node (lf 31339772796951) (lf 53332555816989) (lf 3359035) (lf 31339772796951))))) (node (node (node (node (lf 4764917767) (lf 11437260579116744491030) (lf 68725718605853) (lf 3547567)) (node (lf 32437673631771) (lf 14228750536) (lf 1612345298024710182) (lf 3482023)) (node (lf 160532187676712) (lf 1695823) (lf 1657386792527724592) (lf 1490998)) (node (lf 12685025453) (lf 14564368533) (lf 139104664395965) (lf 12685025453))) (node (node (lf 13825720464) (lf 136901614297269) (lf 123709890928797) (lf 3490127)) (node (lf 120409073885339) (lf 126457663258823) (lf 13282196222757367775272) (lf 3187075)) (node (lf 127005338443943) (lf 62127843434513) (lf 133605831098546) (lf 136351925076026)) (node (lf 62125695688745) (lf 118211594469526) (lf 3260675) (lf 62125695688745))) (node (node (lf 1466517) (lf 846779546229620890) (lf 6376054863) (lf 3318163)) (node (lf 8117288054694580748428) (lf 15638143177) (lf 1630361895557480490) (lf 100065222246416)) (node (lf 15637749927) (lf 123709085556881) (lf 136905641074869) (lf 128656685744206)) (node (lf 1378164162030895155) (lf 123709622509781) (lf 3359007) (lf 1378164162030895155))) (node (node (lf 5838659591) (lf 103916399599773) (lf 1859683) (lf 3178857)) (node (lf 87971601793174) (lf 119860593524939) (lf 13429788191944845393964) (lf 123155772080156)) (node (lf 129204361732267) (lf 14698586323) (lf 16711884985) (lf 126458870415456)) (node (lf 7852236853) (lf 121510733439179) (lf 3408175) (lf 7852236853)))) (node (node (node (lf 5033385995) (lf 101167352135846) (lf 53332555702301) (lf 3293509)) (node (lf 50031738724379) (lf 56630687948871) (lf 127558852821158) (lf 3391859)) (node (lf 12081004712) (lf 1504253957957607494) (lf 64329148555347) (lf 123157516910646)) (node (lf 1433647) (lf 1761367) (lf 25636356158) (lf 1433647))) (node (node (lf 10035389081661512712200) (lf 136351858458792) (lf 8265136760400524181660) (lf 3342675)) (node (lf 14698373275) (lf 5973286983) (lf 136904835915977) (lf 3416479)) (node (lf 126455515512999) (lf 62127843385361) (lf 66528306159669) (lf 1785946)) (node (lf 97318524493969) (lf 53332287348809) (lf 3350935) (lf 97318524493969))) (node (node (lf 1728663) (lf 846779546229620890) (lf 53332555735073) (lf 3490145)) (node (lf 8117414157133615890572) (lf 58829979623499) (lf 129758144512202) (lf 119856431841296)) (node (lf 8560118009301034123400) (lf 1728595) (lf 1135043461982617780) (lf 138552290541646)) (node (lf 12550840499) (lf 136903762043081) (lf 3490079) (lf 12550840499))) (node (node (lf 47832447049751) (lf 1135011022027194524) (lf 194621209395299) (lf 3359083)) (node (lf 2214846481) (lf 5436448843) (lf 139104127639757) (lf 100066161770526)) (node (lf 128654538801323) (lf 16309215443) (lf 68727329366109) (lf 138553498501216)) (node (lf 12685090997) (lf 120960977551514) (lf 3162419) (lf 12685090997)))) (node (node (node (lf 95118293082253) (lf 1515577) (lf 123709890977997) (lf 3342663)) (node (lf 50031738707979) (lf 12027664488512367419398) (lf 66528037642343) (lf 3277173)) (node (lf 56628540153895) (lf 13893198023) (lf 1666395641519816754) (lf 136351656640566)) (node (lf 1360121175480811558) (lf 47834326425623) (lf 2040049) (lf 1360121175480811558))) (node (node (lf 14026940557) (lf 33539064422427) (lf 9298167940976408625308) (lf 3473751)) (node (lf 51129237069837) (lf 7047094345) (lf 1117020816129196200) (lf 3383707)) (node (lf 3288670247) (lf 132505178595533) (lf 68727597867061) (lf 1966192)) (node (lf 1080961229026328744) (lf 8120901719) (lf 3514795) (lf 1080961229026328744))) (node (node (lf 945853788618670228) (lf 68723570860085) (lf 12986944728738332016672) (lf 3260771)) (node (lf 10551960966121102983190) (lf 58829979607051) (lf 129207784521898) (lf 136349106503696)) (node (lf 58827831877675) (lf 63228026216531) (lf 1693419988130267192) (lf 128657222615126)) (node (lf 16308953267) (lf 51133398278219) (lf 3260709) (lf 16308953267))) (node (node (lf 14429905047) (lf 4228309039) (lf 16242262243) (lf 3506539)) (node (lf 6509830173) (lf 7315628109) (lf 1135039063399415980) (lf 119857371365406)) (node (lf 7315234859) (lf 6241853525) (lf 1711436585662906428) (lf 136354877866086)) (node (lf 16443220149) (lf 53332555817045) (lf 3424567) (lf 16443220149)))) (node (node (node (lf 13892837521) (lf 66524279136297) (lf 121510733455517) (lf 3359055)) (node (lf 102815008792731) (lf 127007486189767) (lf 66527500754985) (lf 3408249)) (node (lf 56628540137479) (lf 62127843434573) (lf 134156727894226) (lf 119859250413626)) (node (lf 96768768688294) (lf 12617996332616565440534) (lf 3162371) (lf 96768768688294))) (node (node (lf 14027071633) (lf 11584834534455803985946) (lf 6510338079) (lf 3391835)) (node (lf 103914654638229) (lf 15638012103) (lf 59930564976683) (lf 3506559)) (node (lf 7046897705) (lf 114912858284177) (lf 136905641320629) (lf 117661569302606)) (node (lf 63225878454323) (lf 66526963769417) (lf 3490065) (lf 63225878454323))) (node (node (lf 1237015) (lf 68723570810909) (lf 15101305041) (lf 3408231)) (node (lf 10551960982613777399830) (lf 120410416455883) (lf 68726792478765) (lf 102265050841116)) (node (lf 58827831861259) (lf 120410953392339) (lf 16712114361) (lf 128657491050586)) (node (lf 4094074931) (lf 12765570287955625001034) (lf 3326247) (lf 4094074931))) (node (node (lf 5973155873) (lf 178126521466952) (lf 57731273252903) (lf 3285391)) (node (lf 123705863954589) (lf 14832771277) (lf 1974385) (lf 131951999451166)) (node (lf 11879686315) (lf 14832804051) (lf 16980549821) (lf 138554169589866)) (node (lf 30239992635415) (lf 68725718605909) (lf 3391803) (lf 30239992635415))))) (node (node (node (node (lf 4765048839) (lf 101717107957911) (lf 68725987057749) (lf 3178821)) (node (lf 50029859676187) (lf 1630279) (lf 128108608643271) (lf 3506545)) (node (lf 1417385) (lf 44535523139655) (lf 1657386792259289136) (lf 113261912113206)) (node (lf 15906250925) (lf 16443482325) (lf 139104127525053) (lf 15906250925))) (node (node (lf 13825851536) (lf 136901614297257) (lf 123709890863261) (lf 3539279)) (node (lf 12550660251) (lf 126458200129735) (lf 13282196226605859799080) (lf 3219847)) (node (lf 127005875314855) (lf 62128917192781) (lf 2007157) (lf 138550948364346)) (node (lf 62125695688721) (lf 1777753) (lf 3285391) (lf 62125695688721))) (node (node (lf 1728661) (lf 103366643826858) (lf 6376054815) (lf 3375457)) (node (lf 8117414157133615939732) (lf 1663051) (lf 130307900334251) (lf 102264245534736)) (node (lf 12416589993) (lf 132505178579089) (lf 1135043461982863540) (lf 131955220676686)) (node (lf 102816619602099) (lf 136903762043093) (lf 3408159) (lf 102816619602099))) (node (node (lf 5838921751) (lf 139100906021037) (lf 63229100089443) (lf 3211625)) (node (lf 1318945) (lf 128656686547147) (lf 139104396091627) (lf 131951865233436)) (node (lf 129205167038635) (lf 16309199059) (lf 136904835801273) (lf 128657893703776)) (node (lf 12416622771) (lf 120960977617098) (lf 3457327) (lf 12416622771)))) (node (node (node (lf 5033517067) (lf 101167352135830) (lf 68725987057693) (lf 3342661)) (node (lf 32437673615371) (lf 47834057990151) (lf 127558852591782) (lf 3424627)) (node (lf 1368103) (lf 1504253957890457670) (lf 64329148424243) (lf 126456051843126)) (node (lf 11142112670088899674150) (lf 48934106587207) (lf 2072825) (lf 11142112670088899674150))) (node (node (lf 10035389090458612408332) (lf 1531963) (lf 9298167940976811344028) (lf 3359063)) (node (lf 1286173) (lf 7047028807) (lf 136904835915945) (lf 3441021)) (node (lf 126456052383911) (lf 62128917192721) (lf 68727329415253) (lf 1835104)) (node (lf 132503030849705) (lf 66526963769431) (lf 3416479) (lf 132503030849705))) (node (node (lf 1466523) (lf 102816283967642) (lf 12986944728738600517712) (lf 3514795)) (node (lf 1302559) (lf 58829979639883) (lf 129758144512170) (lf 123154966773776)) (node (lf 1400875) (lf 50033618231379) (lf 2039929) (lf 119861129461846)) (node (lf 133603213615283) (lf 1117012018962530504) (lf 3522847) (lf 133603213615283))) (node (node (lf 47832446984199) (lf 4228341815) (lf 133606435250403) (lf 3391851)) (node (lf 6509830175) (lf 6241755211) (lf 139104127639725) (lf 1294366)) (node (lf 128655344107691) (lf 16309248211) (lf 68727329235005) (lf 128658296356966)) (node (lf 12416622741) (lf 990912328639266970) (lf 3277107) (lf 12416622741)))) (node (node (node (lf 112710479126669) (lf 3825655861) (lf 139103322218715) (lf 3162443)) (node (lf 10404224882845128286218) (lf 12027736546106405347334) (lf 62129454243913) (lf 3309941)) (node (lf 30239724199943) (lf 114363102478534) (lf 1666395641519685682) (lf 138550679928886)) (node (lf 11879702699) (lf 12617996333166656897094) (lf 2040033) (lf 11879702699))) (node (node (lf 10805715081) (lf 32439015923739) (lf 6510338139) (lf 3490135)) (node (lf 51131384569883) (lf 7047159881) (lf 1117024664621220008) (lf 3408255)) (node (lf 3825541159) (lf 114912858316945) (lf 13724918087124272185396) (lf 1982578)) (node (lf 1466419) (lf 66526963769429) (lf 3547567) (lf 1466419))) (node (node (lf 12147990677) (lf 33539064438813) (lf 12986944727638820388896) (lf 3309923)) (node (lf 86441664369572614550798358) (lf 12175256455500821782538) (lf 1941613) (lf 138548129792016)) (node (lf 32438747488267) (lf 1522266157846528083) (lf 1693419988130136120) (lf 136353804124246)) (node (lf 16308986035) (lf 51133398278171) (lf 3309861) (lf 16308986035))) (node (node (lf 118209782210711) (lf 4228309023) (lf 1892455) (lf 3539307)) (node (lf 53328528777233) (lf 14027432139) (lf 1080994218401956012) (lf 123155906297886)) (node (lf 4094042157) (lf 7852466261) (lf 1711436585126035516) (lf 138553901154406)) (node (lf 1499191) (lf 53332555817037) (lf 3506487) (lf 1499191)))) (node (node (node (lf 13892968593) (lf 8120639543) (lf 139103053766861) (lf 3408207)) (node (lf 120407194837147) (lf 127008023060679) (lf 66528037642313) (lf 3424633)) (node (lf 10847144907794660253702) (lf 53331750412361) (lf 134156727894194) (lf 123157785346106)) (node (lf 1450033) (lf 118761685926086) (lf 3187075) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 11584834533905444192282) (lf 6376087639) (lf 3473755)) (node (lf 121508719763613) (lf 13490512009) (lf 1630362445917470794) (lf 3539327)) (node (lf 11879653543) (lf 132506252353743) (lf 139104664576213) (lf 119860592590926)) (node (lf 63225878470707) (lf 6510288969) (lf 3522833) (lf 63225878470707))) (node (node (lf 2080563207) (lf 68723570745373) (lf 15101304993) (lf 3424615)) (node (lf 10805829787) (lf 129206509478091) (lf 68727060930637) (lf 1277980)) (node (lf 10994520702001000833034) (lf 133605092925651) (lf 136905641107641) (lf 131956025983066)) (node (lf 7852171315) (lf 12765570287955625000986) (lf 3162411) (lf 7852171315))) (node (node (lf 10330573028833030750228) (lf 1679561) (lf 1612345848116297798) (lf 3375473)) (node (lf 123705863954577) (lf 14027432077) (lf 62129722695729) (lf 136350046027806)) (node (lf 12684992683) (lf 16443416787) (lf 16980484317) (lf 136355548954736)) (node (lf 11437260579666835947558) (lf 51133398294557) (lf 3506491) (lf 11437260579666835947558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0a3c2c369073d 0xc223c3c6c9034e 0xa123c4c3210876 0x1e1c283478b8582) (w 0x196e35a865a8f1b 0x1da22e2c6b50b89 0x9223c7c77f0782 0xf043b247918092)) (q (w 0x20412447938eea 0x1e5e350869e8f2b 0x1a0634f86a10d01 0x192a3ccc46f0915) (w 0x1e7634f879b8d42 0x12542a9479f88aa 0x1e8e2e286468f43 0x1af42c647a581b6))) (q (q (w 0x17343d4c5b50f4f 0x16323d6c0db0f57 0x1a6c3d7c5b90d66 0x1ece35a869a8f63) (w 0x1aca3dac6b50c8d 0x1ede2c686470d6a 0x196c34d47b988aa 0x17ee35a85fa8f77)) (q (w 0x1214330c5b30cc1 0x1efe0a0820e8f7b 0x17ca3e0c7b10f41 0xb8c1f345f38f66) (w 0x1f0e10a820e8f67 0x19fa3e2c145096d 0xa123e3c6b30d6a 0x173a19bc337067a)))) (q (q (q (w 0x1a6433c45cf8b6e 0x139613e84e50c16 0x63a2dec64f0b79 0x74c10746798232) (w 0x1f2e0e982468f93 0x172a3d8c7b10aad 0x9223e6c5e70d0a 0x11523e7c1d7014e)) (q (w 0x1c0a3e8c32f01f2 0x9dc37747d384e2 0xba23ebc7050fab 0x10e43a747d986de) (w 0x2a41f547db886e 0x1f7e04980d88fbb 0x49c247814b0419 0x1e3624a878c8fc3))) (q (q (w 0x11523f1c1590321 0x17b23f2c0e70782 0x70c2e885ed8d4a 0x7c42a641c3820a) (w 0x14d412a85728fcf 0x69425085028fd3 0xae416083a28fd7 0x156434085028fdb)) (q (w 0x1e523f7c4d9092a 0x18406d479584a2 0x1cea3f8c27701de 0x1fce396872f082e) (w 0x12323fac6990c15 0x16443b647f78252 0x1cec13487188ff3 0x1aac35686488ff7))))) (q (q (q (q (w 0x1ffe13482488ffb 0x188a400c64f0c99 0x193c31246238d0a 0x17d2401c5e90c4b) (w 0x1e8c22945f58b62 0x201e35a863a900b 0x16d42ff48098c8e 0x203635685fc9017)) (q (w 0x202c320480f8b8e 0x1c7c134876c9017 0x204e40386a89023 0x176413e85ad0c1d) (w 0x205e19c8284902b 0x205a40cc2a1062d 0x1ae42c64817882a 0x107c16e83ec8d73))) (q (q (w 0x20762d985e69037 0x207e39784390e55 0x208639483330509 0x208e37784470e55) (w 0x173410185b50bed 0x209635086328bef 0x20a61cd88278b92 0x1a6c317c6b50c5d)) (q (w 0x20b62fa85c89057 0x1a2628385b70d11 0x1aea417c2730ddd 0x179e2c685e70d0a) (w 0x16dc2f548318326 0x188241ac1931067 0xc341cd8837904a 0x20ee09482129073)))) (q (q (q (w 0x1c5220fc41f0509 0x20f63868709075e 0x1aaa41fc62f0c8d 0x16d42e648418d5a) (w 0x173620982848b6b 0x17540e285a70bdd 0x169e303827c838b 0x16b608285ad0bb1)) (q (w 0x1cb22ecc36b0741 0x5a40ce484386d6 0x211e13a8702908b 0x212639487050042) (w 0x392425c16909a5 0x11bc267484d80e6 0x214605480e4909f 0x105c1f5485380e2))) (q (q (w 0x215e35a861c90ab 0x216e18688598c8e 0x18c442ec6ad0c79 0x2186237852490bf) (w 0x218e09284ab091d 0x123a414c82901b5 0x125439a48658252 0x219e2cb85990e72)) (q (w 0x21a637782790e05 0x1cb2435c4950905 0x21b639580a9087e 0x20e639588390e51) (w 0x1d62437c4670df5 0x36a438c6e5010e 0x21ce13c81930f9a 0xb7c0b284f109a1)))))) (q (q (q (q (q (w 0x21d61b083a089a3 0x83a35ec64f0d79 0x16cc341487783a2 0x1db420287588b67) (w 0x62c26946838dca 0x1ad4336487982fe 0x1a0634085588cdb 0x8a611581090451)) (q (w 0x1a3a115c34d07e1 0x1ad4345468f8d42 0xfc417c82e68d17 0x21f6010887b87d6) (w 0x12fc43fc66d0d51 0x115e3ce84569103 0x1aba3cec69b0ab1 0x16c634f85750b62))) (q (q (w 0x1a7e0f381ed0491 0x1744357c6a50b39 0x56c441c1050002 0x14ac2ab488582a6) (w 0x22261e08556910f 0x155a445c6ad0d19 0x5640ca488d8be6 0x1a34356865c911f)) (q (w 0x167c2ce80008cbb 0x167e29485168b3b 0x1a3610185f30ab1 0xa12448c6ad0bc9) (w 0x16dc30048938676 0x180626b85768b6f 0x115c444c21f1111 0x46424244578782)))) (q (q (q (w 0x17ee2fd86a8912b 0x225e19781a70a0d 0x133a44cc4950ab1 0x1a0428344e789ce) (w 0x226e2c384cc8d03 0x107a44ec24902d5 0x107e1f3841b8836 0xfc244fc0a907e1)) (q (w 0x392450c0ad06d6 0x2b41f548a3809a 0x19ce3428672914b 0x19ba342c1590985) (w 0x119c26248a78d5a 0x22ae2db82389153 0x13140c888910cdd 0x1a9431548918b16))) (q (q (w 0x1a9430b462b8c0e 0x205e20988168c2f 0x1c0a456c2e307e1 0x22c641188af8042) (w 0xfb2459c4d90aed 0x22de1f388b580a2 0x11cc136889d09a9 0xdbc083810900a6)) (q (w 0x84436812d07e2 0x105420b8285053a 0x207c45b84190826 0x111439482e31046) (w 0x21b6395843f0e5a 0xce419985cd116d 0x207c171886d062e 0x10fc39684450e52))))) (q (q (q (q (w 0x117c45145cd8e56 0x21b605483ed07e2 0x10fc3968823103e 0x122c398489d8e56) (w 0x12fc249886708ca 0x16bc33f866f0a06 0x64c2f185e50b72 0x7445883150f0e)) (q (w 0x1ca4411858b0042 0x1364163872b088a 0x164c39d85990e6a 0x1343ee45af903e) (w 0x1ccc08785ae8bc7 0x1ce22e6c89d0b9a 0xe1402d45e5843e 0xa120f7c05503de))) (q (q (w 0xe941d0829b078a 0x1cb416e836b0cdf 0xa9245cc6ef0886 0xe9445dc3a10576) (w 0x9c1b58129117b 0x1dc05480e501fe 0x112422086ef0e5a 0xe9245fc5cd0e52)) (q (w 0x1d41b588c1862a 0x10dc21d872d0e52 0xf2414d83a29187 0xc5402883a4918b) (w 0xc541d148c781ca 0x1d445c88c708c2 0x1734461872f117e 0x22fe0f8822c9173)))) (q (q (q (w 0x2a4072845f116d 0x23261b483f09187 0x230a465c4d90a09 0x1bbc21d872f00ee) (w 0x22e4220872d0892 0x116c1d048c38b9a 0x197e350865e919b 0xf4c054884307e1)) (q (w 0x392350c5cd1172 0x23461d088cf88c2 0x10dc39785cd00ee 0x4b2469c6a10e5a) (w 0x8402787bf8f7e 0xa8446980770e52 0x1dc4618729074a 0x206409648d38b9a))) (q (q (w 0x14c410820f0282 0x2314469802106c2 0x1a8439684370e5e 0x1ca445c85cd00ee) (w 0xce441046a19186 0x105414243398e52 0x234e20983e69043 0x19bc46ac41507cd)) (q (w 0x1cb41b5807511af 0x1bbc21e84430e5e 0x22e446187290d42 0x96c36f46a18b9a) (w 0x1cc1d085cc9173 0x110c37785cd078a 0xc1419c88d30e5a 0x23661c082849187))))))) (q (q (q (q (q (q (w 0x236e396889f0ddd 0x23763978437087a 0x235414248c39186 0xa6c221872d11a6) (w 0x4c401083170dde 0x230c40c88dd0d42 0x110446d48c38b9a 0x230e46187290892)) (q (w 0xc5a469c8c50e51 0x236e39483390536 0x237646183610b99 0x237e01084430ddd) (w 0x20641b581310e5a 0x1a842e687290672 0x213246ec8dd1186 0x1bbc45b80a908be))) (q (q (w 0x2374220872d0892 0x164c39d48dd8b9a 0x210e21b884291c3 0x173446188dd0e5e) (w 0x233646683ea9187 0x22ea46ec2bb0741 0xfaa45dc36b062a 0xf1414288e385f2)) (q (w 0xdac45d829f0742 0x1cbc39680730152 0x112421d84410dde 0x230c2e683150e52) (w 0xf1416e82849177 0x10f4224872f0e52 0xe941cf80730dde 0x22ec46185cd06d6)))) (q (q (q (w 0xb7c23a848a91cb 0x5141b68361050a 0x84039812b074a 0x110422187290dde) (w 0x22ec35088e50e5a 0x2312473c5cd1186 0xb9439786ef00e6 0x17341e984370886)) (q (w 0x1cba474c27f1186 0x1cc1e486ef087a 0xdac475c3a5073e 0x173447388e90e5a) (w 0x23ac2e648e79176 0x237c17248bb9176 0x9fc45d836b0e5a 0x239c09888c30b9a))) (q (q (w 0x239439645cd8d42 0x22ea461c4431177 0x1bbc01087290882 0x239c09885cd1186) (w 0xf2414241318d42 0x84438243c9878a 0x1cc22e6c215043e 0x173423a87ef0922)) (q (w 0x117c3ee87d9076a 0xb8c16e80e50e66 0x7439687870152 0x1cac411843f0042) (w 0x165c39c83150262 0x164c39d85990e6a 0x110c46386ee8d43 0x11841e482dd0e5a))))) (q (q (q (q (w 0x1a8618a86a10746 0x207c39788430749 0x8b2350c3150d42 0xdac46847d9820e) (w 0x1cbc22486ef0152 0x1cac220872d0876 0x1a863508729088a 0x1c623f7c3c90745)) (q (w 0x1a8445b48bb82b2 0x231e19c83169187 0x1cac21b872f06c2 0x110439486a1087e) (w 0x1cac1d288c30e5a 0x230e461872d087e 0x1fb446fc37d0509 0xc5c46182fd074a))) (q (q (w 0x1fba3f6c6a10e52 0x1104397872d082a 0x1fb646187ed0876 0x1ca43968413118d) (w 0x1cac40f8445087e 0x1fb635088c30fda 0x1bbc411844911a5 0x208c02888d68fdf)) (q (w 0x230e39686a10152 0x1cb422480a90ddd 0x2082461c8c30e52 0x165c39c48218826) (w 0x392469c529118f 0x105414287ef08be 0xfb4461872d0826 0x1fbe350872d1186)))) (q (q (q (w 0x20d608c88350d45 0x84c29487050aaa 0xdb402985cd0e6e 0x4c42c584610742) (w 0x1cec2cb873910ce 0x20d42ac48c38b26 0x13c10985cd0e0a 0x230c23180e5074e)) (q (w 0x1ce439a801d0f0e 0x162c2cb859910ce 0x1bbc01087030262 0x1ca440c87310886) (w 0x1fbc21f872b0882 0x14407245cd8d42 0x117c461c3a1106b 0x110c37785cd08b2))) (q (q (w 0x17363f7843f0e56 0x1fb23f7c3b50aad 0x235e39485cd0626 0x235c22080a90e59) (w 0x235c220872d07da 0xd7433748d78d42 0x1cb439483390666 0x1bbc41184430892)) (q (w 0x1ca219cc5cd11ae 0x104c39684410626 0xae419c82fd050a 0x40a19cc7ed0b9a) (w 0xa6c1c082850842 0x210c07283a1003a 0x1cb421e86ef0152 0x1cbc21d8729086e)))))) (q (q (q (q (q (w 0xfa419c881f0fda 0x1cb437780a91086 0x207c3978437087a 0x1bba19cc6a10672) (w 0x1cbc21e85cd80e6 0xf9446d466f8672 0xa14182829b073e 0x19bc20a83c90826)) (q (w 0x1cc42338732882b 0x1ca422485cc8cdf 0xfaa20ac339082a 0x105419c86a18092) (w 0x1cba20ac339009a 0x110c2e647ed8b2e 0x105619c84150e5a 0xce420a80e31045))) (q (q (w 0x1736440857681c7 0x2212421c6730985 0x11942e6889104ba 0x13643c387310922) (w 0x7408881170232 0x1cd418a80211162 0x106436f85990b5e 0x38c1f583f30fe6)) (q (w 0xb1c21c881f0262 0x1c438282e30e66 0x10fc39684450e52 0x105441183390e56) (w 0x2272071c339009a 0x17aa071c0e3082a 0x50409641318d12 0xce63df821284bb)))) (q (q (q (w 0x105603880e5009e 0x16be2dc86a90aed 0x9f400086af0c0d 0x17360fa854c8b73) (w 0x74c10945858b0a 0x1a260e9824e8bd7 0xa8a357c8150209 0xa0c21848158576)) (q (w 0xcbc22a442f885e 0x1a1e32786868863 0xe8240fc1410219 0xe1c28e482386d2) (w 0xd8e1b183eb1103 0xe92448c2e3062d 0x714082489d91ba 0x22c61c1854c838b))) (q (q (w 0x149246bc8e307e1 0x122423948db83a6 0x238e35685c691bb 0x1142472c5290f61) (w 0x217435b48e78f6e 0x23ae2c683dd11d3 0x16e2476c43707f2 0x123a477c2c905a2)) (q (w 0xe82161c2c30572 0x20b406d48f18796 0x146c2a448f38402 0x8dc28c451b83d6) (w 0x16bc31d4549898a 0x132c12745af87ba 0x113a31dc0ab07e2 0x23d6190830b10b2))))) (q (q (q (q (w 0x115247bc4d9097d 0x18f247cc39b107e 0x1fd4314463d91c6 0xf82198c33104fa) (w 0x1562314c2cf010e 0x1e7e24a83c10f3e 0xe92004c009007d 0x164c13647f58542)) (q (w 0xf7c404845091c7 0x16ac301861a91f7 0x133247ec00105b2 0x1a1c32644ed89da) (w 0x23fe0e9851e8d0f 0x240624b832b0a01 0x18ce319879b08a1 0x239a3cdc3210a01))) (q (q (w 0x12ac246490387f6 0xc7c22a4905824e 0x163435e8636920f 0x1632484c39b0d7b) (w 0x103c473490b8d6e 0x243e1fc88e6921b 0x163435586ad0d6d 0x9f235bc5710d57)) (q (w 0x1ea4320460f8c1e 0x1aee35d858c8f53 0x1ace35987b5089d 0x242231bc64f0c6d) (w 0x1afa3dac06d04ee 0x24262c6823f0b6e 0x1afc2fcc6050bf1 0x87c488c58d0402)))) (q (q (q (w 0x1ac42bb491380ce 0x8ea326c64d0c9e 0x17e410246b184b6 0xa96152839e922b) (w 0x1532153c2a7062d 0x78c29c49178b2e 0x246603680d68a73 0x181a3e3c7c70b19)) (q (w 0x181e13e86530d4a 0x84248dc49508fd 0x134107491d828e 0x2486093848c923f) (w 0x122a305c60b04f9 0x1f1424849238546 0x1ab448547c58916 0x1ab611e85fd8bfa))) (q (q (w 0x8fa492c1f50491 0xb7c15349278126 0x235617088d49253 0x187635a861d0619) (w 0x9f235ac09307c1 0x119428e460d8c1a 0x14940f5854c9257 0x5e427241eb8a3a)) (q (w 0x121409c84a682f3 0x1acc2c644e588fe 0xc2c42c84528d67 0x24be1a788ee925b) (w 0x1152315c62b04f9 0x193c320485b90b6 0x193e03682008c83 0x8ea498c2e50999)))))))) (q (q (q (q (q (q (q (w 0x23a41ef45fd8bfa 0x24ce04688e98b1a 0xc2249ac04b01c9 0xa841cf4937851a) (w 0x24ee02583a09273 0x161249ec2870619 0x10f43f84585870e 0x246613b89188fe3)) (q (w 0x23ca3edc7db0fc9 0x10e447c47e584ee 0x23e621b890e91e7 0x20e247dc43711f5) (w 0x16a4000483981c6 0x16ae2d580008b53 0x22d0c5a10001 0x169400045a38b46))) (q (q (w 0x16962e881048003 0x4122e8c5d30209 0x175c08245d38baa 0x9f6304827c820b) (w 0x16fa2c6c6bf0b19 0x18142e045bf8c0a 0x175635286528b83 0x177a2ebc6a50c21)) (q (w 0x1a9c2d045df8d4a 0x174635385d08b43 0x168a13ec6a704f9 0x1a6430545a38d32) (w 0x182633e86548c0b 0x174a000c67d0001 0x19142d445d38cfa 0x182e322860c8b53)))) (q (q (q (w 0x16aa2eec6030bb9 0xdfc28d45ab8c06 0x180e22389188a37 0x1ed2306c43b11e9) (w 0x15b42804611888e 0xecc1d5860a8adb 0x194e311830e8c8b 0xb3c49b46558d76)) (q (w 0x1a6642e861e8cfb 0x23aa352c08d0d61 0x127435746a7859e 0x13419c449b8936) (w 0x9240bf816c8d63 0x1ed602886bf849e 0x1e562ba879507bd 0xc3a475c7c70a09))) (q (q (w 0x21c30148f5906e 0x22061be8880921f 0x246628f837f0a49 0x16aa174c2e9062d) (w 0xf8249bc0db00d6 0x101404685771026 0xa242dc493f84b6 0xd344954941851e)) (q (w 0x250e3d486289257 0x123a4a2c34d0a41 0x251e1438493021e 0x23aa3d5c7ab01ad) (w 0xd341f548eb89b2 0xdb41d249498102 0x253634c83dc9297 0xe62409c81307bd))))) (q (q (q (q (w 0x18c42fc3df10be 0x16ba4a7c355076a 0x15d22d7c4d9059e 0x204e12d808d1026) (w 0xf7428984bb0ae1 0x209c06a44bb9082 0x254e0c184fa92a3 0x255e266895589aa)) (q (w 0x155a4acc0670731 0xa2447745b18b62 0x182c334495b851e 0x138c305867a92bb) (w 0x199c251417b82f6 0x101440944e38ba2 0x138426f86ae8ba3 0x19ee26c85008ccf))) (q (q (w 0x1ac2409c34d0741 0x10c06446b180a6 0xa1c1d24043819a 0xd663158358819b) (w 0x128a359c3210d65 0x119428c44a3827a 0x25861a683dc92bf 0x15c24b1c28307a1)) (q (w 0xd341cf496589b2 0x259e3c483dd050e 0xe8c4b4c04d073d 0xa7c254848a92d7) (w 0x25be14f848a92db 0x7aa4b8c46f12d9 0x11bc266497388de 0x14e629c855892eb)))) (q (q (q (w 0x14fe29f835f0a39 0x123a29cc5390aa5 0x150428f4977853e 0xbc4177830892f3) (w 0xd6e1ad839692f7 0x155a4bec2fb05cd 0x702251c5530946 0x190c20841fb83f6)) (q (w 0x195c23444118c0a 0x13a417084cc8c0b 0x25fe15d83d08c87 0x140428382f502f1) (w 0xa1c1d14179892a 0xbd417784be9303 0x26162d6866a9307 0x15d43fec7fd08a1))) (q (q (w 0x25962948964930f 0x262624882bd0919 0x262e127826702d9 0x24c24c6c0a50491) (w 0x263e237897505f2 0x35a4b1c27f12c5 0x75c1274805900a 0x15040e7851e9323)) (q (w 0x2656027820e9327 0x23ba4b0c2c712c1 0xa341cb499780d6 0x1ed602987b49333) (w 0x25aa4cdc4df0a01 0x174409496b853e 0x267616383ec9027 0x4324cfc1d30419)))))) (q (q (q (q (q (w 0x107414249a184ce 0xc044a949a38842 0x114a4a9c4cd09aa 0x257425247b78f6e) (w 0x2576095848c894b 0x133249ec93d0745 0xf1c14249a589d2 0x12b424543c7879a)) (q (w 0x25be256896e879b 0x269e20383a9089d 0x248e24582bb1245 0x1e2e1c082fd0f15) (w 0x13b24d4c0a307d5 0x13c12544ed85c2 0xa3418649ab848e 0x16942ef815e935b))) (q (q (w 0x1ae43478512935f 0x26ce249848a9363 0x1d44dac1d10425 0x26e60fa854a936f) (w 0x26ee228880907c1 0x1af44dec3551331 0x26fe1b785248d7b 0x259e42b880712cd)) (q (w 0xf9a4e0c06101ad 0xa124e1c30105f6 0x74c12442fd85fa 0x271e190867a938b) (w 0x272629e81cf0a41 0x272e28e80530a3d 0x22da4e6c46f12dd 0xa8424549cf92a6)))) (q (q (q (w 0x274e1bd87b293a3 0xa1216ec2dd116d 0x9ec14b49d585be 0x342d588fd0c2a) (w 0xe5c1ee83df000a 0x1cc43a48fd8732 0x27660c1816a93af 0xb662d3861705b1)) (q (w 0x24da30bc3b112b1 0x273a4acc0d90106 0x268c1f649db85c6 0x14c40dd851493bb) (w 0xe5c00282968a63 0x1341d142978732 0x23f249cc9390542 0xe044e948fd86aa))) (q (q (w 0x277e14e831693a7 0x26924f0c51b0b11 0x22d43d949a585be 0x14a42ba48b585c6) (w 0x9f613e861293c7 0x12024f2c2810859 0x36a08ac49d022a 0x1a5c29b449d80da)) (q (w 0xbe446c49e78c16 0x27ae249848e93d3 0x27b63d3864107c1 0x27be0f2837713cd) (w 0x27c61b680750741 0x15c24f9c53b0a39 0xfc24f7c57713de 0xc5a4fac36f015a))))) (q (q (q (q (w 0xcd444949f785be 0x224e1b683a0866b 0x237a494c27f1251 0x201c47e48df85f2) (w 0x23f622886470c5e 0x1a5a2f7c5ef0381 0xc541f446978c16 0x57426249f9874a)) (q (w 0x27ee1b789a882bb 0x27f602880490fe9 0x27fe24582c50f89 0xf32500c6370d25) (w 0x1a1c2834a03853a 0xe62343c32f0862 0xd541cb4a0586aa 0x28260eb8248940f))) (q (q (w 0x8f2505c07101c9 0x189433a4a0d9016 0x28462078986941f 0x199a2d8c5290b61) (w 0x156229ac5350a66 0xf7a250c4a10446 0x42c27d4667811a 0x1c522bcc5790a9a)) (q (w 0xc541f84a13876a 0x216a50ac36b074a 0xe841d283a7050e 0x5a41274a178876) (w 0x286e1e088f89433 0x15da50ec46f09a9 0x22643874a1f84b6 0x28861e088e69133)))) (q (q (q (w 0x994511c2610219 0x289e04785aa944b 0xa12514c0910b51 0xfc2515c427084a) (w 0x7a41274a2d8156 0x2941254a2f8496 0x28ce1fd88fa9463 0x28d61c1837b0a39)) (q (w 0x28d251bc1690495 0x14a42a94a3988de 0x237628588dc9477 0x1232414c0631051) (w 0x18bc3ce4a3d824a 0x114440483dc947f 0x26f2520c3fb1013 0xb9247ac28d11ea))) (q (q (w 0x13544dec4cf05f6 0x1a5e34b85389487 0x1eee2ac87bb0905 0x2552522c145025d) (w 0x147a4aac97508de 0x23da523c1cf0a7a 0x4940ce492b9256 0x31c0c480189493)) (q (w 0x23e438b4a4b818a 0x21c22180d8949b 0x294620d83ea949f 0xfaa529c10f0921) (w 0xc5a52ac2850702 0x19742894a578676 0x296629385688cbb 0x64252dc2c7062d))))))) (q (q (q (q (q (q (w 0x4c40c94a5d9066 0x295646b8a548263 0x297e1d283a10576 0x614530c1e904d9) (w 0xfb41be82fc94c7 0x13742b942fd87e2 0x2146039885094cb 0x842533c3690a49)) (q (w 0x5140954a698252 0x1332535c48b0922 0x11944ecc4d513b2 0x29be150849094db) (w 0xa12538c6730989 0xa845354a73853e 0x29de1a6851894eb 0x44e08d81131105))) (q (q (w 0xa52363c1a70d8d 0x222c28b427d84fa 0x63e419818e94f3 0xe8a53dc1bf03fd) (w 0x13ea15ec2c5057a 0xe9c4c04a7d8316 0xe8414f8a549303 0x29fe1b58a55874a)) (q (w 0x922540c29f0745 0x12c106498b9316 0x1482542c2111507 0x95411c4a87809a) (w 0x15ca544c26f0372 0x176c0904a8b89b2 0x4c44141218b42 0xbec26a40118022)))) (q (q (q (w 0xc942834013899e 0x176e423870485f7 0xe62423c8f90e59 0x3c43644a8d80da) (w 0x392547c72f0dde 0x103c2284a91813a 0x2a5627584ce9527 0xc2a3f2c06d0fc9)) (q (w 0xc843944a978642 0x92a54dc5011533 0x29f600984cf14fa 0x1872455c8ab0b19) (w 0x16a42f0461d851a 0x93a54fc15f153b 0x1a641854aa18156 0x2a9640086929547))) (q (q (w 0x1f9a553c1630219 0x1cb2554c51f1232 0x16643974aab859e 0x2abe29485d0955b) (w 0x1c62096c0210259 0x4a438180a704e2 0x2ace05387189563 0x2ac6558870504de)) (q (w 0x162c19182cf1259 0x2ad63e98718925b 0x124410981d508e9 0xa8a55bc26f0e0a) (w 0x14a439b4ab99312 0x2af623784909577 0x2afe398828d0e55 0x91a560c46f0919))))) (q (q (q (q (w 0x5040ce4ac383da 0x2ae455b4ac5828e 0x99c4d54ac78e62 0x2b2e02782129593) (w 0x2b3612781670f69 0x133a567c3fb1259 0x2b460b284ef89de 0x1d1a561c1e71585)) (q (w 0x1baa569c323065e 0x9a375c3f907f6 0x4b256ac8bd0252 0x2ac445e412d8fea) (w 0x1441098141025a 0x238256bc077009e 0xf043b04ad9880a 0x2b76192879e95b7))) (q (q (w 0x216e2c5832310b5 0x1ce456fc58f0e75 0x114c39683c107f2 0x216c49e88570c8e) (w 0x394073858b0646 0xe841d1828706d6 0x1b24394872f00ee 0x1b2249ec0210036)) (q (w 0x216c3944ae18036 0x84c02983a5050e 0x2b8e1d380e70252 0x1cd406585910855) (w 0x42c0f68add0032 0x1ca4398822d0e72 0x162c1e8827f0206 0xdac07280e7042a)))) (q (q (q (w 0x84c0a0804706c2 0x159403b88bd00a6 0x6c03b80e515c6 0x24f4570872f0042) (w 0x1dc467493d95ae 0x164c557873a95bb 0x1cdc39688c70b16 0xe844f8834d06d6)) (q (w 0x24f407e86df15ba 0x1dc56b80e50e32 0x2abe197879e927b 0x2aba49ec93d1569) (w 0x9bc3824aaf81f2 0x216a56bc71904df 0xe841d283a7050e 0x2b8e42b830a95bb))) (q (q (w 0x2b962d6865908d5 0x2132573c2cf0611 0xdb445e4ae98136 0x2bb649e8ad695d7) (w 0x2bb4426c0a71099 0x7be0f783a095df 0x5a4055836b10f9 0xe842b2822890fb)) (q (w 0x2bb403981ef03a2 0xa1c329863e8acb 0x238c081463f87ba 0xac34f82490ca7) (w 0x1594029816315c2 0x159657680a715da 0x1cb439d83f91259 0x1cbc424858f15e3)))))) (q (q (q (q (q (w 0x66c4da87330452 0x39c2b280fd01c2 0x2bb443e816915c2 0x1cba2b2caed109a) (w 0x26d256ec84915ba 0xf2c56e4af395aa 0xac1d08af30452 0x8457780e715c2)) (q (w 0x93a56ec07315da 0x29c56e8ae180a6 0x27422b2caed0aca 0x43256ec9390ace) (w 0x3ec56a4aef844e 0x26d40f78141025a 0x1dc053884d03a2 0x7be34f810c825b))) (q (q (w 0x5042ed81d1159a 0x4b403b80a7136a 0x4b657685650bb6 0x15962c5894d061d) (w 0x1bac371840f0ec5 0x1bae2c5885e8dc7 0x1c1a42fc04b0491 0x18cc502494d851a)) (q (w 0x2b36233870e8c67 0x2b5610f83b50b61 0x2b3a496c0f71259 0x5a45214acf81ee) (w 0x2bb61da88c69487 0x1cba579c5250e6d 0x1cba576c3b115da 0x5a426a4af58b26)))) (q (q (q (w 0x2516293894495ef 0xf3a57cc3f90e59 0xbfc23183cf8b2e 0x292c397827f0506) (w 0x2be61f98af9018a 0x118c13f8283079d 0x148439b43cf9496 0x16143958ad515f7)) (q (w 0x94438285970e72 0x292a1e7c3cf15ab 0xf3c56a80c505fe 0x1cbc07c8af085ff) (w 0x10443d8af905fe 0x5a439980e5009a 0x21340538249049e 0x6c36488490042))) (q (q (w 0x1cea17fc56b0bb6 0xbfe05382ff0ffe 0xfec1e7c8e30e5d 0x228c43d4ad58dbe) (w 0x2b5449683ce9147 0x5a439988a30e5a 0x924127826704c6 0x1b244248021014e)) (q (w 0xbfc36f85db0036 0x9fc140843284cf 0x14342918736879f 0xf74262857508ca) (w 0x162c42e88a71082 0x148e2cc87348a1b 0x143430f830b064a 0xb3c202892d0e5e))))) (q (q (q (q (w 0x39439681f5009a 0x58c39988a304da 0x93c128814f02d2 0x84053858b0492) (w 0x176c00d86c91092 0x99c39d82ff0dbe 0x1a0a133c0a7126a 0x14c12442ff8dc6)) (q (w 0x1bea286c0ad07e2 0x99c3eb468389b2 0xd141a4828484cf 0x6bc0d5810c925b) (w 0x2bc60b28a9495ab 0x7540e4810d08e6 0x2bf6190845295f3 0x2bfe083816f1589))) (q (q (w 0x2c061cb88370611 0x7ea518c2691461 0xb3c1f041fb83b6 0x2c161a582849607) (w 0x11fa583c0a507d5 0x564260465d8cba 0x2c2e1fc86f49613 0x1e62586c0f50db1)) (q (w 0x1232587c2c50576 0x158c1084b11895e 0x13a425482849627 0x119c3de86ba89d3) (w 0x9c404689ec8f7b 0xed41d8876a84e3 0x1d461e0875093db 0x2b2e0388acb1415)))) (q (q (q (w 0x1d464f687510ead 0x83a3abc2cf0ef9 0x27b603b83a100a6 0x1cbc1d8872b025a) (w 0x24f44f64b15874e 0x165c39c83b50e56 0x8bc1d386ef162a 0x146249ec26f04e6)) (q (w 0x27b61aa8a051402 0x23ca4e0c0e91381 0xfac17f4a01851a 0xa242524b1587e6) (w 0x2c5e0318708894b 0x1ad2424c8490fad 0x111c54646b58886 0x281621f8a04951b))) (q (q (w 0x19f2314c4410c51 0x10e44d3467d8882 0x1f7e22187de934f 0x253a24ec4470939) (w 0x110435e494f887e 0x228e05488a28d7b 0x20a2252c28d0949 0x11145804829888e)) (q (w 0x24de22389369603 0x26b258cc4490ca9 0x10dc47e4b1b8892 0x10e621c861691fb) (w 0x281a139c2730fbd 0x9dc24e4617887e 0x1f7e21d8a96893b 0x1aca503c43b15f9))))))))) (q (q (q (q (q (q (q (q (w 0x110435346b38876 0x23d622288f48d4f 0x13da30ec4450c39 0x153428f4a978306) (w 0xd545194afd9232 0x2c761f983ea9467 0x1b5a58fc4670901 0x24fa590c74d0646)) (q (w 0xc8c364493f859e 0x1cbc010801b0e52 0x8bc55a882f0b32 0x20d43ee872c9647) (w 0x113c07383f307f2 0x1c449e858b08aa 0x1ca241ac26f105e 0x8439587311332))) (q (q (w 0x83c109812d0252 0x24f42c5834d00a6 0x20bc038822f156a 0x14a457d499984de) (w 0x854116855703e2 0x4a40918af9041e 0x1c41178ab5127a 0x2be639c826f105e)) (q (w 0x8540ea8abb0aad 0x266457c8a850426 0x191c325862f0f2e 0x1cbc39c873b106a) (w 0x24f42cc85950b22 0x20d6137882f00e2 0x20d24ccc65908d9 0xb3c47a48359646)))) (q (q (q (w 0x1ca443d872d11eb 0x1ca255dc7330042 0x21ea47ac02111ea 0x1ccc47a872d0152) (w 0x20941cb834d106a 0xa34591830d0c42 0x2ad441780210e52 0x23d62c5893d045e)) (q (w 0x23d439b81d50a49 0x18844128397069a 0x1cc4238828d061a 0x2c8c137893d0b16) (w 0x20bc0108729106a 0x262247ac22f156a 0x84c15181d508ea 0x8447a8129156e))) (q (q (w 0x1c41178ab5071a 0x20d641a826f105e 0x14c09480211179 0x1cac096820f150a) (w 0x20bc1378071106a 0x22f241ac22f156a 0x23d6096820f00a6 0x284255bc1e9041d)) (q (w 0x26c5054a118b16 0x1c40ea821295f3 0x191c3e887ec9647 0x1cac146830d10ae) (w 0x83c094812d0e62 0x1c449e858b0426 0x6c364832504de 0x2ad441780210e52))))) (q (q (q (q (w 0x136426047d1845e 0x2c4c4324b258e76 0x1cac14687310252 0x1cbc42d8a17050e) (w 0x24f407280e70b2e 0x1b24192826f00e2 0x13c01087290036 0x20d439a87d100a6)) (q (w 0x1f46417822f156a 0x1cb418688370c2d 0x13c55d8736906f 0x265255dc1d500a6) (w 0x843944b13825a 0x196c241828d164f 0x1cc424a85590d36 0x83c0878ab1042a))) (q (q (w 0x13c39c893d0426 0x20d439a8b130e56 0x20bc1178ab50fa2 0x3d436f4b1384de) (w 0x9bc0388b129653 0x1c41374b13905e 0xfc441b4b2b905e 0x123443284cb050e)) (q (w 0x1cac116814b15fe 0x1cdc09681e700a6 0x162c59182110426 0x1b24192826f127a) (w 0x2cac01087290036 0x1cd40ce882f1626 0x8bc55a87d1106a 0x1e4008802c906f)))) (q (q (q (w 0x1564250806503c6 0x16fc3cb86df0aa6 0x1cbc313862101fa 0xa3442d830d1072) (w 0x1cc447a84950e56 0xc94137893d0b16 0x8bc55a80210e52 0x4641780e501ce)) (q (w 0x1b240088129106d 0x1ce45898b2b0036 0x8bc4178735156a 0x463e8883504de) (w 0x12862468989096d 0x1f46249828710c9 0xa3424a8a3f0735 0xc8450048358b16))) (q (q (w 0x1c44ca8a0a906f 0x23d60b584ce9073 0x2c9a4c4c3fb1375 0x6c3e986c9064a) (w 0xc943a049958fa6 0x265441746cf8d9e 0x26ee0e4820c932b 0x13ea500c25b13c5)) (q (w 0x1a0251fc4cf0026 0x2654008819f127a 0x9bc49e8aba8d03 0x11d4563882f0fa6) (w 0x8413782130e56 0x12424cac82f0fa6 0x158c4324ab99572 0x1fb22b1c26f0fa6)))))) (q (q (q (q (q (w 0x24f42b1828710b6 0x8439481a90d92 0x440a38225021a 0x9bc56580e70fa6) (w 0x11cc2674563905e 0x5f409689950ac6 0x1c410981d5030e 0x440a38225021a)) (q (w 0x1ce40cc882f04de 0x8422b1c7d30022 0x664542493d8332 0x158c3e9801104de) (w 0x265616783e28ac7 0x1f4c008893d04dd 0x84c0948730927b 0x8b434081e7092a))) (q (q (w 0x9bc49e8215028e 0x158c2a787d30022 0x158e417826f00e2 0x2622340c2cf0989) (w 0x4b4107458b8b16 0x26262c8873a927b 0x66403881c90425 0x6bc0d5810d04de)) (q (w 0x443e985630e6a 0x5940ce4011905e 0x88e11186ae84df 0xf222b1c1d31551) (w 0x10144a746af884e 0x71c08647d3810e 0x1ba42028760905f 0x2aee2948714929f)))) (q (q (q (w 0x1552384ca130e11 0xda428e4a13892a 0x2b2e04185aa958f 0xfb2589c05f0b55) (w 0x2841224b2b814a 0x2cb6024824e848b 0x832597cac30459 0x2b144344b3183a2)) (q (w 0xe9415d88d89667 0xc9446548d98742 0x2cde1da8a04966b 0x83a59cc2631341) (w 0x4a41064b3b80ea 0x2c761a68b1c967b 0x83c1088127105d 0x2cfe35589e28423))) (q (q (w 0x25161ef89450ae9 0x1e9c3d786410d52 0x2d0e14686f09683 0x87c1da80670d19) (w 0x2d160df82008d1b 0x2d1e5618ac50219 0x922577c22515dd 0x249447f4b4984c6)) (q (w 0x1d041678758924b 0x2d3602e83a09697 0x1c7e0718a210e3d 0x2c5a53dc01114f5) (w 0xf042274b1780c2 0x21ce08c8872969f 0x200e0c888030615 0x297a0c7c18f0b19))))) (q (q (q (q (w 0x1e945034b5186d2 0x2d4e00886ba8f4b 0x17f24e0c0851381 0x59c27745fd8022) (w 0x158c2ae88fe89df 0x2d562ae85208ac7 0x2d5e0ea8a87041d 0x412543c04b150d)) (q (w 0x1bba5acc13703c6 0x1e1c39a4b5b84f2 0x2d7e26c8b0896bb 0x24ea5b0c1d30a41) (w 0x42c3ec4b6380a6 0x283650683e08fb3 0x3925b2c4070c15 0xc9c4cd485f90be))) (q (q (w 0x28fc0c589aa9337 0x118a5b3c169099e 0x101c3074b69874e 0xef44834b6b8816) (w 0x2d962058b64920f 0x9225b6c4ab1479 0x47a5b7c0a1039a 0x2c5c379411f8006)) (q (w 0x87410c85ac8de7 0x2a0e5418a6896e3 0x1fdc09484a10296 0x2dd6050824896e7) (w 0x1eda5bbc36f1149 0x1f640b74b7987f6 0x2dee33984c082df 0x9f25bec3f908a5)))) (q (q (q (w 0xfc25bfc3b7077a 0x23c2ce4b818996 0x2c460928b109707 0x2dec5a94b8588de) (w 0xc8c3db4b8789b2 0x15dc25e83e09713 0x210442e8944897b 0x2df61978b7c928b)) (q (w 0x3625c5c0690b39 0x21411d85ff0b6a 0x2e3621e801104b6 0x4404983f91009) (w 0x18f4314443d887a 0x95e12b85a48c53 0x7fa402c01116f1 0x16925bcc21d0222))) (q (q (w 0x96408b81111706 0x242411c8a89032a 0x442c685b71066 0x2e462368480971f) (w 0x22ae00881591155 0x134a5c9c2cf0d69 0x2c120bec17d030e 0x56411c4347868e)) (q (w 0x2a0e0948a82960b 0x24825cac4670a31 0x229c26249218296 0x8325cbc4671216) (w 0x1eba0f4c1e903da 0x7544df4b998022 0x1a161678684937f 0x1cea5cdc1231509))))))) (q (q (q (q (q (q (w 0xfe43b04847908e 0x5fc1364b9d8f06 0x2625cfc249049e 0x65204cc5a30b86) (w 0x15d23e6c0db0f9a 0x13c42694ba187f2 0x1bba5d1c16709e3 0xc843694ba58f5a)) (q (w 0x123a365cad30d96 0xc8c39f46d3895e 0x2b4e228845507f2 0x2e9e320839107bd) (w 0x1eaa418c1191061 0x2e9e47387a7174e 0x1eac31b83d70731 0x25f25d4c7a711ce))) (q (q (w 0xfe4366497d8992 0x2c2c38046d78dae 0x1b9c043875e9617 0x18a63148a4e9757) (w 0x103620684090c1d 0x17f25d3c093174d 0x49c5424bad836e 0x1d3c036870a975f)) (q (w 0x15d4179817a8e9f 0x5c062417b8ae2 0x2e462ea8b909763 0x17f25bac1d116e9) (w 0x170c04b4bb3837e 0x13643a340978b46 0xd5428c45c38e8a 0xfe43ae4747837e)))) (q (q (q (w 0x6240624bb58efa 0x2542d4418984d6 0xa1c4d9879a812b 0x2ede3fd86de9367) (w 0x16e25dcc3f307dd 0x5644934bbb86a2 0x2ef61fd86de924f 0xd5450280d107bd)) (q (w 0x24416a83e2977f 0x2f0e08c8b1e9783 0x1dea1edc3db0a31 0x2f163b787791426) (w 0x1c843918a130e49 0x1c8c0ac87788e43 0x1b1e3638722978f 0x1c8e1d880631751))) (q (q (w 0x1d2a586c0ef1619 0xf0436a4ba98782 0x11442298ba90646 0x3d407c86c08dab) (w 0x2f2e1e087829793 0x115422883f91641 0x1b541fc8bca9643 0xc843c74b219642)) (q (w 0x112c22884531752 0x2ea62e1874c8f1f 0x1b9a5e5c0f50dc1 0x1b9e5e586b301ea) (w 0x15da5e6c09d0495 0x27622e1c74d0b86 0xde434b4bcf85c6 0x1f0419582f10f2e))))) (q (q (q (q (w 0x1ee447386b9092a 0x2f4619087b88d2f 0x1b5c3b18adb15a5 0xe8a36ac6d51642) (w 0x1f1236bc2a113fe 0x1f1615089ff12d6 0x2b4e323832315c5 0x1e7256dc2a10745)) (q (w 0x25fc1d2479d8f5e 0x12543ce497f8742 0x115430e864695c7 0x1f1c17d461d8642) (w 0x125444b47c7834e 0x1a1e0d38686912f 0xb1c454c1591151 0x2f4e26c86b69643))) (q (q (w 0x1d7a4e7c2e1139d 0x1b9c4734bd59166 0x1c7e38f87248dcf 0x24f25ebc01111f1) (w 0x6345ae493d80ee 0x2dbe1308b6e96bb 0x8f211dc0110475 0x4411f423d8022)) (q (w 0x8e60088238847f 0x1f8a352c0110d49 0x11144d647e38022 0x26b62208ae6888b) (w 0x1e42221c4431781 0x71c49247918096 0x249613b89c0838f 0x2df221dc43b120d)))) (q (q (q (w 0x7b455b4907886e 0x28360088a0c9383 0x20c23f2c4470fc9 0x44484483184ea) (w 0x3ae0758b8c9213 0x1ab2224c4490f59 0x10dc31946ad8022 0x18ce2208654886f)) (q (w 0x2efa223c44712b1 0x11bc28e4655887e 0x2ade0088b4492b3 0x193a573c27516f1) (w 0x1104581464f84ee 0x2c0e0088b048883 0x27b2493c011124d 0x9e4224443f887e))) (q (q (w 0x273e32189ce8893 0x1d9a4f6c0ab1415 0x222c25d4b0589b2 0x2d0c37c44bb90ba) (w 0x2d1628884c49687 0x5645e381a70da1 0x1c7420286dc8da3 0x1b0607686c08dbb)) (q (w 0x1b0238ec34d160d 0xa343ad46c181d2 0x2b925bcc39b140a 0x13645af87eb0fd2) (w 0x1fae19284448fd3 0x2542572c18b147d 0x48c4224951810e 0x600085ee908b)))))) (q (q (q (q (q (w 0x9f22f7c3b50ea5 0x24f213ec481000e 0x21411d475383a2 0x10145004b7d84b6) (w 0x77409a81c29403 0x249c11e819502ee 0x1b0a493c1590fc6 0x1b0636086d901e6)) (q (w 0x21aa4a8c951166d 0x2cea5c6c287021e 0x4b441c4b3b83a2 0x176603a85d8825b) (w 0x1bba5dfc3210889 0x3e43644bc181de 0x2f040538a0a978f 0x71c57e4bd981ce))) (q (q (w 0x74c3df85ea838f 0x2f76225859a97b7 0x2f225efc0fb1415 0x2f8e57c8be18036) (w 0x2f960e880750671 0x1ff61fc87fd1741 0x26d25d0c0530425 0x1c43dfc1d10f7e)) (q (w 0x39c20a4be790d2 0x2fae00f86c897d3 0x48c1068215155e 0x93c41b8aa70e52) (w 0x1d40248b490e56 0x2b0a106c05d0096 0x83c091822d0336 0x2f6410681d1136a)))) (q (q (q (w 0x20de1fd8436841b 0x2abe1278b49154d 0x2dd2106c20d0e61 0xf041064b7584d2) (w 0x2f6600d8102841b 0x2fb63c8857d150d 0x1c645ee820d17cd 0x1ca2106c7350022)) (q (w 0x1745d24bef97a2 0x226c45b4bf180e2 0x2b44c5824905c6 0x7437787230e5a) (w 0x2f94395861d0e52 0x2fc45ed847303a2 0x125438186870d92 0x217a30ec3c10e62))) (q (q (w 0x1b7c44dc0a704d2 0x187407380f51782 0x92207ac20d17ba 0x3d439a461d83a2) (w 0x1e9c2da827281eb 0x745de878e9317 0x19fc44b86c917be 0x1caa44bc7af0c8e)) (q (w 0x1b2434383af142a 0x2f42343c071003a 0x1cb434387290782 0x1a1e24a8703112e) (w 0xb1c17188a90e65 0x114434b83f307da 0x242c45387af0c8e 0x262c39683c117de))))) (q (q (q (q (w 0x1c0c2b586870dde 0x282c5e046878e32 0x1cc4343889781ce 0x1a1e07a820d17ba) (w 0xfec377809b0dbd 0x2c8439948a99316 0x22a439687b3116e 0x1a5c5e883f30e52)) (q (w 0x229c028856b11ce 0xe8439548a99216 0x22a4590c3a7075e 0x1c64381804900a2) (w 0x20e45e048a98e62 0x2c843ce821501ce 0x1254454804900a2 0x83407a86870e62))) (q (q (w 0x1ca207ac73517ba 0x191c5e8843117d6 0x2e345d046878f5e 0x1cac03a8b210746) (w 0x197c34383a7075e 0x3d410687310d72 0x1a1e0e8824e841b 0x2ef4396483982d2)) (q (w 0x2e3621183ea9153 0x1ca25dec2690c39 0x2656399872d132a 0x3d410680e717c5) (w 0x3d639a820d1782 0x1ce2106c3a71699 0xa343a440f581ea 0xebc0438a32969b)))) (q (q (q (w 0x28ce39b872b0dbe 0x1cac36f83af1205 0x2f761e088469207 0x14a422884bb0c91) (w 0x1ccc39d83c106aa 0x290225dc7370e56 0x1cdc39586df06aa 0x2f8e50d873a9483)) (q (w 0x2f8a5cac3551729 0x2f9c5f28903177a 0x2f665ec80e49207 0x12ee39d83f90975) (w 0x28cc1678b270ddd 0x12ec3998b751482 0x7ba25dc3c11206 0x2cec0918a418fb2))) (q (q (w 0x240c25d8075136a 0x21a225dc9031072 0x71a481cbdb00e2 0x93c0b484710b22) (w 0x1c8c38041c783a6 0x1c429383af0ffa 0x240c2c88a870e56 0x9440e38bdb17ca)) (q (w 0x3d425d81d30492 0x4438c41c78e5a 0xe6c5a687728977 0x23e439d4723940a) (w 0xf045eb873a8ee7 0x71c07a85910e32 0x1dce25d8772838f 0x240e0d781230339)))))))) (q (q (q (q (q (q (q (w 0x2c1a0e3c1c70e59 0x261c36f83f30f6a 0x2c9e30e82511422 0x240c348814f14e1) (w 0xd3408682c70a26 0x2c1c132826107da 0x28444c386df07e6 0x119c593861d04a2)) (q (w 0x1c72348c7370e66 0x239c4d886df07e6 0x119c348871d921a 0x1cdc39880f50e66) (w 0xfb417180268d23 0x261c36f83f301f6 0x27b430e82511422 0x11e41cb490390d2))) (q (q (w 0x18dc5838553069a 0x1c7436f83f30d36 0x243447387af0f4e 0x14a439588391206) (w 0x20e45f2471d8e6e 0x1cc40e386910e3a 0x1cec1e087370a52 0x1c7605f81028d23)) (q (w 0x1a42481c529130d 0x1caa348c0f50b22 0x26c423c839706d6 0x154c1f983eb069a) (w 0x2e6434d852911ce 0x1cc43d386370e32 0xf0439d87190022 0x14c48f44798e6e)))) (q (q (q (w 0x71c3488478921b 0x1ca223cc0f50b22 0xdbc1f54691957e 0x27b60e38479123f) (w 0x9241b7858516c1 0xfcc5104a1183a6 0x284425d4a2193da 0x11e44f68a21038e)) (q (w 0x11e619a8316838f 0x28443486e311cd 0xebc39549ed814e 0x27b60e38be513da) (w 0x27b64f68ab517b9 0x28463778a330e59 0x97c1a982cd0935 0x23ec1f081d90aa6))) (q (q (w 0x43436f852913c6 0x1cdc396873b0e66 0x210432388070e62 0x114432587970c92) (w 0x284508425f8dc6 0x1f6412f46e3814e 0x28459d82130246 0x204371804f0092)) (q (w 0x1dcc1e089ed038e 0x1b7a12fc3c10e5a 0x239c3b9c73b081e 0x2b4403c4bb0146) (w 0x97e0e3825f0782 0x12402888c109a9 0x1b8c5f281691486 0x2b40e3847304be))))) (q (q (q (q (w 0x12ec423425f838e 0x201a371c3c104be 0x71c12f86e30782 0x149212fc0f50b22) (w 0x71c371c04f00a2 0x1ec2403c47104be 0x2ad459087c38f86 0x148429380490f7e)) (q (w 0x97c0e3804f00a2 0x134c18882e49183 0x6ac27581650a12 0xa04141810d096a) (w 0x14840f887e70246 0x124028820f0426 0x71c4608591009e 0x12d612f880701ea))) (q (q (w 0x148459085270f85 0x12402880ad0976 0x12d412f81c7009e 0x2f0212fc897038f) (w 0x1a0225ac1c717d2 0x220421547c388ce 0x2f0404d8be08fcf 0x71e25a81c704be)) (q (w 0xbf4448425f8e72 0xdb429242fd85c6 0x1d44a544b583aa 0x225e1b588a4900f) (w 0x167a460c921175d 0x19c379494b869a 0x27b650c87028de7 0x22040f588df12a5)))) (q (q (q (w 0x2846055885e91bf 0x224a510c87d049d 0xdbc3ee489380e6 0x1e1653987849467) (w 0x1eba538c2b9073d 0x17943824b0781c6 0x2c865ea875c8bcb 0x1bbc39888730e09)) (q (w 0x136449f487381c6 0x1cb439987290e76 0x24fe07187350dbe 0x2c9e071809307bd) (w 0x1cba5a6c34d0d4d 0x1e7250dc7391436 0x179439c872f0782 0x3bc37e4b7581c6))) (q (q (w 0x110407187a8975f 0x1b7c07486ee8f53 0x23412d8a0c81d3 0x22ca506c2cf01c6) (w 0x1aa42618441046a 0x1e9c3d786730c82 0x38c26c801116a6 0x2e4c37e4441859e)) (q (w 0x2eb45a047af8ebe 0x10ca5a0c0e30022 0x263c23783011102 0x9fc140842a8867) (w 0xc8c569845296a7 0x38c5a74ad381c6 0x1cbc5c486c89727 0x6525c4c0e30e52)))))) (q (q (q (q (q (w 0x179e07181190bce 0x263c23783010fcd 0x38c008898a8fcf 0x2f0444986ef1317) (w 0x1cb42cc88930e5e 0x1cd42208732975b 0x2f561f98bad0e52 0x1cb22d7c0e30b5d)) (q (w 0xa1c4d64bd797aa 0xd34354839f10ae 0x16be19085af1166 0x2d0612d808d1681) (w 0x1b7a5edcbad0e69 0x25525eec3f31682 0x2586071897312c2 0x246a5f0c0930ddd))) (q (q (w 0xe7c0f5828708ca 0x25845938731069a 0x109421388930dde 0x2f5c1f98bdb17ba) (w 0x1ae432f890b10ba 0x1ce40718011175a 0x1cbc1908b92884b 0x1e9c40087350e52)) (q (w 0x109439c80e30022 0x10963968bad07e6 0x27342198a2b0fcd 0x1b224b0c42517aa) (w 0x2c9c37749cd920e 0x224c15283f3069a 0x242c42e859716a6 0x38c212801112c2)))) (q (q (q (w 0xc6c18f8358884b 0x1a0c37e496186e2 0x1096212872c8d07 0x1cea4b3c0e312cd) (w 0x38c3db4425884a 0x2e4e22c8424964f 0x10941c08b5307a1 0x2c143b44bad9726)) (q (w 0x16543598734960b 0x1cbc1d3801107e6 0x10945c98bad0e52 0x1cfc190875e884b) (w 0x239c3598bae9727 0x1ebc3bc4bad81c6 0x2f5616788f68f5f 0x1df42388b4d03d5))) (q (q (w 0x2f5e2c98424969b 0x38c2f289110e09 0x2f76353873297b7 0x191a5f1c5910849) (w 0x1cba5f3ca0712ce 0x1ad437b4b0d961a 0x20043c787671696 0x4448587a710ba)) (q (w 0x1cba35ac3f301c6 0x2f5c35a878f9782 0x1ad63968be31126 0x1cba5a5c57f131d) (w 0x14fc21644298852 0x263e4c7846f0602 0x27925ebc5930eb1 0x164407a49e584fe))))) (q (q (q (q (w 0xc8437e4be981c6 0x24cc3724beb8de2 0xd342c980e30022 0x2792372c3f3054a) (w 0x10945a586e50b26 0x2f5c21284290d6a 0x12545ba46e5884a 0x112c39887390e6a)) (q (w 0x1b942c88b4b17d2 0x1ad600884250d6a 0x1ad2372cbc70e5d 0x29aa35ac4250b1e) (w 0x1be2499c46f053e 0x27941e84b4b9236 0x1b9e07186e696eb 0x1ad41c0845916e9))) (q (q (w 0x1ca2214c4250852 0xfcc1d387350d66 0x10a45f186b50022 0x1bba212c4250b1e) (w 0x1ca439986df1286 0x27c41f9826701c6 0x117c21287191126 0xa92214c42f08b2)) (q (w 0x1aac2e146b586da 0x149c49546ab81c6 0x242c5e986a7114e 0x109438c492b859e) (w 0xf3c21986b49287 0x1cb421784590852 0x10a6071892a879f 0x1b2416783251005)))) (q (q (q (w 0x38c5ae87330e6a 0x10ce1678ad2885f 0x1c7a401c1cf154d 0x10941f98a090976) (w 0x166405c80bf01ce 0x112205cc595079e 0x1f5c5c444bb80c2 0x92c40182489257)) (q (w 0x21341f9892a9007 0x24ae2cc80b91286 0x4a45bac0750425 0x250c49581d31713) (w 0x9041b685209257 0x9842c2810d1492 0x16540508a0904ca 0x250c49581b18362))) (q (q (w 0x6c45474241879e 0x2e44a1884d0482 0x1c7a05cc3cf0b32 0x166405c8ab507e6) (w 0x1afa0d8c595084a 0x1c7e04e824183ae 0x114200ac01502d9 0x191c1ee830b12c2)) (q (w 0x172c2e2885d0c46 0x18fa2e5c0e30b8e 0x38c1d083a3069a 0x21a42cc8a1a8c7f) (w 0x2e41e781b10e3e 0xef418d83589257 0x1a9c47387b706e2 0x1d343be876d0f06))))))) (q (q (q (q (q (q (w 0x142c1f9838d1256 0x6c438f88690b32 0x6c607180b9079e 0x6c21b8c0a11389) (w 0x1c7a0d8c72d0b2a 0x2ab45e083cf0172 0x2e60d884250e32 0x27442680bf1411)) (q (w 0x1c7e3eb8bdc8363 0x11c4440836d03d5 0x28aa05cc5950172 0x282222cc45912d6) (w 0x10a439a47b78142 0x24ae1c083d08853 0xf3c05c84590b35 0x25ae190877892c3))) (q (q (w 0x1da45ea887f1165 0x36a43fc76d0ece 0x2f9c07186fd0b96 0x1de22e5c50b071a) (w 0x172c16786fb0f4a 0x94443f8bc101c6 0xfcc1d0805d0f6e 0x1f5c44984650b2e)) (q (w 0x1c641b688930e52 0x156c0eb85208b97 0x172e38c836d0b96 0x2d84094855d133d) (w 0x172e38c836d0b96 0x432369c1250da5 0x291c3db82651622 0x2e421287190b96)))) (q (q (q (w 0x25aa2e5c3cf12c2 0x38c187830d059e 0x21fe3db87188f4b 0x1db24b5c425079e) (w 0x16bc39a4a1b960a 0x10ba2d7c73b0e66 0x217c07d824b029e 0x1cba217c703013a)) (q (w 0x1ca443f82510b5e 0x1cba2d7c3f30b2e 0xe9c2ed8729175a 0x176c394842f06e2) (w 0xdc62cb83f306e2 0x16bc1b880bb0481 0x10944b085cb0e32 0xdc639680b9079e))) (q (q (w 0x1de2078c0f115a5 0x15dc2ba877b0a6a 0x210435382a90266 0x1aac5a68a2b021a) (w 0x161447f82671216 0x9441308265017e 0x22040f5834d07e6 0x1c644b580e308e2)) (q (w 0xf3c21280b906e2 0x4cc05c859a8267 0x10a2099c5970e5a 0x2eb43b344298fae) (w 0x1e04359876c885f 0x1f5c1d3842f0852 0xa941a6871e8853 0x1ca45a981b10852))))) (q (q (q (q (w 0xdc421287190266 0x2e61f983cf0172 0xdc405c84710969 0x2ec4c840b98e5a) (w 0x2e40b483cf0f6e 0xc0417c884a8177 0xdf41c082a48267 0x2ee05d89428363)) (q (w 0xc06237893311bd 0x120423282e512a5 0x1cc438288670232 0xc0421386b90cbe) (w 0x1c0c1e780b90b32 0x2ee07180bb0bb6 0xf3c05d86af13e1 0x6c41e886b48177))) (q (q (w 0x2e405d87e716a6 0xdf41c38b608177 0xdc62cb80ba8603 0x38c42e88410f29) (w 0x1cd4359872e879f 0x1ca41d385db07e6 0x250c09985950d6a 0x1f9c0d8842b0176)) (q (w 0xf461b88b530172 0x2e8c57780750f91 0x6c421582f91286 0xdc43f38b530176) (w 0x164c05cc3d10172 0x38c2fb80da8177 0x1b7c314873286e3 0x10962c880b887a3)))) (q (q (q (w 0x1cbc39a83c10d65 0x2ec39483f30e72 0x24ac4b34425884a 0x1cd41678a070c8e) (w 0x1cbc1f985910e52 0x1ccc396826701ce 0x2e405d89e5084a 0x164c4c744259286)) (q (w 0xc9409844298172 0x4c639a86c916ba 0x12043318801169d 0x1cd408c84950642) (w 0x1cc439c87050e5e 0x133438184650e52 0x6c421682f90266 0x2e41f985910afe))) (q (q (w 0x279421284291286 0x1eda05dc0e30176 0x2ec4a1813384d2 0x38c47440bb8172) (w 0x2e42c780ba8363 0xb3c55183dc8177 0xdb45b0442581c6 0x2ec05c89430af6)) (q (w 0x38c07a872e8173 0x28042fd86a48177 0x35e07180d68853 0xe5a06dc0e301b5) (w 0x38c22a439781c6 0x10be0718450885b 0x35206cc0e301b1 0x38c06e40d581c6)))))) (q (q (q (q (q (w 0xf8607183e081bb 0xf721efc0e307bd 0x38c22943dd81c6 0x113e071844e88a3) (w 0xe721cdc0e30735 0x38c1cc439d81c6 0xf8e07183e28733 0xc32185c0e30615)) (q (w 0x38c184430d81c6 0xc3e071830e8613 0x239a229c0e30f59 0x38c218445581c6) (w 0x12d607188e48863 0x24422bac0e30f3d 0x38c489457f81c6 0x172e07185d08b5f))) (q (q (w 0x16322e8c0e30f61 0x38c35c458d81c6 0x17ee071890a8bef 0x1aea314c0e30f4d) (w 0x38c484466381c6 0xd6e071835a8d57 0x25ea35ac0e30f55 0x38c5cc46b981c6)) (q (w 0xa5e07182968d77 0x9c238fc0e30f71 0x38c333427181c6 0x1e5607187bc8ccf) (w 0x1f023cfc0e31361 0x38c35b47a781c6 0x1eae0718b3e8d6f 0x24922fec0e30bf9)))) (q (q (q (w 0x38c5c347ad81c6 0x12f607184bc8f63 0x23aa3dcc0e31155 0x38c4a247bd81c6) (w 0x1f260718b8e8f83 0x2e5a3f3c0e31009 0x38c0c7480581c6 0x21fe0718ba6831f)) (q (w 0x2e92418c0e31061 0x38c356488181c6 0x22ae0718bb28d5b 0x2b8a34bc0e30d2d) (w 0x38c5e948df81c6 0x1f1e07187c691cb 0x2de23e6c0e30f99 0x38c54948e781c6))) (q (q (w 0x1b5607186d491d3 0x240a3cec0e30f39 0x38c0e348eb81c6 0x240e0718994838f) (w 0x261a3fec0e30ff9 0x38c391490981c6 0x3d607180f48e47 0x2f42485c0e312a1)) (q (w 0x38c404491181c6 0x38e071825e9013 0x1bb212fc6370735 0x1b7a379cb170de6) (w 0x14f4086491381fa 0x3b4364453d9396 0x1c6412d8b02924b 0x24ae39d87330dbe))))) (q (q (q (q (w 0xe72413c8270739 0x202c3334933851a 0x171c42e83de8ccf 0x250e522819c9017) (w 0x183a4a2c7a308a1 0xc321dcc3b9077e 0x211423a43bf850e 0x1f6441781471242)) (q (w 0x20be0948a690426 0x22ca422c07510e9 0x21406c487587e6 0x9160e8824492a3) (w 0x10b20a3c1471735 0x259e2e289618c8e 0x11424b5c36b0fe9 0x3ec072485990b2))) (q (q (w 0x2004227497b813a 0xfa4c3c3af0c52 0x173c2c6498f8182 0x17ea4d8c0dd132b) (w 0x56435549e59082 0xb0415d889093e3 0x2d6c0d381908577 0xfec39742c1819e)) (q (w 0x3944bd80ff0dbe 0x29a61d88396948b 0x34c4818699061d 0x188c18740d3860a) (w 0x18d61ce86350d33 0xb3c31a40d381a6 0x3f45484635851a 0x4438c8ad90dbe)))) (q (q (q (w 0x1741e980d30dde 0xebc2c787389207 0xfe4191873b1602 0x12e416789030e5e) (w 0x2912481c635051a 0x1c6448186c9014e 0xb3c06986ef0022 0x17414683d30972)) (q (w 0xa3416785650c6a 0x1596576872a81a7 0x93a31aca050e59 0x2a9c0e883a100a2) (w 0x4438c8b3b044a 0x240e3eb88690246 0x7b41d080510491 0x48c1d38903045a))) (q (q (w 0x1f5c4348b3b03a2 0x1c62522c0110e32 0x93a548c0110d3e 0x7440918a91154e) (w 0x1c643eb88691676 0x3342424a918022 0x2e8c32d873308ce 0x162c21782c70c8e)) (q (w 0x2d84397873707f6 0x240c2af83c70796 0x4a4398810f0fb2 0x2b43968081148a) (w 0x2cec05080e90dbe 0x2a4402880110e32 0x1eea066c8690fae 0x43c1d2828710ce)))))))))) (q (q (q (q (q (w 0x85452281290e62 0x89439c8a9100a2 0x2cec09180cd021a 0x4438c87d710d2) (w 0x12140e3872e890b 0x33408682250e72 0x4a400887191676 0x3363eb88690246)) (q (w 0x1f5a242c1d11659 0x48c00887191662 0x21ea2afc7d710d2 0x1c6232dc0ad009a) (w 0x91a3ddc011090a 0x240e00887191672 0x11c2522c5950e71 0x13402488db1072))) (q (q (w 0x1c62548c99f0252 0x2ab2549c0111676 0x2914551c54f038e 0x1f5c4348a83156b) (w 0x21d6128887495c7 0x2582c61d114a 0x110c1ce85190526 0x1aa4582872d06aa)) (q (w 0x19b4412868f0c82 0x136426086710cea 0x1cc42338ae30e6a 0x53c55381d91506) (w 0x1cdc37782770fae 0x2abc39d87330e56 0x21a42af80110e32 0x12c024804d090a)))) (q (q (q (w 0x1c644348a9100ba 0x63eb8a930022 0x1c6400081690909 0x21dc3eb88690022) (w 0x63eb80110e32 0x1b7c39d87d30e59 0x1a7c5b78593015a 0x1ce437780110e32)) (q (w 0x1cbc00087d7044a 0x1ce447f81c70e6e 0x2a9c238822503e2 0x4008871902d2) (w 0x1f5c43481290246 0x1c642a78b2e838f 0x9120ecc0010022 0xec43f6424584ca))) (q (q (w 0x1bbc39580630dd6 0x15745b04293880a 0x1cb414983550e6e 0x93c04080ad00a2) (w 0x89408682450dbe 0x240c39d81d90e72 0x48c066872b038e 0x21a400887190426)) (q (w 0x1fba066c0010fae 0x290c39941c79056 0x1c641e9835501a6 0x1cea069c7290022) (w 0x74406641d98a52 0x3363eb80110e32 0x2ccc0ce81850219 0x1c640b48ac3048e))))) (q (q (q (q (w 0x81c10488690022 0xa4e00087d7019a 0x157e3eb87bb0199 0x1c64000869f154d) (w 0x33402488690022 0x2cdc29481c68cdb 0x1a6c317839a838f 0x149c3f087ef050e)) (q (w 0x1cdc5548a8708e2 0x17410a856b038e 0x89c39c83b50526 0x8245ba872b0cda) (w 0x1f5c066855f040e 0x242c39b41c78002 0x1fec5f686df01d2 0x17437781c70e76))) (q (q (w 0x19b411387390f22 0x81c1048b750e56 0x1c642af87d70002 0x1cda0e3c0cd0022) (w 0x160c543873b0b62 0x1cb445283f30b0a 0xed43c88251038e 0x13433682270e72)) (q (w 0x8245ba872b042a 0x1f5c00080cd040e 0x600887190abe 0xfe439784051225) (w 0x1c40708266819b 0x71e00080110e32 0x49c4e0817f0219 0x81e2f58689138a)))) (q (q (q (w 0x434104c1271369 0x405582110d3e 0x8460088719038e 0xa4e30e817f0d0d) (w 0x4438c80ab0422 0x2ac14942118002 0xa4e00080110e32 0x157e39780fd11c5)) (q (w 0x157a2d8c227041d 0x270408685b101c6 0x394149861d03a2 0x4438c80ab038e) (w 0x1972108c2110002 0xa4e433859303b2 0xa4c39783af10b5 0x6c36480e501ce))) (q (w 0xd34424838d157e 0x21ec1b7873708ce 0x2ac10885db0042 0x40e380110e32) (w 0x149c7330e62 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1294399),(4,62871522110316105037914252),(8,516155),(9,129207784546474),(10,8633859946850014077069),(33,990895282853224588),(74,1824007880823758854),(75,2139957435934103912454),(76,3320675157441081589766),(92,1094496220117393614),(93,1117024664420090039),(102,725166959570427995),(105,559611163893580434043348639807),(106,1288047087694594070),(107,10551816850933027127318),(108,1288063580436160538),(109,1288063580436160534),(110,1288063580369010710),(113,136354878382177),(116,10604478497),(117,4612122900030191558685),(120,3579082724901046706193),(122,1117024664419754081),(130,222104838832168),(137,3800263492206267260938),(138,13208413748962376736809),(143,10847144907794660253719),(144,3763379007409476419590),(150,968374535937318975),(152,72540862307588774950199334),(153,139104529899677),(163,100617193644201),(174,13355924648406880313355),(183,1117021362932097195),(188,61147003124512628533347499552801423432),(189,7707625169460437423097580949741640),(190,129206173704365),(196,5111711970866114490478215791067284),(199,279249568330498086),(216,414381199000584218),(225,4206100871776381009960),(226,4206118886174890491944),(227,1237055),(236,138546586230899),(244,103916131229862),(245,9298276039463033012434),(247,842274846687953050),(253,1378133375638200343),(259,8966158054153384050838),(260,1040434330542088342),(262,118211593576471),(264,14698340415),(273,36573105438660073663922220),(276,16644513974),(277,120410080493651),(284,1414163272303001642),(285,1414163272303001626),(286,1414163272302936090),(287,1414162721943142426),(288,1094503364862263450),(290,842273747243450525),(299,14314948153214964662301),(302,126456253759655),(303,1932092624492609558),(307,102816552321087),(311,1058442681200779430),(312,3394610777814538248221),(313,1288079525166710815),(318,59485062437019035034756677438475403335),(329,8634112174815009497151),(331,846849518089030855946956030024),(338,8486475169637500305608),(339,8486466158589753508040),(349,1058466323519627465),(350,128107534688406),(352,11142342353119804121105),(353,127007620407462),(364,32039633624114613744893962),(366,120960977592525),(372,8634058125577939419334),(381,13577312602188029493265),(382,8670956116774760267930),(383,1135030266030686301),(384,1094496219781619895),(388,1504246261309063238),(389,183623811194954),(390,183623811194950),(391,183623744045126),(408,29017319088589939268976656),(410,132505379938511),(411,116562259992721),(412,1035928531555958934),(419,132505379938449),(428,4206245004558790656072),(429,846853145309220565352855535686),(433,1094498968963555482),(440,18740416487081880051769366),(459,1540279456911474758),(460,1540279456911474710),(461,1540279456911376406),(462,1540278906820018198),(476,224306882355276),(479,183631797157967),(483,136903762043084),(484,123709622509772),(486,1121523315976511686),(487,1032498516613678037151657975890),(488,579403089887133719754122199071),(493,111829881506892948152139803),(494,1558296054712647754),(495,1558296054712647706),(496,1558296054712582170),(497,1558295504352788506),(518,1837521980522823709),(520,37480131907821365445066780),(522,1035928531287408799),(525,139103053766856),(527,1139531116342493384),(530,3948017612972844777551),(532,37783396492986988307562525),(534,1585320401054597152),(535,1585320401323098144),(536,12987016787981636993041),(537,32342344757422828875415569),(539,284755528881373903497283764246),(540,1540284404713799735),(541,12987052816778052313120),(542,309514329630138465305336471574),(543,34760233285634986286137366),(544,37783101309053563839307835),(545,12765628834200420605963),(546,1504258906229702735),(547,123623216985053249566662685),(548,355810211233259542),(551,1585320401323098192),(552,1585320401323032608),(553,34087008198678),(554,436899747295903776),(555,36574286124867379909812256),(556,1040455223813529757),(572,1085484072322023622),(578,102816619511959),(589,36573880323514957748928556),(590,1288077325875019807),(592,9150666051479267508390),(593,931039717331005828323848421448),(594,297137346941367964621597106216),(602,4612231017210124419128),(605,355814610286411807),(606,7708172341677700124820318760296474),(616,8670987641972487217325),(625,33853797224871843798024232),(626,891425031574052344718489616454),(627,1139543212648317098),(628,8892398125847945208020),(630,1139539913509396685),(631,1139539913509134509),(632,1058458625931321514),(646,120410080772283),(653,136355885244595),(657,1843312),(664,13651153627726985224245),(666,37783396502006285545832488),(668,931043344219167655751412547668),(670,1121529913046040744),(671,1139544311555875029),(676,7505387856700126030729720984199195),(689,9298253512116429856951),(690,1753177),(694,111225787617547597250273360),(698,36574175471427284195803168),(700,9150688574425945243852),(703,279253966913945622),(706,136355885326525),(709,240187873930720264126225162266),(710,3539006),(718,26105430022),(719,13651153631026661179442),(720,26373865478),(721,26642300934),(722,213308745809960),(723,213310893555784),(724,27179171846),(725,27447607302),(726,224853617901608),(727,544983387828838450),(728,1121496924475957398),(729,3481969),(730,3514655),(731,3547451),(732,378344154972897286),(734,3514641),(735,3547409),(736,3547417),(737,940910601039015841510602686524),(738,3383583),(741,4612208486017445355549),(742,1135043461982617789),(743,3547423),(744,544999332492329016),(745,220455571390504),(746,3187043),(747,3187015),(748,120411020517559),(749,12215238719),(750,3350823),(751,3186987),(753,120960977199255),(754,16644489273),(755,463904850170994730),(757,1094477526070509718),(758,3186995),(759,1035945570160394329),(761,3088695),(762,3449143),(763,3440702),(764,3547447),(765,3407934),(766,32989308665882),(768,1711498158918041660),(769,10551929453568162258970),(770,222108463186019),(771,195168951697480),(772,3285347),(773,222656742391880),(774,4169401060405654708298),(775,224306009833544),(776,396364600662482975),(779,12618090910408166268998),(782,103366643867802),(785,3481935),(786,3514703),(788,3506238),(789,186372858675272),(791,3383639),(793,409871001766641726),(794,12618554794363924963350),(795,3514711),(797,71032767710572707816292511),(798,2842911),(799,65289927034732198289334346),(800,3514715),(801,1085496717980950733),(802,1824024375511933004),(806,1589839395187032124),(807,11437373169657520209951),(809,6973680002363942994064),(810,7018560508610361091499881717309471),(813,1053962723153895575),(815,3449191),(816,3481959),(817,3473470),(819,11621863147636018077725),(823,128658296430691),(825,3481963),(828,91277699689437103546294314),(829,13577366650333239771216),(830,100949254004974105169363023),(832,13355924648408021327914),(833,8855491084563197567006),(834,109411771653779054783848495),(835,102816619511962),(836,1094477526070542490),(837,3383667),(838,4464580488031875031078),(839,3449203),(840,126458200178759),(843,2515318406800869481697668424515616),(844,233651523108934),(847,102816753819802),(848,120960977617047),(850,11585118278274758623261),(851,3948017612972844769342),(853,32438948806682),(854,32989308600346),(855,1013431426757615773),(856,126457998663854),(857,4169401060405654708286),(858,279240771163602966),(859,563013732344234046),(860,1504253408134668358),(861,3383355),(862,34760417753075723381891134),(863,1053945129088696474),(864,86871888756769),(867,8855274904080005603375),(869,1080977169931051089),(871,8265069165717538734161),(872,594281947880267333963476230187),(873,1121523314097250473),(874,871585959134110393705056444448),(875,74962256293718162583183510),(878,8043618171438351753274),(881,16309305499),(882,15033565217),(883,72543149938050993176117310),(889,117659959279639),(900,1117010367546597430),(910,1008927825250754704),(911,436897547735777312),(912,931005871798895159290219675704),(913,846824135369716858559388114966),(931,111829881506892948957519927),(935,8043744286519219970071),(936,136354475982937),(937,968376736504078399),(939,9298212923638247186507),(953,138548934877277),(962,73450766923757856256327884),(963,95667176218673),(964,12322934001327489499206),(965,14832836817),(966,111227595520068409375907920),(967,15033679905),(968,12617998487),(969,1117019166458298457),(970,4243233078742872473638),(971,3449209),(972,1094503917638443206),(973,13577312604388730871887),(974,544992735422562360),(975,522480785270915134),(976,13872496542763753201752),(977,2892063),(978,100954161428872561898938438),(979,4464634545523806371902),(980,3948017612972643303450),(981,4612231017210392854588),(982,1288061932712222749),(983,7018308004812538888719964559761467),(984,4612194984015730008106),(985,1058466873409683663),(986,128657021952174),(987,133603280773277),(988,481918149437308975),(990,4612194984014522073136),(991,1035930730914758806),(992,1032515441575152628765896966170),(993,109412029908202684592807978),(994,9150666051479267893455),(995,4169432578454475628561),(996,37781108826483329887191071),(997,1094478076094898346),(998,18740084387141758124023830),(999,133603280773279),(1000,1040432130981437511),(1002,10603716663),(1003,12215107647),(1004,16644513965),(1005,106393515870362343802937424),(1006,120960977617055),(1007,1504264404458922058),(1008,1040440377856114857),(1009,1360145915297792047),(1010,3209985700644520198175),(1011,3579078221850168524829),(1012,4237642543515028428393852329292736487647207468),(1013,12322934004626561294353),(1014,2039904),(1015,1693419988130127928),(1016,157236672782367),(1017,121504357154906),(1018,1040449725517127830),(1019,1044962122311065775),(1020,132506184548448),(1021,103914385932346),(1022,37783211944481459865616416),(1023,1139513522008596634),(1024,3514721),(1025,8965964399368870363290),(1026,4243233078743140909098),(1027,133605092802743),(1028,29319845736440270149992480),(1029,1292583676697788442),(1030,3416379),(1031,2580767),(1032,8264992611671437213754),(1033,118761684885527),(1034,119311374598343),(1035,1013431426891784399),(1036,1040449725382910154),(1037,1139531116141191322),(1038,3481903),(1039,101716906573991),(1040,123709890977992),(1041,1094495120471548054),(1042,3449175),(1043,1292580927314640918),(1044,3247018808627530301471),(1046,2547999),(1047,74962330080673014796902550),(1048,56628540211247),(1049,3547439),(1050,2454451367623817491130021256298518),(1051,284755528844466903997535723542),(1052,1058448729051619482),(1053,1040432131183337622),(1054,9150593984536427307062),(1055,2892119),(1056,3416445),(1057,1914089222441615402),(1058,118761685950647),(1059,9298140851200600817696),(1060,12214452287),(1061,1062978718233223343),(1062,118210050654367),(1063,1094504467595583658),(1064,120410952958111),(1065,120408805474463),(1066,1139534415481421978),(1067,3383631),(1068,1508759207657734176),(1069,29319698108434588065071121),(1070,3416411),(1071,846779545021571226),(1072,1094503917571162290),(1073,1085494517078286505),(1074,1044962120432017583),(1075,15100354663),(1077,13208413754460270542886),(1078,123709756620959),(1079,8633787858466026315806),(1080,8265123215508995563547),(1081,69519949954279140380377110),(1082,14020520895449146466411),(1084,129206173802669),(1085,1053962723422486682),(1086,8080642281020750913695),(1087,240188176272914178472988114975),(1088,86865579606038),(1089,234211372563513350),(1090,3947837444795876573190),(1091,13872496542212319518776),(1092,1693419988130209847),(1093,3416435),(1094,1400686012351053880),(1095,11142315339769518088230),(1096,1058466322915647686),(1097,133605160050847),(1098,13208332681418425950255),(1099,120960977658043),(1100,931000429492393648415188647990),(1101,1139513520800653469),(1102,118211594494102),(1103,120410617757855),(1104,120410953302203),(1105,1053962723153674399),(1106,120960977617083),(1107,3416427),(1108,119857237205085),(1109,517946946456313882),(1110,1058466323049865370),(1111,13892837422),(1112,1135043461982658740),(1113,14020088508102268911676),(1114,129207382008015),(1115,14765744330),(1116,85770296074299),(1117,102261762416683),(1118,1035946125889749142),(1119,136355885031592),(1120,127008761110697),(1121,972895727750733974),(1122,1013428127551529110),(1123,1843320),(1124,1094495120404332698),(1125,13577366650333239574576),(1126,68010157995616555272192150),(1127,1013429223841546390),(1128,8302003222548575371414),(1129,123703447691379),(1130,1058469622188753101),(1131,120410617782426),(1132,995413729243398294),(1133,1094498968359362743),(1134,124807925784691),(1135,4464621029226359275576),(1136,1843324),(1137,1013413832088191132),(1138,4612208498113751253054),(1139,846820508149126327687409426454),(1140,12987070831177165439005),(1141,309521584070576447957808676896),(1142,4612122917624525439038),(1143,3357685767219580567558),(1144,1121520016703504534),(1145,29319698144468883111936022),(1146,8707921672960638042284),(1147,13356005721448725102666),(1148,4612122917624927993888),(1149,29319845736440270149648410),(1150,19109802627395240610011181250073182240),(1152,13577312604388663763017),(1154,1085494518957400233),(1155,106390084321065885076029457),(1156,37783211944482009621430304),(1158,14161477815),(1159,86441553801710807428620317),(1160,4169401058206027333664),(1162,15975159621249294188566),(1163,1135041811372998836),(1164,133605831123122),(1165,13208413754460270772294),(1166,824256049930616982),(1167,133605428519066),(1168,1040455771153162409),(1169,8560329705974532849870),(1170,9663946783),(1171,427444833521999232174248183599663207931930),(1172,8671005660219488985293),(1173,94909975052706117683920943),(1174,123709286916241),(1175,27506272503543844001349638),(1176,8707921672962785788108),(1177,12618036865013211848726),(1178,98417029406874),(1179,123623216985053249566662666),(1180,127008090284239),(1181,118761685926067),(1182,968374537145278527),(1183,76171182126839191989092411),(1184,3210111814629971255306),(1185,8597218666330316988586),(1186,1292586425543950368),(1187,127000640020519),(1188,120960976576539),(1189,13651540942794041221170),(1190,7600878270131204579382),(1191,9150566931049000927325),(1192,10551816865776501252125),(1193,9298240006267967611082),(1194,76171292834334579537576138),(1195,9298240006267967471818),(1196,1099011915513651410),(1197,3357699280767510208583),(1198,8560329705972183711912),(1199,1666456664415027250),(1200,1855536378696826912),(1201,136354476007629),(1202,114852565094406983399596124),(1203,1292586425275514912),(1204,118761685827735),(1205,1040451924875927702),(1206,1085494518957662409),(1207,1121523315976626377),(1208,8966203116541158547657),(1209,76171477315286115515269330),(1210,1094504467595583690),(1211,1044962121573015718),(1212,1139544311555596466),(1213,842260552030011537),(1214,130305953980587),(1215,9150593985088197378198),(1216,118207567044679),(1217,1630361895557636173),(1218,198465338834984),(1219,4464548965584940433470),(1220,1974396),(1221,50031738748959),(1222,986391685037965469),(1223,547232368480420023590592848008),(1224,133603213525146),(1225,1139544311555645621),(1226,2351166),(1227,225331384385924658206475542551),(1228,224308023345251),(1229,13577366650333038387277),(1230,120960977158219),(1231,1094477526137757862),(1232,1139514622124392616),(1233,121510733349021),(1234,1085496717980852429),(1235,12987070831177098764368),(1236,120960977617053),(1237,12617998506),(1238,12322906976431257542726),(1239,17531343052985563827470346),(1240,34086941048854),(1241,911193692718559914615343013959),(1242,102816619479190),(1243,118210050842790),(1244,1135041812513849533),(1245,101167352160422),(1246,8670987648019868508330),(1247,133605831172279),(1248,103916131229846),(1249,130306826453197),(1250,1094478076094898330),(1251,111225787599529900205940815),(1252,1121529911972421813),(1253,16376553698),(1254,106390785351392678063595552),(1255,1135036313882026189),(1256,1044962122311327951),(1257,1058466323519676623),(1258,1058462474557808840),(1259,118761685950623),(1260,1058470170803519662),(1261,9298240006267967594703),(1262,986399382491603098),(1263,1040445877025063113),(1264,76473708738656327737770163),(1265,14020088512500852293692),(1266,3121214),(1267,36272091640008665385730100),(1268,121510599155912),(1269,127006881923177),(1270,1058448728715903022),(1271,7707625170669437038695704552898632),(1272,481917599077490714),(1273,1121529913046376658),(1274,133605361270971),(1275,1058460275534569670),(1276,66499000721098271890817174),(1277,133605428519069),(1278,127008023109787),(1279,9150666051479267909830),(1280,114852565094406981922807837),(1281,1121523315976560841),(1282,12618090910408166268950),(1283,12987016787981905813536),(1284,133603280773274),(1285,100616052662426),(1286,309517351981630540618521722909),(1287,2974031),(1288,986391685037818015),(1289,13872496542763753201720),(1290,986406529786921110),(1291,64987511112390551941013536),(1292,1058448728716075162),(1293,9298240005718076661856),(1294,1094503917571096746),(1295,14020088505352482938909),(1296,66196621566123641020866714),(1297,851283145454321821),(1298,103916399558813),(1299,1842004685268148230),(1300,1824007878944710662),(1301,123709890822301),(1302,986403780672577695),(1303,102816485294234),(1304,1139531114798727325),(1305,133605428519071),(1306,133605831155925),(1307,1058449279075868826),(1308,1094503917571219669),(1309,13872514559911175979096),(1310,1044962122311000233),(1311,9298240006267967209642),(1312,1116995524341596314),(1313,8670987648019868377263),(1314,1974392),(1315,1121529913046163637),(1316,1040428282691272873),(1317,66498447071048940483936400),(1318,623976789503702350425024282656),(1319,10551947471814962438173),(1320,1139531116342476954),(1321,127008761233447),(1322,8523382168583801094294),(1323,1085481323207401670),(1324,1121523865061097589),(1325,114363102445643),(1326,1950092726733496362),(1327,986406529988247702),(1328,1135011021960085660),(1329,1135011021960126620),(1330,14020088509751536091181),(1331,1094498968963571890),(1332,1540284404713799750),(1333,1040455772025569454),(1334,1058456975590146147),(1335,1040455773166624934),(1336,972895731106586825),(1337,1040449725651321031),(1338,8523413693780991590574),(1339,1666447868322136114),(1340,1878064824006098994),(1341,11437499272096421175334),(1342,76171182131347188388020378),(1343,1040451924875493526),(1344,1040450275608436886),(1345,127005942538415),(1346,12349530278),(1347,16376553623),(1348,11585118260682304167978),(1349,14020088509751939129404),(1350,12617969311018801094687),(1351,123155906691105),(1354,1085496717980573866),(1355,1080994218401956011),(1356,113257281757265),(1357,13577731441903123890273),(1358,20065632262),(1359,2140029502325308604422),(1360,986391134678106271),(1361,132506587684985),(1362,3039585),(1365,119853948723275),(1366,1974368),(1368,1040423333815083071),(1369,10671579194),(1370,16175120567),(1371,11437499272096421175318),(1372,1040455773099507878),(1373,9150404784419448447030),(1374,1094503917571063974),(1375,126458199138375),(1376,1094503917638443174),(1378,101716571013289),(1379,1099011914909573335),(1380,139100771688618),(1381,1841989291971141638),(1382,8486321992267675230262),(1383,32342344752912631104512017),(1384,1139539913509036205),(1385,3579082724901046714385),(1386,132503232192687),(1387,12483739711),(1388,123701299994653),(1389,1040450275608486038),(1390,9187519004480523329721),(1391,2039932),(1392,116011027480730),(1394,76171182140359338062487722),(1395,11437526291494759424041),(1396,118208238706845),(1397,1094501167718318230),(1398,729175),(1399,136901614297260),(1400,1085496717980590253),(1401,124258908258418),(1402,2072672),(1403,1058470170803527855),(1404,100616052662429),(1405,134154512908402),(1406,9298276039463032750258),(1407,1053944579802652841),(1408,26599578134329822517215302),(1409,11585037196439035723823),(1411,3383358),(1412,13355929156955920621615),(1413,9298140884736309698590),(1414,123155906789409),(1415,1094503917571219657),(1416,1121523315976298665),(1417,224852208443402),(1418,9298167934925336166493),(1420,355825057190625311),(1421,12322888959833724805151),(1422,120406858768467),(1423,13208386729564038815782),(1424,940906974040123966614305194044),(1425,133602945056927),(1426,13356577678601401155626),(1427,436899746759032864),(1428,10469777441),(1429,990912328102273181),(1434,111225787599529898527817745),(1435,12618117945200271351830),(1437,118210050850999),(1438,1040432681274720431),(1440,8965680620359905665053),(1441,8486430102296889712670),(1442,109412029908191688335450154),(1443,842274846889312426),(1444,1139513522210095258),(1445,886434587192676242981432901662),(1448,1094495120403939478),(1450,1121529911972405426),(1451,134156727550135),(1452,1819518574713471015),(1454,131951059410991),(1455,109412398870107956040917039),(1456,1099011913835569335),(1457,14497276083),(1458,1824026575072108616),(1459,9298240006267967332527),(1460,1013430876397371481),(1461,1837537373954220104),(1462,1085494518957334697),(1463,12550840477),(1464,1842038771873669164),(1465,9150666051479267631279),(1466,118209782366374),(1467,133605428519099),(1469,1914089222441812010),(1470,11585118260681968443421),(1471,299610809242095478857383075846),(1472,8670992152169519866010),(1473,1751932692720738310),(1474,9187573052624927580329),(1476,1040449723704950959),(1477,1751930493697449994),(1478,1139531116342124698),(1480,117581244339748101895807014),(1481,8855419053355559501905),(1482,111829881547431942942285874),(1486,9298276025712023183453),(1487,9298001285247925452954),(1488,116010759012502),(1492,9298240005716868702286),(1493,8855419025868774957083),(1495,1080950779504500769),(1496,66498483964537087903039633),(1498,9298212975316300472413),(1499,103912170799132),(1500,986403780672307293),(1501,34759827421229969580310534),(1502,1139513522344140954),(1503,12322934004627232448591),(1504,10603995169),(1505,108203104088588605979025455),(1506,931005871798913197877985361976),(1508,85771571437601),(1509,927827291655487521),(1510,846779545692659869),(1511,8670987648569691291822),(1514,109412398870107956041179215),(1516,8264929562378313613462),(1517,1116992767307169814),(1519,824246153520562321),(1520,86867525984283),(1522,1035946124346056878),(1525,8855364983771751915550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2538828,get4 s2538828 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2538828 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13643f58a0f0981 0x163c2ca873b0e6a 0x1b2442482930e72 0x119c127814f0036) (w 0x8443d836f0e6e 0x176c50c87330e62 0x1c6400080ab0422 0x161c53042938022)) (q (w 0x28dc26780bf0316 0x11cc452887b02d2 0x39414981d700a6 0x71c10885db0042) (w 0x4438c80010156 0x2b4c22f872e8527 0x22941f883f3058e 0x3940738a1900a6))) (q (q (w 0x176c00d86c91092 0x4438c80ab0422 0x157e3968001038e 0x93c23a819b1571) (w 0x157c43d805306de 0x8442ed80210526 0x4438c872d0156 0x1cd2108c38d0002)) (q (w 0xa4e1928323155a 0x2c0403282b10b71 0xffc1da8b37005a 0x1b7c04580b50806) (w 0x39c3ed872f01fa 0xf741f1808101ca 0x16fc42e88250c8e 0x189c30f862110ae)))) (q (q (q (w 0x71c1c680010616 0xa4c108835507a6 0x167c0db83ce805b 0x164c39d80cd0a52) (w 0x1c6410883550002 0x1b7a045c88b0022 0x20404e83df15b2 0x4438c808b01ca)) (q (w 0x8441aa81c70002 0x29c072408b90ba 0x400887190563 0x17c40fd8516879f) (w 0x23bc2d488870a56 0x28140fdc2d10022 0xa24147862f0f2e 0x1f6c42d86470c96))) (q (q (w 0x1cbc1d783cf01ce 0xf4c0e3838d0116 0xb4149821106aa 0x19c59b402d9116) (w 0x1fba045c2110e0a 0x1e1c294803100f2 0x20bc39d8735166e 0x1f6c39785930b32)) (q (w 0xe34008871901ce 0x142c10883d3038e 0xac4045802b0a9e 0x187c318830d0d22) (w 0xb434e86490b76 0x400887190526 0xb618281c7071a 0xf3a018c1290921))))) (q (q (q (q (w 0xa240fd4079838e 0x18bc34587970c2e 0x202421786470c96 0x1b7c41b83fb00ca) (w 0x3fc07d872f076a 0x8441aa800101ce 0xb4364407980f2 0x84000402d80f2)) (q (w 0x40088ab280f3 0x18744e08b9e8117 0x22c07280fd03a2 0x71c00887190b26) (w 0x1ca403c85db0002 0x49c52041fb805a 0x38c0e889b5041e 0x176c0fd872f014e))) (q (q (w 0x153c016872900f2 0x71c00080110e32 0x19416a8096805b 0x1ccc21b880911f6) (w 0x91439d816707f2 0x4341d880af177a 0x83c2d882250206 0x394073801d03a2)) (q (w 0x406780110e32 0x1cbc1088355038e 0x4438c80a70bb6 0x25ec01340658002) (w 0x40e380110e32 0x163c1128b9e80f3 0x4438c81d1041e 0x22c03c85db038e)))) (q (q (q (w 0x11cc069406580ca 0x1e628582110e62 0x1b7c06687fb1355 0x1ccc1338acf084a) (w 0x2ae452181290336 0xf4c1c680110e32 0x6c36483230422 0x1cea04bc7290002)) (q (w 0x163c4008735120e 0x146407386930b2a 0x286441c81b704ce 0x1b2404b846508ea) (w 0x142c00887190036 0x1e4397821106aa 0x194000808b0042 0x1ce42cb802d0e72))) (q (q (w 0x2ac4103402d805a 0x17ac0e980010672 0x19600887190bb6 0xfec5db4079838e) (w 0x22e0008011019a 0x99c07380978866 0x28640cd87330bd6 0x29c0eb89911412)) (q (w 0x1c64397801b0d92 0x8440e380010022 0x165c016873700f2 0x844167830a80f3) (w 0x164c459873a81a7 0x210403f83e10166 0x189c30f85c110ba 0x166439a832501a6)))))) (q (q (q (q (q (w 0xb3c38285e500ce 0x3fc36480e70422 0x41da80fd0dbe 0x29c34f407f8e72) (w 0x17ac1078141045a 0x1c6400080b383a6 0x33447040d38022 0x71c069807f03f7)) (q (w 0x1c6203fc0010422 0x40e380110166 0x1cc441a85228167 0x17940338a4308de) (w 0xed405987050bb6 0x71c1e7807f0e66 0x4438c821107a6 0x264203fc739060a))) (q (q (w 0x1c642ed816901be 0x34c13380010022 0x2ce0e380110e32 0x6c36480971411) (w 0x39c00080110e32 0x1fc39782110bb6 0x1cdc03c80b30e66 0x162c36f4097805a)) (q (w 0x4438c8081013a 0x99c04b80e70002 0x2cc39982cf01a6 0x1ce403f872f075e) (w 0x71c008871900f2 0x1e601687370422 0x1e4394802100c9 0x71c000802d0e6e)))) (q (q (q (w 0x5fc0f6881e805b 0x17ac34489c5041e 0x37c000406583a6 0x1fe096826680f3) (w 0x401687530e55 0x233204bc0110e32 0x21f4127804b00a6 0x1fc03c80970bb6)) (q (w 0x1c64000802d0e56 0x13ac53e40b38022 0x7ec21240d3899e 0x1b242cc8735064a) (w 0x1ccc059872d01fe 0x1cac03f80791432 0x1c642ed8001005a 0xd3404b88490022))) (q (q (w 0x2cc0e388d08167 0xb4395807f00f2 0x2ce00887190002 0x1cac03f807911a1) (w 0x4438c8001005a 0xb4395807f01c2 0x14c00080110e32 0xc8c50b40798166)) (q (w 0x6c02986c90167 0x1cac03f80e71092 0x4438c8001005a 0x176c0e380790e5e) (w 0x24f44244097812e 0x4016872b012e 0x10cc045824881c3 0x38403c872f01ce))))) (q (q (q (q (w 0x24f42ed8a190e66 0x1fc07d86c9012e 0x4438c802d0e56 0x2b3c364408b8002) (w 0x38403c872f0036 0x22c36f8a190e66 0x24f42ed8a210e5a 0x4016872b012e)) (q (w 0x1fc06f80110e32 0x1c64000802d0e56 0xd540d840018022 0x1e61aa83e2805b) (w 0xb9203fc63d07c5 0x64c381408b85f2 0x189c2e780d8812f 0x386033870481bf))) (q (q (w 0x9ca06fc0df0615 0xf7a03fc09300fe 0x203c11e412d86aa 0x7b61aa839c838f) (w 0x17da0fdcbc90e5d 0x1142103c5150d1e 0x2c1c33f421187e6 0xa2c23f42458a0e)) (q (w 0xed4031839884cf 0xa2e2028b4084e7 0x1f02149c0ed08a5 0x18dc31442b1880a) (w 0xf3e4f2857285ab 0x16e21ffca790bf5 0x217420083fd0886 0x17ec353828f0512)))) (q (q (q (w 0xa261aa82cf1632 0x2ec2200c8430cc5 0xfe42174403884e 0x3c616780f0884b) (w 0xf3a219c6730cc5 0xefc24743cf89b2 0x4be097819c877f 0x10b2221c32f08a1)) (q (w 0x14441f1455f8642 0x139e0b484e68a23 0x18a2271c13b09c5 0xb3c200458b8c4a) (w 0x36c0348aca8803 0xfe459345b181b2 0xbe617c83168b77 0x64c0ca86d10d8d))) (q (q (w 0x170648d87308b7f 0x176e1d483ad0c1d 0x19f22f5c8990e29 0xec421645f18b16) (w 0x18862078b268c3f 0x18a22e5c5290b95 0x1ada313c28d04be 0x11c446d46318a52)) (q (w 0x5a44cf8129009a 0x197600085fa8c97 0x1bd2219c4330989 0x131630b839b0e9e) (w 0x1cba336c06d0e09 0x24542c6467181de 0x19f60df86aa8ceb 0x6fc3d6880f16f9))))))) (q (q (q (q (q (q (w 0x1a4e0d78a488d17 0x1a7605687b510f5 0x2f32363c4231655 0x11cc52146d184d2) (w 0x5a40d6801f1492 0x15d619085748dd7 0x1d4e03688270939 0x1db63b687df0e99)) (q (w 0x1ef2103c467040d 0x2e5439e47978642 0x1cfc3a487450e86 0x1be407787648e93) (w 0x1bf44e3870081df 0xe623d6c6fb0de2 0x17dc4128455163a 0x7b614681ec8f77))) (q (q (w 0x1cdc31ac6350e55 0x1f4e00086288f7b 0x2c2c37b425f84be 0x1bbc22487288fb7) (w 0x1fee00088808fdf 0x1b2e36586cf0ed1 0x133a367c7db164d 0x1e8c217476982d2)) (q (w 0x3c61fc80f08f47 0xc32404c3f910fd 0x5040f7480f864a 0xaac157850083df) (w 0x33c3ea89b0855f 0x207e033839a8fab 0x2a2c37d48278762 0x2c1c22986a90e02)))) (q (q (q (w 0x20be1a683969057 0x83c5b08127117d 0x74c02480510426 0x201e1508806906b) (w 0x2a1c5ab81ef0425 0x2714344817f03a6 0x3e607c871e906f 0x1cb40388bc10ff9)) (q (w 0xdfc1c48b7700aa 0x149c0fa854d0b0a 0x20d44e2883704a2 0x164440387510e76) (w 0xdfe397859503a6 0xe265b08051106d 0x1654397837f01c5 0x1e421bfc5990e52))) (q (q (w 0x8b23fec48502fe 0x5041c481f10aba 0x5060e98213041e 0x312403c04d11b5) (w 0xf419b80350602 0x1bbc33880da806b 0xa9c140854d0b2e 0x6542f485b5006a)) (q (w 0x1c0c0b684cb0046 0x267c325810f024e 0x104038807500ba 0x1ff40868485029e) (w 0x1240e9857d173e 0x1e44403838903ea 0xd0401140358282 0x5b423784cb054e))))) (q (q (q (q (w 0x292c073882a807b 0xf439a8169003e 0x15342cd82810506 0x2e7c01a855d0b0a) (w 0x1ff429381f50afa 0x121402480710082 0x94440380750712 0x1ca40a0805d0f22)) (q (w 0xd61bf81d30002 0x1cac39b8b950e59 0x1cda01ec7330e62 0x5063998731040e) (w 0x74e54b8ac909ed 0x20ba103c3af085d 0x2e3458642a7851a 0x18e42e780dc8603))) (q (q (w 0xdfe134898c866f 0x36a1c4c1671529 0x26c5ef448584f2 0x157613a867889ef) (w 0x2542201c1010805 0x101450645e98022 0x9e613c87cc8c97 0x13ca33cc4ed139d)) (q (w 0x9dc1b841d383a6 0x9de13b85b086e3 0x502262c38d0989 0x409841418002) (w 0xf4600083d08263 0x179a008c011124d 0x45ed427584ea 0x34e0b480d289e7)))) (q (q (q (w 0x13e2008c0930021 0x87c37645b18316 0x1bb603689328bcf 0x2d423c8c99d0615) (w 0x96453247cd8152 0x17a404281c68ffb 0x201e29385d0838f 0x1f4a3f5c58b0fd5)) (q (w 0x22a41e8482b8b6a 0xf46396872f0e52 0xf7e1ef863d01b1 0x1c5a31ec0610e15) (w 0x624063482f80c2 0x20d610f85d08313 0x20de51e81491491 0x210e1b681d70a49))) (q (q (w 0x362424c13f1239 0x1f5c3674857932a 0x1d5e3ab87628d9f 0x1d043b38a1b0801) (w 0x1d5c3b647d78eb2 0x2c9a3abc74d0f02 0x179c37f476d8646 0x1ce42ba87348bcf)) (q (w 0x216e39787290e62 0x1bda434c96701b1 0xfe43a646cf8d9e 0x15d610f857490ef) (w 0xe5a43bc8770e7d 0xbb416c487f851a 0xf0c110822285b3 0x88626f84e10776)))))) (q (q (q (q (q (w 0x22e231808b0999 0x532111c0e30e5d 0x1be21ddc125035e 0x1cd21e1c70f00da) (w 0x1a841d044e19532 0x25341e146a186d2 0x2d0c1cc8397151a 0xc7c5b54881872e)) (q (w 0x1e3a443c42f085a 0x6fc21448998b26 0x17ae38485ea8853 0x35a34cc6990cc5) (w 0x56435640d79016 0x31e02480c68d5b 0x1bf437f8b431695 0x1a4425887988e13))) (q (q (w 0x9f423f44b1850e 0x1b245ae8b3484fb 0x232405c447f8e6a 0xbb417984be9017) (w 0x4f409b848085e7 0x4f64ca85e8826f 0x200422180b5005d 0x20ea017c32f0b7a)) (q (w 0x1b8a05ac1d50092 0x28d449d45bd88de 0x1c42459c35f1232 0xebc38f48bf959a) (w 0x15760ac855c919b 0x23464e982bb0509 0x42c685cf0fe1 0x163247fc70511f7)))) (q (q (q (w 0x458349038002 0x1ccc16788049217 0x1c0c0108a430e52 0xf4c398800104ea) (w 0xa1c3da83a4900b 0x1c0c08c84b90f2a 0x1352489c7050002 0x14c1d288bd062a)) (q (w 0x1cc44898733049e 0xc3a489c50b08e6 0x18a414389158c4a 0x1cd41e08a44923b) (w 0x22a43238a0708aa 0x3fc4bd8b070e5e 0x39c0008729004e 0x2b843fa492781ca))) (q (q (w 0x244e1e98913124e 0x2d8c23080b30e5d 0x1ca4073824f00a6 0x244c010801b0d92) (w 0x247424840b381ca 0x1ccc23a82cf100a 0x840cd81690e52 0x20160a7850b0002)) (q (w 0x118418c871f0e5d 0xe9c23a84cb1032 0x1cc4493893914ea 0x53c402870304ea) (w 0x142c00087050166 0x2ce07280e707a6 0x1f62230c16703dd 0x11d40b6892715ba))))) (q (q (q (q (w 0x26dc0cd825d08c2 0xf4c28580b31676 0x201603b89b484bb 0x2cec0e88461049d) (w 0x74435f4461900a 0x1a1c12e872d10fa 0x1dc032873708c2 0xdbc05488ac84bb)) (q (w 0x1cc5a844618e52 0x455f8698900b 0xa14258869890fb 0x2ae41b189bf0256) (w 0xb1c402887d08de 0x2a41b788d707e2 0x12c618280010036 0x2b4c29280e71269))) (q (q (w 0x118439784b10d92 0x12c61f282c707e6 0x118443e859712e5 0xb1c25884170826) (w 0xdbc1f843e587ca 0x11bc48f83e50827 0x21f4163841287cb 0xf9623080a907ca)) (q (w 0xf94209c0a91009 0x11862f0816087cb 0x216a258c2d50739 0x106407445e18bca) (w 0x20160eb8a188d33 0x22b4489c87d0e51 0x28c48ec3f1058e 0x247e23b838d06de)))) (q (q (q (w 0x11dc1c6836f1239 0x4f6000813c923b 0x1b7c37780e90e32 0xf9448f891d015a) (w 0x1b40878674923b 0x14943828ab9036e 0xdbc2de89bf115a 0xe3448e873108de)) (q (w 0x14961f286ef0002 0x299c02585bd16a1 0x19d6292872b08de 0x17422986990f1d) (w 0x1bbc0008b5107d6 0x1494395836907ca 0x1cec12d8908923b 0x235420d83f30e5e))) (q (q (w 0x234415d87b301d2 0x208c45e8527074e 0x13c02487190a42 0x247405186df015a) (w 0x1494395836907ca 0xb3c43e42bb8cea 0x2d721f2c72d0e66 0x2f0a19fc341067e)) (q (w 0x15844ff4525892a 0x2c3c142448b8916 0x242c4b046759472 0xd944d189a890fb) (w 0x24262cc878e91ab 0x247600083c10e3d 0x3e248fc9a90ee5 0x2d7446540f98646)))))))) (q (q (q (q (q (q (q (w 0x17414948cb8e6a 0x249e16f89d88527 0x1cd2499c6370731 0x10c639786c90862) (w 0x236c028804d00c9 0x1a1e056868691b7 0x22b2104c20908e5 0x28da49ac04d0092)) (q (w 0x1d4a49dca1914c2 0x15ec0f5493d850e 0xdbc1b1851d07d6 0x2b94267451d8dc6) (w 0x175413a846a8af7 0x1f8c0d181a50b4a 0x25622d2c15916be 0x29c415245d58ab6))) (q (q (w 0xdb403987f4854b 0x25461d88764929b 0xefa4b0c0fd15f1 0xebc47441998332) (w 0x23a60308484877f 0xb1c1f988590615 0xf9a42cc3f107d6 0x171416386470422)) (q (w 0x216404080d901be 0x84610f820281bf 0x207a42cc3210c41 0xe4c186481f876a) (w 0x295a4b3c9110642 0x4fc247497b853a 0xccc4fb413f8292 0x26360c28b468667)))) (q (q (q (w 0x9724cac0211571 0x2634123425d814e 0x744094819d167a 0x124c0cc498d82d2) (w 0x1cb41aa807e8333 0x213c07689350e6e 0x61c16386c9004a 0x1fe377817d0352)) (q (w 0x1cb43de8093066d 0x3a4229417d8002 0x94019803b0186 0x14841da817d115a) (w 0x8940f881e90e72 0x1bbc395807f021a 0x1c402680750082 0x40ce8ac50092))) (q (q (w 0x2cf44c687190252 0x2ae2019c83b00ba 0x4a45ba88ad1702 0x20ec0198049009a) (w 0x1594430817c8067 0x1744c687190066 0x1bbc026812916ea 0x36a019c83b00e2)) (q (w 0x43ce403b81da 0xfbc34c867080ff 0x10fc143872d1052 0x2b1423284cb10ca) (w 0x2a1411689210296 0x40e4804f00a6 0x1cdc01981b70252 0x153c3958063019e))))) (q (q (q (q (w 0x1cd42c5880e830f 0xa8c36482b90a12 0x131c432801b050e 0x21240a58ac50e52) (w 0x79c11680211242 0x61c377804b150a 0xcc09480010a9e 0x188c0cc8506830f)) (q (w 0xc9435d86630cfe 0x18c0be4199833e 0x1ca401088ad0dde 0x6a439a86c90332) (w 0x4340b2819d15aa 0x13c0298a85044e 0x1c6409480010392 0x1ce44c6872b0066))) (q (q (w 0x1c0c3958aed030e 0x61e0ea803282fb 0x72601981c90219 0x14c3fa81990e51) (w 0x6a439a86c90096 0x1c6400081c90356 0x51e4c681470066 0x1aac319888b07b5)) (q (w 0x2954143872d0bf6 0x52c394846510ca 0x4343fa804f1242 0x79c0a781651742) (w 0x51c541819d0096 0x6dc0c3873702fa 0x44c687190066 0x8b2019c7030252)))) (q (q (q (w 0x51e3818a8303ce 0x2ae418785d91555 0xcc39981290e52 0x52e3818031050e) (w 0x1bbc39580630075 0x7c0108a6f0d92 0x198c2e786230296 0x40a385670b1a)) (q (w 0xcc23a87f70252 0x11d446087031506 0x7c492403b8066 0x2dd43778ab908a6) (w 0x174094800100e2 0xcc23a803b1076 0xa4c41d403b8e06 0x84377803b03aa))) (q (q (w 0xe6a0a3c0010e06 0x2c8c012414b8fa2 0xec3818129028e 0x72c5c441478d92) (w 0x6a40d6810d0076 0x52a0bec1470e06 0xed4314879d0c6e 0x89439c817d0e56)) (q (w 0x20ec59e805d042a 0x6a40d6810d0396 0x51c01d87030002 0x5be520816e8297) (w 0x36c07380c301d1 0x136426086770b9e 0x16542c787350e76 0x5bc577817f0302)))))) (q (q (q (q (q (w 0x53c54187330002 0xcc05a8b230dde 0x119441d804100ba 0xec0ea8b751572) (w 0x52c094801f033a 0x201a05ac703028e 0x2bfc39c8b61076a 0x13439580b5044e)) (q (w 0x8540ea883b16ea 0x4a4019803b1506 0x2d7205ac0010e06 0x2c43dc40c38b32) (w 0xed412f40b193e2 0x52e5ae87e2828f 0x92a0b7c2c70a91 0xb1c0a783ed10ea))) (q (q (w 0x5f626c88f70982 0xf3a0bfc25b0f55 0x162c4d641818a52 0x6662338bd4830f) (w 0xffa0d4c25b0bf9 0x6fc3d588ab07ae 0x2af439b41c98a52 0xfd41fb85a68397)) (q (w 0x7a60ac87c883cf 0x19cc0df81b90b49 0x163433181e91066 0x7c653387368373) (w 0x1d8212fc6750d41 0xe6c1ce8355076a 0xae625985088527 0x1caa19bc34d1265)))) (q (q (q (w 0xe0c2e643d78746 0x28bc4d0824a8707 0xfde4c8873687df 0x173221fcaeb0e6d) (w 0x147c48c8a090afa 0x1cd2263c1d70dc6 0x141e39d87330302 0x1b82290c0630e55)) (q (w 0x1d34383871b0d16 0x14a43cf45498de2 0x170439a456586aa 0x16964ad830a8acf) (w 0x17064b9854312b1 0x1cda137c1ab04dd 0xda439b45fd909e 0x73e0e7873686d3))) (q (q (w 0x1cda2a1c5430e6d 0x147c39b45418a82 0x11be23787368a3f 0x1cda2a5c50b0a95) (w 0x142c23a41d783ae 0xd7e1af873688eb 0x1cda1b3c3670e6d 0xdb439b436f86de)) (q (w 0x151e285854686db 0x1cda29dc53b0e6d 0x1f3c39b41d583aa 0x1a2e46487368cef) (w 0x1cda239c50b08e5 0x7ac39b436386c6 0x1a664b9873683d7 0x1cda29fc53f0e6d))))) (q (q (q (q (w 0x1e6439b46a192e2 0x1c6e48c87368dc3 0x1cda3ccc9750e6d 0x27d439b479d9396) (w 0x1f3e51a87368f7b 0x1cda3e8ca390e6d 0x255439b47f793f6 0x212652387369053)) (q (w 0x1cda427c50b1371 0x2bf439b48659412 0x2326563873690eb 0x1cda3e5c7cb0e6d) (w 0x272439b491992f2 0x208e41187369243 0x1cda4aacb510e6d 0x158c39b495b9326))) (q (q (w 0x25c654387368ac7 0x1cda3e0c7c10e6d 0x2ddc39b4973943a 0x25e65c2873692eb) (w 0x1c8a4acc9590e6d 0x26fc39b47238a16 0x1b8e3718736931b 0x1cda05cc0b90e6d)) (q (w 0x200c39b47b78f6e 0x1e163c287369007 0x1cda449c8930e6d 0x90439b428b8516) (w 0x264651987368483 0x1cda344c6890e6d 0x14f439b499396aa 0x1bae28586ea8a7b)))) (q (q (q (w 0x1cda430c8610e6d 0xd439b499d9582 0xf6285803c806b 0x5023a4c50b0e91) (w 0xac439b41418a16 0x19603287368563 0x1cda3e6c7cd0e6d 0x4cc39b499f93e6)) (q (w 0x202e40587368267 0x1cda421c8430e6d 0x19d439b45bd8b7a 0x25364a687368ceb) (w 0x82215dc2bb0e6d 0x201439b42098a16 0x22ce4598736900b 0x1cda209c4130e6d))) (q (q (w 0x147439b48db91b6 0x17562ea87368a3b 0x1cda01dc50b0075 0x131c39b425f84be) (w 0x142e2e08736898f 0x1ca204bc787012d 0x1706398872d0f86 0x1cde00084050f51)) (q (w 0x2b4c3b486010fe5 0x28b41f98473058e 0x1b24396889714aa 0x458386a90166) (w 0x1cc00d884d01ce 0x93c02989ab04a2 0x8439480a703ee 0x2f432946018e66))))))) (q (q (q (q (q (q (w 0x1cca329c05503e6 0x194a300c60102d2 0x75c432836d02c6 0x6c426860107ee) (w 0x16a300c0a700e6 0x1541c280bd03e6 0x2cc39640558742 0x2ce02a824880b7)) (q (w 0x7dc1b5805b06d9 0x16a05ec0a700e6 0x2ca02dc0a703ee 0x2f443d805b03ae) (w 0x213401086010972 0x15202dc0a700e6 0x21340eb886506da 0x974382405580e6))) (q (q (w 0x191c218405b80b6 0x96c25e823c8167 0x1cba05ec08d080a 0x3f436481f38eda) (w 0x1b7c574801b019a 0x190458386a9017a 0x1c642fd880d0c52 0x116c39740bd80b6)) (q (w 0xc34163832307d2 0xe843648287061e 0x21441b5801b074a 0x189405e872d0152) (w 0x1cc01087290c52 0x16c39d8ad70e66 0x8f60548a7e817b 0x25fc22b85290fa1)))) (q (q (q (w 0x165439c872f0742 0x1cbc19189110e6a 0x3340108729119e 0x6c364873b01ca) (w 0x1a9212dc3a1074e 0x3f40f943858cce 0xdb40df83850dbe 0x334364825b069a)) (q (w 0x1c6439d80e50036 0x7ce010872900b6 0x200447884250e5d 0x10a41d385ff0e72) (w 0x1b7c0df83a10d4a 0x7cc04d85bd00a2 0x1c6439d823d0e5a 0x2b5c05e807300b6))) (q (q (w 0xdac43d409b80b6 0x3ce07986de817b 0x7ce331846716f5 0x96e00087430e8a) (w 0x1b7a02bc0570195 0x32e39987290c96 0xe1602e883b0e9d 0x50222bc495163d)) (q (w 0x1c1222dc705037e 0x12f639887331786 0x2bea2fdc1bf13e1 0x103c0bf45ff900e) (w 0xb5616a8a048c03 0x1bca325c1b715f5 0xf5a329c05d15b6 0xb8459543d7850e))))) (q (q (q (q (w 0x1a962378b668ccf 0x4be0838163025d 0x236374808d0ec1 0x7fa227c327089d) (w 0x1cba08fc201023e 0x2d6428a42019652 0x123c39846e988d2 0x124c04b880f08fa)) (q (w 0x18a412288330c4a 0x13f45ae80010b1a 0x91636483250e06 0x2552180c8550601) (w 0x11f60f886e30096 0x128a247c5270c95 0xad413346298cd2 0x192e1aa829684cf))) (q (q (w 0x1f5a334c287101d 0x87c25a474f8002 0x19c16a87630ec2 0xd5421c872e8edb) (w 0xd5421c47878e5a 0x1f465ce876a8f53 0x2864368804b17b1 0x29c4ca847502d2)) (q (w 0xfba368c7030b26 0x1b44092819b014e 0xd541ff43ef8e06 0x5a423a8ab88da3) (w 0xa042a585688faf 0x3f440a82a30b36 0x2b540728149027e 0x28bc49d804b021a)))) (q (q (q (w 0x11d40538b471432 0xfbc0ce80211572 0x1eaa010c0210fae 0x1cec39686df080a) (w 0x4340538a2e827f 0x8601081250336 0x1c0a0a4c5070e71 0x22e439d43ef8042)) (q (w 0x1f5e202812c8a97 0x22ac016856f07fd 0x7ca2b7c1bf06aa 0x4229480789b2) (w 0x1cbc466873888a7 0x152e2a58718902b 0x1ce241dc8ff0ddd 0x29742c64147828e))) (q (q (w 0x43b687048b1b 0x23c617088b69173 0x1ee42ce825304ad 0x45c2fd81bf0112) (w 0x19c10840898222 0x94e1b7887a8423 0x147a12bc4650f61 0xc322cec4c108ca)) (q (w 0xf1c49c45a58b4a 0x16162c28afa91ff 0x97a23cc9d308f1 0x190c4648285070e) (w 0x11e212fc46f0d42 0xe1e17189390542 0x24e223cc46f179d 0x20dc08646a18796)))))) (q (q (q (q (q (w 0x1a940b4895b09de 0xccc1e444ef88de 0x1a9641f82068667 0x1e2e49c878b1031) (w 0x1e742bc819b099d 0x165c25b827f0502 0x72c37081450b32 0x21d20a2c46f14d6)) (q (w 0x5ac0ea810b0b26 0x514094846f11b6 0x1c6a094c5970396 0x15e43ce41cb83aa) (w 0x4a42fe801309d2 0x1b840a281cb0b2e 0xc54172412988de 0x11bc094801312e6))) (q (q (w 0x51614e89d48027 0x165c34c836d0545 0x514498827f0397 0x1e642c9812908de) (w 0xa0c18a8930828b 0x4a42378799028a 0xa062cc8828828b 0x51426485930506)) (q (w 0x72c09444b78026 0xa02094c4b70b26 0x514264859304fe 0x42448b41cb8026) (w 0x66c49388db0256 0x11bc3ce82850b26 0x12dc00981cb0252 0x424257854c8503)))) (q (q (q (w 0x13a429e84a089d3 0x2694140879d091a 0x12dc0e582850252 0x4c2c981450306) (w 0x24406c401388de 0x51651188028253 0x12e4000866f0865 0x9c44548af48307)) (q (w 0x1cec16783d30dbe 0xc1425c81590196 0x240c281b48197 0x41c050826a8013) (w 0x9fc0c680090212 0x16642c98101002e 0x6d600b81010086 0x118a0e5c41908c5))) (q (q (w 0xb8c3454271925a 0x10ac1be88d88503 0x1b2407686ee86fb 0x10ae526870c81db) (w 0xa1c15086110e55 0x24e416289d0896f 0x13a603a896a858b 0x19d22a6c4f7004d)) (q (w 0x13b6237882309da 0x15e614286751501 0x258c345c36d0741 0x15e427680130b1e) (w 0x2e4a276c46f0a7e 0x14fe22a871f07f6 0x11bc1b688b30d31 0x1a2c1b685d48af3))))) (q (q (q (q (w 0x2562276c4ed0af2 0x162a285c50b0a82 0x149c28f45418002 0x23bc3194579836e) (w 0x162e00083b30756 0x13e22eac3230c3d 0x41c0d785090b22 0xaf615e897689f3)) (q (w 0x26aa319c5410619 0x92345c26502ce 0x63419c46eb8dd6 0x1c7e446864e8673) (w 0x8145ac811d0b51 0x476000806d0c9e 0x43ca81fd0739 0x1e6649e8890873b))) (q (q (w 0xa12411c4670ef1 0x268c1f588f106ca 0x20fe03984ec9053 0x257a02bc9c100ad) (w 0x464108488d869a 0x42e848b38002 0x232622e898e8ba3 0x6420c9c0010325)) (q (w 0x40ca41918002 0x36e00080da832b 0x37206cc00101b1 0x410140dd8002) (w 0x7fe00081fe8407 0x1152102c0010409 0x447644558002 0x12d600084b491b3)))) (q (q (q (w 0x15fa476c00111f1 0x42d7457f8002 0x23be0008b188b5f 0x17da359c0010d65) (w 0x433145f78002 0x1a9e00086a68cc7 0x1ad2478c001126d 0x435e46b58002)) (q (w 0x23e60008a4e8d7b 0x1e7a3cac0010f29 0x4593479f8002 0x1e9e00087a6922f) (w 0x1ada346c0010d19 0x43d546b78002 0x63e000818e8f57 0x1a5a223c001088d))) (q (q (w 0x446f46978002 0x239600088e491bf 0x1b9a3e3c0010f8d 0x448846e78002) (w 0x211e00088469223 0xb20d8c0010361 0x44c3402d8002 0x16fe00085be9263)) (q (w 0x189a318c0010c61 0x414446278002 0xf3e00083ce8513 0x1002219c0010865) (w 0x431044018002 0x17c600085f08c43 0x20223ddc0010f75 0x41ff48098002))))))))) (q (q (q (q (q (q (q (q (w 0x1fae00087ea87ff 0x20d2434c00110d1 0x406b48358002 0xf7e00083de81af) (w 0x37a07cc00101f1 0x442c40df8002 0x6e600081b890b3 0x7223cbc0010f2d)) (q (w 0x442b41c98002 0x61e000818690af 0x25a2b2c0010ac9 0x44b340978002) (w 0x233600088cc926f 0x602283c0010a0d 0x409f41818002 0x20560008814827f))) (q (q (w 0x18022c6c0010b19 0x440346018002 0x5fe000817e900f 0x16ea258c0010961) (w 0x40f945bb8002 0x17fe00085fe83e7 0x522447c001111d 0x408f41498002)) (q (w 0x1db6000876c823f 0x8422b7c0010add 0x409442118002 0x10ae000842a8253) (w 0x14fa16ac00105a9 0x4368453f8002 0x1b4605086888003 0x123e2e8848f0afd)))) (q (q (q (w 0xba069cad101a5 0x7dc04d402f81ee 0x8602d80208137 0x3de38c813d0dbd) (w 0x114a09ec82d0409 0xc644a2482d80da 0x1c023ccc799093a 0x1b6637b86d90c42)) (q (w 0x1d5a49ec36907d5 0x260418645418a82 0x237c4c0886a8eaf 0x12fc0ba8a9e90d7) (w 0x24ca0bac2cf0d02 0x20d42bf87d30a1e 0x140a287c21f00ce 0x242c0c7867f08f6))) (q (q (w 0x20d616784328d03 0x114a499c82b01b9 0x18dc3e9494580c6 0x576169815c92b7) (w 0x8ee11c800b0475 0x652169c8bb0e65 0xc43818491021e 0x22ee1f9802c8063)) (q (w 0x10024afc05d0409 0x24543e9496789b2 0x17e44814915851a 0x24e44b188d092ef) (w 0x8f6039823c91a3 0x14521ddc3bb0e05 0xbbc48b447b88f6 0x1f4c312831b0616))))) (q (q (q (q (w 0x258e148830e85df 0x1e963d28b930619 0x25fe39680930e31 0x220a4c3c3d90615) (w 0x1b7a441c15102ae 0x1b7a4c7c7ab080a 0x11bc4ae44298852 0x16862d0861292bb)) (q (w 0x83625a820d156d 0xe2a309c05d0405 0x26861f982ff06ba 0x1b224d6cb650209) (w 0x10644d440f381e6 0x1e3c1b580e91363 0x26dc0738850936f 0x32e0658732936f))) (q (q (w 0x24e24dcc54b1155 0x39c57449bf874e 0x3ca4e4c201138b 0x1cc46149c5938a) (w 0x218449f48c381ce 0x144027843f0e32 0x164c1e488cf036a 0x6c38180b90b32)) (q (w 0x1cea027c8c300e6 0x6d63968739131e 0x39c2c98ae90a96 0x1ce40bf873a919f) (w 0x233a0bfc7190dbe 0x74461804f0796 0xf244eb892c809f 0x27244db804f068a)))) (q (q (q (w 0xf2e074804f938a 0xd1449683c91089 0x1242a18188908b 0xe840258afb00b2) (w 0x24b41e4859306be 0xd144db80e70172 0x31c1d0435f8796 0x22ac1b0805904a2)) (q (w 0x25fc49683c91456 0x26dc07386ef0e32 0x21143828349068a 0x3b41e5835f009e) (w 0x166027878f009e 0x3b2063c04f0f1d 0x16406383458682 0xa6c4b44059809e))) (q (q (w 0x7c38140c7918a 0xd26040867c8537 0x24084810704d5 0x109c00b8043003e) (w 0x31c515400984fe 0x166400483c908c6 0x3b43c780e90b26 0x9ae02c804f01ce)) (q (w 0x14a42a988670e61 0x1cb422087ae86bf 0x118c3908bc507e6 0x1a6c1af83a700fa) (w 0x14a43e9890b0c82 0x7aa03ec59901ce 0x2e423183c506da 0x1ca44db847100fa)))))) (q (q (q (q (q (w 0x39c02c85930e76 0x13c39c826b0f1e 0x10c2e6897080fb 0xf141e48017087e) (w 0x9ac4db80b908c6 0x3a407380590b26 0x2e6027878f01da 0x22c1f984d70c61)) (q (w 0x1a6c1af83a708c6 0x1f405c84731216 0x1e3c2c9873b0e72 0x16402789b701ce) (w 0x165c3c7407d84d6 0x1f6027807d0117 0x39c231845901d1 0x2e603e8059009e))) (q (q (w 0x13d2135c0b50bc9 0x4c17583030316 0xa40c6826b096a 0x5c2cc80090086) (w 0x1cec39c83a70d5e 0x165c2c980b90792 0x1f43c780e901da 0x39c4db804f00b2)) (q (w 0x13e1f987aa8013 0xdb41b0892d08c6 0x65c01440598742 0x28ac06382bf1192) (w 0x1341cf824f08c6 0x2d8c124825100b2 0x164c39d80090142 0x1e3c07385970e72)))) (q (q (q (w 0x1cca03ec0e901da 0x149c2a383cf10c2 0x1174152892d0716 0x104026807d0682) (w 0x2d8c124825100b2 0x240508b6f0e6a 0x39c2cb87390b32 0x3a407685930e76)) (q (w 0x1fd401440598f1e 0x1e9c28387311432 0x1041288afb0a52 0x100c0218047008a) (w 0x1abc1e488b1002e 0x2dbc39a8059074e 0x164c39c873b0142 0x3a407685970b32))) (q (q (w 0xa63c7800901ce 0x2401480e71099 0xa607d8ae88013 0x1ca427087571221) (w 0x1f4c31280090e5e 0x11340bb85768087 0x182c2808503020a 0x116299899b0a6a)) (q (w 0x114195856d1261 0x1a6c10e82190aa6 0x242c03f88410cfe 0x6c2022c3af0cba) (w 0xb6a02cc6b51026 0xe8203ec5a30c32 0x81205cc36b00e6 0x58c38140c7837e))))) (q (q (q (q (w 0x58e369870281f7 0x1c1c38586bd0e1d 0x9ae41d872e832f 0xa963e98337091d) (w 0x5160a282651005 0x24bc2d5899904cd 0xafe277870284cf 0xaac32585d703cd)) (q (w 0x115443e86370c2e 0xfcc22a42db8fa6 0xc7c315835a8607 0x209431186b9080e) (w 0x17dc331845510fa 0x1cec1fc86b2866f 0x1cfa1adc7350e52 0x19c41282d511ce))) (q (q (w 0x189a0cbc1970bee 0x2bdc381435f80ce 0xe2e412863486c3 0x124c2ac85f314f5) (w 0x31e03680c6878b 0x4ba1e4c3211635 0xf0c229412f8356 0xcac43e41ab8df2)) (q (w 0x1b2433482448787 0x43c3e986250e6a 0x20cc3818b5d0326 0x22ec23142459206) (w 0x185c25883a701a2 0xd543e9863701ce 0x36e2e780da8797 0x17c2201c27f0545)))) (q (q (q (w 0x1dfc3ba877b0642 0x1b62213c74b0ec2 0x1e5c394444197d6 0x11663268206889b) (w 0x117650382070e95 0x1caa277c97f10ad 0x13d602e806d09da 0xba2281c9bf0e55)) (q (w 0x12a437042e985f2 0x75438d8285053a 0x223a17cc46f134a 0xf12283c491021e) (w 0x29bc4e883a7021e 0x24e439543c59272 0x14d61d383af0a67 0xcce49c82a10665))) (q (q (w 0x16922a1c98b0e59 0x24395832107ea 0x1f4c31b827287eb 0x1cb4004872b06aa) (w 0x17f22a3c73909de 0x176a2acc14f09ae 0x4c3c7456d8b5a 0x168e2778547019e)) (q (w 0x20cc0fb80110169 0x1f52008c9030b6e 0x4438285f180da 0x25fc38c85a30e66) (w 0x13bc004872b0e5a 0x102c22840118a8e 0xee4443431b8636 0x168e5b286288773))))))) (q (q (q (q (q (q (w 0x11bc276804b03e1 0x268c2a588ea89db 0x5ea2f9c8b507e6 0x245c39d83b70a52) (w 0x10ec1f9842308aa 0x20432386a907da 0x12e442b80f70d76 0x17f639487390e32)) (q (w 0x42305c03b04d5 0x17f627e872f0bfa 0xa6429583510f3d 0x196430a860f08d2) (w 0x10ec1878005144e 0x1aec3e986470c4a 0x1ca442b844905de 0x33c2fe82c70c16))) (q (q (w 0x1ce438c84b908ee 0x101c4a043518e5e 0xbbc22a8337011e 0x114a295c72910ae) (w 0xebc29545fd8cda 0x164412f873b0e56 0x1c6400883d306a2 0x244212fc72f0e72)) (q (w 0x1cbc39c83518782 0x97e394825f0e6a 0x1cac39d83af0be5 0xb8c1c3897b0b22) (w 0xebc18188b48be7 0x1cbc39c88d10e56 0xd8a12fc01104be 0x277a2dec46f0b7a)))) (q (q (q (w 0x22d4305c821102e 0x18c14c461785c6 0xaac0028a270c2a 0xfb4163830b061e) (w 0x1f4c04084190c4a 0x11dc224885701ee 0x1ca438c825f0022 0x1fcc2a589e281ef)) (q (w 0xf4c1f98419082e 0x26a436f42998896 0x1cec2cf8b7d069a 0x1a3c2db82990b26) (w 0x1aec2fb89030d52 0x6fc39c801104be 0x3dc01d87190e0a 0x2d4031844881ef))) (q (q (w 0x1ca400884ed0e56 0x13d43fd429981ee 0x33c07b82990e0a 0x3de008825f0c2e) (w 0x12c41cc83ab1281 0x20404783eb069a 0x1f4c31b85b501ba 0x20418e879084bf)) (q (w 0x18942da80dd04be 0xcf418b425f8fa6 0x1e3c07b4299853a 0x268c45a42ab819e) (w 0x1c64031825e863b 0x10642cc87350e52 0x33c00882ab01d2 0x3dc004872b0e72))))) (q (q (q (q (w 0x97e04085f081ef 0x44155861701ed 0x81c22e877e81ef 0x4d400181208557) (w 0xbd44d986b88007 0x1f8c001888e867b 0xec42b8449011e 0x20cc394847703ee)) (q (w 0x180439d40039206 0x25b44d1841b0dbe 0x1c641f982070e56 0x183c1db88868757) (w 0x47a20bc31b0876 0x2dc42aa8a7b0272 0x1ff40f484170bba 0x262408fc1bf0a52))) (q (q (w 0x17dc2fa80030e0a 0x242c323869b0d52 0x1c6439c87330e52 0x104209cc47701ee) (w 0xedc19e81e98bd2 0x4e439a8911140e 0x10ec0018705023e 0x11d400883d308ee)) (q (w 0x1cbc39987390e32 0x1a6c33f86470e52 0x18942da890b0d52 0x3dc2fb85f50fa6) (w 0x27c2001c0cf0f1e 0x107c04082c7168a 0x247c1a6815914a2 0xa1c14e8397069a)))) (q (q (q (w 0x229c22a83ab0a0e 0xebc41986470c6e 0x240c48587d30cba 0x11d401d84e90e56) (w 0xf1208fc7330e32 0x4e638287390bca 0x1cec29485e50e3d 0x4e439583af0b22)) (q (w 0x11d408f8705037e 0x1ce438c80110006 0x33c3c7872f01ee 0x2eec04780d8823f) (w 0xa1c1cd839700d6 0x205419583270a0e 0x18dc39c872f075e 0x33c3c7803b0fa6))) (q (q (w 0x240c2e7883308ea 0x31a01dc7330e6a 0xec38284b714a6 0x1cac48183af0bf2) (w 0x1ce4397811f0f8a 0x3dc23a80030e32 0xda403a87f48007 0xfcc040893c8077)) (q (w 0x1fd402e84550d6a 0x1d649c8369074e 0x1ac18f84090b71 0x233422a82ef0106) (w 0x1212041c8570892 0x1e1402e83a70f46 0x268c20e8421113a 0x47e1b487f707e6)))))) (q (q (q (q (q (w 0x1ff426e85270b39 0x2043dd413982aa 0x1b419ec3af0d6a 0x152c0e386de872f) (w 0x440018591023e 0x1ccc38c81590e5e 0x128a08fc0b501ee 0x2e0c208866506f2)) (q (w 0x14ac22a806b0d36 0x242c1778857063e 0x20541d7808308a6 0x11dc27e811f0e56) (w 0x1c64001801107a6 0x2d4394872f0e72 0x37c1b4872a8107 0xc04184e1102a))) (q (q (w 0x20e394872f0022 0xe6c047828f0241 0x7740e140df81ba 0x34435689f102ee) (w 0x6440ca813501be 0x240c2da86371066 0x2439583af0fa6 0xc23b87290106)) (q (w 0x5640fb872f0e72 0x3dc3998719016a 0x28c58682068107 0xb1c45b83f107e6) (w 0x11943e984331002 0xec395836f131a 0xc05a81590106 0x1ce438c80cf0022)))) (q (q (q (w 0xee39780f70e66 0x20e22980690b55 0x281c1db898303d1 0x1cec2c887351222) (w 0x11940ae8083082e 0x1ccc38c83d308fa 0x229c3e985b50e0a 0x191c394843b0cba)) (q (w 0x20b439540df9216 0x2f0438280df023f 0x3dc00180cf0076 0x37e39c872f0022) (w 0xc03a83970e55 0xec382872f0e72 0x10ca090c01101be 0xb1c535815908ca))) (q (q (w 0xd0c00f83170e06 0x2043ea41358e66 0xd3403680110602 0xebc3e98637151a) (w 0x1ce439780090e56 0x33c01d81210e0a 0x1ff44d6857082bb 0x136402282af0aa2)) (q (w 0x4d439a815d0e76 0xd34247821d0432 0x19fc3548637151a 0x242c3e984b70c22) (w 0x3dc39987190006 0xebc0678a8f01be 0x1cac03687390e5e 0xec38281210012))))) (q (q (q (q (w 0xa01dc5990007 0x230425040458b26 0x1c64399888f021e 0x2dcc48187031066) (w 0xc07b84750b32 0x56412b898c81bf 0x1ccc05a87350e76 0x3dc01d80450e32)) (q (w 0x13ca01dc01101be 0x1c1438c81bf00c2 0x18422940458076 0xee01d870501bf) (w 0x11407484190fed 0x33c00880030076 0x461a6816e8007 0x2434087821510d5))) (q (q (w 0x5e201dc8bd1742 0x11633f83b7077a 0x281c21d83b702f1 0x5ea090c3211222) (w 0x16ec47683b7077a 0x4d648586a907f2 0x14020aec90116d5 0x25fa0b7c2f309b6)) (q (w 0x16a20bbc08107da 0x5cc35a810500be 0x12fc0f9800f046a 0x7842fb865f026e) (w 0x4de448854280bf 0x21f428082f516fd 0x4dc18c8815122e 0x159c2408287000e)))) (q (q (q (w 0x1cc439c8735092a 0x17dc32f890b0cfe 0x2f3a003c7290e5e 0x1aaa09bc97f003e) (w 0x53c396897f0a22 0x133426782c705c6 0x5ee3e986410e32 0xcbc364813701b1)) (q (w 0x1c0bd84d70a02 0x11cc39781210e52 0x1ce439a84950e32 0x242c33f86470e62) (w 0xc4c487d30b6a 0x1e39d85930972 0x108c5c6801102ed 0x2044bf80850dbe))) (q (q (w 0x229c2fb868f0e32 0x4de06c80118cba 0x16d439d866f0e66 0x1e00180070fa6) (w 0xd34119804f07d5 0x1a3c294879f0a2a 0xfaa027c0810bee 0x15cc1f982331296)) (q (w 0x5de04085290c62 0x105c04180e30e09 0x5dc26b817b0e52 0x1c64239808f009e) (w 0x1aa432380070e72 0xc2fb868f1216 0x14a409a872d01b2 0x1f4c2da8739000e)))))))) (q (q (q (q (q (q (q (w 0x13e55684fd0972 0x1c644bf822102ed 0x17dc347890b0d52 0x38c03d86b481c7) (w 0x13c39a87a71426 0x1ce400385290e62 0x13e001890b0d36 0x14a40278aa308b5)) (q (w 0xc38c8739000e 0x284c26c805e81c7 0x1ccc07187350292 0x1a6c453804f0cde) (w 0x1cc438c890b0cba 0x1c294856b0006 0x261c50340078e72 0xfcc45a404f8642))) (q (q (w 0xe9c02c405f840e 0x1f2071c3f911da 0x111418782ed001a 0x1c15d407d80d6) (w 0x11448b417789de 0x1caa022c90b1222 0x70e23e817b928a 0x70a0e3c34d04e5)) (q (w 0x1c277817708e2 0x1ac2c540078006 0x18dc35e828d03da 0x19c400341778fa6) (w 0x1dd40f687608387 0x2448a872a83bb 0x12c41d9899683c3 0xff40f083d510fe)))) (q (q (q (w 0x1cac14687d30c6e 0x191429c41e98012 0x6c41f0834f0592 0x1f4c320890b0d36) (w 0x7b630486950cae 0x78432283d510fd 0x189432b81ed0d72 0x1cac14687d30c6e)) (q (w 0xb3c0f041ed8012 0x7ce1ca80dc83c3 0x5e613d82f102f1 0xa1c48d801f14d9) (w 0xe4406e401f862e 0x1ac1338444843b 0x18940f0862705a2 0x1cac2fb865f0fa6))) (q (q (w 0x7b423642218012 0x87411041e183c2 0x6c42da80090e56 0x7b63e9864107c2) (w 0x72c1f383a7054d 0x111448a8319058e 0x1894004872b01ce 0x72e20c87d30c6e)) (q (w 0x12540f081e903d9 0x166432f87350ace 0x1cb44bf81770bee 0x70c39887390e56) (w 0x1c00486910e52 0x72c39841e18006 0x3a4001872903c2 0x72e0e180cf000e))))) (q (q (q (q (w 0x1cac0f0c35504e5 0x1f4c31b872d0e72 0x7b6492800683d3 0x118c23287cf03d5) (w 0xd340f983f30ace 0x7c16383e307c2 0x39c0f685930682 0x19042da81cb0e56)) (q (w 0x242fb865f0fa6 0x1ce42a385990e6a 0x1cb40e1873112fe 0xcc200fc003000e) (w 0xf84154834f059a 0x112c1f98a2b0362 0x1e720d8c7d30c82 0x118c1d387a70a4e))) (q (q (w 0xd0439d867b0362 0x1ccc076802b0b26 0x1cd424a801f08e2 0x242c33f85470b32) (w 0x1cac073872d12fe 0x1c07487390012 0x70c0018731019e 0x1ec200fc1cb060a)) (q (w 0x19bc39981410462 0x11cc4ed81490a52 0x1fdc39d87350e72 0x7c20c85990b26) (w 0x3a438c81c30396 0x1e00180cf000e 0x24dc229401f8b2a 0x114a015c7d30c4a)))) (q (q (q (w 0x10945c941b19626 0xd7453941c3885a 0x1fa0e5c3a10746 0xa5a0f6c10f13d6) (w 0xd3445641f3869a 0x8861da874a843b 0x36a119c60708d1 0x10b404986510c7a)) (q (w 0x220c1a4409390d2 0x4441a681e3115a 0x31c28c8515022e 0x17dc2bf85f50d1e) (w 0x2a3a0f1c06d037e 0x95e17189a30532 0x64c17d8947101d 0x16a432c86e884cf))) (q (q (w 0x8ec11c8a2702a2 0x1a3c0df88ab1606 0x45c48185b70bee 0xa5e1a68bb884f7) (w 0x146428a837306ad 0x245c19389ee854f 0x130c16383ed07e6 0x1974453890b0d52)) (q (w 0x4741e742c989b2 0xb2411b823502aa 0xcf404785f70bea 0x20403687bb075a) (w 0x1d6c0718776823b 0xb2603086b482ab 0x245a168c3b704f9 0xf0a0bcc32702f2)))))) (q (q (q (q (q (w 0x9543dc42ed877a 0xfcc3cc4255837a 0x168414a42ef869a 0x118214ac06d00d2) (w 0x20c400581710b52 0x5e2178c06904ea 0x1f7a0bcc90b0cfe 0xc0a17ac0d9001a)) (q (w 0x7f444742fb874e 0x115410385028603 0x2542181c7d31002 0x56413a431f84ea) (w 0x4d629481348663 0x15bc3a380950c09 0xcf61f98990812b 0x1b0c37e89070e01))) (q (q (w 0xebc48843438dea 0x2fac3ed89168693 0x70c4888780869f 0xaac43b87d1075e) (w 0x19645b8820c8387 0x9641a6872b08d2 0x7242cf80010a2a 0x17e40df84770a52)) (q (w 0x62fb868f1206 0x240c4198089111d 0xedc0bc85a68113 0x22ca0bcc2ed0d2e) (w 0x83631c81c98bf2 0xaae3a58877040d 0x10ca1abc4b30509 0xc1c146865708d6)))) (q (q (q (w 0xebc103833716ca 0x1f4c400843b119a 0xcde4768336860f 0xd761d389390f25) (w 0xda626c840f143d 0xe4630f847d0e55 0x10bc1f988b505fd 0x1d8a1cac7d31002)) (q (w 0xd743a843978f52 0x29ec23d855486bb 0x143a1d5c1bf0a52 0x125434643b3876a) (w 0x48e0918702877b 0x1c0a095c18d0255 0x5a4381416582ca 0x9e0c6802682d3))) (q (q (w 0x1c0a011c18d0045 0x6bc381419d833a 0x5ae0c6816a835f 0x1c0a0b6c18d02d9) (w 0x66c381401b8036 0x49609287028337 0x1e320d6c1ad0e05 0x134438143c3831a)) (q (w 0xf3e0c687b4878b 0x1c0a1eac18d0d61 0x212c38143e190c6 0xff60c689d887c7) (w 0x29d2204c18d14d5 0x2924381441f831a 0x109656a87028843 0x1c0a217cac50e05))))) (q (q (q (q (w 0x2bc438144339486 0x11765a387028897 0x23d2230cb6d0e05 0x25e43814469831a) (w 0x11ee0c68be488db 0x2f3a20ac18d0829 0x6343df44b7831a 0x134641c8702897f)) (q (w 0x1c0a26dc8030e05 0x63435f44dd9622 0x9060c6824089db 0x1c0a00ac18d0029) (w 0x28dc38144f39286 0x34e06987028a07 0x1c0a283c7690e05 0x139c381450f95a2))) (q (q (w 0x14460c6869c89cf 0x1c0a295c6930e05 0x20143814539906e 0x15465b387028a8f) (w 0x1c0a2aac18d124d 0x9bc38145719276 0x25e0c6809684df 0x1c0a2b9c9950e05)) (q (w 0x4bc3814385870a 0x26e04d8702825f 0x1c0a02dc05b0e05 0x51438140218042) (w 0x15360c6854c828b 0x1c0a27cc4f90e05 0x634122458b8dd6 0x16760c6895c848b)))) (q (q (q (w 0x1caa0c6c18d08f1 0x111622284798012 0x168625b888d0f65 0x96409c81b70f71) (w 0x16e61f986b28273 0x1fa22eec3b10ed9 0x178c07245e98272 0xfcc20786df013e)) (q (w 0x102420182e48bc7 0xec429942e587fa 0xa1c0f64403874e 0x14ce02f872a83db) (w 0x1b222f8c0070ddd 0x14041978607803a 0x140624a84cf09ae 0x14040a78275115d))) (q (q (w 0x1cbc39a86bb0cfe 0x11cc2f887190e62 0x2efc23c45018e72 0x1ca43e980450c4a) (w 0x1cc4397873509c2 0x1ce4280856b0972 0x197c5c840458b22 0x12e424a85f702f2)) (q (w 0x1a3423c41798ad6 0x1254457811902f2 0x1cc439c872f0e6a 0x1ca2022c5f1008a) (w 0x1cc439787350aea 0x18942224179808a 0x1cbc27087290fa6 0x1ce402281790e62))))))) (q (q (q (q (q (w 0xf0442340458b22 0xe5404f828082f3 0x1cbc1d583c1108e 0x240c2fc890b0d36) (w 0x1c6439d85f70d1e 0x211a140c1f70bca 0xa0439583af00be 0x1cc42f8890b0c8e)) (q (w 0xeaa140c0450e5e 0x242c34d87310bca 0x17dc34789030bf2 0x7dc38c80450e76) (w 0x1116039843e872b 0x1cac34883af066d 0x17c41ca8445066f 0x1ca4022873b0e5e))) (q (q (w 0xd7c39440458502 0xa063988479115e 0x240a11bc23704e9 0xd7e23c81c98392) (w 0x17c439881c90501 0x1cbc0228479075e 0xa062c980458e72 0x29ec1cac57903fd)) (q (w 0x17e4485869b1426 0x46424084651206 0x11162fb865f092a 0xe9c1da88930e55) (w 0x1a6c46f83ab0903 0x1a3c48185f91216 0x179439d87190bee 0x1cd40fb85f10e62)))) (q (q (q (w 0x1a4440f42818502 0x1142cc82808757 0xa062c780458e72 0x1cbc39a8bbf0e51) (w 0x14063e986250e62 0x29622bac0e1156d 0xd3424183ff0926 0x1741d183a1050e)) (q (w 0x197c48185f9040a 0x37c37743a38bee 0x1caa1ffc8af01bf 0xe9c3968bbf0172) (w 0x1ca427089110b76 0x1cc439787350e76 0xa041ff87d30c4a 0x1ec102448381be))) (q (q (w 0x1cc4423811914f6 0x11cc14084b7037e 0x15e648185f90e32 0x2efc10a83a30e55) (w 0x4644888a7b074e 0x6fc39887350e52 0x1f4c31289030bf2 0x120c39787190af2)) (q (w 0x2f842b743a3808a 0x120e39d84790e5a 0x12c44a9834d07cd 0x1bbc3c4806d058e) (w 0x1f4c312872f0e6a 0x120c4ed8729051a 0xa04077871908f2 0x209a1f3c3a308e6))))) (q (q (q (q (w 0x22bc34887d30c6e 0x241f384838e5e 0x3922bcc3a308f2 0x12dc396856f0102) (w 0x464102805d08e6 0x17e438c81bf0e62 0xa0439d85011206 0x15e41d1847901ce)) (q (w 0xe8e022859707ce 0xfb21f3c34f0ded 0xbbe17188ad05de 0x181a280c3a30575) (w 0x1cd439d872d120e 0x15e648586470adf 0x1cec27085bb0e59 0x1cbc28085790c0f))) (q (q (w 0x1142cb80df0502 0x1b9230ac78f0c23 0x120c30a46198036 0x120e30884790012) (w 0x8de0db82370f81 0x197411b80670409 0x240c2fc811907f2 0x19e0338478846f)) (q (w 0x17e4102823104e9 0x8dc03381191206 0x1cc4397873b0e5a 0xe8c140871908f2) (w 0x165c28084830c22 0x25fc0714067808a 0x24416c42318e5a 0x3841d88436846f)))) (q (w 0xb6600e86e48503 0x116022859500cd 0x1bba033c82d0ddd 0xebc16d43a3915e) (w 0xb6e39c872f0e5a 0x43788ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,571966081546338682240187719735),(1,136354945515551),(3,16644522015),(4,1761313),(8,76471420797393502849982491),(9,1058472921126355058),(10,8633846428353745231919),(13,10671497262),(15,16174759967),(16,8523238029752802369582),(17,10604380207),(19,13825605679),(20,118208171581585),(21,4169401057656271274015),(22,517964540790104090),(23,129661463554705191426285585),(24,11142873876292594753578),(25,129208119910446),(26,102816619053134),(29,7261672155512732973785459335241831),(30,111834272426527470155358258),(33,8855446079908441407601),(34,129208052826167),(39,871610737132246594920365948955),(42,968376734893424754),(43,66497672402373436857565324),(44,65289926773522866186215450),(45,118210050646062),(47,871580820129416288927610495008),(50,842273745968218226),(51,86867257516064),(58,571994494771501847447356047391),(60,12765664862997775466522),(62,55497419014481076904617840642003001367),(63,66527433523256),(65,1842002486312034314),(68,4243233054552609906717),(69,16711401505),(70,9150566931048664883227),(73,539796866832282976534753706015),(74,61479330391011064914006987279859900422),(75,1360166259886776358),(76,3320675157441081589766),(77,76170849999845026569764896),(88,3947868971642803986461),(89,15201198103802206158880),(90,15503646766),(92,120411020517535),(93,1117024664420090039),(94,1053962723758031002),(97,123704722202671),(99,93695994163116321102151711),(101,8633778838071021101103),(102,725166959570427995),(105,8670987630975223283758),(106,1288047087694594070),(107,27808651527870649867649046),(108,157232310509594),(109,238046415151126),(110,157232243359766),(111,10603651104),(112,12214525975),(113,64984374927203939310100506),(116,10604478497),(117,4612122900030191558685),(118,10604380193),(119,1035951070201561121),(120,37782879903088132489469969),(121,10470162465),(122,1117024664419754081),(123,1117021915707818015),(124,53332220174353),(125,102815948431406),(130,222104838832168),(137,3800263492206267260938),(138,13208413748962376736809),(142,20005697612729178688720555964682400182932252909595),(143,117651435421727),(144,61151627521332319459823603763085172768),(145,100616656707630),(146,127004935774254),(148,1288079523354763275),(149,100066833784879),(150,12765664863547799822362),(151,8892366574258851520558),(152,8855085730906832756774),(153,139100771557490),(154,309521584070644009649404862496),(155,708178173892034910745149046815),(156,940943842255763620476385353773),(158,1292563332980850710),(159,9298140883638408863804),(160,1053968764427460658),(162,6899838974626769027118),(163,136345280888854),(164,9298276037814301646908),(165,11142914363603156426799),(170,5111736738432681950130636503375898),(174,1010270297844469834767580012637),(177,1121523314097201198),(178,129204227498030),(180,129205167022126),(181,102266125508655),(182,128654404575279),(183,111234531356220838533414989),(186,7342497225312352008643822783381510),(187,36574249258400280969076767),(188,1135026960985759776),(189,14361559071),(190,7708211984171665776226566818062434),(191,9298276008122253205596),(192,4612231017211802509372),(193,1035891143395065898),(195,481935193277063238),(196,623988277582909994478114914452),(198,71032915284523648157630511),(199,26391433527334),(200,166029477404714),(201,166029477404710),(202,166029410254886),(203,69521278336098901424799831),(204,896306371617738378730550288463),(205,11476983854),(206,96768433111086),(212,562982392370012186),(213,8486322015906839584800),(214,97318121644078),(215,132503030800430),(216,224852275617802),(218,9298276025714439249980),(220,37783101309035419481268255),(225,58491143595847221928563082456961048608),(226,4206118886174890491944),(227,1540347079158325279),(228,544992185599582255),(229,8523382169133892862102),(231,102816485367922),(233,1080994218401956027),(234,12282388594),(235,12550824050),(236,138546586230899),(238,6937198172229634782358807857717270),(240,12618117945200271351839),(241,39050514736427039979787215294714732575),(243,1747449987975569480),(244,1117012568717549599),(245,9298276030116244635762),(246,8522940745992001486887),(247,842274846687944858),(248,1017933926738837618),(249,846849522110484114960512827464),(253,123155772473377),(255,1396146674501828646),(256,15033663521),(257,1396146674501730326),(258,1396146124410372118),(259,12987052816778924843040),(260,8375664083211111284851),(262,12655011426750351990831),(264,1396182410777255974),(270,1058466322848104531),(272,1117005963258945614),(273,136354878718135),(276,16644513974),(277,120410080493651),(280,65894390106687241806151711),(281,3911169165219880075336),(283,2150160748464657939917601346150427),(284,1414163272303001642),(285,1414163272303001611),(286,127008291610783),(287,1414162721943142426),(288,1053945127477592111),(290,131951059656751),(297,1053962723153625202),(298,4612203991212367454255),(299,4766938252864292741016549305065505),(301,70730646877534465519370282),(302,118210050842783),(303,85217990074399),(307,7464753769372479635652969415172113),(309,15033876638),(311,1085496714423746606),(312,8302025743848803926161),(313,1540297598853333023),(314,56628540203050),(315,15090724712026558685213),(316,1734183115005916078102),(317,2332729662324020583085567151235103),(318,7261360160768925175141195976376392),(320,55010367980502328143437856),(324,37783175096029308653264927),(325,563012631691485213),(329,103372308143959300899389462),(330,23576710133417695275835402),(331,986399379404070995),(332,1040445326933696657),(333,13892722734),(338,36574212297355938035589142),(339,111838108831314865575084082),(341,7140032177226632345205983198953504),(343,1657386792527667271),(344,1032495794575179479080858001434),(348,8892393607402762928297),(349,15772377202),(350,1040449724912812182),(351,8855495628299160141870),(352,11142342353119804121105),(353,127007620407462),(354,1040455773166624969),(356,30238717501466),(360,487304456113845770582258270127587676749896),(361,128655343083563),(362,517963990832963606),(364,123159195148321),(365,614085967374745421759193399328),(366,120960977592525),(370,4766938253468644947840875621695535),(372,8634071641874446803142),(374,544997683828957216),(375,4766908537162942745316768503562271),(376,262474420308425731350280232983),(377,1630361895557537869),(378,827030388608137522873677111307),(380,8892389116447921987698),(381,121510598287392),(382,8670956116774760267930),(383,1135030266030686301),(384,91277847249878894541922327),(385,8523328073703642333216),(387,20771641887984023668058399041883815968),(388,1504246261309063238),(389,183623811194954),(390,183623811194950),(391,183623744045126),(397,12987070831176561827872),(398,1058466322848481437),(399,69521499170054398707884074),(408,481941788937347119),(409,1058472921126330575),(410,132505379938511),(411,4665484109440990281435588091043872),(412,1035928531555762223),(414,120407194484829),(415,1013424829015400495),(417,7140032174808780489829781929721886),(418,1013424829016293409),(419,132505379938449),(420,4464621025927757422624),(423,5111761499046967536030421218492446),(424,544997683829006368),(427,1085495617529675945),(428,4206245004558790656072),(429,9298239990316390899800),(430,1117015866782564441),(431,544992183452033057),(432,1058470170803527726),(433,1017933926604423282),(435,14295916658),(436,114852565058373787259985949),(438,14430134386),(439,14698569842),(440,2066283055127843823638),(446,76170591772482038731997334),(447,1139531114798792861),(449,1135043461982658749),(450,571994192503022838055887429655),(451,8892389116448727556303),(452,1085496717980688557),(453,15533140412437671641110),(456,106393811040759681158610976),(458,93700089475438910080737318),(459,846827157241174755388594774071),(460,1540279456911474710),(461,1540279456911376406),(462,6936868843000473018281953585455155),(465,13891911710),(469,103371644043208278906953783),(473,66528171712567),(476,123323420671523352381849632),(477,72846340961464289342849070),(478,4464621029226292109350),(479,106390084357094681826557981),(481,111226488611836796655501359),(482,8670987641972487200814),(483,136903762043084),(484,100949475365906288218857503),(485,557135886064202096774431907871),(486,1121523315976511686),(487,128657021952047),(488,70730425570698807533109279),(490,126457998663727),(491,118757322833991),(493,111829881506892948152139803),(494,1558296054712647754),(495,3394610782210772688922),(496,1085494517078237230),(497,1062978718233223214),(498,1053968771273375823),(499,623994323614131779300587995166),(503,69823362131476081516896302),(506,100949475338882491699814433),(507,102815746965618),(510,1058470170803519535),(511,113803144839200),(512,486447589735653418),(513,127007485337689),(516,1040455772025569327),(518,1837521980522823709),(520,37480131907821365445066780),(521,120410952949874),(522,1035928530347876399),(523,123323420671536547729367072),(525,139103053766856),(527,8523413693780991590447),(528,1040428282355720238),(530,132503232192558),(531,5030631863655118179298559530901591),(532,47152719195987748139262007),(533,76170591596771825752129568),(534,1585320401054597152),(535,101716235460654),(536,12987588814957059964960),(537,8670987648019868377134),(539,614088083216754554153208496160),(540,1540284404713799735),(541,12987052816778052313120),(542,309514329630138465305336471574),(543,1035946125620854898),(544,5111761499046524597998770563842078),(545,12987016787981905428497),(546,36574175471406391864254511),(547,15090724729618744729629),(548,355810211233259542),(549,1085496717980573742),(550,7600621570451344990256),(551,12987016787981905887309),(552,1585320401323032608),(553,2147737622),(554,53332488683552),(555,108203325485551235583762470),(556,309521583812322030925807845408),(557,8634112154473709068347),(558,842274846687969326),(560,1085494518957285422),(564,8707921672960638025775),(566,9187537021624724111406),(567,129208120270962),(569,15436898419),(570,15705333875),(572,704545),(573,1035946124346056751),(574,124259512541298),(575,111230030490288337657126959),(576,87419295514713),(578,1288055334098952214),(581,1080990919330308294),(583,63473070155292609173970966),(589,36573880323514957748928556),(590,1288077325875019807),(592,9150666051479267508390),(593,931039717331005828323848421448),(594,297137346941367964621597106216),(600,47834259308566),(602,563016481593032760),(603,8670987648569691291695),(605,355814610286411807),(606,108207494967663784778072111),(607,1035930730914562095),(610,846816880043695580120248672326),(611,136354609979506),(616,1058448729051447342),(621,6936818037214422122542),(622,1121523315976249390),(624,131955220553809),(625,33853797224871843798065196),(626,891425031574052344718489616454),(627,9335137998015013806126),(628,1040451924875927735),(630,1053945129088532527),(631,119859249938463),(632,1058458625931321514),(633,8597218666330316947502),(634,8671010108833265868823),(635,100615985537169),(636,72846414752957380297039918),(641,1058449279075696686),(643,1062978719843835950),(645,9150643533480057020530),(646,120410080772283),(647,1139539913509019694),(648,1053962723153895471),(653,136355885244595),(654,136354610241650),(655,134155586650226),(656,14361550871),(657,1843312),(658,886401642377635721902182293551),(661,1085494515199189038),(664,13651153627726985224245),(665,871580820129447861405612777504),(666,1040445321497026649),(668,1040455770146414638),(669,136905641074802),(670,1121520563573293170),(671,72543592885088743304986653),(672,76171182126842491329691772),(673,119850727112735),(675,1058448727104962606),(676,623984046342550349375679127630),(677,138550948626493),(678,927842139223859247),(680,9298240006267967332398),(682,8670987641972487307311),(684,1058472913676378155),(686,91277847448039477437923375),(687,12987016787981637378080),(689,9298176929482153582706),(690,4612231017210795745367),(691,13208949747138566045766),(694,29319735037954830299922472),(695,871585958838962489076466065440),(696,76170997447703980284264494),(697,8523413693228484124718),(698,93698466152938381179813943),(700,76171182054775547482611744),(701,9298240006267967348906),(703,30790016974870),(706,9150580471538992431218),(709,581897712522198550910600110126),(710,3221610538),(718,71032952232041246001872943),(719,13651153631026661179442),(720,7505073451668582870645960121663535),(721,62476251402708054973642869016728633416),(722,12322834916638464802895),(723,213310893555784),(724,27179171846),(725,27447607302),(726,224853617901608),(727,66526292402226),(728,1135037413930401981),(729,3481969),(730,3514655),(731,3547451),(732,995357646566129743),(733,563003285842821152),(734,1058472920723660914),(735,91282754872004460325232678),(736,109416273159295822887477290),(737,940910601039015841510602686524),(738,3383583),(741,37783396492986989851140125),(742,1135043461982617789),(743,3547423),(744,66528238829624),(745,220455571390504),(746,12986944724889436946449),(747,3187015),(748,120411020517559),(749,1837521980254511180),(750,76171477202630145139728439),(751,3186987),(752,74962256289213462840000544),(753,8080394567644726698077),(754,16644489273),(755,1116992773749678110),(756,517290349550174368700421426915617247027247),(757,931005871429888218022766116918),(758,3186995),(759,1035945570160394329),(760,16644522142),(761,40047760311271943290036185820325224480),(762,3449143),(763,420),(764,3547447),(765,4243233054552609906714),(766,100061396860959),(767,7748434218219788238904),(768,4612231017210728374301),(769,10551929453568162258970),(770,222108463186019),(771,9298239996920775581728),(772,3285347),(773,8523409193480704614602),(774,4169401060405654708298),(775,224306009833544),(777,1396198901371297830),(779,1058472921126363343),(780,123155972997153),(782,103366643867802),(783,1585320400987488288),(784,563003285104230429),(785,3481935),(786,3514703),(791,3383639),(793,5369356358),(794,12618554848791562485782),(795,3514711),(797,71032767710572707816292511),(799,65289927034732198289334346),(800,3514715),(801,1085496717980950733),(807,11437373169657520209951),(809,8523368653384993456151),(810,7018560508610361091499881717309471),(813,1053962723153895575),(814,416),(815,3449191),(816,3481959),(817,424),(819,8670960626971792859293),(823,128658296430691),(824,15032655903),(825,3481963),(826,1058472920589369458),(827,103366643671154),(828,129207784661197),(830,517946396431958042),(832,34156139364758386114945066),(833,8855491084563197567006),(834,109411771653779054783848495),(835,120409074098346),(836,842273747041992818),(837,129205167038621),(839,3449203),(840,126458200178759),(843,307045703955184262902547415072),(844,76171477279255118197964914),(847,102816753819802),(848,1121523315909517519),(850,12655011423452152913952),(851,481935743771099215),(857,508960090381549647),(858,17594266632214),(859,68727262249052),(861,3383355),(862,4243215057748501389391),(864,86871888756769),(867,1139531115805499549),(869,1080987069696835665),(871,623989487689330235919275655198),(872,842273747042017394),(874,871585959134110393705056444448),(875,74962256293718162583183510),(878,8043618171438351753274),(881,15167873138),(882,15033565217),(883,8855364982672240377944),(886,103366957998188231465033759),(889,117659959279639),(900,7261716728910819167369514036420638),(909,124259109585010),(910,1008927825250754704),(913,846820507706404471567714803734),(923,4612167953620597448730),(932,7505070978810781986970028349177906),(935,623994323983093688972834766890),(936,136354475982937),(937,3210102802481504583711),(953,138548934877277),(963,12618581872588349956151),(964,12322934001327489499206),(965,1040453024387555530),(967,15033679905),(970,517972787932479526),(971,4612194984015663063088),(973,13577312604388730871887),(976,13872496542763753201752),(978,827016490425869025854142144582),(981,563016481593065532),(982,7464550728467797728603775821422622),(984,4612194984015730008106),(987,103366643654770),(988,481918149437308975),(989,66194370657973198062354454),(990,120410080764018),(993,109412029908202684592807978),(994,9150666051479267893455),(995,508963937799495697),(996,37781108826483329887191071),(997,846779546565165170),(998,986406526565662834),(1001,428),(1002,30238650351638),(1003,104576695600647841765367834),(1004,16644513965),(1005,9298167939323516395550),(1006,120960977617055),(1007,1504264404458922058),(1008,1040440377856114857),(1009,1360145915297792047),(1010,3209985700644520198175),(1011,3579078221850168524829),(1013,508963388580814865),(1014,2039904),(1015,927828387811295254),(1016,157236672782367),(1017,121504357154906),(1018,1040449725517127830),(1020,132506184548448),(1022,14020088509751536082989),(1023,1139513522008596634),(1024,3514721),(1027,4612203994514123972650),(1028,37782510941182860168790047),(1029,8154429267762761384050),(1030,3416379),(1032,8264992611671437213754),(1034,1117015858729320480),(1036,1040449725382910154),(1037,1139531116141191322),(1038,3481903),(1039,1540297598853234743),(1041,8855491060922825105507),(1042,3449175),(1043,1540284404713701431),(1044,1058466322378367130),(1045,287),(1046,47832447057951),(1047,1135007169977245719),(1048,56628540211247),(1049,3547439),(1050,481939042305957930),(1054,9150593984536427307062),(1055,1058472920454783090),(1056,3416445),(1057,124259243876466),(1059,1135026959375073312),(1060,1121520564580032626),(1062,118210050654367),(1063,1135041810500395123),(1064,120410952958111),(1065,120408805474463),(1066,1139534415481421978),(1067,2147737626),(1068,4612194978516896579613),(1069,74962256289213462838968352),(1070,3416411),(1071,846779545021571226),(1072,1058472920119394418),(1074,103366643630194),(1078,123709756620959),(1079,8633787858466026315806),(1080,8265123215508995563547),(1081,69519949954279140380377110),(1082,9298276030114096889970),(1083,9298140911124588765262),(1084,129206173802669),(1085,1053962723422486682),(1086,53332220182560),(1088,846820507706706249576388157522),(1090,3947837444795876573190),(1092,1693419988130209847),(1093,3416435),(1096,1058466322915647686),(1098,13208332681418425950255),(1099,120960977658043),(1100,16979836961),(1101,1139513520800653469),(1103,120410617757855),(1104,120410953302203),(1105,1053962723153674399),(1106,120960977617083),(1107,3416427),(1108,119857237205085),(1110,1058466323049865370),(1111,13892837422),(1113,11437526317885521584175),(1114,129207382008015),(1116,76171477202666979987226711),(1118,1035946125889749142),(1119,8634112154473641828406),(1120,127008761110697),(1123,1843320),(1125,111230030490288337657135151),(1126,544988887064903712),(1129,123703447691379),(1130,120410819068061),(1131,120410617782426),(1132,563003285842837578),(1133,124257364795506),(1134,124807925784691),(1135,544997684231733304),(1136,1843324),(1137,1013413832088191132),(1138,563013732679901276),(1139,846820508149126327687409426454),(1140,1288059733152104479),(1141,309521584070576447957808676896),(1142,563003285842886688),(1143,43435675926559),(1144,15090724729618744729610),(1145,29319698144468883111936022),(1147,13356005721448725102666),(1148,1288079523354763293),(1149,6510010399),(1150,19109802627395240610011181250073182240),(1151,1121523315238363340),(1152,13577312604388663763017),(1153,432),(1154,1085494518957400233),(1155,106390084321065885076029457),(1156,16174530593),(1157,413),(1158,14161477815),(1159,86441553801710807428620317),(1160,508960090113040416),(1161,126458200178762),(1162,56630687948874),(1163,53332488618016),(1164,1139534962686836850),(1166,66526963695648),(1168,1121511768487010418),(1169,8560329705974532849870),(1172,8671005660219488985293),(1173,94909975052706117683920943),(1177,2080587798),(1178,129207314800791),(1180,127008090284239),(1182,990912328974418034),(1188,120960976576539),(1190,1040449725315407986),(1191,9150566931049000927325),(1194,986406526230118514),(1195,9298240006267967471818),(1196,1099007517198532722),(1197,343),(1199,1396198901304148006),(1200,123707340349597),(1201,1504258905692782599),(1202,114852565094406983399596124),(1203,4612194984015260409898),(1205,1040451924875927702),(1207,1121523315976626377),(1209,1058472919582457970),(1210,120960977428594),(1211,311),(1213,1085494517682487497),(1214,130305953980587),(1215,119859249930267),(1216,118207567044679),(1218,198465338834984),(1221,50031738748959),(1222,124259512279154),(1225,1121511768352768114),(1230,1058473471284396146),(1231,1121520566325100658),(1232,5111771402567208072658962749751389),(1233,121510733349021),(1235,12987070831177098764368),(1237,12617998506),(1239,17531343052985563827470346),(1240,123709756686493),(1242,102816619479190),(1244,76169189527141825707958298),(1245,101167352160422),(1246,8670987648019868508330),(1248,103916131229846),(1249,130306826453197),(1251,111225787599529900205940815),(1254,106390785351392678063595552),(1256,1044962122311327951),(1259,118761685950623),(1261,9298240006267967594703),(1262,986399382491603098),(1264,76473708738656327737770163),(1267,36272091640008665385730100),(1268,121510599155912),(1270,1058448728715903022),(1271,7707625170669437038695704552898632),(1275,1058460275534569670),(1276,66499000721098271890817174),(1278,127008023109787),(1280,114852565094406981922807837),(1281,1121523315976560841),(1283,12987016787981905813536),(1285,100616052662426),(1288,986391685037818015),(1289,13872496542763753201720),(1290,986406529786921110),(1298,103916399558813),(1300,1824007878944710662),(1303,102816485294234),(1304,1139531114798727325),(1309,13872514559911175979096),(1311,9298240006267967209642),(1314,1974392),(1322,8523382168583801094294),(1325,114363102445643),(1327,986406529988247702),(1328,1135011021960085660),(1329,1135011021960126620),(1332,1540284404713799750),(1335,1040455773166624934),(1339,1666447868322136114),(1341,11437499272096421175334),(1346,12349530278),(1348,11585118260682304167978),(1351,123155906691105),(1357,13577731441903123890273),(1358,20065632262),(1360,986391134678106271),(1362,3039585),(1366,1974368),(1370,16175120567),(1371,11437499272096421175318),(1372,1040455773099507878),(1373,9150404784419448447030),(1380,139100771688618),(1391,2039932),(1395,11437526291494759424041),(1398,729175),(1401,124258908258418),(1402,2072672),(1404,100616052662429),(1405,134154512908402),(1412,13355929156955920621615),(1414,123155906789409),(1418,9298167934925336166493),(1424,940906974040123966614305194044),(1426,13356577678601401155626),(1429,990912328102273181),(1435,12618117945200271351830),(1444,1139513522210095258),(1454,131951059410991),(1458,1824026575072108616),(1460,1013430876397371481),(1461,1837537373954220104),(1463,12550840477),(1464,1842038771873669164),(1477,1751930493697449994),(1478,1139531116342124698),(1481,8855419053355559501905),(1482,111829881547431942942285874),(1486,9298276025712023183453),(1487,9298001285247925452954),(1488,116010759012502),(1492,9298240005716868702286),(1493,8855419025868774957083),(1495,1080950779504500769),(1498,9298212975316300472413),(1503,12322934004627232448591),(1509,927827291655487521),(1514,109412398870107956041179215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2538828 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120e02280f70745 0x140602280f70ddd 0xd4639a83510e51 0x120c308c7390e5e) (w 0x1cd41a487288907 0x1cac1a4c7390e5e 0x14042c9809a8c2b 0x1caa241c483008a)) (q (w 0x1ce40df86278b5e 0x22d2241c4830e32 0x16bc39c425784ae 0x1c640df84790b5f) (w 0x15d2241c4830c53 0xebc2ab86a30bf2 0x26c39d872b0a52 0x7dc2f281f70b22))) (q (q (w 0x120c022872f0e72 0x140430c85010e32 0x14042cc84828a03 0xa41e084308907) (w 0x17c16d45018e5e 0x1ce41d783491222 0x138202fc7350e5e 0x1cb445487e70606)) (q (w 0x16841a845578dbe 0x17408782bd0836 0x17e40df857f14f6 0x1cec2fb868f1206) (w 0x14042ab86df0c02 0x11439786bb0c8e 0x191c02f872b0bca 0x11dc0fb87390d76)))) (q (q (q (w 0x11407b84830dde 0x214439642bd8e32 0x12e42c9873b0002 0x1bbc07e87190e72) (w 0x189c15e804501ee 0x638c8739037e 0x6a41f989490e59 0x1cec0bf84290b3e)) (q (w 0x1ce415e81bf0b26 0x1b7c38c85f70d1e 0x2222000c6290002 0x1a6c2c8873b0a52) (w 0x1ce400087190d76 0x600085990e5e 0x8120d4c09f13b9 0x1bba037c06f022e))) (q (q (w 0x11407b8001107e 0x142c0298918822f 0x143c2b98125021a 0x3dc377811708de) (w 0x256208bc001008a 0x18dc29385d703e6 0xbb422a85d103ce 0xc1425b872d0fa6)) (q (w 0xd241d7846f08ee 0x1cac39785910e6a 0x3dc3778117107e 0x7dc2f280450002) (w 0x25ca08bc5930e72 0x22bc55c819b137a 0x79e237883f0a3a 0xebc0f9c2bb108d))))) (q (q (q (q (w 0xaf641f872b0e5e 0xd462de836f0d31 0x407b82bd0ddd 0x3de39c8117008a) (w 0x3dc15ec3510025 0x3de0008045022e 0x240c2e885f90729 0x43c249899c822f)) (q (w 0x1794237811700fe 0x11e439c872f075e 0x40fb804501ee 0x3da08bc59301ef) (w 0x1140008117057a 0x1cba07bc58f0003 0x242c3238117940e 0x1cc46a85491342))) (q (q (w 0x72c2a280410e6a 0x244b783c7050a 0xf3441442bd93b6 0x6c3658309050e) (w 0x1ca411c80810a96 0x19c38c81bf0cfa 0x165451f814f13b6 0x16dc39580f7008a)) (q (w 0x43e986251206 0xc2630c878e8473 0xaf426682c70472 0x13ec23484dd021a) (w 0x11400080f70b2a 0x8aa11cc67903ee 0x6fc33e85190102 0x1c64115c5f70d1e)))) (q (q (q (w 0x11940a784cb057b 0x15a4243839e86a3 0x146410a8527069a 0x11940df8ab70a2a) (w 0x17dc34789030bf2 0x72c02e82390e32 0x72e0228001078e 0xb8c269814f0579)) (q (w 0x53c265822a842b 0x1f7c5d7422b88ca 0x8ac26982c70e5e 0x189438c80670e52) (w 0x119410a822b8fa6 0x1cd41f98116857b 0x1ca428c834d0fba 0xaf430c8719037e))) (q (q (w 0x242c3238465042a 0x134a08bc5f70d1e 0x157a10ac2e302d6 0x1cd43948789071e) (w 0x189448586470e5e 0x1a3c0df85190fa6 0xe3c35942bd8bee 0x1cd439485e30f12)) (q (w 0xaf4073872f0e76 0xb1c38c81bf0a32 0x854115816b09a6 0x17dc312868f022e) (w 0x8e423280f70fa6 0x3dc27d81cb0e56 0x134a08bc0010b2a 0x45c170823906a2)))))) (q (q (q (q (q (w 0x14640df871882d7 0x270c1a685f70d1e 0x45c11c846502d6 0x5ae4578066822f) (w 0x1cea0e5c6070e5d 0x1cac377872f0462 0x24a0b5c0f702d6 0x206439783a70632)) (q (w 0x24e02281f71272 0x1b94457811702d5 0x3dc0e5416b8536 0x1f4c31b8786842b) (w 0x5ac10a822b88f2 0x100c423416b822e 0x3dc022872f0473 0x1cec04a872c857b))) (q (q (w 0x17dc2fc868f00de 0x1c640df84791206 0x11dc25c82bd012b 0x85415ec0f7008a) (w 0x11dc25c816b012a 0x165408b80f7008a 0x28c36f40958002 0xe8c0df82ef01d6)) (q (w 0x3dc38c872f0e76 0xb8c27888ff0e56 0x2540b28001008a 0xb7c04986ee81d7) (w 0x402288ff0136 0x24e38c80eb01ee 0xfe404982810e55 0x7dc397873b0e5a)))) (q (q (q (w 0x10b2049c0eb01ee 0xe9c18c85a1154a 0xb8c49c88190f16 0x1464054821c81d7) (w 0x17dc0f1868f0dde 0x45e0df84b708ca 0x1c640df80eb0e56 0x11404982bd0e5e)) (q (w 0x183c156830c8127 0x173c17a808281d7 0x5963e986251206 0x1cac28c83ad0465) (w 0x27c1f580b9069a 0x102c07581650dde 0xdd4312868f07e6 0x17dc48b86df074e))) (q (q (w 0x138442c89110fa6 0x1cbc39d87350e52 0x1c640df84770972 0x85404980f7008a) (w 0x24e00085950126 0x45c45782571619 0x11404984790e32 0x1f5411a827a8173)) (q (w 0x1b43e480c70c9e 0x240c2fc81bf0dde 0x3ae1d886b2818f 0xfcc1f580470311) (w 0x254085809f01d6 0x31c394872f01ce 0x2e438c80f70e76 0x11423b809308f2))))) (q (q (q (q (w 0x16ac26f85da808f 0x1dcc11d85770dce 0xc2403780470a96 0x240c35485f90b6e) (w 0x1cec39a81bf1216 0x11e407b87190e5e 0x42ca80b90126 0x11c1158092808f)) (q (w 0x267a023c0010b2e 0xa6c364406f86ce 0x1cd4396843d065e 0xa12049c72f0e76) (w 0x11b4037853d078a 0x114a04ac46f1406 0x11402386ef09ea 0x11bc4ed82388173))) (q (q (w 0x114000858f0e5e 0x138430f40c7808e 0x1cbc485864701d7 0x31c41f872b01ef) (w 0x165c02280470172 0x155414240b98002 0x13ec234406f80de 0x280c0378094818f)) (q (w 0x1e3c05c406f88de 0x42cb80b90c32 0x167408380c6812b 0xff41708285095a) (w 0x31e237858f0b7a 0x254063846f05c9 0x405c800900de 0x165402381f7008a)))) (q (q (q (w 0x163c2f840018002 0x5940ae8a06808b 0x1ca4377873309b2 0x1cc4397873b0e6a) (w 0x11e485867f0c8e 0x1e3c00083ff008a 0x1d14090876e80df 0x191c3b387790ef6)) (q (w 0x184204ac90b0cfe 0x2e603788af0b1e 0x27e040809f1371 0x281c28c82c7052d) (w 0x1ca4399866f11ee 0x191c397873b0e6a 0x229c2fb868f1216 0x404f88af0cba))) (q (q (w 0x2e438c81bf00de 0x72c457806e813f 0x228a04fc0b9013e 0x1a3c01e40b981ce) (w 0x2e40df80090bee 0x1bc04f8719115e 0x1be2c9803d8002 0x116a04fc8230ee1)) (q (w 0x7dc037873b11a6 0xf638c803d0002 0x1ca439681990e65 0x1be398873b0e6a) (w 0x12f42ae84ff1611 0x1cc439a87330cde 0x240c419871903ee 0x197445385f70cbe))))))) (q (q (q (q (q (q (w 0x1caa01ec03d0002 0x184205cc7c505b6 0xf400185930746 0xe9c14d8430818f) (w 0x163c06341079272 0x45e2c78628818f 0xc37740c7818e 0x20c15b8b6a8007)) (q (w 0x1e6c2af8a0705ea 0x191c39781070e52 0x240c2e7890b0cfe 0x165c39a87d30c4a) (w 0x1364003849d0e56 0x1cec39a87330dde 0x240c2e780c7007a 0xe8c07540838002))) (q (q (w 0x26c39780eb8e56 0x191c063803d019e 0x16ba083c0831216 0x26c39581218b2e) (w 0x6fc04180c7007a 0x1e3c041c1070e32 0x165c001803c818f 0x6fc0904003818e)) (q (w 0xc30c84790e32 0x2b7c00340038106 0x1cd439986ef0372 0x20e00080030e32) (w 0x14d4063c01d0861 0x1ce4083c90b0c8e 0x140436f41218e5e 0x4841a480890e56)))) (q (q (q (w 0x242c323803d0e72 0x1c6400087330106 0xf62c9858f0006 0x1cd4364832f1195) (w 0x157c0d2856c8113 0x74394844d0636 0x1cbc04480290e56 0x20c485867f0c8e)) (q (w 0x95448185b71256 0x1cec0df87b904b2 0x1c643998735007a 0x1cb2090c0030002) (w 0xfcc1ec834d07d2 0xb1c04089650b3e 0x130c09088c702bb 0x1cec0ac85fb09b2))) (q (q (w 0x242c35487350e66 0x197445385f70d1e 0x1c640df80010006 0x45e08b803d807a) (w 0x269c09d84a5104d 0x138454d87970596 0x1cd426c84790e52 0x19fc3238089003a)) (q (w 0x1fb43e986371216 0x1364261815d0e72 0x1cec0df81590bf6 0x1c6439a87330106) (w 0x17dc347890b0d52 0x4001865d114e 0x14da001c117007a 0xf6472845506ee))))) (q (q (q (q (w 0x1cbc39c83c10d2d 0x1cd4001856b0e62 0x45e30c86ee8107 0x20e0418121800e) (w 0x20c0ac82750e61 0x20e00087330e32 0x155a0aec8af0691 0x1c6400185010826)) (q (w 0x1f4c40085f10106 0xd22041c7390e5e 0x20c39583af018e 0x20042f8872f0e72) (w 0x31e18480838fa6 0x10420b5c1a70fc5 0x56434284c30596 0x62427f87e28313))) (q (q (w 0x1fc2e8849f06f2 0x197445389031066 0xb6439486b3043e 0x15ac39986ef015e) (w 0x1fe23c872f075e 0x63c58484ff0aa5 0x2bec0fc84650a4e 0x242c34d85ff15e6)) (q (w 0x6dc0ac865d114e 0xd3418083988313 0x1fc36f80b10312 0x20cc23c872f075e) (w 0x1ccc3e986371206 0x1c38c80c70e72 0x1cd400080830006 0x20e2cd807f8b1e)))) (q (q (q (w 0x24a058c47d0461 0x1cac0368603023a 0x1c6406780470162 0x1cec39987350006) (w 0x173c39884710e5e 0x11e000807f1206 0xe8c0e584e10721 0x11c44858647008e)) (q (w 0x1cbc03f80010006 0x1c640308092808f 0x1274395409380fe 0x1cbc001809300ea) (w 0x1d648185cf008e 0x59420382b70c1d 0x244450389c70636 0x1ccc39a80750e52))) (q (q (w 0x19fc323872f0e76 0x1d6000807f1216 0x1d4377809b01d5 0x1cbc03f890b0c8e) (w 0xa6c5474047808e 0x45c338804680eb 0x1a5401e4047808e 0x68c08285d316ca)) (q (w 0x1a044808a89034a 0x240c3d8867f0b6e 0x153c00187311216 0x1cec26c872f0106) (w 0x11c0ac873500fe 0x24e00087330e32 0x2d9439682a90351 0xb1c34a803d07f2)))))) (q (q (q (q (q (w 0x130c32b86090dbe 0x1bbc23583691512 0x1ec435485b7114e 0x242c481865d0372) (w 0x24c23b815909b2 0x20c2a787190006 0x1cec00087330e6a 0xf6023872f00fe)) (q (w 0x2394227837313cd 0x10e441382af16ca 0x9d423586570762 0x19fc2db86371512) (w 0x240c3e987b10c8e 0x56401e84791216 0x1cec39784d9008e 0x1c6400187350e66))) (q (q (w 0x20c2a7800100fe 0x237a023c593007b 0xc39885e50902 0x1c37787390e6a) (w 0x7b440f407f83ee 0x179410883b50107 0x26e04d872b0127 0x1f4c2fc863700fe)) (q (w 0x1c39c86ef1206 0xf42cb804703ee 0x31e2cb803c8163 0x1cec2f284450bd1) (w 0x1aa433f80030e72 0x1ccc39a865d114e 0x7dc00080471216 0xe06380b10e32)))) (q (q (q (w 0x240c31b85f90125 0x7dc03f87390fa6 0xf42cb800308f2 0xf64c284a68007) (w 0x502023c5910005 0x6fc03fc73903b2 0x165400080470e32 0x166400140b18006)) (q (w 0x7e00f86ee818f 0xcdc39440cf8006 0x11c40bc88af08fa 0x1cec00080cf0162) (w 0xc3978a45008e 0x1c62058c0030b32 0x439980b10662 0xd7c39c40b18e62))) (q (q (w 0x165439880b10242 0x1ce2058c0c70006 0x1c05886ef0136 0x1f4c31b89030bf2) (w 0x128a04dc1f7008e 0x14d443e8553056a 0x16b433584170e52 0x6fc2948ae70ffa)) (q (w 0x2c423b800309fa 0x242c354869b0c8e 0x16dc0ac8a890bf2 0x11c39d87191206) (w 0xc0c19e8846818f 0x33e05880470a6a 0x2dc43e681110c25 0xc1c09c872b0b5a))))) (q (q (q (q (w 0x229c2fc86a907a6 0x16dc0ac8a890cba 0x242c32384171206 0xebc1ac86a681d7) (w 0x1cb442383f9076e 0x1ca418d843b01d6 0x242c32380c7019e 0x2ab4023873b0e32)) (q (w 0x1ccc00386ef0e72 0x604d80010006 0x2c40fb80930e71 0x1f4c31b89030bf2) (w 0x842000c00108f2 0x240c2fc821f0106 0x211a023c7d30c6e 0x165400040838762))) (q (q (w 0xe38280018006 0x24e00080bb0e09 0x24c04dc0b50005 0x38c404872a8163) (w 0x1c6439d872d12fe 0x11cc4ed86ef018f 0x22bc39780b10b1e 0x3ae2c780b0819f)) (q (w 0x27e2063c0c70e5d 0x1cb41b585d905f6 0x364397805d0102 0x240c2e784531316) (w 0x23da088c0030e32 0x45e399873b0cde 0x102c221411d8e6a 0x1cec08b86c905ae)))) (q (q (q (w 0x242c32388f10c36 0x23c4c5865d114e 0x1cd448185cf01b2 0x444395829b0e5e) (w 0x33c0758719060a 0x1bba047c8af0dde 0x264c10740cf818e 0x3ae0ea893506de)) (q (w 0x3ac088c4711319 0x23c001858f019e 0xc2404d88af0162 0x17c2047c5f10b2e) (w 0x22bc047409b8b2e 0x145a047c8af003e 0x14b40de860f06a6 0x55c0a881130b56))) (q (q (w 0x46c0c88329065a 0x25c5ae86c90786 0x1cc439c872d003a 0x11cc25b87190e6a) (w 0x240c419890b0cfe 0x17c404785f70d1e 0x1c40ea83388163 0xc04785f10162)) (q (w 0x2d7416981908163 0x20cc2f880b1003a 0x52a058c08f1206 0x240c41980eb803a) (w 0x44e04787190e66 0x2c60018ab50161 0x17c405881070e5d 0x23b439641078e72)))))))) (q (q (q (q (q (q (q (w 0x14d42c8873b0be6 0x12245d0411b8162 0x25ec05482fd115a 0x23c25b82e300e2) (w 0x15a090c5f10162 0x40c3ec822d0032 0x49c07289f706fa 0x2e844868051066a)) (q (w 0x1dc3fa837b003a 0x2c42c882a11272 0x41a00cc1210be2 0x23f202bc72f0236) (w 0x1d843b58b9d06ba 0x48400c872b00ae 0x164425c8477060a 0x660588003020e))) (q (q (w 0xc00c82f90161 0x742df4019820e 0x1284481810f1066 0x17c423a88c1011e) (w 0x138c3f140578162 0x1ff42a98833056a 0x240c43e869b0d52 0x1cec485852904aa)) (q (w 0x11dc04787190e66 0x15c2c884fd0a6a 0x1ce405880030032 0xcf418140198e5e) (w 0x1ce405885f10032 0x13dc2ab40198e5e 0x1c643e988010862 0x14d400c85f10006)))) (q (q (q (w 0x164442340578162 0x64058853500ae 0x1b7a00cc72f0e72 0x1cec1aa85cb12c2) (w 0x1c6402bc5f10e5a 0x164c19986170e56 0x40e00180b10032 0x23c081818d0025)) (q (w 0x1cca081c0190162 0x40c08940eb81d6 0x1ce400c85990be2 0x40e27b82008033) (w 0x39c42941078dca 0x400c87050be2 0x1c9c36e87aa8237 0x4c23c80570a96))) (q (q (w 0x164c0738af90236 0x6438285f1020e 0xb202bc0b10002 0x1d843c1808d129e) (w 0x39c57c80570e4a 0x46c009859308f2 0x640008705020e 0x17c408980b10be2)) (q (w 0x6438281070b32 0x163c00cc0010be2 0x1bbc2c780c680af 0x23c23984b70032) (w 0x23415d80ce811b 0xa64011408d80ae 0x8e17188b50836 0x2c638c85430ddd))))) (q (q (q (q (w 0x1b7c37784470bb5 0x16d4448829d063a 0x245c3e98319064e 0x1e2c395872f08aa) (w 0xb8c45a873507e6 0x642cb80b1011a 0x23600c85970f1e 0x1ad40db805d0671)) (q (w 0x1cec4068011047e 0xb4c33788070cba 0x1c6439886ef0e66 0xc39a808f011a) (w 0xc08884ee8023 0x463778011011a 0xfa4143834d14d1 0xb1c4d180a30062))) (q (q (w 0x13641b484c30dbe 0x13a4395858f0e76 0xc23a80b11406 0x1ccc39a87190022) (w 0x2104453872f05a6 0x20cc3e986370cba 0x64047808d1206 0x2e343d8873a8023)) (q (w 0x1b7c4c6836f08ca 0x215c2778081010a 0x1cd438c80030022 0x23c04682d30e66) (w 0x1e3c00c85970dde 0x642ca80190b2e 0x23c25b856e8023 0x64008858f08e6)))) (q (q (q (w 0xc63e9872f1002 0x42042c3b10c69 0x23c481883301d6 0x1b7a018c7190062) (w 0xa2c364808d89ee 0xaec39d872d120e 0x1cd4382872f0b1e 0xc400880010e32)) (q (w 0xc600c87d31002 0x1cec1b4808d0111 0x23c38c87350e66 0x1cbc33f86a90022) (w 0x15e00180571216 0xe9c42340318062 0x25a046c93912d6 0xfc400e8ba1021e))) (q (q (w 0x23c00882e30152 0x163c046872b0106 0x1cd400c89031066 0x44001872f00e2) (w 0x642ca80570062 0x41a018c0190b2e 0x15e00087050b2e 0x4600c80110062)) (q (w 0xf241d385d90e55 0x31c3e9887d0c4a 0x1ca439784e10e62 0x4401987350dde) (w 0xf5a00cc003008a 0x18cc015805d074e 0x1ca437787ef1222 0x1cbc27080318022)))))) (q (q (q (q (q (w 0x4400c80338e6a 0x24040d88b6a8033 0xbd409b873b09b2 0x19fc48b85b50c4a) (w 0x1cc433786bb0fa6 0x1ccc3948735016a 0xc4377801109c2 0xc39a872f09c2)) (q (w 0xc600880190e32 0x64238898d018d 0x2d42c780310006 0x1e3778003000e) (w 0x1e00380110065 0xc00380770085 0xec448840078022 0x1c39580110e52))) (q (q (w 0x1f32003c72f0e6a 0x1fac364401980ee 0x1cac00887290e62 0x1cc401d87388063) (w 0x17c400180770022 0xc2019c6630cc2 0x88439140318036 0x17bc473403b8e7e)) (q (w 0xa4c01d828d03ba 0x17c401980308077 0xce00385970e6a 0x1a022c09b000d) (w 0x3fc42940778b2e 0x1b2407f84148107 0x1cc439c84950f8e 0x23e00887350e52)))) (q (q (q (w 0x1140018033000e 0xc05a803380ee 0x1cb450088e0808b 0x1c6427b80830dbe) (w 0x99c36440978e72 0x1c04b8b5d0137 0x1ca401985f10006 0x20742d987d30c4a)) (q (w 0x11432e88410cc6 0x4c06540a38022 0x2a627b80830e5a 0x64428285590e65) (w 0x2d74364832502d6 0x16cc40e80a30152 0x17c400180070cc6 0x1ca438c8033008a))) (q (q (w 0x1e03b87350022 0x2401840338f1e 0x1c12018c5f1000e 0x24c0188001011e) (w 0x40c2f840318be2 0x11600080070e0a 0x11432e8841012d 0x1de2f880010e0a)) (q (w 0x4438c80a90e51 0x17c402280770036 0x11600087050062 0x188c008809b0e51) (w 0x2d7433185b3103a 0x43828031016a 0xca018c735008a 0xc402b80310b2e))))) (q (q (q (q (w 0xc62cc8007800e 0xee200fc01f000d 0x1dcc0bf40338636 0x164427b80458e5e) (w 0x15e0038003003e 0x1ce436483231239 0x1cbc02b80110e52 0x1c2c8804480af)) (q (w 0x1de59b872c808b 0x15e003859900ad 0x1c1427b80310dc9 0x15c000c01f0002) (w 0x1b22018c031008a 0x44394872f0baa 0x1161ea83f08023 0xc600385950061))) (q (q (w 0x242c32384f70021 0xefc39d40118e56 0x1b7c02bc7390e5e 0x42049c72b011f) (w 0x7c00180310032 0x1dcc1d784548023 0x1cac00887390e5e 0x1c01885910032)) (q (w 0x1cba001c01f0006 0x1c2c8873902f2 0xe00385990006 0x166400182010002) (w 0x60038595000e 0xb8c3944003845e 0x1e000816909aa 0x1cac4d58587112d)))) (q (q (q (w 0x13541638507122a 0x1544000816908e6 0x1cc40008473000e 0xb8c3de40078576) (w 0xb8c1b084730002 0xb4443e40118002 0x5bc18b8319102a 0xbb424a82c7050e)) (q (w 0x1cc433781830ace 0x1ccc39c87350e5e 0x19cc330890b0cfe 0x162200cc3050cc6) (w 0x2e3440d851b03a6 0x294134837f0846 0x1c00c401f8002 0x9dc2064031829e))) (q (q (w 0x1ca436f843b140e 0x1c1439a86ef0e5e 0x173c48586470e72 0xb1c36340979206) (w 0x15ac04a8183012e 0x25f44f0409b8002 0x1b1c1bf8423171a 0x28e00080a504d2)) (q (w 0x53c00380310135 0x2c3400f80a28063 0x1b2200fc0070062 0xa6c0cf80d9005e) (w 0x1cc422b810f033a 0x1ccc39a86ef0e5e 0x19843e987390dbe 0x240c2e78b0d0cc6))))))) (q (q (q (q (q (q (w 0xc65868096805f 0x1c00f8a31005e 0x1c5a00fc59b0002 0x25e3958807093a) (w 0x4127805310f5 0x28e2c7801e8137 0x173c04b849d0e1d 0x1c0204bc72b1206)) (q (w 0x2c637c80a9900e 0x19cc45082c7022d 0x53c04b80010cc6 0x2c437e40978e6a) (w 0x53c0038733012e 0x201c39d40978146 0x25c39a873301de 0x25e0a780070146))) (q (q (w 0x2051c1cd0001 0x98c00040b1839e 0x32e1308000818f 0x2067c1670001) (w 0x75c00040eb82d2 0x2b605680008207 0x2052c0a50001 0x90c00040ab8156)) (q (w 0x27604e8000820f 0x2053c0a70001 0x91c00040a18142 0x44e12580008223) (w 0x208dc24d0001 0x9a400041218492 0x4e61278000826f 0x7020a0c00302c1)))) (q (q (q (w 0xc0af414b8006 0x3ee07d800082a3 0x20abc1d10001 0xc408415984ca) (w 0x58631d800082bf 0x20b2c3cf0001 0x2294000416787c6 0x5ae1fb800082d3)) (q (w 0x20b7c9ab0001 0x26d4000417f9092 0x62642f80008307 0x20c6c4330001) (w 0x1a7c000418f909a 0x67e00189ae8323 0x20d2c7cb0001 0x248400041a78a1a))) (q (q (w 0x6c65a480008353 0x20dcc5630001 0x2dbc00041bd88ba 0x7064ba8000837f) (w 0x204cc0030131 0x11ec00041cd944a 0x74625f8000839f 0x20e9c61d0001)) (q (w 0x1edc00041d789a2 0x77626d800083b3 0x20f1cb9f0001 0x90400041ed89da) (w 0x7e6595800083ef 0x2108c6890001 0x27b400042158a06 0x34e0698000843b))))) (q (q (q (q (w 0x210fc65b0001 0x141c00042219422 0x8be27380008457 0x2118c5110001) (w 0xd40004233912e 0x8d61bf8000806b 0x20f7c1ef0001 0xc0e2406580ca)) (q (w 0x8e61c48000838b 0x211dcac90001 0x824000423f9086 0x9062a380008413) (w 0x2121c6870001 0x15c400042478aa2 0x92e46d80008493 0x2126c25d0001))) (q (q (w 0x131c000417d82fa 0x9565178000849f 0x212bc89b0001 0x4cc00042599542) (w 0x4be09780008267 0x212ec8650001 0x16c000405580aa 0x86010800080b7)) (q (w 0x2130c3ef0001 0xafc00042638cce 0x5160a2800084cb 0x2133c6d10001) (w 0x1a2c00042699142 0x9ee2c5800084ef 0x20bac00302e9 0x1ffc00042818cee)))) (q (q (q (w 0xe00182f08003 0x114c040805d1429 0xa2e48185cf01b2 0xa2c395849d0e09) (w 0xa2e37789030b9e 0x26c149c08110ad 0xa5c22086f6852f 0x163c145809b014a)) (q (w 0x25e003801f012e 0x1cec052846702f9 0x1cd43998b0d01de 0x19cc00f858f012e) (w 0x1c48586630d52 0x1cac0338704803f 0x1c238847d00cf 0x1bba003c78f003e))) (q (q (w 0x20448185cf01b2 0x25e05d8006803f 0x2ee11381231509 0x434112819b1375) (w 0x1c04b80bb01f6 0x2ee0568138812f 0x1e00380970485 0x268c19d84b309f1)) (q (w 0x25e1b5823311ae 0xb7427c836506ad 0x23341f9831902d2 0x25c3958739040e) (w 0x3ac09780cb021a 0x1ce204bc90b0c8e 0x2c54112c4550782 0x191c04b809306d6)))))) (q (q (q (q (q (w 0x1c09085911216 0x242c32380568127 0x1dd4376874a80af 0x220441e83af0dfe) (w 0x3ac05e40978e56 0x1c5c55d8512817b 0x2f404b4227917e 0x21ec1a687d30c6e)) (q (w 0x7c075872f0126 0x25e0db807e8127 0x1c04980eb0b22 0xfa049c0930206) (w 0xfe13680c1017e 0xfc1a3841d0491 0x4340b4819d0286 0x9540128053084a))) (q (q (w 0x8bc05d80ad042a 0x24c003812f08e6 0x40c05d40118022 0x13e2008c0930022) (w 0xfc446b84f30622 0x4e40298425021a 0x2b4097809b04aa 0x1e3c00880070126)) (q (w 0x442ca80068023 0x1c2ca82228023 0x94408840078022 0x8542c0822a8023) (w 0x53c00c403f88e6 0xba00cc075007e 0xfc00c8113026e 0x15ac2e080948033)))) (q (q (q (w 0x640c686630ce6 0xbe0a7800708e6 0x1ca407787c30e59 0x19cc0a7802f0e66) (w 0x11cc00c818d0cc6 0x4dc018402f800e 0x166c00c802f0226 0x198c339806e8033)) (q (w 0x1bbc47c86de805f 0x4dc48185cf0e5a 0x4cc586403184ba 0xfc0038030807f) (w 0x22a450340198032 0x6600c859a8063 0x1be0a780eb0e9d 0x663c7801f0031))) (q (q (w 0x18944858647009d 0x163c00c404f8fa6 0xcbc31080988127 0x36422986cd00d2) (w 0x201c47b800f0536 0x1d6c3ae876308ce 0x240c2e7870b0ebe 0x11cc12386630ce6)) (q (w 0x241c14d86c4801f 0x242c32388fb0e2e 0x19942724095801e 0xacc2298b8b052a) (w 0x27c3c085bb11da 0x24404a87710e26 0x198c33083050a9e 0x2560078473048e))))) (q (q (q (q (w 0x25406a80e3105d 0x25600789030b9e 0x52c16685ed0b4d 0x144c1d683a903be) (w 0x1c5c2158b9511ee 0x20b43898711117e 0x25439581ab06aa 0x1a3c3318673001e)) (q (w 0x3e23982470bee 0x242c323829b0685 0x24c00c8007001e 0x3ac00f816a801f) (w 0x13644f74095801e 0x20b43898711064e 0x16ec47683f9075a 0x1974420872d0e76))) (q (q (w 0x11c42a7823f0e56 0xcac42089ee813f 0x1a0c32e8455064e 0x1bf43ed87010d9e) (w 0x1c0078095013e 0x3e04980190a9e 0x5c42d385df02a1 0x13643cb84071202)) (q (w 0xc6c50382f5100e 0x1cfc3af875b0eba 0x19fc32389030b9e 0x663e986251216) (w 0x9f204acba904b5 0x794297819f0932 0x170c35b846702e6 0xc9c3a18ba90e8a)))) (q (q (q (w 0x1aa42398247009e 0x16ec33186611216 0x72a048c09107f2 0x1e3c0038093001e) (w 0x11cc0c6400f8e5e 0x27e09b88a88127 0x1ce205dc591001d 0x165400380bb02f2)) (q (w 0x5d2007c72f001e 0x19cc3bb877d08ce 0x240c2e781290cc6 0x3e3c7800e8177) (w 0xb3c3ef40c18446 0x1d145da8a0681ab 0x163c2ca8246825f 0x191c4e6873a826f))) (q (q (w 0x50e2c7829b1216 0x53c12880810235 0x1cd40a1872c8297 0x1c06080750b2a) (w 0x2efc3aa41438e5e 0x1f4c312876f0e8a 0x6600c876282a3 0x25407189010121)) (q (w 0x19fc1c6874d1752 0xa4405d40919216 0x2441908bd5030e 0x64331867308ce) (w 0x2464858647025e 0x2443a1804f02a9 0x4b2048c34f0032 0x2540db85c30296))))))))) (q (q (q (q (q (q (q (q (w 0x35439e874910ee 0x1aa431286410d1e 0x17dc04881510032 0x163c1a7890b0fa6) (w 0x4dc0a180070e6a 0x5d200cc0c108e6 0x246167846712c6 0x6606085950031)) (q (w 0x1bbc14682cf11dd 0x1ccc077872d0e52 0x4a4048409588f2 0x198c2da86250ce6) (w 0x1d643b387410fa6 0x25400c86f70eca 0x1c23981370286 0xac439640198182))) (q (q (w 0x94417f8a070c92 0x99c39d86df0102 0x3ac2c7821d034a 0x165439a81d5006a) (w 0x244238824a8123 0x3c0608019000e 0x922003c78f0e5e 0x16043ee80e5017e)) (q (w 0x8ac10a80530096 0x3e05580d3043a 0xd2400cc8af000d 0x1c02d872b0b22) (w 0x1a3c21c82268123 0x21ec2fb834d104a 0x2ac39580910032 0x1c239805b001e)))) (q (q (q (w 0x22bc45140918e5e 0x3c048809581ce 0x24a007c00708e6 0xfec0164091915e) (w 0x2ee2c883488127 0x1df205fc05b0e56 0xe5a060c77b026a 0x89c06082cf11b2)) (q (w 0x70c27e872d06aa 0x209439580bf0556 0x17dc347890b0c8e 0xe72060c05b0122) (w 0x1d041468b9506aa 0x1d943ac876701a7 0x209434780c10e1a 0x24439580190bee))) (q (q (w 0x306003805b001e 0x2f2c39683af0d79 0x164412b84270e62 0x1c1206ac0e7000e) (w 0x35402d872b0bba 0x24406088af0e56 0x306003800f00b6 0x3043b280d30eb1)) (q (w 0x22bc2fb88250d1e 0x3c04887330e0a 0x3e003805b0e56 0xd8c05f836f03d5) (w 0x2ac12084710032 0x207a048c00f000e 0x16c39585f7104a 0xa343b5870d000e))))) (q (q (q (q (w 0x24205fc7650e82 0x1c0558241012a 0x22a41034091801e 0x3c39581330e72) (w 0x16c48586470122 0x16c39580bf000e 0x211a007c019000e 0x3c3958739075e)) (q (w 0x2fc003809100b6 0x1c02d872b0032 0x39c12b8200801f 0x1c30c800e8033) (w 0x6c365400f8446 0x242c32385950c3e 0x16c395800f115e 0x1c30c872f000e))) (q (q (w 0x3e2e6851e800f 0x164c048c599048d 0x1704399409588e6 0x3062c98006817f) (w 0x2a637c80a90df5 0x484069c2510291 0x30404b809501ab 0x1c2cc8007012a)) (q (w 0x38e05881b0812f 0x11c404b823f00cd 0x1a0c200412981d6 0x1bec38086f10dea) (w 0x25c094816a825b 0x2a605486fc812f 0x1c1204ac095000d 0x1b409e41298592)))) (q (q (q (w 0x20409486ee825f 0x12421f4097812e 0x3e00781108253 0x3b204ac0950481) (w 0x97c23c4137835a 0x25c04a86ef0e0a 0x50e14d80ec827b 0x256c440414b812e)) (q (w 0xb9c17b8463074e 0x10644d881f9069a 0x3a423c80e7000e 0x54604b813d0296) (w 0x240a883e50e51 0x165c09e814b012e 0x1dc39c4097800e 0x4f6457809680ef))) (q (q (w 0x1ce20a5c5eb0e25 0x17940a581518756 0x1f4c48586370d36 0x4f404b805b0e56) (w 0x1c2cb80070b32 0x4f62cb8006812f 0x1cb436f87370e75 0x82a0a5c7330e52)) (q (w 0x1240868123085e 0x2440758111018e 0x55c0eb81110316 0xc1401a84730456) (w 0x1260758097000e 0x1c22048c0ad0129 0x1cac331866110ae 0x2842cb80e90252)))))) (q (q (q (q (q (w 0x2440c6846508e6 0x2540408049000e 0x522024c0070b32 0x74c048c2510b26) (w 0x25c1828035000e 0x166400385970092 0x7bc1094095800e 0x25c0ab821f121a)) (q (w 0x254024887b01f6 0x31c0ab8138818f 0x19cc05f40c7812e 0x25c125814f0cc6) (w 0x12404a80c708e2 0x30401782108223 0x12404a80c70222 0xbe0038599012e))) (q (q (w 0x1b0406c4095815a 0xbc040829b0142 0x16d43398095017e 0x53c05487d30cc6) (w 0x11c437180c10092 0x1c2cc802f0092 0x3040088148805f 0x25c0ab802f0092)) (q (w 0x3e38d800e8023 0x25c060801103aa 0x1664017804908e2 0x60a003c13d000e) (w 0x1c04b80710336 0x29c04b81570272 0x1f140334007800e 0xbe23a80070023)))) (q (q (q (w 0x60439d4049843a 0x1ccc5868739046a 0x1cd409082510092 0x11d405c4049843a) (w 0x1d410e8477060a 0x352024c0070092 0x1cb204ac593043a 0x12204bc705121e)) (q (w 0xdbc2c24049812a 0x16d404b40958382 0xdb439586ef0fa6 0x160c36f8afb0382) (w 0x4842cd80010afa 0x25c01f859a812f 0x25e5928732807f 0x11940a786630ce6))) (q (q (w 0x164c39a824f043a 0x126024803f807e 0x430a80bd07a1 0x52410e80490dde) (w 0x126090821d04a2 0x126024821d0121 0x1ca439d89670e59 0x12409040918e66)) (q (w 0x600080e88093 0x484000821d01a5 0x609c803f0092 0x1c07584750021) (w 0x1ca43d28af48023 0x4340928491050e 0x1c02980a310f6 0x1f4c312847501f6))))) (q (q (q (q (w 0x21ec048403f81d6 0xfc024c0530e6a 0x3ac000814f0022 0xfc2c980748023) (w 0x12201fc0110002 0x53c008803f0286 0x4081800101d6 0xfe2c9826a8023)) (q (w 0x1f92024c0870e59 0x1cac38286ef0bca 0x12c02981b70fea 0x12241d2806680eb) (w 0x8540868185033a 0x91c025825500a6 0x1c0008011007e 0x2a40d684208153))) (q (q (w 0x40038075004a 0xbe01780018022 0x1d611d82550219 0x1d4054c0d30225) (w 0x92000c0010022 0xbc0008421035a 0x3a2000c011000e 0x2a412a810d04ee)) (q (w 0xbe000801100ea 0x401781370841 0x440b58011000e 0x9a44f482328003) (w 0xefa008c939058a 0x1cec36f872f0c8e 0xbe377849d0b8a 0x1cbc3b983af11d5)))) (q (q (q (w 0x6fc39c80b98e76 0x3ac23a8461021a 0x23aa05fc25101f6 0x1b6c41e870d081e) (w 0x1caa060c7150e2e 0x66c53740bf817e 0x16640758475017e 0x118408681b10242)) (q (w 0x40758475000e 0x118408680a301f6 0x11d407d8001000e 0x20b437f40bf81d6) (w 0x32c12880c10172 0x3ac23a8461021a 0xdac2cc872b01f6 0x4003887b0b22))) (q (q (w 0x6d205fc0eb017e 0x48412880bf0196 0x11d42c88461021a 0x3ec003800101d6) (w 0x1b7c024814a817f 0xa2439440498dde 0x31e37787330e5a 0x11d423080a30219)) (q (w 0x2fc07d80070002 0xa2439640bf81d6 0x11840df810c81a7 0x11d405f8599161a) (w 0x400380eb01f6 0x2c3405c872a817f 0x112c2cc8489074a 0x944086827704de))))))) (q (q (q (q (q (q (w 0x85412a80530096 0x14ac03a8739043a 0x35605f80070002 0x1cac2cc802f0181) (w 0x944086801102b2 0x26c08982550e72 0x4623a852b00ea 0x94408681590369)) (q (w 0x14ac03a811304aa 0x3c439740118022 0x1cec364872d0e52 0x31c39d402f8e66) (w 0x1c00880008183 0x34a008c0d5017e 0x1bbc14d87290136 0x16643998a8f0e76))) (q (q (w 0x1d406a801108f2 0x400380bf0a56 0x24e41c18afa8023 0x1a941cc407586da) (w 0xd34379835d0e5e 0x5140fa82ff15f6 0x2fe39580fb021a 0x1c2c38683f908b1)) (q (w 0x2bec1a687530e2e 0x142414184d70b9a 0xf84143831309f2 0x11dc05f84ab035e) (w 0x1cac12880eb0b32 0x1ce404a859100ea 0x4412e81030dde 0x94c03ac001000e)))) (q (q (q (w 0x2bea05fc01101d6 0xeea063c1f506da 0x16c411485090072 0xdb457d85cd0506) (w 0x43425581af004a 0x40038591018e 0x3ac008812101f6 0xe62d88508804b)) (q (w 0xf84151827f0586 0x43409284ab035e 0x2fc01280490196 0x400385910242) (w 0x9603a80fb01d6 0x94c23288350e59 0x32c14d88750e52 0x940748733151e))) (q (q (w 0x53c07581030242 0x400885910b32 0xb2000c01102d6 0x4637a8701080a) (w 0xe1436d80930e19 0x9639586b500da 0x1a016c01f0001 0x1f5c396404993fa)) (q (w 0x3642e3885d0e76 0x1b7c024872b0dde 0xfe05680a1007e 0x401680a101d1) (w 0x114a000c007016a 0x123437785610ca6 0x11d400380010336 0x1eb437b402d81d6))))) (q (q (q (q (w 0x242c33f84930bfa 0x12449185688093 0x165c0d880bd0e56 0x28c09081f50322) (w 0x423a84dd021a 0x3ac01680fb000e 0xe9c04380588093 0x1bc48b853f1726)) (q (w 0x166075814f025a 0x9448b80871725 0xbfc096806f00b2 0x6fc36f802d0092) (w 0x28c0d8814f0b2e 0x3ac23a84dd021a 0xb607d80070002 0x4342cb81bf1619))) (q (q (w 0x1c075847509ba 0xb6016800101f6 0x940084049815a 0x27f402c40118e56) (w 0x28436f82ff0022 0x41c040858f0092 0x4003802d0b2e 0x4600085970f1e)) (q (w 0x12c0298a5500cd 0x9600880070272 0x434016c1590225 0x2ca024c2a102c6) (w 0x15a41d384c50c5e 0x59c27d8283109e 0x58c2578287062a 0x165c14d81cd037a)))) (q (q (q (w 0x1662c7821504ee 0x11d429c81cd0225 0x124395805900df 0x9400880070002) (w 0x166097849c8093 0x1c2c1aa808707bd 0x43c377805980b2 0xbfc3fa819d0e56)) (q (w 0x6dc029804b14c6 0x87410a85970dbe 0x4400380010b1e 0x122a024c049004a) (w 0x11d400389390542 0x4412a804900ce 0x9dc13d810c8093 0x94008800700de))) (q (q (w 0x1641f3406f8092 0x43c46e83a50e56 0x1b7c53182ff033a 0x6dc029804b0b2e) (w 0x163c123821d042a 0x12401280110002 0x13c5d5405980de 0x150406c8b2110e2)) (q (w 0x1f4c2da82510b86 0xf9c17f890b0d52 0x1bc08980010b1e 0x9402480590022) (w 0x942cb8000804b 0xfa008c01104aa 0xf9a012c0110102 0x2b42c785970526)))))) (q (q (q (q (q (w 0x460008011004a 0x46008808b0001 0x40b182a100cd 0xdc0624025800e) (w 0x5e0d68017029a 0x10400b802f0ddd 0x156c29d83a1050a 0xdb414f8afb1326)) (q (w 0x58c2cb858f1016 0x1c00084af024a 0x9412982eb00ce 0x163c12e810304da) (w 0x3ec086801104ca 0x440b580070002 0x960ac81d8802f 0x137200bc01f002d))) (q (q (w 0x53c08684c108ca 0x284003816b004a 0x1cd426c86630ce6 0x5c07487330e76) (w 0x4413280010b1e 0x25c39a4017800e 0x99400fc6630ce6 0x1c2c78255029e)) (q (w 0x400b817f08ca 0x5c0d480510022 0x42ca80110002 0x242000c007016a) (w 0x4cc39a8095115e 0x3ac0a7810304ba 0x400380fb0042 0x238c0fd815c8023)))) (q (q (q (w 0x8400d825d0022 0x16c395800701f6 0x8ec2cd40118002 0x4fa00bc05b04c2) (w 0x12c072845f0fba 0x5bc10e825100a6 0x984016823b0e72 0x4008801700b6)) (q (w 0x98411d80a9000e 0x1c000801100b6 0x7a008c01102d6 0x53c28f801788ca) (w 0x2c40ee825503ea 0x42c010826501c6 0x400380110212 0x8605380008023))) (q (q (w 0xc2c3a040118022 0x2c543e989170c4a 0x14c163801b0d96 0x87413b88790b2e) (w 0x3ec457858f02de 0x72a012c05b04c2 0x22bc01285970136 0x3ec01080110b1e)) (q (w 0x1c000805b04c2 0x1c140708204804b 0x44c0ac80f2805b 0x3ec010801b004a) (w 0x402d800704c2 0x11940a7801e804b 0x442c7810d09ba 0x3ec003802504ca))))) (q (q (q (q (w 0x6e00d81fa803f 0x53c00f801702fd 0x9413280110b1e 0x29c012816b000e) (w 0x94405c40118002 0x1cac0b782770b32 0x16c13080fb0476 0x9440ac813e802f)) (q (w 0x5c04d823b0226 0x98407d8739115e 0x96409f401780b6 0x44c025825102b2) (w 0x1ce400b80e701ca 0x3ec11d80210b2a 0x402d800704c2 0xe414040178022))) (q (q (w 0x22bc151827f0586 0x49425581af07c2 0x79c02d80fb021a 0x1c00b85910b2a) (w 0x5aa003c0110002 0x5c0008007014e 0x1b7c2cc8056800f 0x1cac08481dd0196)) (q (w 0x16442ca800700b6 0x6c0088001002e 0x5c2cc81dd0196 0x1c08480110002) (w 0x362000c001014e 0x1c14001c4530006 0x16d437784b90e62 0x4600080078fa6)))) (q (q (q (w 0x1ce438285250e65 0x198c33080178e62 0x6e00080110e6a 0x17d439888b30e71) (w 0x1c1423c80010bee 0xa9a00dc58f0036 0x16ac0cc81bb0c5a 0x1a40368295110a)) (q (w 0x125c24c815b08a6 0x19bc08c88070f2a 0x1cc439d8733097a 0x229c38286630cc2) (w 0x1c377865d1116 0x1e000801b0e6a 0xe3e985b50005 0x6e0dd821903fd))) (q (q (w 0x119c2d481150209 0xc034815b02a6 0x198c330845304ea 0x17dc2fa81190036) (w 0xe00087310e72 0x221400285e70405 0x45444a801b04ea 0x1bfc37d886f0232)) (q (w 0x198c33080030df2 0xe00085f70bea 0x9d409d81530079 0x2a740a040059062) (w 0x1654001400b8016 0xe3828011000e 0x2003c57b02dd 0x37c3824011883e)))))))) (q (q (q (q (q (w 0x1bbc25d80008037 0x2a010c729003f 0x2e0c9819502e2 0x2a012c3a70c7d) (w 0x11941a6851903fa 0x36439580110fea 0x1a3c02e806d00d2 0x17dc22985b51066)) (q (w 0x2e00087d31206 0x35c1ee823708a1 0x2a017c3f90752 0x4408f400b8972) (w 0xc010800b08ea 0x2e1aa802e8007 0xe38280030ddd 0x2444319805d1301))) (q (q (w 0x1ca2008c3210892 0x1cac39a872f0056 0x49c067810c8043 0x83c10981390322) (w 0x17404081570057 0xc00087ef10ae 0x44397402f8dde 0xde00087350e52)) (q (w 0x1ec50940398b26 0x1ce43f785290f42 0x1a6c39887350e76 0xdc2cb80391216) (w 0x8401bc02f0002 0x5dc03e40398b2e 0x1cac3f7869110ae 0x189439887290e72)))) (q (q (q (w 0x401b80390fa6 0xbe377802f0972 0x1ca439780110041 0x165c008c7350002) (w 0xde2c980108043 0x40406480150225 0x9441f980b70dbe 0xdc39d814912ca)) (q (w 0x91448580810d52 0x1ca4399873910ae 0x84008802f0002 0x1654008c6ef0e6a) (w 0x167c1a68a54802b 0x81a010c02b036e 0x8439583af0b46 0x174040872d0876))) (q (q (w 0x4d4400869b0d1e 0x242c2fb844910ae 0x1ce439d85290fa6 0x164425c84770e5e) (w 0x92010c00109fa 0x1cb442382cf07f2 0x112402e82310e76 0x8c406040258e66)) (q (w 0x8439780250e56 0xc0088591002a 0x1ca400885990002 0x4455a8002802b) (w 0x1482008c6ef002a 0x163c229805d011a 0x2a00ac5970e5e 0x73c0e8872b00ba))))) (q (q (q (q (w 0x1cb442385bb0566 0x1cbc00a847313b6 0x165425c83050002 0x1f4c40086410b2e) (w 0xc008858f0e76 0x1a84046872e8017 0x56229805d0a42 0x40ab80ad03d9)) (q (w 0x6dc1ed872c8043 0x174040833902fa 0x1f4c2da845301b2 0x17dc347890b0d52) (w 0x19bc012c65d114e 0x439a8015023a 0x1ccc39d865d114e 0xc008800b0b2a))) (q (q (w 0x6dc53b400b8b1e 0x1b5c01587f508ca 0x22d4305859a802b 0x8e00082e30046) (w 0xae3e9880100bd 0x1cb42b28a290c09 0xac2c987390e76 0x54395806b0046)) (q (w 0x1a3c02e80d90102 0x1f4c2fb84530b6a 0xc25c84770016 0x55c0f640158022) (w 0x5ea015c0010047 0x4400a84750f8a 0x15ac3f940158016 0xbe1e989db116a)))) (q (q (q (w 0x1cb201bc1cf0001 0xdc0f4403983c2 0xbe23980f5005e 0x164c39d8025022d) (w 0x1ccc39a866f0e5e 0x407a865d114e 0x440058015005e 0xe1c29940158006)) (q (w 0x1cec39781350e5a 0x200425c84fd0e72 0x962cc85910fa6 0x124c39c8a3b0e75) (w 0x164449c89d1074e 0x242c34d802508ea 0x1cac0108038805f 0x1f4c31b80250e72))) (q (w 0x540058003005e 0x166411140118022 0xc0058011002a 0x60c0f7820e8007) (w 0x90c06780ad126a 0xb82ae 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,86869136375839),(2,2434166483349640330912404716552239),(3,1135039063265132714),(4,1761313),(5,129207314800823),(7,9298276030113962606706),(9,1058472921126355058),(11,886440030163260538310246670383),(12,139103254601761),(13,12215107616),(15,86866720645152),(17,128655142633519),(19,13825605679),(20,118208171581585),(21,15704973466),(22,1396215945881862182),(24,106393515609127175525621792),(25,15054128499941815476256),(26,12281856078),(29,6937198172229635205747202488721430),(33,8855446079908441407601),(34,8486488673287744471087),(35,1040398040282357815),(42,118208171556978),(50,100615649935474),(59,12618689958979406848022),(60,12765664862997775466522),(63,9298276034515498328114),(65,1013430324963827857),(66,103371201321300480488038422),(68,111230030490288337657274415),(71,106394770402116380348047392),(76,405339361438154758),(78,10671595675),(79,1139530565176533085),(80,1286299),(82,14698127515),(83,1302683),(85,14698143899),(93,9335169517163748450336),(97,123704722202671),(101,12685058205),(102,725166959570427995),(103,15772000427),(108,157232310509594),(109,238046415151126),(110,157232243359766),(112,12214525975),(116,10604478497),(118,10604380193),(119,1035951070201561121),(123,1080987069696368672),(124,53332220174353),(137,12617859226),(141,103366039781530),(144,12617924762),(149,100066833784879),(152,8855085730906832756774),(154,309521584070644009649404862496),(156,11946770586),(163,136345280888854),(168,103372308198056930239504439),(171,1499315),(172,12684992669),(175,1008910230916923488),(176,8670992152169519923359),(178,15705202735),(182,128654404575279),(183,1540266),(193,12282282134),(196,103364831731866),(199,14429716639),(201,166029477404710),(203,69521278336098901424799831),(211,14698496188),(218,9298276025714439249980),(220,1135031363327942770),(223,1482909),(226,513438948245471272),(227,1540347079158325279),(228,544992185599582255),(230,12684951709),(233,12617965722),(234,12282388594),(241,1135006074090520730),(246,128654807089199),(248,1017933926738837618),(249,9298217421740719144992),(251,128653196148783),(252,120960977551517),(256,15033663521),(257,1396146674501730326),(258,1396146124410372118),(260,1022417732069671027),(262,12655011426750351990831),(272,120409141018783),(273,136354878718135),(274,136345952157728),(280,128657558978607),(281,14765744343),(284,132506923581613),(286,127008291610783),(287,15168364658),(294,14429905055),(295,16644849778),(299,139098959634589),(300,120408470012063),(305,1058466873409642653),(312,8302025743848803926161),(313,1540297598853333023),(316,1734183115005916078102),(338,36574212297355938035589142),(348,8892393607402762928297),(349,15772377202),(352,11142342353119804121105),(362,517963990832963606),(364,123159195148321),(365,614085967374745421759193399328),(372,8634071641874446803142),(377,1630361895557537869),(383,1135030266030686301),(391,183623744045126),(399,69521499170054398707884074),(409,1058472921126330575),(412,1035928531555762223),(415,1013424829015400495),(418,1013424829016293409),(420,9150666047629633970208),(429,9298239990316390899800),(433,1017933926604423282),(440,2066283055127843823638),(453,15533140412437671641110),(461,1540279456911376406),(473,66528171712567),(478,4464621029226292109350),(485,557135886064202096774431907871),(490,126457998663727),(494,1558296054712647754),(506,100949475338882491699814433),(516,1040455772025569327),(521,120410952949874),(527,8523413693780991590447),(539,614088083216754554153208496160),(545,12987016787981905428497),(554,53332488683552),(567,129208120270962),(569,15436898419),(570,15705333875),(572,704545),(575,111230030490288337657126959),(578,1288055334098952214),(583,63473070155292609173970966),(589,36573880323514957748928556),(600,47834259308566),(602,563016481593032760),(606,108207494967663784778072111),(624,131955220553809),(635,100615985537169),(657,1843312),(664,13651153627726985224245),(678,927842139223859247),(700,76171182054775547482611744),(710,3221610538),(719,13651153631026661179442),(722,12322834916638464802895),(726,224853617901608),(730,3514655),(732,995357646566129743),(738,3383583),(752,74962256289213462840000544),(754,16644489273),(762,3449143),(763,420),(764,3547447),(771,9298239996920775581728),(774,4169401060405654708298),(776,1117024664017289248),(786,3514703),(793,5369356358),(794,12618554848791562485782),(795,3514711),(800,3514715),(801,1085496717980950733),(810,7018560508610361091499881717309471),(814,416),(815,3449191),(823,128658296430691),(824,15032655903),(826,1058472920589369458),(839,3449203),(840,126458200178759),(874,871585959134110393705056444448),(889,117659959279639),(910,1008927825250754704),(936,136354475982937),(967,15033679905),(981,563016481593065532),(989,66194370657973198062354454),(1001,428),(1002,30238650351638),(1004,16644513965),(1006,120960977617055),(1007,1504264404458922058),(1008,1040440377856114857),(1015,927828387811295254),(1016,157236672782367),(1020,132506184548448),(1024,3514721),(1044,1058466322378367130),(1045,287),(1048,56628540211247),(1049,3547439),(1059,1135026959375073312),(1066,1139534415481421978),(1068,4612194978516896579613),(1069,74962256289213462838968352),(1072,1058472920119394418),(1078,123709756620959),(1081,69519949954279140380377110),(1086,53332220182560),(1100,16979836961),(1103,120410617757855),(1107,3416427),(1113,11437526317885521584175),(1114,129207382008015),(1116,76171477202666979987226711),(1118,1035946125889749142),(1137,1013413832088191132),(1140,1288059733152104479),(1145,29319698144468883111936022),(1153,432),(1154,1085494518957400233),(1155,106390084321065885076029457),(1156,16174530593),(1157,413),(1158,14161477815),(1160,508960090113040416),(1161,126458200178762),(1162,56630687948874),(1163,53332488618016),(1172,8671005660219488985293),(1177,2080587798),(1178,129207314800791),(1182,990912328974418034),(1190,1040449725315407986),(1194,986406526230118514),(1195,9298240006267967471818),(1199,1396198901304148006),(1200,123707340349597),(1211,311),(1240,123709756686493),(1248,103916131229846),(1259,118761685950623),(1285,100616052662426),(1290,986406529786921110),(1325,114363102445643),(1327,986406529988247702),(1328,1135011021960085660),(1372,1040455773099507878),(1398,729175),(1404,100616052662429),(1414,123155906789409),(1454,131951059410991),(1460,1013430876397371481),(1514,109412398870107956041179215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2538828 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x262001c0030ddd 0x1f7c319800d051e 0x2c3439780af0642 0x1cd406e83d308f2) (w 0x1f4c31285b50e52 0x461d98738801b 0x19c200ac8990005 0x11e400880030b2e)) (q (w 0xfb2010c7050006 0x18cc16383930b72 0x1cbc05284e10fbe 0x1cd4394800d161a) (w 0x3623c87d30c4a 0x732012c0e90005 0xc3c09082870fc2 0x7e42cf82c7036e))) (q (q (w 0x26c420c8739069a 0x340128597014a 0x1f4c2fb86250d1e 0x5400187290e76) (w 0xea432a400d8042 0x11e427083f50b4a 0x1ce200ac7350e52 0x54397859704e6)) (q (w 0x18dc312872d06aa 0x3423c87d30c82 0x3600189090006 0x29448a82c70089) (w 0x11e40778b0d0e52 0x941ea89b0802b 0x340108003002a 0x18c01d40158002)))) (q (q (q (w 0x2423c87d30c6e 0x3400a878f0b2e 0x1e3c001400d8006 0x7e41718164802b) (w 0x401289b10832 0xc5a017c015001a 0x53c265858d067e 0x119428c81b70272)) (q (w 0x102423a85f70d1e 0x12c414387d50102 0x1b4000872d06aa 0x3401784790e0a) (w 0xf2a01bc0150006 0x11e40068287068a 0x6dc3f040398006 0xee232810d0a32))) (q (q (w 0xec24881270219 0x74c0ac80cb0072 0x1cb41aa85f70d1e 0xbc00a8025006e) (w 0x94050800308f2 0xfcc5b48634806f 0xb1c03c83dd01a2 0x39c1a0892912ae)) (q (w 0x190431b84730012 0x1b2423c83550fa6 0x28409c814f0582 0x240c419873502ae) (w 0x118a01cc0010e5a 0x296c03c403b85d2 0xec1d382d501a2 0x39c1a083cb050e))))) (q (q (q (q (w 0x3b423c87d30c82 0x94010872d0072 0xdc00680150b26 0x1422001c02f0006) (w 0x166400a400d8366 0x1cba001c6ef0006 0x1cd200ac7290062 0x1632010c0730086)) (q (w 0x9c0004025829e 0x13841d888f2805f 0xe34397869101c2 0x9601281128063) (w 0xa439a823d0029 0x1cac00187d31002 0x1cec42c872e802b 0x3dc00a40378e52))) (q (q (w 0xc43954015805e 0x5600a80030042 0x1cd42a680370dbd 0x542c780030002) (w 0xfcc45a872c802b 0x22422189070e66 0x19fc3e988010d92 0x1cec397801d1216)) (q (w 0x542c780010e6a 0x2c01540158006 0x6600c80028017 0x1cbc1d8860d0e51) (w 0x227c3ee82c707e6 0x39423c8735009a 0x1cba010c00301ce 0x18dc23c8009010a)))) (q (q (q (w 0x39c072805d0fa6 0xb6400a80030042 0x802010c0150006 0xc0108031813a) (w 0x863088015802a 0xde00180731429 0x5e23a841f002d 0x1b24012809f0885)) (q (w 0x20042cd801d16ba 0xc00080370fa6 0x1cbc39a8021002a 0x1cac1d987048043) (w 0x29c00a87390042 0x2c16d40218006 0x11dc1d783491222 0x88c39787390e56))) (q (q (w 0x54001824d0e6a 0x2e00180a70042 0x18343b587ab02bd 0x1f7416383f30e52) (w 0x1341008751113e 0x2400a822104a2 0x2c073803101ca 0x1d441c540218006)) (q (w 0x5400480210bee 0xc407380e500ba 0xb6439a800b0006 0x1654005c00b0006) (w 0xa417f8224802b 0x863e988010daa 0x96397823d0b22 0x190c21a838113ad)))))) (q (q (q (q (q (w 0x862c880210466 0x1cc01081651179 0x9c014802508e6 0x164400540218e5e) (w 0x1cac07087ba804b 0x5400580210ea2 0x22e2014c0010006 0x1d4439580290b22)) (q (w 0xc00a800b0042 0x12d43fc40298002 0x843a880290ed6 0xc00080150bca) (w 0x1d4445c40218016 0x16440f140298e56 0x74c038854d1382 0x2c001800102ae))) (q (q (w 0x270408d40218042 0x7438e80e4806f 0x24d417188b5034e 0x1cb409a873a8073) (w 0x13f42ca872f0e72 0x2c01080390972 0xa01cc0250006 0x1cc52f403b803a)) (q (w 0xf6000800302ca 0x1201fc0730005 0x1cec4238531056e 0x1cc4399866f097a) (w 0x1a3c32f872f0e0a 0x11d420f854f0bee 0xedc0d0849a800b 0x245c418853105e6)))) (q (q (q (w 0x1cec42386c9019a 0x1cc4399866f097a 0x1cbc38287390e5a 0x229c2fb868f0cbe) (w 0x39400280418cba 0x164401d803d007e 0x13f40018001083e 0xe423a800b0042)) (q (w 0xee02581ec800b 0x201ec0390002 0xc542ca807f0812 0x7b40b281b7113e) (w 0xe423a800b0002 0xfe0018021004a 0x540208305086d 0xf4072801d007e))) (q (q (w 0x4002872b004a 0x1601c80210006 0x88a00ac0710005 0x33c0868209120a) (w 0x74c0ab89c10272 0x8c0058595002a 0xc05380050002 0x12a4006810c800b)) (q (w 0x132441481bf0696 0x964100889f019e 0x4013804b009a 0x1407380e50016) (w 0x64014400d8006 0x2c2ca80050012 0x140738a0b001a 0xd2c15c400d8006))))) (q (q (q (q (w 0x6cc44f88290992 0x5418f8196802b 0x13410081bf021a 0x4e40a780710e0a) (w 0x11cc11c80270096 0x11e40058001001a 0xc00280e701ca 0x642ca8028801b)) (q (w 0x2400682310016 0x39c5058001000a 0xc0188003000a 0xc00282d9000a) (w 0x2e07f818e800b 0x360028003005e 0x5601380ff01c9 0x2ae44894019809a))) (q (q (w 0x5840f181090256 0x215407f80e50096 0x3400c889f058e 0x9c0018001000a) (w 0x1c400a40198002 0x1400180010032 0x662c98004802b 0x94400c85970369)) (q (w 0x5400280ff0312 0x5600080270006 0x1cac38285970021 0x3f457c8005001a) (w 0x360028003002a 0x133c00384eb14c1 0x1632003c13902de 0x64003814f0186)))) (q (q (q (w 0xccc239801d0002 0x1da003c003000a 0xb8c436401581c2 0x5200cc0050006) (w 0x643e986370b2e 0x34003872b000a 0x63c008872a800f 0x1c07e85970e0a)) (q (w 0x238a003c003000a 0x258403880cf1382 0x1c0ab81d30272 0x12003c0050006) (w 0xec072400d8b2e 0x4001800501fe 0x148a00ac007005e 0x17dc32f8597002e))) (q (q (w 0x1400a80070002 0x340088704800b 0xda002c0050e56 0x49c3ec822d02da) (w 0x1c40c1820f0672 0x1c002800d02ae 0xc05380030002 0x16237823e8007)) (q (w 0x1e3c2c785e510b6 0x36c31c40078006 0x1bbc20482870736 0x1cac001800108de) (w 0x343c785e0801b 0x163c00386f30ea2 0xdc2003c5910f1e 0x1c1439880610232))))))) (q (q (q (q (q (q (w 0x164c003400d8dde 0xc237824e800f 0x17404080648023 0xc000848501b2) (w 0x442c98222802b 0x52003c58f000e 0x1fbc00040159056 0x14379878f002f)) (q (w 0x19d413840198006 0x29420c826306c6 0x11bc07380e901da 0x6400b80030026) (w 0x1600180050de6 0x191c0b885ad0065 0x4642e2887304f2 0x1fc410d821700c2))) (q (q (w 0x1ca439d8731001a 0x1e3c377872f0e0a 0x5e00280070002 0x5c42fa81c50409) (w 0x46443985c904f2 0x86c030821711d2 0x1bbc3828731001a 0x3600280010006)) (q (w 0x66398820d02a1 0x11e438285970e72 0x1400b800d0012 0x6e448640058002) (w 0xc0ea846f10c2 0x1400a86ee801b 0x51a00ec78f002f 0x34377869100c6)))) (q (q (q (w 0x1423c8009000e 0x1600b801d0b2e 0x1e3c394801f0e09 0x123c31b81c6800f) (w 0x1ce400183b50fa6 0x1c1437985970bca 0x1c00d800908f2 0x53c00740078dde)) (q (w 0x13645ea84c308ca 0x2400a400d859e 0x24ca007c6ef000e 0x204377872b00c6) (w 0x14003800f0056 0x1e1f9893c800b 0x2430380ab122e 0x3e001858f09c2))) (q (q (w 0x7c44aa81b712bd 0x165400740158156 0x1ca44888734801f 0x1cbc39c83c10012) (w 0x11540558006802f 0x16440048003108e 0x3c39c83c1002e 0x7ca003c72f000a)) (q (w 0x1c39583b10b1e 0x1cb2004c72f0006 0x80412b835b0576 0xc2ca800901ce) (w 0x1c39583b1000a 0xec443e40098e5e 0x2740fb400f8e5e 0x5e00180010402))))) (q (q (q (q (w 0x5c007859509c1 0x1c39580050012 0x11c00c40098e5e 0x1cac1d880090e72) (w 0x1c14000872f000e 0x4c2007c597000f 0x1cc408c84950016 0xc00084130026)) (q (w 0xaec009401d8e6a 0x400e872b0032 0x1c1439480050006 0x16640078739000e) (w 0x2c23f4019800e 0x164c39d890b0cfe 0xa92005c7330002 0x2c39580e1076a))) (q (q (w 0x1c1439480050006 0x3c39c85e5000e 0x1e00385990032 0xc055807100c9) (w 0x80405d808e8017 0x3e440086c909ee 0xf04126872b0fa6 0x1439780090e72)) (q (w 0xce2004c0070e52 0x4005801300e2 0x22005c00303aa 0x20c396400f8b26) (w 0x3c39d847f001a 0x1ccc0ea87290e6a 0x1974453890b0cfe 0x2400585970006)))) (q (q (q (w 0x16640008007000a 0x2ac3dd40058012 0x1ce408c83bc800f 0x2638287350e62) (w 0x1418280350035 0xed4023400b8006 0x11c382400d8e56 0xc0028305006a)) (q (w 0x1e3c2cb8739076a 0x22007c00b08f2 0x11e4000800f0b32 0xc0028305006a) (w 0x26005878f0b2e 0x1cbc0708007108d 0x163c182803515da 0x244a6872b0b2e))) (q (q (w 0x2532003c003000a 0x1c39c800d0006 0xc1401a80090e0a 0xaea003c003000a) (w 0x165c39785790006 0x24002858f0b2a 0x1cac0db802c8017 0x4055801503da)) (q (w 0xc1401a87050012 0x1cba006c003000a 0x3e2c785970af2 0x3c08c89770019) (w 0xc1401a87050e62 0x1c00584710002 0xc00280090b2a 0x1cac05380548017)))))) (q (q (q (w 0x1ce448185f91166 0xc18280350e0a 0x2c00487310002 0xb62003c005000e) (w 0x1400380110b2e 0x11c39c400b8012 0x2bb400580170b2e 0xd4003870508f2)) (q (w 0x140048003060a 0x7140d181928013 0x80c39a81db0436 0x20cc2fc8595005a) (w 0x4640e489030e72 0x407080090e62 0xd4003870508f2 0x18005060a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u7 := (R u71 Z300 71)
  have u9 := (R u73 Z406 73)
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
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2538828 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z1364 u59 59),Z2337,Z3596⟩,⟨Z618,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨Z818,(R u98 Z1948 98),(R (R Z2880 u55 55) u64 64),Z3980⟩,⟨(R u82 Z1108 82),(R u98 Z2154 98),(R u128 Z3218 128),Z4164⟩⟩,⟨⟨(R u71 Z346 71),(R u12 Z1410 12),Z2364,Z3683⟩,⟨(R u73 Z650 73),Z1789,Z2665,Z3861⟩,⟨(R Z941 u17 17),Z2019,(R (R Z2961 u123 123) u125 125),Z4059⟩,⟨Z1185,(R (R Z2219 u111 111) u123 123),Z3319,Z1185⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1478,(R u63 Z2396 63),Z3739⟩,⟨Z717,(R u98 Z1836 98),(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R u82 Z998 82),Z2046,Z2998,Z4105⟩,⟨(R (R Z1256 u9 9) u17 17),(R u12 Z2242 12),Z3439,(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨(R u12 Z518 12),Z1532,(R u128 Z2480 128),Z3789⟩,⟨(R u71 Z755 71),Z1886,Z2768,Z3949⟩,⟨(R Z1048 u17 17),(R u73 Z2094 73),(R u128 Z3114 128),Z4131⟩,⟨(R u18 Z1299 18),(R Z2300 u61 61),Z3524,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1375,Z2342,Z3633⟩,⟨Z626,Z1751,Z2636,Z3832⟩,⟨(R u82 Z907 82),(R Z1979 u55 55),(R Z2908 u119 119),Z4039⟩,⟨(R u82 Z1119 82),(R u98 Z2163 98),(R Z3228 u125 125),(R u82 Z1119 82)⟩⟩,⟨⟨(R u71 (R (R Z352 u67 67) u69 69) 71),(R (R Z1443 u76 76) u96 96),Z2371,Z3691⟩,⟨(R u73 Z657 73),Z1799,Z2679,Z3873⟩,⟨Z961,Z2027,Z2966,(R (R Z4067 u32 32) u96 96)⟩,⟨Z1211,Z2224,Z3325,Z1211⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R (R Z1496 u95 95) u125 125),(R u63 Z2402 63),Z3759⟩,⟨Z721,Z1854,Z2736,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u82 Z1009 82),Z2055,(R Z3015 u114 114),Z4111⟩,⟨(R u73 Z1264 73),Z2254,Z3463,(R u73 Z1264 73)⟩⟩,⟨⟨Z529,Z1536,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3799⟩,⟨(R u12 Z778 12),(R (R Z1903 u69 69) u97 97),Z2782,Z3959⟩,⟨Z1064,Z2102,(R Z3121 u123 123),Z4137⟩,⟨(R u82 Z1319 82),(R Z2324 u111 111),Z3542,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z249,(R (R Z1392 u95 95) u123 123),Z2354,Z3642⟩,⟨Z633,Z1765,(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨Z922,(R u71 Z1988 71),Z2932,Z4045⟩,⟨(R (R Z1153 u7 7) u55 55),Z2174,(R u128 (R u127 Z3292 127) 128),(R (R Z1153 u7 7) u55 55)⟩⟩,⟨⟨(R Z378 u7 7),Z1452,Z2379,Z3718⟩,⟨Z674,(R u34 Z1803 34),Z2683,Z3878⟩,⟨(R (R Z969 u67 67) u81 81),Z2033,Z2972,(R (R Z4073 u32 32) u96 96)⟩,⟨Z1218,(R u12 Z2230 12),Z3333,Z1218⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1500,(R Z2458 u64 64),Z3764⟩,⟨Z725,Z1867,(R Z2749 u119 119),Z3913⟩,⟨Z1025,Z2067,Z3086,Z4115⟩,⟨(R u73 Z1273 73),(R Z2275 u76 76),Z3488,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 Z550 73),(R u63 Z1568 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3805⟩,⟨Z786,(R u34 Z1916 34),Z2789,Z3969⟩,⟨(R u18 Z1077 18),(R u34 Z2119 34),(R (R Z3198 u61 61) u64 64),Z4154⟩,⟨(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3560,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1398,Z2359,Z3665⟩,⟨(R Z643 u9 9),(R Z1770 u33 33),Z2654,Z3854⟩,⟨Z935,Z2011,(R (R Z2938 u59 59) u61 61),(R (R Z4050 u32 32) u96 96)⟩,⟨(R u71 Z1161 71),(R Z2193 u59 59),(R u128 (R u127 Z3298 127) 128),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z386 71),(R Z1469 u61 61),(R u63 Z2388 63),Z3724⟩,⟨Z701,(R u98 Z1826 98),Z2700,Z3883⟩,⟨(R u18 Z974 18),Z2042,(R Z2990 u50 50),(R (R Z4077 u32 32) u96 96)⟩,⟨Z1236,(R u12 Z2236 12),Z3341,Z1236⟩⟩,⟨⟨(R u73 Z492 73),Z1509,(R u128 Z2473 128),Z3774⟩,⟨(R Z748 u7 7),(R Z1875 u33 33),Z2755,Z3940⟩,⟨Z1038,(R (R Z2088 u9 9) u33 33),(R (R Z3096 u59 59) u64 64),Z4124⟩,⟨Z1288,Z2285,Z3496,Z1288⟩⟩,⟨⟨(R u12 Z573 12),(R u63 Z1573 63),Z2597,Z3813⟩,⟨(R u12 Z795 12),(R u98 Z1936 98),(R Z2804 u114 114),Z3975⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),(R u128 Z3214 128),Z4158⟩,⟨Z1343,Z2332,Z3579,Z1343⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z1366 u59 59),Z2338,Z3613⟩,⟨Z620,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R (R Z829 u76 76) u96 96),Z1955,(R (R Z2881 u55 55) u64 64),(R (R Z4019 u32 32) u96 96)⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),(R u128 Z3219 128),Z4167⟩⟩,⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),(R u12 Z1414 12),Z2365,Z3684⟩,⟨(R u73 Z651 73),(R (R Z1794 u67 67) u97 97),(R Z2670 u50 50),Z3864⟩,⟨Z948,Z2020,(R Z2963 u125 125),Z4061⟩,⟨Z1186,(R (R Z2221 u111 111) u123 123),Z3321,Z1186⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1490,(R u63 Z2398 63),Z3745⟩,⟨Z718,(R u98 Z1837 98),(R (R Z2724 u55 55) u61 61),Z3897⟩,⟨(R u82 Z999 82),Z2047,Z3001,Z4108⟩,⟨(R (R Z1259 u9 9) u17 17),(R u12 Z2243 12),Z3445,(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨(R u12 Z519 12),Z1533,(R Z2483 u111 111),Z3791⟩,⟨(R u71 Z761 71),Z1892,(R Z2776 u50 50),Z3951⟩,⟨Z1051,Z2096,(R u128 Z3115 128),Z4132⟩,⟨(R u18 Z1303 18),(R Z2302 u61 61),Z3536,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1388 u95 95),Z2343,Z3635⟩,⟨Z627,Z1754,(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R u82 Z910 82),(R (R Z1982 u7 7) u55 55),Z2912,Z4040⟩,⟨(R u82 Z1120 82),Z2166,(R u63 Z3246 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z353,(R (R Z1445 u76 76) u96 96),Z2376,Z3697⟩,⟨Z660,(R u34 Z1800 34),Z2680,Z3874⟩,⟨(R (R Z964 u67 67) u81 81),Z2028,Z2968,(R (R Z4068 u32 32) u96 96)⟩,⟨Z1212,Z2226,Z3327,Z1212⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1497 u95 95) u125 125),Z2435,Z3760⟩,⟨Z722,Z1855,Z2745,Z3906⟩,⟨(R u82 Z1011 82),Z2056,(R Z3016 u114 114),Z4112⟩,⟨Z1265,Z2255,Z3464,Z1265⟩⟩,⟨⟨Z530,(R Z1548 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3800⟩,⟨Z781,(R (R Z1904 u69 69) u97 97),Z2783,Z3960⟩,⟨(R (R Z1070 u69 69) u81 81),(R u73 Z2103 73),Z3177,Z4139⟩,⟨(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3543,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z261,(R (R Z1393 u95 95) u123 123),Z2356,Z3644⟩,⟨Z634,Z1766,Z2647,Z3840⟩,⟨Z924,(R u71 Z1991 71),(R (R Z2933 u59 59) u61 61),Z4046⟩,⟨(R (R Z1154 u7 7) u55 55),Z2179,(R u128 (R u127 Z3293 127) 128),(R (R Z1154 u7 7) u55 55)⟩⟩,⟨⟨(R u71 Z382 71),Z1453,Z2380,Z3719⟩,⟨Z677,(R u34 Z1810 34),Z2692,Z3880⟩,⟨Z970,Z2039,Z2977,(R (R Z4074 u32 32) u96 96)⟩,⟨Z1227,Z2231,Z3335,Z1227⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1506,(R Z2459 u64 64),Z3765⟩,⟨Z736,Z1868,(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨Z1027,Z2070,(R (R Z3092 u59 59) u64 64),Z4118⟩,⟨Z1274,Z2276,Z3489,Z1274⟩⟩,⟨⟨(R u73 Z551 73),(R u63 Z1569 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3806⟩,⟨(R u12 Z788 12),(R u34 Z1917 34),(R Z2800 u114 114),Z3970⟩,⟨(R u18 Z1081 18),(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64),Z4155⟩,⟨(R u82 Z1331 82),Z2329,Z3572,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),(R u12 Z1402 12),Z2361,Z3670⟩,⟨(R u73 Z645 73),Z1777,Z2655,Z3858⟩,⟨Z936,Z2013,Z2948,Z4053⟩,⟨(R u71 Z1167 71),(R Z2195 u59 59),(R u128 (R Z3316 u96 96) 128),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z387 71),(R Z1470 u61 61),(R u63 Z2390 63),Z3733⟩,⟨Z707,(R u98 Z1827 98),Z2706,Z3884⟩,⟨(R u18 Z983 18),Z2043,Z2994,(R (R Z4078 u32 32) u96 96)⟩,⟨Z1239,(R u12 Z2239 12),Z3393,Z1239⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z1510,Z2474,Z3784⟩,⟨(R Z749 u7 7),(R Z1877 u33 33),Z2756,Z3944⟩,⟨Z1039,(R (R Z2089 u9 9) u33 33),(R u128 Z3109 128),Z4127⟩,⟨(R u18 Z1290 18),Z2294,Z3500,(R u18 Z1290 18)⟩⟩,⟨⟨(R u12 Z575 12),(R u34 Z1719 34),Z2598,Z3816⟩,⟨Z805,(R u98 Z1937 98),(R Z2805 u114 114),Z3976⟩,⟨(R u18 Z1094 18),(R u98 Z2145 98),(R u128 Z3215 128),Z4160⟩,⟨Z1344,Z2333,Z3589,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z1367 u59 59),Z2339,Z3620⟩,⟨Z621,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1958,(R (R Z2883 u55 55) u64 64),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z1113 82),(R u98 Z2158 98),Z3222,(R u82 Z1113 82)⟩⟩,⟨⟨(R u71 (R (R Z348 u67 67) u69 69) 71),Z1424,Z2368,Z3686⟩,⟨Z654,(R (R Z1795 u67 67) u97 97),(R Z2671 u50 50),Z3866⟩,⟨Z950,Z2021,(R (R Z2964 u123 123) u125 125),Z4063⟩,⟨Z1189,(R (R Z2222 u111 111) u123 123),Z3323,Z1189⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1494 u95 95),(R u63 Z2399 63),Z3756⟩,⟨Z719,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z3901⟩,⟨(R u82 Z1000 82),Z2052,Z3007,Z4109⟩,⟨(R (R Z1260 u9 9) u17 17),Z2250,Z3460,(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨(R u12 Z521 12),Z1534,Z2488,Z3793⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1900 u69 69) u97 97),(R Z2778 u50 50),Z3952⟩,⟨Z1053,(R u73 Z2097 73),(R u128 Z3116 128),Z4135⟩,⟨(R u18 Z1306 18),Z2307,Z3538,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1389 u95 95) u123 123),Z2344,Z3639⟩,⟨Z628,Z1763,(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1983 u7 7) u55 55),Z2920,Z4041⟩,⟨Z1129,Z2170,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1129⟩⟩,⟨⟨(R Z375 u7 7),(R (R Z1446 u76 76) u96 96),Z2377,Z3706⟩,⟨(R u73 Z663 73),(R u34 Z1801 34),Z2681,Z3875⟩,⟨(R (R Z966 u67 67) u81 81),Z2030,Z2969,(R (R Z4069 u32 32) u96 96)⟩,⟨Z1214,Z2228,Z3328,Z1214⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1498 u125 125),Z2450,Z3762⟩,⟨Z723,Z1860,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨Z1021,Z2064,(R Z3017 u114 114),Z4113⟩,⟨(R u73 Z1267 73),Z2257,Z3465,(R u73 Z1267 73)⟩⟩,⟨⟨Z531,(R Z1552 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3801⟩,⟨(R u12 Z782 12),(R u34 Z1906 34),Z2787,Z3964⟩,⟨(R (R Z1072 u69 69) u81 81),(R u73 Z2106 73),Z3194,Z4140⟩,⟨(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3553,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z287,Z1394,Z2357,Z3651⟩,⟨Z638,(R Z1768 u33 33),Z2652,Z3847⟩,⟨Z926,(R u71 Z1997 71),(R (R Z2934 u59 59) u61 61),Z4048⟩,⟨(R (R Z1155 u7 7) u55 55),Z2185,(R u128 (R u127 Z3295 127) 128),(R (R Z1155 u7 7) u55 55)⟩⟩,⟨⟨(R u71 Z383 71),Z1455,Z2381,Z3721⟩,⟨Z680,(R u34 Z1811 34),(R Z2697 u114 114),Z3881⟩,⟨(R u18 Z971 18),Z2040,Z2978,(R (R Z4075 u32 32) u96 96)⟩,⟨(R Z1230 u96 96),(R u12 Z2233 12),Z3337,(R Z1230 u96 96)⟩⟩,⟨⟨(R u73 Z455 73),Z1507,(R Z2460 u64 64),Z3771⟩,⟨(R Z746 u7 7),Z1872,(R (R Z2752 u119 119) u125 125),Z3916⟩,⟨Z1032,Z2076,(R (R Z3093 u59 59) u64 64),Z4119⟩,⟨(R u73 Z1277 73),Z2281,Z3493,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 Z554 73),(R u63 Z1571 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3808⟩,⟨(R u12 Z790 12),(R u34 Z1922 34),(R Z2801 u114 114),Z3971⟩,⟨(R u18 Z1083 18),(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64),Z4156⟩,⟨(R u82 Z1332 82),Z2330,Z3575,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u71 Z335 71),Z1403,Z2362,Z3680⟩,⟨Z647,Z1778,Z2656,Z3859⟩,⟨Z937,Z2014,(R (R Z2959 u123 123) u125 125),Z4055⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2196 u59 59),Z3317,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u71 Z388 71),(R Z1471 u61 61),(R u63 Z2392 63),Z3735⟩,⟨Z709,(R u98 Z1828 98),Z2710,Z3885⟩,⟨(R u18 Z985 18),Z2044,Z2995,Z4103⟩,⟨Z1242,Z2240,Z3397,Z1242⟩⟩,⟨⟨Z512,Z1519,(R u128 Z2475 128),Z3786⟩,⟨(R Z750 u7 7),Z1880,Z2762,Z3945⟩,⟨Z1043,Z2091,(R u128 Z3110 128),Z4128⟩,⟨(R u18 Z1293 18),(R Z2297 u61 61),Z3506,(R u18 Z1293 18)⟩⟩,⟨⟨(R u12 Z584 12),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2604,Z3823⟩,⟨Z807,(R u98 Z1942 98),Z2859,Z3977⟩,⟨(R u82 Z1103 82),(R u98 Z2148 98),(R u128 Z3216 128),Z4161⟩,⟨Z1355,Z2335,Z3591,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z1370,Z2341,Z3632⟩,⟨Z622,Z1746,Z2623,Z3831⟩,⟨(R u82 Z906 82),Z1959,(R (R Z2884 u55 55) u64 64),Z4038⟩,⟨(R u82 Z1115 82),(R u98 Z2160 98),Z3223,(R u82 Z1115 82)⟩⟩,⟨⟨(R u71 (R (R Z349 u67 67) u69 69) 71),Z1429,Z2370,Z3688⟩,⟨(R u73 Z656 73),(R (R Z1796 u67 67) u97 97),(R Z2673 u50 50),Z3868⟩,⟨Z952,Z2025,Z2965,Z4064⟩,⟨Z1192,Z2223,Z3324,Z1192⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1495 u95 95) u125 125),(R u63 Z2401 63),Z3758⟩,⟨Z720,Z1852,Z2733,Z3902⟩,⟨(R u82 Z1007 82),Z2053,(R Z3013 u114 114),Z4110⟩,⟨Z1262,Z2252,Z3462,Z1262⟩⟩,⟨⟨(R u12 Z522 12),Z1535,Z2499,Z3794⟩,⟨Z777,(R (R Z1901 u69 69) u97 97),Z2781,Z3957⟩,⟨Z1058,(R u73 Z2100 73),Z3117,Z4136⟩,⟨(R u82 Z1316 82),(R (R Z2323 u111 111) u125 125),Z3540,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1390 u95 95) u123 123),Z2345,Z3641⟩,⟨Z632,Z1764,(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨Z917,(R (R Z1984 u7 7) u55 55),Z2922,Z4044⟩,⟨(R Z1151 u55 55),Z2172,(R u128 (R u127 Z3291 127) 128),(R Z1151 u55 55)⟩⟩,⟨⟨(R Z377 u7 7),Z1447,Z2378,Z3716⟩,⟨Z671,(R u34 Z1802 34),Z2682,Z3876⟩,⟨(R (R Z967 u67 67) u81 81),Z2031,Z2971,(R (R Z4070 u32 32) u96 96)⟩,⟨Z1215,Z2229,Z3331,Z1215⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R (R Z1499 u95 95) u125 125),(R Z2456 u64 64),Z3763⟩,⟨Z724,Z1866,(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨Z1023,Z2065,Z3071,Z4114⟩,⟨Z1268,(R Z2273 u76 76),Z3467,Z1268⟩⟩,⟨⟨Z532,(R u63 Z1566 63),Z2525,Z3803⟩,⟨(R u12 Z784 12),(R u34 Z1910 34),Z2788,(R (R Z3966 u32 32) u96 96)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u73 Z2109 73),Z3196,Z4153⟩,⟨(R u82 Z1328 82),(R Z2327 u125 125),Z3559,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z288,(R u12 Z1397 12),Z2358,Z3661⟩,⟨(R Z639 u9 9),(R Z1769 u33 33),Z2653,Z3848⟩,⟨Z934,(R (R Z2005 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4049⟩,⟨(R u71 Z1158 71),(R Z2191 u59 59),(R u128 (R u127 Z3296 127) 128),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z384 71),Z1464,(R u63 Z2385 63),Z3722⟩,⟨Z681,(R u34 Z1813 34),(R Z2699 u114 114),Z3882⟩,⟨(R u18 Z972 18),Z2041,(R Z2989 u50 50),(R (R Z4076 u32 32) u96 96)⟩,⟨Z1235,Z2235,Z3339,Z1235⟩⟩,⟨⟨(R u73 Z491 73),Z1508,(R Z2461 u64 64),Z3773⟩,⟨Z747,(R Z1874 u33 33),Z2753,Z3917⟩,⟨Z1037,(R (R Z2086 u9 9) u33 33),(R (R Z3094 u59 59) u64 64),Z4122⟩,⟨(R u73 Z1280 73),Z2283,Z3495,(R u73 Z1280 73)⟩⟩,⟨⟨Z557,(R u63 Z1572 63),Z2594,Z3809⟩,⟨Z792,(R u98 Z1932 98),(R Z2802 u114 114),Z3972⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),(R (R Z3201 u61 61) u64 64),Z4157⟩,⟨Z1341,Z2331,Z3578,Z1341⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),(R u12 Z1404 12),Z2363,Z3682⟩,⟨Z648,Z1780,Z2664,Z3860⟩,⟨(R Z940 u17 17),Z2016,(R (R Z2960 u123 123) u125 125),Z4056⟩,⟨Z1182,(R (R Z2217 u111 111) u123 123),Z3318,Z1182⟩⟩,⟨⟨Z405,(R Z1473 u61 61),(R u63 Z2394 63),Z3738⟩,⟨Z713,(R u98 Z1829 98),(R (R Z2721 u55 55) u61 61),Z3886⟩,⟨(R u82 Z997 82),Z2045,Z2997,Z4104⟩,⟨Z1248,(R u12 Z2241 12),Z3399,Z1248⟩⟩,⟨⟨(R u12 Z517 12),Z1520,(R u128 Z2477 128),Z3787⟩,⟨(R u71 Z752 71),Z1881,Z2767,(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z1044 u17 17),Z2093,Z3113,Z4129⟩,⟨(R u18 Z1297 18),(R Z2299 u61 61),Z3517,(R u18 Z1297 18)⟩⟩,⟨⟨(R u12 Z588 12),(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3826⟩,⟨Z812,(R u98 Z1944 98),Z2872,Z3979⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),(R u128 Z3217 128),Z4163⟩,⟨(R Z1363 u59 59),Z2336,Z3595,(R Z1363 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
