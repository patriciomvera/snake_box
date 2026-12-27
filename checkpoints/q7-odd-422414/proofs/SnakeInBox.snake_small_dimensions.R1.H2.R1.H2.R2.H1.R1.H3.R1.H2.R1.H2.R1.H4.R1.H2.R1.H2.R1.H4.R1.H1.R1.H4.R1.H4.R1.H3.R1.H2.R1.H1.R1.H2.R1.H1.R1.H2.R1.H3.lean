import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2396228 : Store4 := (node (node (node (node (node (lf 90119) (lf 127005338427527) (lf 4058707078016750108686) (lf 3178789)) (node (lf 96216999387275) (lf 62126769446957) (lf 1777753) (lf 126454038577176)) (node (lf 87421443301523) (lf 136902151184553) (lf 128108608643239) (lf 11677491246)) (node (lf 720663361889681550) (lf 1026937276964864194) (lf 531488535422451762) (lf 1597554))) (node (node (lf 10134560903) (lf 15637881001) (lf 101553901283135817486237712) (lf 3211601)) (node (lf 7600842271574514024582) (lf 132503030833297) (lf 136903762026649) (lf 10469720092)) (node (lf 119307280507029) (lf 35738221912093) (lf 136905372803273) (lf 13825065014)) (node (lf 35736342732825) (lf 8486430125394151096454) (lf 7986896951) (lf 131955757547606))) (node (node (lf 5033517067) (lf 7315365933) (lf 117661972979906) (lf 3219847)) (node (lf 1204243) (lf 16443154611) (lf 778331) (lf 117658348077086)) (node (lf 1269787) (lf 4228309039) (lf 13429734148748914294828) (lf 1876026)) (node (lf 106113677861009) (lf 14564270217) (lf 136904768684216) (lf 1876082))) (node (node (lf 95118293082253) (lf 97318524510375) (lf 16443416725) (lf 131951059927056)) (node (lf 117108525703317) (lf 1515577) (lf 106993846205060452603936802) (lf 14362001443)) (node (lf 121508719730843) (lf 1597507) (lf 1974385) (lf 12885835840)) (node (lf 1417379) (lf 14832738507) (lf 974911) (lf 1417379)))) (node (node (node (lf 1204359) (lf 3288670247) (lf 936862535504150670) (lf 3309863)) (node (lf 113809185431687) (lf 62126769446929) (lf 5973401625) (lf 136349643374616)) (node (lf 118207768879239) (lf 1116998273120764072) (lf 1044962122311188646) (lf 11677679662)) (node (lf 87421510402190) (lf 98530627489893313900199942) (lf 13724918087123332661300) (lf 13825163342))) (node (node (lf 11208351879) (lf 58827026571307) (lf 114912858284177) (lf 3162467)) (node (lf 97316511015053) (lf 132504104607889) (lf 51133398278219) (lf 10469851164)) (node (lf 119309428007063) (lf 106115557073053) (lf 9150634525732254580904) (lf 1876022)) (node (lf 2214797329) (lf 5973286983) (lf 2039929) (lf 15435874394))) (node (node (lf 13624254603) (lf 15906218155) (lf 5973385299) (lf 10939924496)) (node (lf 12013707411) (lf 12685058197) (lf 6376087639) (lf 10604068894)) (node (lf 50031738740763) (lf 4722659250934311747616) (lf 15906480301) (lf 933946)) (node (lf 864779649745617040) (lf 50033081294923) (lf 2007229) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 96768768688294) (lf 4353854988144777773078) (lf 86871619387416)) (node (lf 954862087250813074) (lf 35737953558569) (lf 860261) (lf 15436374118)) (node (lf 121508719730837) (lf 811075) (lf 4722875450107657584688) (lf 14362001475)) (node (lf 1876137) (lf 15906513101) (lf 576525630872207422) (lf 1876137)))) (node (node (node (lf 1335435) (lf 11879653543) (lf 1712209) (lf 3178821)) (node (lf 96217938911371) (lf 106114751783081) (lf 5973286937) (lf 95667980976156)) (node (lf 963853893275631750) (lf 279256166205636650) (lf 66528037642343) (lf 11677810734)) (node (lf 2214846493) (lf 113812943986823) (lf 16443416757) (lf 131955220676686))) (node (node (lf 13356032135) (lf 58827831861259) (lf 941365585509941392) (lf 3178861)) (node (lf 114909770817673) (lf 1466419) (lf 423388398255423514) (lf 10940039198)) (node (lf 119309428072601) (lf 12684992669) (lf 61030076604459) (lf 933942)) (node (lf 88521357631633) (lf 14027399367) (lf 4722911483303528431672) (lf 16643981402))) (node (node (lf 11476885643) (lf 15906349229) (lf 14564368595) (lf 105562780467216)) (node (lf 14161207443) (lf 31339772796967) (lf 6375989279) (lf 11678277678)) (node (lf 86871888846986) (lf 106115557105825) (lf 7584211023) (lf 113262583201856)) (node (lf 811043) (lf 927853687049044106) (lf 15906611389) (lf 933994))) (node (node (lf 25839664226311) (lf 1450033) (lf 119311441649815) (lf 10201022488)) (node (lf 30238650343447) (lf 66524279136297) (lf 1908965) (lf 16107462768)) (node (lf 8117414157133615939724) (lf 1859779) (lf 132506789224625) (lf 1876163)) (node (lf 1026919682631073954) (lf 15906480269) (lf 1056881) (lf 1026919682631073954)))) (node (node (node (lf 873787397950750854) (lf 12416589993) (lf 62127843434513) (lf 3342661)) (node (lf 113810124955783) (lf 132504104607919) (lf 119311441764505) (lf 10469531676)) (node (lf 3246879176145877778440) (lf 1548349) (lf 132506789404873) (lf 475190)) (node (lf 35736342749201) (lf 118211393151111) (lf 8121147479) (lf 14362124374))) (node (node (lf 110511187435657) (lf 94569476931722) (lf 63228026200147) (lf 3309941)) (node (lf 7674638247921714299016) (lf 12013813906) (lf 6241869853) (lf 105563719991326)) (node (lf 7969822190145161576596) (lf 4362592287) (lf 495455339819909162) (lf 1597498)) (node (lf 106113677910161) (lf 14564335817) (lf 136904835801273) (lf 1876074))) (node (node (lf 86321394720907) (lf 4058562945784431853606) (lf 14832836821) (lf 9664413712)) (node (lf 86321931657363) (lf 4353710855362368127014) (lf 576512435524665376) (lf 12885426211)) (node (lf 86322065875085) (lf 106115490054304) (lf 7449960495) (lf 15369502784)) (node (lf 1859747) (lf 6241755211) (lf 1056863) (lf 16643981426))) (node (node (lf 43432789794827) (lf 62125695688745) (lf 118761685926038) (lf 113259898847256)) (node (lf 47832446984211) (lf 106115288703129) (lf 4353927054535982596166) (lf 16644333688)) (node (lf 88521357615255) (lf 1745097) (lf 132506722107568) (lf 1597546)) (node (lf 56628540203047) (lf 61028197556295) (lf 3187075) (lf 56628540203047))))) (node (node (node (node (lf 286727) (lf 783718705347707014) (lf 114912858300559) (lf 3227941)) (node (lf 113809185431691) (lf 62125695672337) (lf 5973401685) (lf 10201415704)) (node (lf 118207768879251) (lf 136902151184537) (lf 128108608413863) (lf 13087653934)) (node (lf 87971601793174) (lf 1630279) (lf 531488535422320690) (lf 16643981379))) (node (node (lf 11208302727) (lf 15637749897) (lf 132505178595533) (lf 3211609)) (node (lf 1187857) (lf 106114751733905) (lf 136903761928345) (lf 10469810204)) (node (lf 101715631349911) (lf 11658630518499183001628) (lf 136905372803241) (lf 14362001462)) (node (lf 2214830105) (lf 8486466154191170060422) (lf 7986798679) (lf 14362230870))) (node (node (lf 9597722763) (lf 11879686315) (lf 963886882651390098) (lf 83572547584016)) (node (lf 3025491222364862709779) (lf 12685090997) (lf 778327) (lf 10603937822)) (node (lf 32437673631771) (lf 4228309023) (lf 16175177933) (lf 15435874362)) (node (lf 725166411895472272) (lf 15638012041) (lf 1121530463204868280) (lf 16643981413))) (node (node (lf 112710479126669) (lf 97318524477583) (lf 9003002018649834406036) (lf 9664610320)) (node (lf 117110136348821) (lf 35737953558581) (lf 106994141352965631956762658) (lf 14362632278)) (node (lf 121506840682637) (lf 581699) (lf 62129856716849) (lf 136352327729216)) (node (lf 1482915) (lf 15906480331) (lf 909407) (lf 1482915)))) (node (node (node (lf 1335431) (lf 3825541159) (lf 114363102478478) (lf 3309867)) (node (lf 96217938927759) (lf 106114751783085) (lf 66526426882073) (lf 86871887822876)) (node (lf 118208171532435) (lf 1116998273120764056) (lf 127558852591782) (lf 11677769774)) (node (lf 1318945) (lf 98531217821732469624815622) (lf 16712114389) (lf 15369617486))) (node (node (lf 13355835527) (lf 58827831877675) (lf 132505178595473) (lf 3211625)) (node (lf 97316511015049) (lf 7084346957107568115856) (lf 423388948615282762) (lf 131951865233436)) (node (lf 119307817394325) (lf 12953559213) (lf 9150666052578913616040) (lf 15435874358)) (node (lf 4362346521) (lf 7047094345) (lf 66527500640313) (lf 868442))) (node (node (lf 10403045515) (lf 12685025453) (lf 7852433491) (lf 95667175669776)) (node (lf 14161191059) (lf 16443220149) (lf 6376087631) (lf 131951999451166)) (node (lf 87421711769747) (lf 4722659250934311682080) (lf 1080994217999302828) (lf 16643981370)) (node (lf 864779649611399312) (lf 58829979639883) (lf 1941725) (lf 15435972710))) (node (node (lf 918828892453707914) (lf 96768768688270) (lf 4353854988144777674774) (lf 10939990040)) (node (lf 954862087519248530) (lf 35737953558553) (lf 893029) (lf 868387)) (node (lf 6936696433977169445004) (lf 1630403) (lf 132507057856721) (lf 14362894422)) (node (lf 1482925) (lf 14027432077) (lf 8658034801) (lf 1482925)))) (node (node (node (lf 1597579) (lf 12416524455) (lf 5436465229) (lf 3195205)) (node (lf 113810124955787) (lf 97318524493969) (lf 8120901657) (lf 10469425180)) (node (lf 963857191810515078) (lf 279256166205636634) (lf 108807456308923179341512744) (lf 131953073193006)) (node (lf 18144022437905) (lf 127008023060679) (lf 1117027413064843444) (lf 13825359950))) (node (node (lf 84122371432583) (lf 90068884478223274941366282) (lf 1080978823225868432) (lf 3244397)) (node (lf 114910844690577) (lf 63225878470707) (lf 1810525) (lf 95668115193886)) (node (lf 119309428007049) (lf 4362592315) (lf 58830516477995) (lf 16643981366)) (node (lf 106113677910173) (lf 14564270279) (lf 4722911483302723125304) (lf 15435874405))) (node (node (lf 13624369291) (lf 15906218125) (lf 14832804051) (lf 13087408144)) (node (lf 12013756563) (lf 65424767508531) (lf 8657805345) (lf 442403)) (node (lf 85772310036618) (lf 106115288670369) (lf 7584210991) (lf 117660629778496)) (node (lf 1368227) (lf 112163810721930) (lf 134156258083004) (lf 16643981418))) (node (node (lf 25840603766799) (lf 35737416622125) (lf 118211661586583) (lf 105563317338136)) (node (lf 47830836387863) (lf 66524279136281) (lf 1941733) (lf 933923)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 132506990739664) (lf 15435874371)) (node (lf 1368103) (lf 8707854109071898132620) (lf 8657969217) (lf 1368103)))) (node (node (node (lf 4764803079) (lf 11879653513) (lf 5436448785) (lf 3162439)) (node (lf 113811198697607) (lf 132503030849681) (lf 136903762043081) (lf 13087506460)) (node (lf 88520954929301) (lf 35738222026805) (lf 132506789404841) (lf 12885426230)) (node (lf 2214846481) (lf 127007486173319) (lf 8121147447) (lf 15369683030))) (node (node (lf 900812294115631238) (lf 95668988559498) (lf 63228026216531) (lf 3342709)) (node (lf 7674638256168252850316) (lf 1482805) (lf 14832803997) (lf 10603749406)) (node (lf 7969822186296669536392) (lf 4228341815) (lf 495454789460115498) (lf 13825065018)) (node (lf 88521223381137) (lf 15638077641) (lf 136905574121688) (lf 16107044965))) (node (node (lf 95117487743115) (lf 4058562945784431853582) (lf 16443449557) (lf 15369109520)) (node (lf 117108257235091) (lf 4353710855362368126998) (lf 576512435524599840) (lf 12886237248)) (node (lf 103914386186389) (lf 106115489988768) (lf 7449927759) (lf 126456722931776)) (node (lf 368681) (lf 6241787981) (lf 1056831) (lf 368681))) (node (node (lf 43432789794823) (lf 35737416622097) (lf 972895731106496662) (lf 117657945423896)) (node (lf 30238650327047) (lf 136902151184565) (lf 4353927054535982596134) (lf 11677384750)) (node (lf 88521357582479) (lf 1876169) (lf 1085497268139327664) (lf 16107044931)) (node (lf 56628003266567) (lf 4058707078566841499718) (lf 3326211) (lf 56628003266567))))) (node (node (node (node (lf 9518817198302440800262) (lf 1035920284480454790) (lf 114912858267791) (lf 3309861)) (node (lf 87420906365063) (lf 35737416572945) (lf 5973401673) (lf 131951596797976)) (node (lf 87421443301511) (lf 136901614182553) (lf 127558852821190) (lf 113261375242286)) (node (lf 87971601793166) (lf 56630687948871) (lf 531487984525656114) (lf 16644595832))) (node (node (lf 13355786375) (lf 1400875) (lf 114912858316945) (lf 3293529)) (node (lf 2951623176328392572936) (lf 132504104607913) (lf 1117012018962530504) (lf 15369207836)) (node (lf 101715094462601) (lf 106115557138589) (lf 132506789159081) (lf 737334)) (node (lf 2214830097) (lf 1646665) (lf 7986798647) (lf 136353804124246))) (node (node (lf 10403029131) (lf 12684992683) (lf 116562394103954) (lf 85771570872336)) (node (lf 10134659219) (lf 12416622741) (lf 778319) (lf 15369224222)) (node (lf 50029859676187) (lf 4228243487) (lf 16175177901) (lf 868410)) (node (lf 864779649745649816) (lf 8560262142083443769480) (lf 2007277) (lf 16644874360))) (node (node (lf 112711552966797) (lf 96218744414351) (lf 1761367) (lf 136349106503696)) (node (lf 810733705035423890) (lf 31339772813337) (lf 125359560868002) (lf 1335386)) (node (lf 103914386137229) (lf 614467) (lf 4722875450107926216784) (lf 13825065027)) (node (lf 1417385) (lf 13758980237) (lf 909375) (lf 1417385)))) (node (node (node (lf 1597575) (lf 7046897705) (lf 114363102445710) (lf 3244349)) (node (lf 113810124972175) (lf 97318524526737) (lf 5973385241) (lf 10469269532)) (node (lf 118208171532423) (lf 1116994424494424216) (lf 127008761233574) (lf 15369355310)) (node (lf 18144022470681) (lf 118211393167559) (lf 16712114357) (lf 126457662455886))) (node (node (lf 11208417415) (lf 58827831894059) (lf 132505178579089) (lf 3309929)) (node (lf 114909770817679) (lf 8855234388183685070992) (lf 423388948615282714) (lf 10469916700)) (node (lf 101715094446217) (lf 12953559197) (lf 59930564976683) (lf 868406)) (node (lf 4362346513) (lf 5436416009) (lf 4722911483303528562776) (lf 16107044954))) (node (node (lf 11476787339) (lf 11879686285) (lf 6241853525) (lf 9664118800)) (node (lf 10403111059) (lf 16443154581) (lf 6376087583) (lf 10604134430)) (node (lf 87421711769739) (lf 4722659250934043246624) (lf 7584211051) (lf 12885450816)) (node (lf 319523) (lf 50033081278475) (lf 1941693) (lf 136354877866086))) (node (node (lf 1171471) (lf 96768768655502) (lf 4353854987594686316566) (lf 95667712540696)) (node (lf 1237015) (lf 66524816023607) (lf 958565) (lf 1335402)) (node (lf 8117288054694580748428) (lf 1663171) (lf 132507057856689) (lf 737347)) (node (lf 1876141) (lf 15906611405) (lf 1056889) (lf 1876141)))) (node (node (node (lf 1335443) (lf 11342766217) (lf 7583965263) (lf 3227973)) (node (lf 113811198697611) (lf 132503030849705) (lf 103972048106303450790821912) (lf 10469457948)) (node (lf 1253401) (lf 279256166205571098) (lf 108807751456828358694338600) (lf 11677876270)) (node (lf 35736342749209) (lf 118210990497927) (lf 8121147507) (lf 136353267253326))) (node (node (lf 92919001325703) (lf 96218878664843) (lf 1728595) (lf 3309933)) (node (lf 6493974569610265067656) (lf 63225878437907) (lf 6241869909) (lf 10603642910)) (node (lf 6789122479188201341064) (lf 4362592311) (lf 495455339820105802) (lf 12885426234)) (node (lf 88521357598865) (lf 15638012103) (lf 136905641238745) (lf 15436914790))) (node (node (lf 13624500363) (lf 8707709976289488486540) (lf 16443416787) (lf 113259361976336)) (node (lf 14161240211) (lf 65424767508519) (lf 576512435524665424) (lf 1335350)) (node (lf 86871821664394) (lf 869298094524989600) (lf 7449960551) (lf 12885639232)) (node (lf 1400995) (lf 1679437) (lf 1056887) (lf 16107061360))) (node (node (lf 43432789811215) (lf 62125695688749) (lf 118761685926086) (lf 10201096216)) (node (lf 47832447000599) (lf 35737953542169) (lf 2007269) (lf 1335410)) (node (lf 8117414157133615890572) (lf 1745091) (lf 132506990739632) (lf 15436636262)) (node (lf 30239724216359) (lf 1695823) (lf 1056833) (lf 30239724216359)))) (node (node (node (lf 4764852231) (lf 15637815465) (lf 5436416017) (lf 3211591)) (node (lf 113811198828687) (lf 106114751766673) (lf 119311441666201) (lf 113260167282716)) (node (lf 84122774184073) (lf 35738222026797) (lf 136904835915977) (lf 548918)) (node (lf 4362346527) (lf 127008023044231) (lf 7986896999) (lf 126458199326806))) (node (node (lf 900812294652502150) (lf 1417261) (lf 63228026183699) (lf 3252619)) (node (lf 7674638256168252850312) (lf 7852171315) (lf 14832738461) (lf 13087522846)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 1941613) (lf 14362001466)) (node (lf 106113677893785) (lf 14027399305) (lf 136905574121656) (lf 16108003440))) (node (node (lf 95118293049483) (lf 4058562945784431820814) (lf 14564368533) (lf 126453501706256)) (node (lf 99516339626131) (lf 4353710855362368028694) (lf 576512435256164384) (lf 1597603)) (node (lf 121506572230805) (lf 106115221553312) (lf 7449927727) (lf 12885770304)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 974959) (lf 10773348927599370633250))) (node (node (lf 43433863667727) (lf 62126769446959) (lf 118761685827734) (lf 10201284632)) (node (lf 47832447049751) (lf 136901614280857) (lf 4353927054535982366758) (lf 11677417518)) (node (lf 87421577519247) (lf 1745101) (lf 64329148424243) (lf 16107724912)) (node (lf 88859811084653856798556166) (lf 4058707078566841499662) (lf 3350935) (lf 88859811084653856798556166))))) (node (node (node (node (lf 1138823) (lf 1035923583015338118) (lf 114363102478534) (lf 3326245)) (node (lf 96216999387271) (lf 62126769446953) (lf 8120901719) (lf 10201481240)) (node (lf 118208171548823) (lf 864792845361676440) (lf 127558852821158) (lf 117659421818926)) (node (lf 87971601760398) (lf 56630151012359) (lf 2007157) (lf 117661569302606))) (node (node (lf 10134610055) (lf 32438747504683) (lf 132505178595529) (lf 3318163)) (node (lf 2951695242168969052168) (lf 132503030800529) (lf 977398781112287384) (lf 126454307012636)) (node (lf 119307280507017) (lf 12953559221) (lf 8855486620552901755048) (lf 827446)) (node (lf 4362346525) (lf 5436416071) (lf 7986667575) (lf 1876058))) (node (node (lf 11476770955) (lf 11611234445) (lf 117661905731730) (lf 86871082516496)) (node (lf 10403094675) (lf 16443187381) (lf 778271) (lf 126454441230366)) (node (lf 50031738724379) (lf 1581121) (lf 132507057627309) (lf 16107044922)) (node (lf 864779649745649808) (lf 1663051) (lf 2007261) (lf 15435907174))) (node (node (lf 918820095555379338) (lf 792729753094504590) (lf 4353854988144777773126) (lf 85772107743256)) (node (lf 954848893111279762) (lf 66524279136309) (lf 827491) (lf 1876131)) (node (lf 121506572181645) (lf 680003) (lf 4722875450107926020144) (lf 13826023502)) (node (lf 1482921) (lf 14832771277) (lf 778303) (lf 1482921)))) (node (node (node (lf 1204363) (lf 7046766601) (lf 113813011087502) (lf 3350935)) (node (lf 113811198713999) (lf 132503030849709) (lf 8120901705) (lf 10940022812)) (node (lf 711652314142883974) (lf 1116998273120665752) (lf 1908841) (lf 126455514972206)) (node (lf 35736342749213) (lf 127007486189767) (lf 136905641074869) (lf 13825294414))) (node (node (lf 13355901063) (lf 58827026554891) (lf 132505178546321) (lf 3342697)) (node (lf 97316510998665) (lf 8855301943827363070096) (lf 423388948615217178) (lf 136349911810076)) (node (lf 119307280490633) (lf 12685058205) (lf 61030076801067) (lf 16107044918)) (node (lf 88521357631641) (lf 7047159881) (lf 4722911483303528562744) (lf 933978))) (node (node (lf 13624270987) (lf 15906250925) (lf 7852499029) (lf 9664151568)) (node (lf 12013723795) (lf 9002857885867424759956) (lf 6376054815) (lf 136350046027806)) (node (lf 86871888846994) (lf 106115557171377) (lf 7584211047) (lf 13087801408)) (node (lf 352291) (lf 113813212455051) (lf 1810621) (lf 16107044970))) (node (node (lf 25839664226315) (lf 96218677297294) (lf 119311441748119) (lf 10200989720)) (node (lf 17044108140563) (lf 31339772715033) (lf 1876195) (lf 16107044899)) (node (lf 8117414157133615939732) (lf 1728707) (lf 132507057660081) (lf 1597530)) (node (lf 1876149) (lf 14832738445) (lf 8658034753) (lf 1876149)))) (node (node (node (lf 1597587) (lf 15637749927) (lf 5436465169) (lf 3293509)) (node (lf 96217938911367) (lf 106114751783057) (lf 136903762043093) (lf 105563585773596)) (node (lf 48932092911641) (lf 279255615845777434) (lf 136905372803303) (lf 136351119769646)) (node (lf 2214846489) (lf 127008023109831) (lf 8121147495) (lf 14362034262))) (node (node (lf 92919001391241) (lf 95669055742114) (lf 63227757764691) (lf 3342701)) (node (lf 7674566190327676371080) (lf 12081062050) (lf 6241869901) (lf 10603675678)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 495455339820105770) (lf 548922)) (node (lf 106113677910169) (lf 13490512009) (lf 136905641238713) (lf 868453))) (node (node (lf 9887797121271134789642) (lf 1433647) (lf 14295916693) (lf 117657408552976)) (node (lf 29138736029715) (lf 2287648496959042666518) (lf 423388948413939744) (lf 1335354)) (node (lf 1286173) (lf 106115490054320) (lf 7449960527) (lf 12885729344)) (node (lf 1466531) (lf 5436448843) (lf 1056879) (lf 136355548954736))) (node (node (lf 43433863553039) (lf 35737416622121) (lf 972895731106496662) (lf 13087473688)) (node (lf 30238650327059) (lf 66524816023577) (lf 1892455) (lf 16643981347)) (node (lf 1302559) (lf 1679561) (lf 132506990543024) (lf 868419)) (node (lf 30239724199943) (lf 61028331806795) (lf 3162371) (lf 30239724199943)))) (node (node (node (lf 4765048839) (lf 12416524425) (lf 7583965201) (lf 3342663)) (node (lf 7600842263877932630150) (lf 132504104607917) (lf 136903762043033) (lf 117658213859356)) (node (lf 101715094462613) (lf 35738222026781) (lf 136904835915945) (lf 1597494)) (node (lf 18143888220177) (lf 7896134315035445444742) (lf 7986896983) (lf 14362165334))) (node (node (lf 1138699) (lf 4094009387) (lf 118211795902611) (lf 3187075)) (node (lf 7674638256168252833928) (lf 4094107701) (lf 121510263619740) (lf 113260301500446)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 13429720636300764741676) (lf 737338)) (node (lf 106113677893777) (lf 15638143177) (lf 136905573990584) (lf 933989))) (node (node (lf 112710479093899) (lf 4058562945234340462606) (lf 14832803989) (lf 9664544784)) (node (lf 99516339658901) (lf 4353710854812276670486) (lf 63229100089443) (lf 13825761358)) (node (lf 103914386186381) (lf 869298094524989600) (lf 7449731119) (lf 131954281152576)) (node (lf 1384611) (lf 14027432139) (lf 974943) (lf 1384611))) (node (node (lf 87420906365067) (lf 62125695688721) (lf 118211594469526) (lf 15369175064)) (node (lf 47832446984199) (lf 106115288604825) (lf 4353927053985891008550) (lf 105564793733166)) (node (lf 720663361889681550) (lf 1876173) (lf 531488535422451794) (lf 933955)) (node (lf 127005338443943) (lf 4058707078566841466894) (lf 3326221) (lf 127005338443943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bfa3edc4eb0a7d 0x19423eec27f0512 0x1f763ee864b04fa 0x1f7e2a785510f19) (w 0x1f860e681d109f5 0x102a3f1c3b90701 0x1c3a3f2c40f0762 0x1c4a3f3c7c90aa6)) (q (w 0x1f9e3f3854f0aba 0xd323f4c07304b5 0x124c34047eb84f6 0x1f5c24986848fdb) (w 0x23c212840a8fdf 0x1fb63f687cc8fe3 0x1fce17582890699 0x1bea3fac49d0701))) (q (q (w 0x13723fbc337066a 0x1fee0ce87f9898e 0x1ff619a82ed05b1 0x10323ffc2170a55) (w 0xf7c3f14801804e 0xe02402c40d1007 0x119a214c4250852 0x18f431948078706)) (q (w 0x14fe1b9853f0c2a 0xd3230ac41109b9 0x12e4355463384fa 0xc7c35548098f5a) (w 0x107c0d484dc9017 0x1c6c1a186b8901b 0x2046084847c901f 0x204e19983350e31)))) (q (q (q (w 0x20562a685550f91 0x205e26084c30f2d 0x20662cc85a70e65 0x20643d2859b0e45) (w 0x2016402840e9033 0x206e2cb859b0e55 0x206c39985a50f99 0x130426386c29037)) (q (w 0x207e116825a903b 0x13742d5c5ab0ad1 0xe5c3d44821869a 0x140c29448238f2e) (w 0xf3c2034825876a 0x11f2414c423104f 0x13f2415c3b10772 0x20b62cb85550a22))) (q (q (w 0xe02417c5110b65 0x20c61d883a10846 0x1702419c5170ae9 0xbe40f84835893e) (w 0x20e60838186906f 0x1c1c41dc1070305 0x2740c2483d8d66 0x1dac3718018907f)) (q (w 0x1c82421c0911083 0x62422c6fb013a 0x1bec38f86d50122 0x2126152835c908f) (w 0x136a425c5f50d71 0xcec35b484d898e 0x21462fa8734909f 0x62429c5f50ea9))))) (q (q (q (q (w 0x205a372c76f0dca 0x1b6c00c483b9076 0x1b5c00c46db8e9e 0x52c0a688558e72) (w 0xdcc2fe861890af 0xe5c20348598c0e 0x20de17f883690b7 0x1e223fac4990fe9)) (q (w 0x1e2242ec709013a 0xb7242fc6e50126 0x3c0a7486185c2 0x1b9c00c414f82a2) (w 0x13043d341518702 0x218e15982de8dcf 0x2196199833f0d71 0x1b5638f86d50031))) (q (q (w 0xd6a433c23504d5 0x21ae19588698516 0x1d4c39182ed0f49 0x1c8c243873290db) (w 0x21c6049818490df 0x1bf2439c09d04d5 0x1c6441b83410516 0x7c241bc6d70e82)) (q (w 0xdca371c79b0dc6 0xcac1ad48758c22 0x1d0441b81f110ef 0x1b5e17c82ff0dae) (w 0x21e636585510d7d 0x21ee2a9855d0a25 0x17f60ee85fd0c0d 0x612303c3350d69)))) (q (q (q (w 0x4040c1487d8122 0x220626086e490ff 0x11fa441c0910311 0x1bfa442c36b06de) (w 0x2740c448878682 0x1d8c2ca87609113 0x223614c83569117 0x1e72447c43b0959)) (q (w 0x1b3a448c7a10a2e 0x17b43b148938bda 0x146c28548958bea 0x17b4399489783fe) (w 0x226e081813a9133 0xcac44ec29f06b5 0x117c0b480ea913f 0xffc3c841698592))) (q (q (w 0x228e1b583a29143 0x1b220b4c0c502d1 0x1afa452c6cb0a9a 0x1ea2453c6c70ab6) (w 0x1b22454c7cb0876 0x1d22455c6bf0aae 0x1d42456c6ad063e 0x1432457c6ff0abe)) (q (w 0xd32458c36b06e2 0x1c0c00c48b38672 0x57407548b58da2 0x6245bc0c708be) (w 0x1b2236fc7670dbe 0x1f3245cc6cd09be 0xd1412e48bb8bda 0x12f41988172917b)))))) (q (q (q (q (q (w 0x126421f8478917f 0x15d41dd85289183 0x153c3e748c38aee 0x16743d148c58aaa) (w 0x17b43eb48c78b46 0x13d42de48c98be2 0xefc2bc48cb89e2 0xf7c21948cd8772)) (q (w 0x233e206840f0772 0x23463e785590e25 0x23442a9854d0e21 0x1c1c243871691a3) (w 0xde41be843291a7 0x235e07a82dc91ab 0xc2a46cc39b0819 0xc32185c30f03ce))) (q (q (w 0x1faa187c1e503d6 0x60a46dc5e70bb2 0xaaa46ec107035e 0xdbc23b48df8432) (w 0x236c32c48e186d6 0x1e243aa885d011a 0x16c242ec4c50982 0xacc2c048db8926)) (q (w 0xf1611083c491c7 0x2396086810b0031 0x17da473c4110819 0x1430088e98c7e) (w 0x8a411788eb83ba 0x8be28785ae8453 0x7e41ae827104b9 0x23be22e80ea91db)))) (q (q (q (w 0x1d72478c3c10075 0x12479c7d305da 0x228a2fbc5f90bee 0xbcc46d45f98762) (w 0x23d617982dc91b7 0x102a47bc2eb05b9 0x8e22fcc40f0bf2 0x7cc16e42438486)) (q (w 0x23ee138834c91f3 0x23f617582ed0d11 0x23fe3a5822d0e2d 0x1e22471c4df11c5) (w 0xe02480c4c1098a 0xacc18b4903884e 0x241e0fc825e920b 0x10c2484c099030d))) (q (q (w 0x242e2ba85770776 0x15a2486c2ed0699 0xc7c1a4490f84fe 0x244e15982d89223) (w 0x1ae248ac41f0ad1 0xbb43c2491785da 0xacc2c249198e9e 0x179c2f189069237)) (q (w 0x247622d8592920f 0xb6a48fc1f904b9 0x248e179892181e2 0x5c3fa810308ed) (w 0x249615982da88ef 0x9aa493c0ed05b9 0x9aa494c2450496 0x10d42c2492b8422))))) (q (q (q (q (w 0xbcc0db867a925b 0xa8c05a492f90da 0x24ce213840c9263 0x15ca49ac56f0a95) (w 0x130442f49378a32 0x217e48083f50132 0x15ca49cc4c10e7d 0x13043d4493b8a7a)) (q (w 0x24fe26087aa927b 0x1f74389827b0cc1 0x177c2ec882e8fbb 0x16be2c385ae9283) (w 0x1d8a4a1c22d04b1 0xe5c207494585e6 0x25262608754928f 0xe024a5c0510309))) (q (q (w 0x20ac23c894d88b2 0x274205482b87ce 0x25461c68406929f 0x14a24a9c05104d5) (w 0x25562b98577043a 0x23d24abc39908fd 0x103a47ac5e70bbe 0x114c1c049598132)) (q (w 0x25760fc84fa92b7 0x17024afc2b30b05 0x23d24b0c2e10a1e 0x88429348f583f2) (w 0x17024b1c5bb0b7e 0x2742074965843a 0x19dc335801892cf 0xd74161835a8cd7)))) (q (q (q (w 0xa8c01e80b692d3 0x18424b5c07f0176 0x18461b9800511d2 0x23a602e832902d5) (w 0x6120efc1df0031 0x21640ee496d80fe 0xd74125835890b3 0x1ea447a87b092df)) (q (w 0x1a7a47ac7090cfa 0xe7a4b8c797028e 0x107c26e49738766 0x25de049818692eb) (w 0x16fa408c7f51021 0x236a4bcc5bb0442 0x16542f448db8b36 0xf241e6861092f7))) (q (q (w 0xeec1d8850a8793 0x18461528574879b 0x25f601283b70079 0xd624bfc5170af1) (w 0x5242574981837a 0x9c428785789307 0x261e1e5853a930b 0x7fc00c823503e1)) (q (w 0x151c1c049898402 0x13724c5c8cd0aea 0xe5c23f498d882e 0x24ae495826e931f) (w 0x2646029804b0815 0x15924c9c1b5030d 0x3d42354565882a 0x1fc0da817e932b))))))) (q (q (q (q (q (q (w 0x266607e846a932f 0x1a424cdc4b909b1 0x65c0d186b3029a 0x267e24984d8933b) (w 0x13e24d0c2a306b9 0xcb41ac49a38a1e 0x269e0cb866c934b 0xdca4d4c38508d5)) (q (w 0xcc09a46198c32 0x26b619689809357 0x24824d7c1250169 0x24c0c449218686) (w 0x26ce20884da9363 0x13724dac56b0b75 0xe141fd49b78336 0x11d401784789373))) (q (q (w 0x102c01584069377 0x26fe20884d4937b 0xd5a4e0c027081d 0xe8423a49c3854a) (w 0x23435949c59376 0x26f41d149c78c96 0x17c42b243a3880e 0x26f61c284668acb)) (q (w 0x12aa4e4c4c10955 0x84c2e044ab878e 0xe7a4e5c51f0a0e 0x273628285070062) (w 0x14321cdc39b0a19 0x16ea3ffc5050ffe 0x6ac26e49cf8a2e 0x269e4d386b293a3)))) (q (q (q (w 0x1b4400c88e50206 0x68c26c46d18e06 0x274e0a4831691cb 0x271a30bc61706e5) (w 0x16ea4e3c19d035a 0x26cc2bb49a39346 0x27561c284f89367 0x1bf24ebc147095d)) (q (w 0xc641ab49d98676 0xa94110835693b7 0x277e1cb847493bb 0xffa4f0c5170ae5) (w 0xbac1a649e38706 0x80e0e9820293cb 0x110a103c1d3040d 0x13d42c9444386de))) (q (q (w 0x13960ec84e48b27 0x11121cfc36b073d 0x75411b444586de 0x8e60ea8238846f) (w 0x111a220c36f0881 0x74c102444786de 0xae60eb82b8840b 0xe82412c4f11049)) (q (w 0x75c15b43a186d6 0x8ee0ea823a83af 0x152a15bc36d07a5 0xdb41e843d389e6) (w 0x152e1b6880287a3 0x14aa293c4f10a4d 0x13c4294452b89e2 0x1f761a387dc8a53))))) (q (q (q (q (w 0x2472401c85f1039 0x754121485f89ea 0x24761b589728487 0x144a119c1cf0465) (w 0x17d43fd451389d2 0xe2e1b1838a8ff7 0x162228ac4e90a29 0x13ac2a0458989da)) (q (w 0x7360e681fc8a83 0x138a0fec3630711 0x744270438983a2 0x1386274887a83a3) (w 0x22fa271c1031181 0x17b446d487b80ca 0x23062798934917f 0x20c2406c5f11019))) (q (q (w 0x20ec40e483186d6 0x236e49787a49077 0x20aa497c5f112e9 0x7544c4482b910a) (w 0x25ce19d82de926b 0x248a42ec85d1039 0x73c11449758686 0x8a61a182da839f)) (q (w 0xf22235c4c308d5 0x17d426c43c986ca 0x279e26284dc9313 0x26624f4c4c10959) (w 0x12244ca49eb8b4e 0x27b62d385e8932b 0x12410c5ef1041 0x18040ee40058bf6)))) (q (q (q (w 0x180630181dc8bf7 0xdca0eec60503b9 0x18fc31443738c26 0x181631f861a8c07) (w 0x18021b9c64106e5 0x189c31246018c7a 0x185e31386168c27 0x122ffc60f0bfd)) (q (w 0x74c00c40058c1e 0x78e0f1801883a7 0x620ecc1d90031 0x78400c41d583aa) (w 0x183e358801883c3 0x6230dc6e90031 0x1bc400c46258dea 0x18a634780188c4f))) (q (q (w 0x6231ec6f90031 0x192400c463f8dda 0x2e00581f08033 0x7c2008c01103e1) (w 0x1b740f84015802a 0xe261b4838883e3 0xe220e8c36903a1 0x139c0e8438989ce)) (q (w 0x139627784e483a3 0x762273c2171049 0x1dc40f841d986e2 0x19061f488c083e3) (w 0x186a307c6bd0c1d 0x1e04312461b8eea 0x189e3be86268c4b 0x18f2314c69b0c51)))))) (q (q (q (q (q (w 0x1de431f463d8f0a 0x6632980188c7f 0x260a324c59b0ff9 0x133c4f544cd899a) (w 0x1a3e264888e8ca7 0x101a358c5a71329 0xf2c4dc46dd8706 0xcec37d46e98aaa)) (q (w 0x1bc62aa85e88ddb 0xfb42bb46f58e22 0x1dc607a84688df3 0x17a23fec0fd0451) (w 0x23442f448258aae 0x230602782b6911f 0x1c424c1c40d080e 0xca41ad4995904a))) (q (q (w 0x27ae47d85769373 0x27be00a800b1169 0xbe414f89f18022 0x1c341ac835b05fe) (w 0x27d6004815293e7 0x15fa4edc2e113b5 0xc641ad49f789be 0xc044f849f984e2)) (q (w 0x1bf24fdc70d05f6 0x51c25646ed8dda 0x27562aa89d493fb 0x13c00388a30819) (w 0x28061d182b713ff 0x280e13882e106ad 0x17a2502c02903a5 0x10ec4de4a078aa2)))) (q (q (q (w 0x28260428186937b 0x14f4505c4df0a69 0x283e01d813a941b 0x28462ab83cb07f5) (w 0xa8c125832513dd 0x27be386835d06b2 0xd741ac824b0559 0x2856015847e9427)) (q (w 0x26224f8c70d13e1 0x105c26b4a17834e 0x7600e838a9433 0x282a289c20d0a25) (w 0x41c23c4a1b8796 0x12ec25e8380943b 0x2886111813c943f 0x111231bc5fd0c6d))) (q (q (w 0x288e23e847501a2 0xe4c512c5190a09 0x24ee287893a944f 0xcb4514c2a906b5) (w 0x1bfc32586911457 0x62c0d581a90346 0x28be1c98504945b 0x15ca518c2f913e1)) (q (w 0x15d2519c3b50762 0xfea51ac5770776 0x15e200ec3fd003a 0x62c26e4a378552) (w 0xf461f183d09473 0x18ac2d685130b61 0xc94008451386e6 0x43408489a69477))))) (q (q (q (q (w 0xf6429a46d18da2 0xaa41af49a787ba 0x18be2fe862e86bf 0x28f620a81970ff1) (w 0x141a0e6c6090399 0x1372304c50d076a 0xe7423e4a3f882a 0x42408188b49483)) (q (w 0x4f40b4813e9487 0xec4511416986b2 0xe4c5114a4586f2 0x3140754a4786f2) (w 0xff2524c13d027e 0x17f431d4a4b8796 0x293e154835c949b 0x136a528c10d1481))) (q (q (w 0x6a43254a53882a 0x614368866d00fe 0x1c1c3598183107a 0x168437d483d8316) (w 0x1414018820294ab 0x11442a54a578a0e 0x296e290838094b3 0x297624d84970701)) (q (w 0x28ba52fc51d0a09 0xecc4e64a2f8a3a 0x12841c04a618a0a 0xc0c1ae44a18946) (w 0x11641f387e294c7 0x299618185c08fc7 0x27c2533c9cb14ad 0x1c52534c32f0662)))) (q (q (q (w 0x26564ca8a5594aa 0x26224dec59d1379 0xa842bd49898356 0x29b624087f894d7) (w 0x1c3a36ec3c70db9 0x1c442aa88d10a2e 0x29c628b888e94df 0x61a539c3970a09)) (q (w 0x192c4ce808d0da2 0x65c0d486b3107a 0x10ec23346d18316 0x101c1d983a2907b) (w 0x136423286d0933b 0x2654382849f0cda 0x150c25046d18902 0x234451685730cda))) (q (q (w 0x1204386870309b2 0x167c2f489bf14de 0x120438a86d10e0e 0x29d626f84f88da3) (w 0x101c42d83830e1e 0x826104885894ef 0x11f242cc58f0b7d 0x258a400c3991002)) (q (w 0xe024b1c3790b16 0xaf42c44a7988aa 0x1c3a15ec57f0b0a 0x1394537855514ce) (w 0x1c0c52a85e90e22 0x12243b846d18da2 0x29be5388a668ee3 0x101a378c6f10e1d)))))))) (q (q (q (q (q (q (q (w 0xe345114a71900e 0x290c3364a7b86f2 0x290e240849308fa 0x103453ec0290405) (w 0x29cc1cb850d042e 0x1c1453fc70309ca 0x80a540c9bf132a 0x85c5408a43000e)) (q (w 0x1c5c1cb8a730a1a 0x1c1438184e50da2 0x10ec2554a43932a 0x10ec4ca870514e2) (w 0x1c1c4df85950e12 0x1c5c52188d30e2a 0x165437844ab8da2 0x26fe38a87110e2e))) (q (q (w 0x26fa521c3730c39 0x27c2255c6d10956 0x12fa368c32b064e 0xa1c2fe49bf86f2) (w 0x6fc1ac4a718502 0x2a0e18189809503 0x15ca542c3e11299 0x108c28b885b07c6)) (q (w 0x1bd637a870e950f 0x2542544c4231205 0x8642bc4951884e 0x216c460840c9517) (w 0xdf425248c1872e 0x14c0c244a586ee 0xd6a547c40f151b 0x146c3084a918366)))) (q (q (q (w 0x1a4419689f29527 0x62c0d681a50dfe 0x28c24f9ca2d0cda 0xac42c24a2d853a) (w 0x28c630b86388563 0x144a54ac38311cd 0xeae26e85ad0756 0x277a289c4510889)) (q (w 0x2a5e1cb847d01a2 0x277a54cca55111d 0xe042e9845508b6 0x29a453f84230ad6) (w 0x14342828a27042e 0x1c343818a9909ca 0x1c2425c86910966 0x265438283970956))) (q (q (w 0x3344c74a7f8e0e 0x29fc37a4a9b81aa 0xefc3ff46f594aa 0x201c2824a558a0a) (w 0x161c1d54a7f8a2e 0x146c2a18a690ba6 0x1c0438585051306 0x158427b870309ca)) (q (w 0x1a4425988070e2e 0x12d44478a7f0972 0x1c0c27284ab096e 0x1c542cf87090876) (w 0x18544ca87050dea 0x1bd42cf87110de2 0xc142e043ab8e2a 0x139453746158a3e))))) (q (q (q (q (w 0x137c15e46f18e06 0x18e4378870f0e22 0x121c46984850c2e 0x167c21d83ab0902) (w 0x12dc25a86f508ca 0x12ac380870b0e12 0xe3c52f43ab8e2a 0x18e61088202871f)) (q (w 0xe0215eca310579 0xf8c20346f187d2 0xe261c4853a8deb 0x19b2380c43b08d1) (w 0x65c1ad8219145a 0x1bfc359832d13de 0x52c0c0470b811a 0x271c041870a8e1f))) (q (q (w 0x86c534470b8316 0x1640b880bb016e 0xb340ba48079322 0xa9c53489f10ba6) (w 0x150c1f285770542 0x1c2c2058807056e 0x1a4454c842b0316 0x12ac25987090972)) (q (w 0x192c1d589950e0a 0xb361d58a9913e6 0x20f21d5c32502d5 0xecc4c143e58b3e) (w 0x1b441ac44ab86ee 0x15dc2b9821d0b72 0x17344fd83588e17 0x174a385c70b0a8a)))) (q (q (q (w 0x15dc2b983510b6a 0x16f42b6835686a3 0x17142a285cd13f6 0xd4425984d6900f) (w 0x201c240870b0316 0x17d437f85ed0e2e 0x16fa447c5f10e26 0x223c4fd88d38b1a)) (q (w 0xaa44f8864b082e 0x15dc2b9821d053e 0x1c5c2fa86ff100e 0x192e2f887130bda) (w 0x27ec4f8858d0b85 0x15cc2bc8545054a 0x148c36883568b87 0x174a447c5710b72))) (q (q (w 0xa7c36889f10b1a 0x1f8c44785750c22 0x223e403870d0e06 0x10c40dc84cd0d65) (w 0x16dc2e984b307ce 0x148c368835b06ae 0x1bf440383bb0ae2 0x1ace38287110796)) (q (w 0x15d42e0829f13f5 0x192c403888f0d66 0x1c5c2fa86ff0e0a 0x192e2f887130bda) (w 0x27ec4f8858d0b79 0x12ba359c29f054a 0x192c38449958972 0x271e0a3868e8c97)))))) (q (q (q (q (q (w 0x1c2a325c64b0599 0x15ca1a8c80706a2 0x2672385c38107da 0x14841c083e114ee) (w 0x1c542b9850f0a2e 0xd4422c8711100e 0x175c2ea870d0e06 0x17b438b85f50dfe)) (q (w 0x135a1a8c5f10e26 0x223c1a847118972 0x17b438b85f50dfe 0x27c21a8c5f10e26) (w 0x15dc14f89fb11a6 0x170e2e188070a46 0x201c4bc86d10ba5 0x20ac07682da8da3))) (q (q (w 0x201c3478706900f 0xb840a386fb0566 0x1c342df87150dfa 0x12ec22986910966) (w 0x109c1c0858b0da2 0x1c4c1a885c30846 0x17b42f886ff0e2e 0x175438687030bea)) (q (w 0xb363258709059a 0x14121a8c2b312e5 0xc042e045c38a2e 0x1b462da85728c97) (w 0x61a37ec2cb0b79 0x107c26d46ff811a 0xb406881d28e07 0x1cb42ab87208e1b)))) (q (q (q (w 0x1c5e0a586d48e27 0xbdc39948078096 0x20ae083866e85ef 0x136a447c1a50d25) (w 0x1440ea49738972 0x21bc249882a93df 0x1144402482b8e66 0x27ce4ab839908fa)) (q (w 0x1c5a516c4930e65 0x130c26e4717829a 0x9dc2fd4a318912 0x12e450b427384e6) (w 0xc6c17a834884ef 0x5400886d485eb 0x105c3264a5f8e52 0x1cbc2a6872c94d3))) (q (q (w 0xa4131863894df 0x15dc1f189828c73 0x1034203850d0c72 0x153439785570e42) (w 0x139439685550e56 0xa641344a778e3e 0x2a6625c89e894ff 0x9b252fc00b14bd)) (q (w 0xa6c1354a9d810e 0x2a862b8826c953f 0xa3c13545018a02 0x175c24089b69547) (w 0x10ac32684110bc6 0x1c8453b854d0e5e 0x6124dbc72d0aae 0x259c15b80531472))))) (q (q (q (q (w 0x12044db86b5108a 0x1bec20885e30bae 0x153439784230ab2 0x29dc39685570e42) (w 0x43408586d4936f 0x2542074a7788fe 0x1c8c41e8730954b 0x814137483d872e)) (q (w 0x20f4395492b9256 0x1204392872d0aaa 0x26dc1c185e30bba 0x9b4121826e907b) (w 0x2a9e11c8268936f 0x9b2554c2490471 0x7fc2834aab8536 0x20f641e8712955b))) (q (q (w 0xada557c09d0819 0x1ca452f4ab187be 0x2ace17f835c94bf 0xbe41ac4ab58546) (w 0x26e255cc325156f 0xcf42f449b9853a 0x2af62f885531577 0x17a255fc32506b1)) (q (w 0x9b2560c3390bea 0xc9452f4ac3811e 0x31c0ba4ac58652 0x85c1024ac782e2) (w 0x2b2e0dc835c9593 0x15da566c1ff04d1 0x22c5344acf8496 0x1c82568c6fb108a)))) (q (q (q (w 0x107c20a864d011a 0x1c062cf870095a7 0x2b5639784190c99 0x1b5256bc3cb095d) (w 0x297a56cc0cd1322 0x1a2a56dc2f905fe 0x8b429b4add834a 0x11d4386847c95bf)) (q (w 0x23e647c850c8e1b 0x230a570c22d0a75 0xd22571c1e5051e 0xc7c2f385d905d6) (w 0x144e289847c95cb 0x26da573c39912ae 0x79411c4ae9805a 0x2bae4db892b040a))) (q (q (w 0x1032576c92b00a2 0x2bbe4b38ab19562 0x26da578c4df09fd 0x11f2579c26f00a2) (w 0x2bd62068a5994b2 0x255e1cc895712ce 0x24aa57bc9e51291 0x14c0288967072e)) (q (w 0x20b43a34af9830a 0x9ba416c7450e96 0x259a57dc1d503a6 0x255a57ec36b06da) (w 0x2baa4abc09d021a 0x62402986e51536 0x130c3cb8957013a 0x207448084c10f4e))))))) (q (q (q (q (q (q (w 0x259c1cb8aec95d7 0x6243d3895715d6 0x1e5c40e8901013a 0x259a575c4c30982) (w 0x84c02a8205072e 0x2bfe04e826d04d6 0xe5c580c0551255 0x16ea581c40d0816)) (q (w 0xabc1638b058ae2 0xd4c10c830b060e 0x17644f242af8166 0x1c94083867d0bce) (w 0x13043cb8aeb103a 0x124c4a0430b8986 0x149c2e087b105e6 0x252414882990f5a))) (q (q (w 0xe3423882af0616 0x24ac11a805512ce 0x1c94083867d127a 0x1b9458182710316) (w 0x1e9c4ab8aeb0216 0x240404e84c30f2e 0x2912157c4c1103a 0x2cc14c8433119e)) (q (w 0x259c1e7809d1606 0x42c37282af072e 0x130c3cb895715d6 0x240440e84c10f4e) (w 0x179c2ec827115ee 0x2bac39281070cfa 0x207426084c30f2e 0x218c3d742af8316)))) (q (q (q (w 0xabc136873f03e6 0x3b404e85df0bce 0x24042608aeb0e4a 0x42c3728af9103a) (w 0x1e9c3cb895715d6 0x130c2608901013a 0x24c54742af903a 0x43408586e48617)) (q (w 0x60c54d8802919f 0x207418588cf030e 0x250640b8901072e 0x141428682170405) (w 0x3540a686e4951f 0x2340838a1d0302 0x69c32c867d0d42 0x200a575c1ad0356))) (q (q (w 0x61c23c880381aa 0x1ec4083883b093e 0x207417582ed0cfa 0x2b94350483b902e) (w 0x233c33e814d0e7e 0x21740c38185020e 0x11c437f485d868e 0x21740d68aeb0cb2)) (q (w 0x6ac33e43998732 0x11fa42ec10710ba 0x21740c381831006 0x240440e883b0732) (w 0x179c4764399902e 0x1eba401c7090bc6 0x200c17082d90566 0x177c2f3806d1272))))) (q (q (q (q (w 0x24f4157870903f2 0x1c941cc89491282 0x177c2f388609007 0x61c076870903f2) (w 0x9c44a187aa9077 0x200c39f883b06ba 0x1c940fc83991292 0x179c3848941127a)) (q (w 0x1304157881d0bc6 0x177c2f382dc8733 0x20ee18c83109007 0x19aa42ec10b0305) (w 0x1432430c67b0216 0x149c2de48cf872e 0x13fe1c184fe91db 0x2a3a401c1f91005))) (q (q (w 0x178c5784941872e 0x1eac4a1c1f90bbe 0x1c9415784c10e12 0x119420783831046) (w 0x1ebc44084c100a6 0x250c3d749498982 0x13043848725127e 0x35449e847f0706)) (q (w 0x5e415789491536 0x27ca4a1c399103a 0x5e44a188850dce 0x20124a1c399103a) (w 0x20724a4c471092e 0x1f12572c9430312 0x290c0fe48cb9196 0x9f44f241fd86c6)))) (q (q (q (w 0x2bae1f384329487 0x23d257bc4c10e49 0x23d627b82af0982 0x258e23789630889) (w 0x177c2f184ff08e9 0x252227fc4df03f2 0x258c27f49498026 0x130427b85610f5e)) (q (w 0x2bdc373881d0216 0x258e260865889ff 0x41c47a894909fd 0x207457b80ed0dce) (w 0x130433e44ff927e 0x1c26260870891eb 0x43444082af09fe 0x20740c4881d0216))) (q (q (w 0x29cc3da44ff9286 0x2a3a4a1c4ef09e2 0xe5c40e810d09ca 0x24f44a3836d055e) (w 0xabc384494989fe 0x252452c898e8e13 0x24f41cb8947081a 0x263a27fc4ff1286)) (q (w 0x25261cb894715ea 0x1eba4c7c4c10f59 0x13043d84a598982 0x1034414890295eb) (w 0xf3c20548298026 0xe5c1c688310702 0x13f2414c0131052 0xe5c49e883183f2)))))) (q (q (q (q (q (w 0x2bdc2ef85e30706 0x20ea481c50f0e12 0x296411685d30566 0x15ac22a8453127e) (w 0x179c481840d08ea 0x2204414870915ee 0x2074572810d0216 0x24e437384ff131e)) (q (w 0xbcc2e08af49077 0xe5c285490385c2 0x1c240f981f9127a 0x179c41d890305ba) (w 0x23d40768af70bbe 0x177e40e8ae5020e 0xbcc07688030e11 0x1b9c414849715ea))) (q (q (w 0x220457b810711ea 0x177c40e810d0216 0x13fe27f898f15ca 0x13fc49e84e51281) (w 0x42c4408013055e 0x240440e8ae5021a 0x177e116831089ff 0x200e014802b0a19)) (q (w 0x13fc036890715ed 0x1c24116893d0e12 0x1bd42bb4829927e 0x9c413f898f0846) (w 0x20a449c46f58e12 0x263c46683809053 0x2214138827f0dea 0x2344b187090dce)))) (q (q (q (w 0x11f423f84511202 0xe6440e84ff02f6 0xe5c272850c88a3 0xe640bd88851052) (w 0xe6640e84ff1202 0x974480839708a1 0x7cc03685e30bce 0x81c27f87090732)) (q (w 0x207404c8399055e 0x442157c4ff1202 0x24ca1ccc007001e 0x145c28343918722) (w 0xabe157881688a3 0x14da27fc09911b1 0xf8415b45e389be 0x1bd612a80108dcf))) (q (q (w 0x612384c3b31145 0x137c2c04817829a 0x20a62908572903b 0x20ee03b807d0c8d) (w 0x20ec35f80730ca9 0x1fdc443871a9077 0x22062f88a3e8fef 0x221e35c819b0ca1)) (q (w 0x16f22b2c5510ac9 0x67444348f58432 0x2652480c18b017e 0xa5c3b049038bce) (w 0x2c31249078cc6 0x2a499c7c10022 0x9a249cc2910516 0x7c4008800b03aa))))) (q (q (q (q (w 0x24f6008800b03a6 0x1d04008800b10a9 0x258e19d8854927f 0x263e0828097030d) (w 0x1c924b1c9630da9 0x1ad24cac73f0676 0xd044ec484f909e 0x1c6419e86fa93b3)) (q (w 0x7c449e4a3f93b2 0x9a40258a04927b 0xcfc38c4a0584d6 0x21dc56d4a598686) (w 0x21de52c884f036e 0x1b5a572c015127d 0x213c0db88770676 0xa2c37d46d794b2))) (q (q (w 0x21de19d833d15b6 0x20da57ac3cb1205 0x213a36bc6d710ee 0x5449e483794b2) (w 0x181e19c860690ef 0x114c222480f901e 0x2c008860e927b 0x2bde36280150d8a)) (q (w 0x2c00880150db5 0x25c36d4af98eb2 0x2c2626f8986960f 0x752583c091160d) (w 0x9a41368235012e 0x51c57a4b0b851e 0x179420b8a4a961b 0x18241cf4b0f8bce)))) (q (q (q (w 0x2c4e19d871a9623 0x2c563ad83850ea5 0x9a2589cb130e69 0x2c6610c8b178426) (w 0x2c4a58dc1b51411 0x151457146d78dae 0x2c7e04b8188963b 0x1b5a590cb0f0c99)) (q (w 0x107c3c846d79026 0x2bd439f4b23882e 0x5043a2873b0d2a 0x1a440d1866c95eb) (w 0x179c2ed898c8d23 0x2a660a38a98964b 0x193c3a584931649 0x1d1a593c6710e76))) (q (q (w 0x263439d4b29901a 0x24fc1998af8931b 0x2cb64098b129657 0x2cbe04b809112c5) (w 0x2cb40c3835304d9 0xcec52f4b31965e 0x4345984b33927e 0xa2c133823512c6)) (q (w 0xbec1808b2f1666 0x3c4db4267965a 0x1cb459087209663 0x1d14587864e9643) (w 0x2c3e590833b0e76 0x2652590c4b90d29 0x2cc4036809d161e 0xa2c122835b0372))))))))) (q (q (q (q (q (q (q (q (w 0x1d02587c267165a 0x2cc600a8a5f0676 0x2cc41458b0f04d1 0x2cb417d830104ce) (w 0x11e42408b2484cf 0x51c25c84ac961f 0x1a4c5878435132a 0x2cb42f3818b0366)) (q (w 0x2c9619d88450216 0x1a4c0cfc19f161d 0x2c940c1880701aa 0x9ac04588450c9a) (w 0xcec12b80090216 0x201c597826a900f 0x297c14586d70cde 0x2cb417d83010676))) (q (q (w 0xb40a98188900f 0x2c343904b0f83aa 0x42c10289951292 0x6cc3498b0f0012) (w 0x994122872d06b6 0x297c1458807046a 0xc0419d87290e3e 0x201e1338b2d05f6)) (q (w 0x8140c4894915e9 0x2bd63a080090216 0x2ccc1358235161d 0x6cc18082fb15ea) (w 0x2cb41a982670e72 0x25cc4ca4af5900e 0x2bd404e873b082e 0x6cc0dc86950c9e)))) (q (q (q (w 0x2cb42f385db0316 0x3540cf4af5900e 0x2cc419481830d2a 0xd6c39d864f0216) (w 0x18e404e808b165e 0xa2c433419f965a 0x42c0168b3312c6 0x19c457a819f030e)) (q (w 0xc0436b8267100e 0x67e51f8b2d05f6 0x1ccc2f384931019 0xa6414b864d0e5e) (w 0x4344b1805104d6 0x2cb40c381850216 0x1bec0cf86d70cde 0x29da133c33b067a))) (q (q (w 0xa64397841913c6 0x179c2f282c306b6 0x2114048806d165a 0x211c085818301aa) (w 0x99c045864d012e 0x201e19d833d0df6 0xc341488239162d 0x2cb41338091100e)) (q (w 0x1bec0cf86d7061e 0x2652133c33b067a 0x6cc34985db1336 0x99c0c58b2d0926) (w 0x1b5c337819f0e66 0x2632133c5e70676 0x27642f385db013a 0x1c11c48078926))))) (q (q (q (q (w 0x9b2423c213040a 0x19c41878847100e 0x1c644ec874b0dae 0x211e04e8b26900f) (w 0x80411c8aff1319 0x176c403884704da 0x1c644ec830f0bce 0x67c3a584930146)) (q (w 0x201e36b82670ce2 0x2764403884704d5 0x99c0cf80a30e32 0xa6459448078dae) (w 0x276459685e7100e 0x67c3a584930e32 0x67e36b82670ce2 0x67a403c14b10b9))) (q (q (w 0x99c36b86710352 0x4344a98854833f 0x22c0c381850216 0x67c32781b9052e) (w 0x2cb4133871913b2 0x22c0488018833f 0xc040054267812e 0x16e4539484785f6)) (q (w 0xcdc4f8485d952e 0xac0c4495395f2 0x137c395498d821a 0x2f41f5806a93c7) (w 0x1dc32643eb816a 0x4f4477813494ef 0x4d2477c105006a 0xfbc0344af58436)))) (q (q (q (w 0x297a1f7c16b02de 0x61a586caf9066a 0xc041ae4b0f805a 0x2c96100826c962f) (w 0x2043074b279006 0xb41364b29810e 0x154c2b44b2f804e 0x2cde1be8430966b)) (q (w 0x2ce604180890c1d 0x2cee136804d0471 0x86410981e51632 0xa841538af69633) (w 0x2cfe01c8136967b 0xac25a0c4cb12f5 0xabc4c442b18876 0x19a44c486b89687))) (q (q (w 0xabc2598301060a 0x17d426e49898902 0xacc45c8580968b 0x84c28386b50d8e) (w 0x148c35e85c109ca 0x2d1e35b86cd0b0e 0x2d1c5a4c5a10d69 0x24925a3c9790d9a)) (q (w 0x16342dd4b4b81ea 0xacc4968462969b 0x150c36688b90702 0x169436286bd0ba6) (w 0x287c488868a925b 0x1ad42fa81ab125a 0xbf435c88650cd2 0xb8416182c505f6)))))) (q (q (q (q (q (w 0x273c36386c50d7a 0x27f2432c5210b1a 0x21942df49118876 0x2d1c57b858d169a) (w 0x9dc35c48658d6e 0xc9c361868b125b 0x16125a3c5d3065e 0xac43614b4d8876)) (q (w 0x173436688b9059e 0xe04360845d0b46 0x1b145a3854314ba 0x148415785b90902) (w 0x145c36385b50d7a 0x26744ea86be8563 0xd640e1849f0d82 0x167450b86b90552))) (q (q (w 0x15dc36486cd1172 0xabc36384810d7a 0xc9c49648b98d16 0xe042a183e11172) (w 0x1f8c22c86c30d16 0xabc15884b3143e 0x148428b85b915ee 0x1b1435e850f0a46)) (q (w 0x2d0a158c8650902 0xbec35c84b30902 0x16342de82fd0cd2 0x26242e385bc9173) (w 0xac443288b915ee 0x15e42e288f49173 0x17d44f248f58ae6 0xabc0d68b44925b)))) (q (q (q (w 0x2cf415286470d72 0x262647a84110902 0xc0435c85f513a1 0x19a4157858b0b7a) (w 0x15d42a184a10702 0x120436286bd1312 0x2bdc47a83b90822 0x16f247ac2b110ca)) (q (w 0x26262c685d30586 0x1dc62cf843b0ee1 0xabc36686c30d6a 0x297425086c10cd2) (w 0x22e447a89890a86 0x1b1435e88650562 0x219621783808563 0x111451180090741))) (q (q (w 0x8841df852a8743 0x147c28348b98b72 0x2746029815491eb 0xe8c45183e11305) (w 0x12242ec8710942f 0x287c19885d28bb3 0x24b60d5892c968b 0x19c25a3c6d70271)) (q (w 0x297a245c74b0916 0xd74165821d0496 0x67c2df85c106b2 0x20dc24084890e46) (w 0xa6448a872e969f 0x24560dc864d04e2 0x1c8c0cf85c90b7d 0x24541ab833b106e))))) (q (q (q (q (w 0x1c8c0cf85c10a1e 0x176c2408b4f0912 0x1bec199871b0bca 0x245619d8837067a) (w 0x28b25a7c3bb0a55 0x245619d866f122a 0x28b624384890d11 0x9aa5a8c4930cf5)) (q (w 0x2d4e1dd85270ae2 0x28b65168b510f49 0x2d4623a83b51389 0x1a1a5aac4890d05) (w 0xcac1ab4b578912 0x1341344b598516 0x2d1c2df882a96b7 0x120452f82c90596))) (q (q (w 0xd74145829106b2 0x1bec59686d7036e 0x20ae48a833b067a 0xcfe415833f109d) (w 0x20ae194832515ed 0x9b248ac0951605 0xfc40344b0396b6 0xa9414f8af6968f)) (q (w 0x87410b826c96b7 0x74c57e86de96bb 0x2d861db803a96bf 0x2d8e0ce81ad0c8d) (w 0x2d96152829f14bd 0x1c824cdc1911335 0x2cd25b3c72f082a 0xa8c52f4b358be2)))) (q (q (q (w 0x50c1894b69853a 0x2db62ac85e896d7 0xd2a5b7c559103d 0x1b525b8c31f034e) (w 0x4fa5b9c101020a 0x2dd629483bf0786 0x1902272c37109c9 0x35449e4641849e)) (q (w 0x221e5b18886927b 0x2ad255cc1bd1571 0xdb45424b638382 0x2ce60468b38950b) (w 0x1c025bbc4271051 0x41458d47018992 0x2c760f68b1c9637 0x1ba2598cb311665))) (q (q (w 0xee452246e98996 0x26f626589bc948b 0xbd2255c3b90955 0x131c56042f58666) (w 0x131e2f88a528667 0x1ac2408c00d1021 0x1c57f44c38986 0x245600389148d63)) (q (w 0x290a480c1771201 0x6342ec4a43866a 0x294e0f68b448bb3 0x25aa477c1e711dd) (w 0x7b44c5496b800e 0x281e2f88a069317 0x2792560c4c90961 0x344f949e5866a))))))) (q (q (q (q (q (q (w 0x2bc62aa8af093e7 0x24b257fc5ed09b9 0xcdc319492d866a 0x27ae2f789ea8c67) (w 0xf9247cc59b11f1 0x126c53d43e58992 0x131e26284c68993 0x9da53dc55915bd)) (q (w 0x131444042778982 0x2b7e0f68ae29103 0x23ba521c5f31485 0x6e44b548ef8012) (w 0x2b8e2ab898692d7 0x2092262c4c5140d 0xa643594a078996 0x2bbe04e8aee8d67))) (q (q (w 0x18ca578c59d15e1 0x9241e946338be6 0x2d1602982b69667 0x2852572c74115c9) (w 0x176c51c4a15804e 0xd6a51cc33f0bce 0x19343498297065a 0x223a5bcc1a90346)) (q (w 0xa5c148864d158a 0x19bc36b835d06b2 0x176c51c84dd16f2 0x1bec596833f0bce) (w 0x2cc219fc33b067a 0x52c1f7488f9252 0x376007832501ba 0x27d21f7c4b9138d)))) (q (q (q (w 0x15412149f5800e 0x102c136824384de 0xa6456a4a398822 0x1c841368ad5852e) (w 0xcf437d8b2d1472 0xcfa51cc33f0676 0x6e45344b79882a 0x9245ae8b3112d2)) (q (w 0x1cbc2bb857904d6 0x1bec5968ad516f2 0x104419d8837067a 0x140c5644a69867e) (w 0x107c3264ad58062 0x84c4474b798372 0x2de41ae835b12d2 0x2b5459685790e5e))) (q (q (w 0x104419e86fb081a 0xcec5348721067e 0x612447ca39106e 0x1cbc5bc818715b2) (w 0x1034018888f0532 0x2cb451c8a690e42 0xcec19e86fb106e 0xcfc568833f0822)) (q (w 0xcee19d833d106e 0x1a7219ec32706ad 0x2aa219fc645082e 0x2c0c554488f80aa) (w 0x13cc2ba4a3984d2 0x1542fc4a6989e2 0x102c1e38ac09553 0x2b660d1869695a3))))) (q (q (q (q (w 0x14aa5bcc0511409 0x26a2295c5070c12 0x205a2f3c5e70bc2 0x6cc4d246098122) (w 0x18be3178514934b 0xe424d4c1b3157d 0x10ec56043918132 0x26c04a860e957f)) (q (w 0x2df600a8afa96f7 0xa440f889390022 0x5431e49398516 0x1f163e2800b0022) (w 0x11aa588cb110a19 0x3b40c44b7f8706 0x2e0e22a84789703 0x70a5c2c3cb0a71))) (q (q (w 0xfc40354b878856 0x9b4273840c87e3 0x2e2e03382549713 0x2c008801503b1) (w 0x540e94b8d89de 0x198c20c8792971f 0x2e4e26f85849723 0x2e56180829106ad)) (q (w 0x26764ce836b080d 0x13625cbc1bf06b5 0xecc4a64b99945a 0x2e6e23c847f110a) (w 0x2e762c584590b7d 0x102a5cfc68f0d85 0x235a5d0c04d00aa 0xcec33848d785e6)))) (q (q (q (w 0x119408688609747 0x2e2604e8b8890c3 0x19fc00880150cd5 0x18fa5d2c67f0016) (w 0x1ee400a80110016 0x5400581d4974f 0x4400586de9753 0xc523c5c78b002a)) (q (w 0x16944ae43158676 0x2eae2ac895d89be 0x1b7a5d6c56d0b79 0x120420382af1432) (w 0x12cc2de85bf0ae2 0xdb400c8bad0ba6 0x341b58013002e 0x241436a4a198316))) (q (q (w 0x1b944b18147045a 0x24fc31286290c7e 0x1cea45ac1e3116a 0x1b4327840b00ee) (w 0x241612c825d045a 0xcec482493f8682 0x7f2482c93f0e32 0x10ec21c83cb083a)) (q (w 0x27f425784d709f2 0x51c2ce84df03f6 0x1cc4393864d0e56 0x7ee15786930e32) (w 0x73c1598147062d 0x1a9c3b987cb0f66 0x7e40fb81f50e86 0x73e48281fb0682)))))) (q (q (q (q (q (w 0x1ebc3d4895d0e49 0x102c3c741cf839e 0x7e412e806d00ee 0x1f1c3a2872d0676) (w 0x1f1a0e7c1cf0cbe 0x73c0fac55d0ab2 0x7de37682cc839f 0x4ae167812b01cd)) (q (w 0x7ee45a82b90016 0x30400a82bb039d 0x7dc240818b03f6 0x50c35041cf855e) (w 0x12cc13881ce83f7 0x2a1428b85710a1e 0x14841c083d5143e 0x2e742d488cb0b7a))) (q (q (w 0x270c154829f1432 0xd5c1ac85d30b7e 0xae409541cf911a 0x287c0e7800f0022) (w 0x232c2de85bf0a42 0x28642d485d3173a 0xd5c154829f06b2 0xcec5b7412b9386)) (q (w 0xd5c5d6812a839f 0x7f626f8a7a8257 0x186a15dc51714ad 0x168415982bb103a) (w 0x215414f8b8d16ca 0x440058933174e 0x161c27a858d002a 0xa7c4e1888d0256)))) (q (q (q (w 0xcec2ef412b86ae 0x29fc4f844d78566 0x2b9418c8ba709ae 0x2c0e9893303aa) (w 0x16a446580150022 0x4ac193832b03e2 0x4ac193832b14be 0x177e4de874289af)) (q (w 0x148c2e4c5c90b79 0x15d2095c4d70256 0x1c4439f44d78b9a 0x1ea2388c2af0d2a) (w 0xd0438c47b389be 0x5240fd48b58676 0x21dc53d89fa83f7 0x145c30d84df15ca))) (q (q (w 0x18945d3853d0ada 0x13cc00880150016 0x4ac17d83010a8a 0x27c435982689197) (w 0x4400581d503a6 0x13cc2a2801503e2 0x232c095830105f6 0x186c0fe8ae48d67)) (q (w 0x232c359825714ae 0x540058ba70c4a 0x14f42a28b8d0022 0x4ac18082fb09e6) (w 0x16940fc89128d67 0x24cc57288cb8682 0x297c170861b120b 0x24fe09582fb0602))))) (q (q (q (q (w 0x297c17088cb1265 0x1d0409582fb0602 0xbec49f800b0f6a 0x1ed249fc12b0602) (w 0xb8449f8011120a 0x4ac17d830114be 0x2b9446587c0920b 0xb8448280150f6a)) (q (w 0x4ac18082fb14be 0xc045c682570576 0x21da482c12b05f6 0x24144f8829914d2) (w 0x2416095830105f6 0x2b4218809d0385 0x5c1028a5304da 0x81458140ad8012))) (q (q (w 0x1a3c3ce493f83c2 0xdd4229893f1376 0x12cc35384bf028e 0x4c30d495d8f52) (w 0x1f2c4ae8a53001a 0x11d43b8884092bb 0x19dc37286250daa 0x24fc581836f06d6)) (q (w 0x9a23b8c2af040a 0x1b024b1c1f3044a 0xb6c0f980f11616 0x2d2c159833b05b2) (w 0x244439149c38676 0xabc4e187250d26 0x199c488867a9387 0x244615789c30cfa)))) (q (q (q (w 0x17a42ec8b1f0d99 0x1ebc34387a30aaa 0x231c48887d10d5a 0xe040a984531376) (w 0x1c0068b2f14a6 0xabc19d895d0ee2 0x12cc2088a3503da 0x1c023b8c57707ce)) (q (w 0x26ea488c0f50912 0x21524adc00d12b6 0x1cf44ad82051606 0x19c438c873f1222) (w 0xd6c05687710e92 0x16e42e981f707ce 0x28d42bb85b70a2e 0xc0418182e10aea))) (q (q (w 0xa7c0f682af0256 0x2b635989050656 0x1f2a3b8c23b1715 0x3c433d495b8b4a) (w 0x4c11d495d81fa 0x231c2ec85e88477 0x1ab43d786870f46 0x1e72463c2af0f96)) (q (w 0x19c24e1c73d1196 0x1ea24fdc6811196 0x27ec488873f1196 0x1ba439049119386) (w 0x1cb4392872b0e46 0x231c36649119222 0x271448887cb0aba 0x10ac25f837508a6)))))))) (q (q (q (q (q (q (q (w 0xf9c20888b5037e 0x294c11d8254918f 0x169427e416382c6 0x8ee39887cb03f2) (w 0x16744188a750e59 0xacc2d082da9223 0x24443a1872b1387 0x1cb211dc8b50476)) (q (w 0x8ea488c719045a 0x4440c4423b83ea 0x27ee2078475168a 0x228c11d80ed08f1) (w 0x3c04989fb0706 0x10c40e18771000e 0xf9c25f845304ae 0x8ec0dc88c68477))) (q (q (w 0x143c28b85b902c6 0x15d451a857706b6 0x4ac18182e10b8e 0x1acc482832b053e) (w 0x15d2056c0ad04ae 0xcac05685d30b6e 0x4ac3598905053e 0x4ae2f6897a815b)) (q (w 0x156419d86250c7a 0x4400a800b055e 0xb1c4f88ba715ca 0x174c14c829f09ea) (w 0x58e05686110aea 0x1f3211dc5ed0bd1 0x295c25fc7331196 0xb8427287d90e96)))) (q (q (q (w 0x1ace2f6899e8c7b 0x13623b8c2af0ce2 0x228e15787ed1176 0x231e15786b30d0d) (w 0x231c0fe86b30d05 0x1ace15787711146 0x24cc451c1fd0c35 0x540058ba715ca)) (q (w 0x295c35982f90022 0xabc0fb863d09ca 0x1aa40fe86a68d67 0x231e59084b90d5a) (w 0x1ebc39f81fd0f51 0x139452b88c70f56 0x62463c2af03ee 0x2c482c629034a))) (q (q (w 0x190a4f8c011002a 0x1a524fdc1a50346 0x1ab435486a703fa 0x27c417c8a5713f6) (w 0x7dc27288c70d66 0x11403449fd855e 0x228a50cc17502de 0x2b9449981d30a0e)) (q (w 0x540058ba703e2 0x27f450c82c50022 0xaa414c82af03ee 0x13cc272821906a6) (w 0x7f434343538a7a 0x124c451c6830ce2 0x6f452b8aff0fda 0x1394359863d118e))))) (q (q (q (q (w 0x1ace15781f70316 0x1f643a588cb0e65 0x1fb63f688a30926 0x2bfc3ec84bf0e95) (w 0xbfc10985070fda 0xb8427281f70d66 0x244a25fc2af0316 0x1ccc359c33b0b42)) (q (w 0x244a3f6c7d90e96 0x2bfc3f648a38676 0x231e157818b05c2 0x1a1c33785951145) (w 0x231c3f684930ce2 0x9aa3f6c1f305c2 0x231e00380290472 0x28e443b82f90fd9))) (q (q (w 0x14f427984bf1632 0x51c0a4868a897f 0x19bc07987228fdb 0x292c39040f392ba) (w 0x8b45c249138e5a 0x104425f495d8ab2 0x150c1a9857906b6 0x58e05681630a8a)) (q (w 0x96a1a9c34f09ad 0x4400c44bf8676 0x135615784d493fb 0x186a50cc4930bda) (w 0x1ed400880150016 0x7d411d863c94f7 0x206c15781f7116a 0x18442ba829914ae)))) (q (q (q (w 0x2b41a981630b96 0x135c1ab416389ca 0x54499435382c6 0x1ce03984be8c7b) (w 0x8ec39981f90f99 0x8b452b881b04b2 0x12fe19d82af0ab2 0xd640db899f0d05)) (q (w 0xc9c0d285ed0972 0x2e9c32f87d30d52 0x9c427280ad097e 0x7dc14f82a9054a) (w 0x26941a98299055e 0x105c38844bf82c6 0x1a5432781a50e76 0xd640db87708e23))) (q (q (w 0x2b9434a81a5064e 0x12fc3a5864f1642 0xa7c15482a5015a 0x58e0b189a506a6) (w 0x15642ca833b0475 0x1eac3d7873f0f62 0xabc0fb80ad02c6 0x4aa0b1c3530532)) (q (w 0x1ebc3d8812b8ab2 0x17a225fc2af0f56 0x267e41b8933855e 0xe0c3cf848707c9) (w 0x7d43c7850514e6 0x16544cf855f0ab2 0x8b4039499f8bda 0x198c36680738ab2)))))) (q (q (q (q (q (w 0x1cc3674a7f8fa2 0x29fc4cf87d30cca 0x267e154827109ca 0x1d143a4812b0e95) (w 0x58c41b84bf133e 0xd4c14c82af03ee 0x10ac2bc412b815a 0x12fe268840082c7)) (q (w 0xd6a268c0fd05b9 0xcec189499f8372 0xbac0ca834894ff 0x192e28f864a9617) (w 0x22f258fc58d1129 0x22ca45ec55f00fa 0x10ec4af427b84f6 0x16842d387a292bf))) (q (q (w 0x13d427885ba965f 0x13402186f49697 0x1cb40fc87c68deb 0x1e3a5b7c25d16de) (w 0xd6a5c5c55f0ab2 0xcec39d4b9d852e 0x2ebe0458a9e975b 0x270a5d8c29d06b5)) (q (w 0x2ece19d872301e6 0x1e7c5dac54d0f41 0x21025dcc545176f 0x9625ddc185029a) (w 0x8041cd4227844e 0x141c5ae852a8737 0x2ef60a5887e8a57 0x61246cc08911b1)))) (q (q (q (w 0x5243cb4bbf8116 0xf761ee853e9783 0x295a29fc09504d5 0x5344b64bc38422) (w 0x2f1619d85e892db 0x23d25e3c5170b79 0xcec1a448f583fe 0x2f2e19d89329793)) (q (w 0x29fa5e6c3cb0a69 0xb4c1894bc19782 0xc4e5e086c085a7 0x1b8a387c1010e1d) (w 0xd6c1ae832905fe 0x2b325e0c1bd1572 0x29fa566c1ff1676 0xa2c3714b3b8566))) (q (q (w 0x2f065e08ab90522 0x19ea5e7c54d0f3d 0x6440cb869f1782 0x2f4e2ab879e97a3) (w 0x22425eac2fb0b7d 0xa5c5cb48918aaa 0x15540ff879c972f 0xd2a5ebc79f1472)) (q (w 0x2f6619d834b8bea 0x1e7a5edc0291591 0x2f760ff879d0aaa 0x1d4a5b8c5f516e1) (w 0x16225efc27117b2 0x15b45da444b8896 0x2ed62e985bd0f3e 0x170432b8481125d))))) (q (q (q (q (w 0xa5410e82930f42 0xa3c5db492f855e 0x2f8449786e297c3 0xb844368bb50b1a) (w 0xc64138833b069a 0x2cbc19987530bea 0x2f7c36087530e46 0x1e7c2a688908667)) (q (w 0x15543ce48918b7a 0x24be2e2879f1066 0x21b44488bcf0f42 0x1cf419d834905c2) (w 0xb3a448c5d70ea6 0x228c37182e101be 0x2ee451c81f317ba 0x15e25dac73d0ba6))) (q (q (w 0x1e1c3ce8519084e 0x16442ab85550702 0x2f5c2a186e30f3e 0x2ee45db876b0f36) (w 0x1e94436822e8f3b 0x15343d0892f0aea 0x2ed42c3879d0f3e 0x175c3918b2f0f46)) (q (w 0xc4a117c8910632 0x1cf439187a30566 0x1d4c2fa8bc48f3b 0x8bc39e8723165e) (w 0x8be39e82af0666 0xcce34f831f16d5 0x1b043a9833b045e 0x1cf439187a30566)))) (q (q (q (w 0x174c0dd8b46845f 0x7ac160816f02e6 0x75c00780d30192 0xc6418f869f0572) (w 0x1d4c39e822f0f3a 0x1cf415987a28193 0x2cbc49241d78e46 0x19ec07982eb0f46)) (q (w 0x1c8c39e833b0192 0x1252064c6c10ea6 0x1e8c25684d90872 0xbb417481dd0c26) (w 0x45439186e10f32 0x1d4c2fa8149074a 0xa141e58420845f 0x77453886210466))) (q (q (w 0x185c30c83730c16 0x136c020844907ae 0xc5c26684ad09b2 0x5242fa822f069a) (w 0x1a7c50f8797074a 0xc4c18e831f0636 0x1b843cd87990ed2 0x1d4c12b833b0ed6)) (q (w 0x10615784b30d82 0x136418e84490411 0xd341eb84ad05ae 0x17d426d8b0b05ea) (w 0x1e5c1d28149099a 0x1e6c3cc8769143e 0x12cc19d876b0dc2 0x19ec079833305d6))))))) (q (q (q (q (q (q (w 0x75c06482af0082 0x1d4c391873d0676 0x1d4c360819d0d82 0x61408088428083) (w 0x263c5dd40c98306 0x6ac33d41d78e1e 0x2440a5884083bb 0x6bc4c781d70192)) (q (w 0x23ea0ebc0410193 0x19ec17585f50676 0x8be0f988a28413 0x2f4c3c3809d04da) (w 0x1e8c597867b05d6 0x1d4c02081d70412 0x2cbc5e5873d0e46 0x1cf43a985f50e46))) (q (q (w 0x75c06481dc83af 0x29fa020c0410ea6 0x3263d182b312e2 0x10434f831f0e46) (w 0xd22020c7530e7a 0x153411d41d785a6 0x1e9440c833b0f3e 0x77614c87a1055e)) (q (w 0x8263f28aeb0815 0x1cf2119cbb30f45 0x8ca0eec04103ba 0xcb45e0835705c2) (w 0x8ca160c0410e7a 0xc9c1ab82e105f2 0x2f145eb89b28467 0x15343d0873d0972)))) (q (q (q (w 0x1b8c5e2879f0f2e 0x1e942f688190656 0x2f44160869f0466 0x1cf402081dd055e) (w 0x143c2d785d28583 0x15343d083530a8a 0x1e7c58c86e3178a 0x8cc160835705c2)) (q (w 0x77440c80410e7a 0x8ce3d285ed055e 0x174c51c822f0f45 0x25a41ab88db058e) (w 0x2aca117c73d064e 0xcb406442c1836e 0x1c8c020873d0632 0x6dc58c830c8193))) (q (q (w 0x8bc064835b06ae 0x10439182330d82 0x173c064c1dd1032 0xabc2598b98845f) (w 0x26ca119c7a50bda 0x1e82169c4b30a8a 0x1b8c32b82d30e06 0x8cc17c82ff0382)) (q (w 0x2f44117835b06ae 0x32425981dd0082 0x8be3d285ed055e 0xb0433d8a2d11c9) (w 0xcac19686e30d3e 0x17b415784b3064e 0x6dc5cc42338f4a 0x1b04119835b0316))))) (q (q (q (q (w 0x10415785ed045e 0x32425981dd0f4a 0x17a40568bb68193 0x1e8459785f10676) (w 0x32439182af015a 0x2f52020c73d0082 0x15643cf40c98b1a 0x8be20889e083bb)) (q (w 0x15dc46683ed0701 0xb4e19d83108467 0xaa40b142d78566 0xcec0ee85e885eb) (w 0x1cf4020870703bb 0xbec1ac4311855e 0xcce19d8b6c8627 0x7420eecb2f03b9))) (q (q (w 0x150c1c043538c06 0xf5e2c58a88874b 0xfb62c0844b0b09 0x17f4301863b03a2) (w 0x77439e41d18bf6 0xabc02087070e46 0x24da0eec7530bea 0x206418843cd879a)) (q (w 0x2af2188c7a50bda 0xabc391873d165e 0x2b43d080410e0e 0x1b02020c1dd0622) (w 0x116411941dd81e6 0xc4618c8b3a8467 0x10861b986230929 0x15dc2bc854714b5)))) (q (q (q (w 0x112e21688648893 0x2c0c55344498892 0x12b631b8540892b 0x133628c842f0af1) (w 0x1f1a2a3c127016d 0x1e4a2d7c815118a 0x58a305c7d10aae 0x148c39741638a36)) (q (w 0xd9c236461394be 0x26c592462186c6 0x120c20d86188c47 0xa141a6441b890a) (w 0x11c0b9428585d2 0x18de2d387fc8907 0x195e128824b1065 0x1e42360c54d0f59))) (q (q (w 0x1cba370c5570a9a 0xea381c72b0a2e 0x105433043c38786 0x142a383cb230caa) (w 0xa9c2bc47238a3e 0x1cba3ccc42b0a46 0x19ba3cec7211102 0x19ca17bc8fd05ee)) (q (w 0x19a23d2c8fd128a 0x3ce23280f301ea 0x19e43fec5570d05 0x7c40088ba89083) (w 0x163417e85be9087 0x21b607e870090cb 0x247a448c5450aed 0xe0c1f248a38aba)))))) (q (q (q (q (q (w 0x18f63e0863c91b7 0x23962af85530f21 0x23f633282ed0c99 0xf42292c5250af1) (w 0x1dc32843d180aa 0x17dc318491f8ea2 0x24962fa87528c63 0x1a72418c3851061)) (q (w 0x16b2497c789028e 0x1702276c4ed09d2 0x17f420d45ad8a2e 0xdc41b585048837) (w 0x2516272850686e3 0x2d24b8c4b90d59 0x544fe49b3806e 0x240aa49fd8016))) (q (q (w 0x52438c4a5b800e 0x2ace031816c954f 0x27461f98ac713a1 0x22f247fc8ff0fa5) (w 0xd9425f42d585aa 0xa9c0b14abd86c6 0x2bae02c80b682c7 0x1b7a4e8c9d102e1)) (q (w 0x6b43224b23820a 0x121c2d94b25834e 0x4da5a3c5f505da 0x1e525b5c45908be) (w 0x131a5b6c72105da 0x543144b998972 0x265a5d4c0110016 0x543134997829a)))) (q (q (q (w 0x1a725d9c0110016 0xacc5a64bb5834e 0x2ede0a6863e969b 0x10ec159859f1725) (w 0x2ee60c886969727 0x1a5a4e9c22d13a5 0x150c4f04bbb8972 0x542d086249783)) (q (w 0x2f3e52f800b0022 0x1caa5e8cb490d99 0x1cc25e9c5a10b3a 0x1a524adcbd312b6) (w 0x2b43e94bd58322 0x11aa5eec7cf17af 0x1f125efc385090e 0xbe417f8adb0b36))) (q (q (w 0x1ec42cd872497c3 0x6440cd864497c7 0xcac19387c497cb 0x2fa60e0835a97cf) (w 0x2fae3a3822d0f9d 0x293a55bc327156d 0x2b743234bed8382 0x16743e34add97ca)) (q (w 0x2fc6211857697df 0x19ca5f9c29f06ad 0x19a25fac19d032e 0x1a025fbc19d0356) (w 0x1b925fcc66f0b4a 0x1b9600a80110016 0x2fee0cb81910ccd 0x2fec33481a30d15))))) (q (q (q (q (w 0x2ece3de8bb297f7 0x2ff63d881490e95 0x1d2a372c7a70dc9 0xa744cf47a78926) (w 0x300632d89fc97ff 0x27ec33381a90c89 0x2e940d18ba88c8b 0x300e1958bfe93f7)) (q (w 0x2c5a3d3c7a70ce1 0x19a2602c2a3037e 0x190a603c19b0352 0x191e6038647032e) (w 0x301e33c81a30d39 0x302634281a30d55 0x27ec5d281a30d49 0x5c422f80e893f7))) (q (q (w 0xa741aa4c0b82d6 0xc9431e4c0d837e 0x293e0df8a4e981f 0x2a02608c1bf1451) (w 0x5244f44a81865a 0x30361948c0c9827 0x230442d83e30aed 0x305e0df89b8982b)) (q (w 0x198a51dc3291475 0x1ffa60cc793082e 0xe5c4a18a55148e 0x11545114a5589ee) (w 0x11f260dc39713be 0xcac5f94c1d872e 0x307e116831497e7 0x440f8800b171d)))) (q (q (q (w 0x20161b68804971f 0x1cfa610c397128e 0x2e0c2c94c239642 0x11c448e4b8390be) (w 0x2ae44fe491d805e 0x27f60cd8be50cb6 0xd52156c24f0559 0x103a5f2c1bd1476)) (q (w 0x26440f04805900a 0x2ea63528ba89323 0x1e82612c4570275 0x1e7a613c6850912) (w 0x5344384b5596aa 0x19c4244873c90e3 0x199c244869e9853 0x2a3603f8a8c9857))) (q (q (w 0x2d405d83bd0079 0x2276194889c877b 0x2d12616c14d0305 0x94c1f84b4587c2) (w 0x2dee04e8b7a87e3 0x2f82430c10710c1 0xcec18b4be18606 0x28462658a10862f)) (q (w 0x25b2387c1af0e1d 0x7ac06e496d8362 0x13462d384d081bb 0x1faa585c3351615) (w 0xcd414247eb866e 0x2d1e2cd8b46850b 0x18ba461ca691185 0x166c46b462f89d2)))))))))) (q (q (q (q (q (w 0xf7627583dc91af 0x266a267c4cf1331 0xd0445149998982 0x9ee0cc827a9147) (w 0x12b2418c55b1061 0x168c4ea44ad89d6 0x16c62f685b09337 0x2dba4eac55f04b5)) (q (w 0x7b42244b6f8676 0x30be2cb85b28893 0x24fa260c4c112e5 0x6dc41c493f83ca) (w 0x3760d980dc92e7 0x270a268c34309a1 0x132c56b49c38676 0x257e2d3895e8997))) (q (q (w 0x2d32418c5a31061 0xcec4e94ad78b4e 0x2d3619d8b7093a7 0x8ca5b7c1f516dd) (w 0xa84224423394d2 0x13060c884c08893 0x144a59bc379166d 0x210a289ca150056)) (q (w 0x6a43384a158492 0x122c39e4b718c9e 0x30c619283548917 0x30ce35381470f51) (w 0x1e4239ec4870e79 0x1f7e3ef87c90ab6 0x1f2a61ac4870e01 0x21a261bc7d10aaa)))) (q (q (q (w 0x85c24a48698652 0x1d142aa87429873 0x1ea42aa87aa9877 0x30fe2ab878c987b) (w 0xd72620c73d0e95 0x12e43d84c438522 0x1fb40fd86c2988b 0x31261958bb0988f)) (q (w 0x9aa625c2a306a9 0x14446174c4d80aa 0x91e12383bc8a23 0x2fdc35c4c2f84d6) (w 0x1640e24bf597ea 0x19420e2c0bd0172 0x6b41334c4f8352 0x6ac3384267960e))) (q (q (w 0x22c4c94c518e6a 0x314e20a8a109327 0x19ca62acafd15f5 0x6ec09a4c57989e) (w 0x2ee435c4c5981b2 0x316e01b80109773 0xd3262ec1bb02d5 0x1d522b1c4dd0ac6)) (q (w 0x158c2f44bbb9776 0x69c0ce868a8ac7 0x67435f45e99772 0x6743634bb98ea2) (w 0x23c409a4c5f8eb6 0x67430748f18272 0x10544264c618db6 0x1d6c2aa875c98c7))))) (q (q (q (w 0x319e0408a9e98cb 0x31a630d85550c7d 0x1d6c3b08af10eb9 0xdfc1f1895498d7) (w 0x31b64c1840706ee 0x4e24fbc9f70e89 0xc7c18a4c6f8376 0x30fe61f87c698e3)) (q (w 0x1e3a639ca89080d 0x30fe61f85550ab6 0x31d636385550d91 0x31de029804b0bf1) (w 0x190e0d681ab0c85 0x2c9434b81a50ca1 0x1b140ce8758964b 0x26e04d89b698f3))) (w 0x2b9a63dc4e50a19 0x242894ae78012 0x315604e8c548a27 0x63ec04f0819))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,6612337908430164117279736798462024),(32,1753174),(57,3947868970543292342289),(77,932341341274325127),(86,16712081601),(100,136903694753973),(110,7121258451406152687760),(121,711652309847171095),(149,16175136961),(167,10604478619),(168,64080595611984007657504902),(177,1085494517682217105),(180,66801121396443998319747208),(207,118209916428351),(226,4219216619733198953004432920502408),(230,14905428604010761609222),(231,481917598943272974),(232,163355144567727868511113725296057621217314),(233,873790146729820294),(234,873792345753075846),(235,2596443078644095970021955156049946),(236,124804368777350),(238,963857191877132311),(239,873791246241448070),(240,873793445264703622),(241,873797843311214726),(248,107214464712872),(250,15435948079),(251,11677712430),(253,85765866643483),(254,4243237584543737667631),(257,95668787273862),(258,126455112851590),(259,126455515504774),(260,8855432564711244300430),(275,33247747701406211737231398),(276,4353683833214512390166),(279,1121528814205984849),(281,8892326058356624605360),(283,11678351531),(284,11544125578),(285,545000433480613950),(289,914328042880680078),(291,3570132469184064351383507946291334),(307,7084337941660231131169),(313,117269494144196338226946082),(315,50033685176349),(317,4722659247634904244241),(322,4722659247084745785361),(342,8855504605810728960144),(343,95),(344,1121528809910419486),(347,13691871370),(348,1466514),(349,9187564043226314031272),(350,19940813545863404787735146536871985218),(352,869291496448450713),(358,95663820357678),(361,32989308665898),(362,35968457975834282608156703),(363,517946946456313898),(378,1085495067438227601),(379,136349642924089),(389,932353985255563403),(391,136351858401432),(392,851243555451494426),(393,1121502422705283232),(394,32989308600346),(395,32438948806682),(409,4722897966455855734831),(413,516155),(414,106115221594288),(415,927827294809628700),(421,292768064666468384),(424,4353949547791886106646),(425,213862125977699),(431,8892199941622528737425),(440,15571148995),(441,14499591248083033849922),(452,106994141388998277467815978),(453,12027736550504451858438),(455,1121523315976560841),(456,1085481323139948679),(460,117657945956491),(461,1040455772629491847),(463,963883583378350214),(464,69521204589671502350762184),(465,69521130771167260737863874),(466,8892398121998244970690),(469,58337349238422802915295372),(478,435805674616520401644369838214),(481,1049431081818857606),(482,65289669010057027776749704),(484,2028466290842674116885172300431366),(486,1085497268072161446),(488,130305953980587),(489,131957301805228),(491,75264672261099652355055810),(494,32947139713123221101887532),(498,517963990832963654),(501,435806883542358030672054009992),(502,112434528974226188065472562),(503,517963990765625373),(504,130302598029450),(525,16617155297192223428673112734328700945),(528,2434136767347830231678982132613144),(532,8412670175645416308881),(544,14363033811),(545,117661972979858),(546,14228807826),(547,14363025554),(548,9187564032778806075537),(549,8892357580805304238225),(552,1121528813870399654),(565,531473140380385302),(571,68916704763853643288092819),(577,66497856824778177679360139),(581,1117010365533331514),(586,96768768704678),(592,9187505488733100589209),(594,136354006221005),(597,14564319433),(598,33853944681719847509622818),(607,4058639521273291726862),(608,576510785451450397),(609,47833453879321),(610,64878769987646),(611,62128581632032),(612,136903627759817),(613,481935743771074586),(614,1085494517279621265),(615,4353827965996116664351),(616,391843957598109727),(618,70374918914128),(619,132506721951920),(624,13282155690358707970088),(625,118211795427475),(626,227),(627,136355079839911),(630,576527280676577368),(639,1040445877024710791),(640,72846377854976078946623630),(648,4722911480553876947000),(649,118207567487111),(650,13282196222757367775272),(658,1085481872895901865),(659,1080992019110232232),(660,1117020816129196200),(661,74962256293718159898493070),(671,932341891634380939),(672,1639371844329504812),(675,537328847096122237376208683148),(677,1026940026280878283),(689,2596440617272307952361761436794912),(690,62129655578703),(708,1675405039931916340),(713,136355885252788),(725,316949224232560298457716695088),(726,1121528813870317752),(727,16108011631),(728,545000433883217976),(737,1121528813870399686),(740,136904768463032),(748,38991215381850356149624857),(751,69517477788854081183932474),(753,4243246592293017018410),(755,3800425643785434161174),(756,105563720744993),(763,14351864145614343323654),(764,8486466158039661658246),(765,14315123789751604543522),(766,15089887040847405711394),(767,3350797),(768,14647165183078376472610),(769,3187043),(770,3187015),(771,10603733055),(772,788217906391654539),(773,13825359983),(775,711649014735487006),(776,1085497268139204777),(777,9187527986388124172342),(778,1121523315305160857),(779,14942313105852063088706),(780,15052993570294320398402),(781,1035908187906162790),(784,531476438915244054),(785,1040445325188653191),(786,80273610948722),(787,1080944184179867760),(788,702641815480746012),(791,297137347494716228791800496162),(792,13466420430076284846086),(793,508942495779250208),(795,391843957598208031),(796,11879637135),(798,98967590600818),(799,80273610948714),(800,15906513073),(801,83572547919905),(802,85772108693537),(803,86871620321313),(804,544971292731129894),(805,1121523315305357481),(809,396364600662482975),(811,1121528813870096557),(821,684627416971264024),(839,517964540790104090),(840,783712107270357025),(856,64987400589595533726965899),(857,517946396499173414),(864,131948845293658),(872,9187582063123053093072),(874,80273610948662),(875,12416393279),(877,864771402066083904),(878,114363101438023),(879,927821796849270862),(880,131955220668523),(881,963869287847886934),(882,98967590600794),(883,14832722058),(884,3948067152569081397327),(886,11677458478),(888,8744783628215627874498),(890,584376614251204040031361687691),(892,1085489020191482032),(894,1121523863249158325),(895,932333094467453073),(896,517963990832963606),(897,1121524407836917814),(899,131955220938833),(900,1035947225669755014),(901,596757225045801650684908077250),(902,7969961822627082592394),(903,716158662683549838),(904,927827294809686074),(905,13825335350),(907,716158662817660982),(913,1121523314097201318),(926,117655865073722),(952,684613669988286496),(965,927840490828922958),(972,1121528812259319953),(974,1080977166172602400),(978,1116998270905163831),(979,136349643120698),(985,1035891143395270746),(994,1116991675178483832),(1005,1639370194860736556),(1006,1080959577744744497),(1007,131956832059503),(1008,531485236149411875),(1009,1026942225639678146),(1010,113813011112078),(1011,131956831797359),(1012,33247747651866065744683025),(1013,4722659247634904252433),(1014,711654509138894875),(1015,1117024659184681049),(1016,932357836364963985),(1017,316946804609817446646217383953),(1018,8412692696941886718105),(1019,12886327359),(1020,576509136184016927),(1021,48383880863775),(1022,83570333442072),(1023,74962256293719262832951494),(1024,972895730972352647),(1025,127008760782983),(1026,8412692695292820635790),(1027,968361891486474387),(1028,131951865233501),(1029,8855139778499468304443),(1030,508958440845156369),(1031,12886196287),(1032,8412683683694915035271),(1033,532543),(1034,131956831281259),(1035,720663362090942603),(1036,16644751479),(1037,16644882551),(1038,4353954082181329248306),(1039,33249407921889691860066318),(1040,2454451369739659004851612786491424),(1041,932354531118497878),(1042,4722897966455855898686),(1043,936862535705477259),(1044,1121528814205796553),(1045,7121294485151041167390),(1046,9150665981100053446694),(1047,38690090871220856651710520),(1048,3837386685927263756335),(1049,1121528814205984944),(1050,1121523864993988761),(1051,1294399),(1052,968361891486441614),(1053,927828394320977935),(1054,14563532854),(1055,932341340871843994),(1056,113259899117592),(1057,1026919682631098536),(1058,716150961068228654),(1059,9187505475537685807239),(1060,1085473625417785504),(1061,105563720523806),(1062,576511335207272479),(1063,10603716638),(1064,12885958714),(1065,12885958746),(1066,80273610948666),(1067,716158662817660986),(1068,1121515068766748853),(1069,1040449725382910154),(1070,75264155684704447117074579),(1071,136355885293748),(1072,968361341193633816),(1073,35667554709024130031992854),(1074,136903694655641),(1075,792729753295634571),(1076,869290946961080477),(1077,106114617548960),(1078,4243161012903638130719),(1079,136353803870262),(1080,932333094467510411),(1081,932341891634380959),(1082,14315123807345938333762),(1083,8412526042313250930856),(1084,1080977170870689822),(1085,923333041904107668),(1086,788217906391629963),(1087,720663361889706131),(1088,62128313196576),(1089,788217356300238987),(1090,14430003350),(1091,105563720646689),(1092,932341340804694166),(1093,136352327721024),(1094,1085473625686343855),(1095,15906463915),(1096,132505111232685),(1097,136350046101534),(1098,16644571265),(1099,1085494517078286505),(1100,16644055094),(1101,65289927187888124550340744),(1102,1085473624679514269),(1103,132504104575136),(1104,594273482669258805506443100174),(1105,463901001410535438),(1106,131951999442974),(1107,1035941174596984862),(1108,126450683011155),(1109,113260301770782),(1110,85769557909565),(1111,927847088032440384),(1112,15503745190),(1113,4722659247634971361311),(1114,516143),(1115,121508115734677),(1116,131957033476281),(1117,136354877939814),(1118,355810761995763743),(1119,66528238559257),(1120,1040449725382910156),(1121,9150670557827942449320),(1122,16107036775),(1123,792729753228730503),(1124,16644964481),(1125,4243215040154167599151),(1126,132505715417264),(1127,1040455773166624934),(1128,16107552879),(1129,136903694680245),(1130,131955691233424),(1131,4464503913093844484121),(1132,1040445877024596103),(1133,896279553872953431),(1134,968361341596418201),(1135,7084382987553988771984),(1136,118761685803158),(1137,35667591841229449202196535),(1138,131955220668463),(1139,113812742193233),(1140,58337054090517623562469515),(1141,2028404384168011861222355525255174),(1142,75264635363109004216041640),(1143,55616823422433217888854151),(1144,455612715245090992391564951686),(1145,1116998267818156087),(1146,1121523315976298665),(1147,35665710034614558912618518),(1148,571996609764109536384279568406),(1149,6530723898583773806624),(1150,1116971876787626000),(1151,136351119769643),(1152,62871226962395530910769183),(1153,409868252249038874),(1154,5756041755717075517473),(1155,797233348962942992),(1156,932333094467453063),(1157,8892393606303452627088),(1158,38690090632502035633012768),(1159,38689795687281930933755921),(1160,3624263723),(1161,62263738417238016719765518),(1162,968388282986913931),(1163,7084261359569871495198),(1164,1116999922856960055),(1165,4353949569234174959671),(1166,119310837670039),(1167,7600923328665922953231),(1168,4353683833214512390169),(1169,36574359754197344811474969),(1170,117660630130774),(1171,5571448169104933314598),(1172,103915594293390),(1173,1035924132972314758),(1174,35737819283481),(1175,927827290380263451),(1176,58336906516558436010918024),(1177,70376663924798),(1178,571997214079711165617330774162),(1179,1085497268072218825),(1180,8412584591307564245134),(1181,132505110683753),(1182,14832787611),(1183,69520392757271530147299462),(1184,8523413693780991524998),(1185,125908511481958),(1186,15571148966),(1187,1040449725315760270),(1188,8523422700980246069390),(1189,770203507882049675),(1190,8412710712439907877058),(1191,936862535503962271),(1192,1085485721589465289),(1193,7084360467906450227263),(1194,74962293209726508034818248),(1195,8412683685342639022215),(1196,932356186828955783),(1197,1884279),(1198,3984978655114472939567),(1199,4280162589091381600311),(1200,136903694032953),(1201,96768767647783),(1202,1121515066820534441),(1203,932356186829086879),(1204,106115020226720),(1205,515043509754858294182025461899),(1206,87421711687819),(1207,106115221528736),(1208,85769558138971),(1209,968380033428299918),(1210,4464643520833666670617),(1211,932333094467453067),(1212,136905573990569),(1213,4722911481653858385982),(1214,109412682498185),(1215,1121528813870252208),(1216,869298094524833945),(1217,114363102494918),(1218,132505110650929),(1219,4058765635258407313450),(1220,1121526065158389941),(1221,72846340898429289400500397),(1222,968383331963191431),(1223,788217906391621767),(1224,62871780445800678707839110),(1225,788217356233130129),(1226,737343),(1227,5866771764703841624203),(1228,576510785988321309),(1229,3948071662766516789327),(1230,8486479672687237652682),(1231,869298093987979409),(1232,869295894494970001),(1233,616567892008640794358029500486),(1234,106115221414045),(1235,495454789460271181),(1236,869295895300268189),(1237,55616491349509745386070151),(1238,106115221397657),(1239,458091013175300982749267083404),(1240,932332544376094859),(1241,53198971783200660266270860),(1242,9187577559523492823249),(1243,96218408665226),(1244,869289846577012881),(1245,118761685926023),(1246,4243215057748501389391),(1247,121509726724252),(1248,932356186828890247),(1249,517946396499173398),(1250,69521204589670402503540930),(1251,4243165518152532975645),(1252,50583642456138),(1253,1121523315976634537),(1254,70126220951341723301773506),(1255,1121530463808970968),(1256,4787193422950786419168146399404172),(1257,3948013091778883608607),(1258,2914864813214439653390),(1259,3468402267055859392541),(1260,11677458487),(1261,106114683740217),(1262,1085495616254476457),(1263,1040450275608510671),(1264,1121528814205984976),(1265,1035891143395270710),(1266,4722659247085215547417),(1267,576509136184401952),(1268,50583642456090),(1269,596758433233301061579059953696),(1270,4722861930511541452855),(1271,873792346357121158),(1272,68915413320611903751454753),(1273,8412683685340961161351),(1274,10470252679),(1275,4353954082181060640826),(1276,106113609998385),(1277,6641602578040793268257),(1278,58337017233056073467043871),(1279,69521130771167260804972683),(1280,69521130771167260872081602),(1281,106115489013809),(1282,7158129430352400441490),(1283,4722897966455654572094),(1284,720663361621205127),(1285,4243246592293017018442),(1286,8744274665375796093002),(1287,4381495706021261461097490666356870),(1288,481935193277063238),(1289,72542670448848202592682128),(1290,1067478468093370536),(1291,569519219118951960798557651078),(1292,66526628151321),(1293,34760676084064395415216207),(1294,972895731106177177),(1295,1026942224498704541),(1296,70427898814747242860322966),(1297,118761685942470),(1298,1085494518957547718),(1299,1085494518957662409),(1300,1085473625686147217),(1301,1085473623807074449),(1302,136353804386393),(1303,1121523315976626377),(1304,576508586428203033),(1305,132506990485703),(1306,132506990485680),(1307,1085495067505336465),(1308,130303940485286),(1309,8412584596254762442891),(1310,4722875438011351556121),(1311,1425471),(1312,1040450275608019079),(1313,4169256924873861890073),(1314,14430118089),(1315,127008090284233),(1316,534854176828936409132123234440),(1317,33249408066022474269712398),(1318,13761721467540317995042),(1319,1085473625417687185),(1320,1040450275608092807),(1321,9003074067446503940253),(1322,9150666051479267893455),(1323,1044962122310992040),(1324,516127),(1325,10604470407),(1326,9187505488733838868674),(1327,98967590600758),(1328,70126220951343373106135234),(1329,1121502421899804825),(1330,1121523865061171353),(1331,9187523510829668040878),(1332,16175112368),(1333,8892393620597372199057),(1334,977351493252546591),(1335,16107036726),(1336,123616834470152191827386402),(1337,1044962122311327951),(1338,35667554925223303713710150),(1339,648561780674912271),(1340,9039931532844889342146),(1341,1035926881885814886),(1342,95668787273871),(1343,32989308665882),(1344,106115221397649),(1345,1121502422705086617),(1346,1026942225639629000),(1347,9187564043225576104141),(1348,8892357580805304344770),(1349,1085495067505270953),(1350,914318695957930123),(1351,1040455772025503878),(1352,869298093987979421),(1353,1085497268072095913),(1354,113808983597127),(1355,1040450275608486035),(1356,50033282474013),(1357,1040449725315375251),(1358,792729752825897095),(1359,1085463728873414798),(1360,8892380097151891718286),(1361,1085463729074946190),(1362,932356186829086859),(1363,50031403196443),(1364,69521130766643865874161798),(1365,1085463728604979342),(1366,1044962122311000233),(1367,936862535235526815),(1368,932356736584630410),(1369,66498483964537087903039633),(1370,869287647553724561),(1371,106115020095641),(1372,106115020071065),(1373,4722897968105123176495),(1374,495439394216599566),(1375,517963990765748250),(1376,409875400350056474),(1377,932341891634348177),(1378,869298643206905910),(1379,8117414157133615882380),(1380,128108541042822),(1381,869295894964723857),(1382,1040428282691289257),(1383,1085497266528559277),(1384,62871780211568413543907354),(1385,716150963417260086),(1386,15637995687),(1387,4243192539750297198647),(1388,864776894657339417),(1389,869296444452053046),(1390,86871888756769),(1391,9150670557827942441133),(1392,4058765635257266298927),(1393,481939042305957930),(1394,98967590600762),(1395,118211392749703),(1396,788212957448323207),(1397,62870046285209169762017416),(1398,1035924131965681798),(1399,932353986262196362),(1400,517972787932479526),(1401,96218408771726),(1402,55617118610871343442477204),(1403,810742502202261534),(1404,864790096045736000),(1405,7158124910807975280774),(1406,113812541137055),(1407,544987237864570912),(1408,8486416600847547981958),(1409,96768768655499),(1410,9187577559522083479729),(1411,7084337941660231131200),(1412,34760676079558595959185450),(1413,4722659249834464370713),(1414,864790096045735999),(1415,752189109372567687),(1416,8523413693231168536710),(1417,12885426239),(1418,8486466149785069477952),(1419,1121502421899878560),(1420,12416573609),(1421,87421443252359),(1422,1117025214175502509),(1423,134703060787329),(1424,85768148836410),(1425,62265546463902608049389646),(1426,105563586428961),(1427,1040455770549117063),(1428,6457072074813548388382),(1429,7084360466806669983807),(1430,1572927),(1431,14362271799),(1432,98967590600767),(1433,131957301805227),(1434,508963937866612783),(1435,117112015798416),(1436,932325396946477086),(1437,517946946456313882),(1438,8892141388778314014750),(1439,65289410570967669760229521),(1440,38690090857708407696777278),(1441,50583440990233),(1442,14832722075),(1443,544992735355478071),(1444,86869405491230),(1445,16711983320),(1446,35738087718941),(1447,1117024664621293736),(1448,70428415467721786926940354),(1449,70428415436174596618125454),(1450,117657945587801),(1451,83570534850647),(1452,106115221545133),(1453,8892199937224012447774),(1454,128104850071694),(1455,52896666536813259746492494),(1456,896308694488260742),(1457,106114214731921),(1458,1085473625149415478),(1459,131955220422710),(1460,869293696008462390),(1461,8154420235271450837128),(1462,1117005962520567865),(1463,1035860353109843982),(1464,83572547862561),(1465,716156463526002742),(1466,614088687900872197106937569428),(1467,1121528814205788361),(1468,7158129430351393734795),(1469,932341339932188702),(1470,4624869764775942602002249773301894),(1471,896281202939060246),(1472,87421510336535),(1473,1117027412192166038),(1474,4058770143805837008938),(1475,72845492303137862524829848),(1476,74961997935707891241967775),(1477,13825335343),(1478,124806650757288),(1479,1026919682631073959),(1480,927820695726858321),(1481,34760565381073157854027831),(1482,1121502422705234089),(1483,869298093920854161),(1484,508956790973792285),(1485,8412710711340798935190),(1486,869298093920878737),(1487,5829689091832739512346),(1488,114363102224523),(1489,10201063448),(1490,810742502202212376),(1491,98967590600810),(1492,810742502202245148),(1493,4243233079294842822703),(1494,13825065023),(1495,1085463728873529489),(1496,869298093786661009),(1497,1080962878159519856),(1498,927827290380312609),(1499,5866771765803084726378),(1500,927847086958428193),(1501,105563586011200),(1502,720663362091032723),(1503,788217906391629969),(1504,1121528813870252237),(1505,8560329705971848167591),(1506,576525630872207419),(1507,1121530463808970936),(1508,4722659249834733010976),(1509,70376663924795),(1510,4058770143806306869327),(1511,1026919682631073911),(1512,10604175390),(1513,15436013683),(1514,85765799551007),(1515,132504104140906),(1516,292766965087731744),(1517,128108541042831),(1518,106110926061674),(1519,4464643547224429158422),(1520,869296444452053111),(1521,16643973210),(1522,564558995374124356240726499467),(1523,1116998823144915064),(1524,869298093987930257),(1525,131948911910955),(1526,1085473625417654417),(1527,126451824091242),(1528,1085497266461581488),(1529,132504104665261),(1530,105563720712225),(1531,86871619674145),(1532,126454038716440),(1533,86871888822305),(1534,136347495161883),(1535,869298093786652817),(1536,810742502202146832),(1537,106114483216529),(1538,1121502421430018193),(1539,927827295346475041),(1540,1080949682677350433),(1541,465519862336850895076083253388),(1542,869295894763380881),(1543,7121294487350735511666),(1544,1085473625686122641),(1545,414381199000559647),(1546,8892371093253386789040),(1547,106114483200145),(1548,113259362271313),(1549,1103508916796055759),(1550,1040450275608486038),(1551,481918149437284378),(1552,69823878775441777262977166),(1553,10469744698),(1554,65289853522526062416937096),(1555,1080981568514555993),(1556,117657945448506),(1557,963856092365529116),(1558,720663362091008139),(1559,3570137421548684402711922130141318),(1560,7121271974300937879709),(1561,1035913683047768091),(1562,544998782938046486),(1563,15435972719),(1564,1049435481946030249),(1565,15435948090),(1566,15435948122),(1567,15436726383),(1568,136353803870266),(1569,869295894897696928),(1570,136347495669789),(1571,86871888060443),(1572,106114483224721),(1573,7121289990348245041297),(1574,914327493124669579),(1575,864770297587572761),(1576,105563317288993),(1577,508965587872505926),(1578,7637740263871517638790),(1579,864774701003046945),(1580,55616380669045303061651592),(1581,68915413320603656676008073),(1582,56825306493165181198278796),(1583,1035933478015516705),(1584,7084261373319203307553),(1585,4722875440210374819871),(1586,126456723005504),(1587,1085463728873414795),(1588,1035908187906162799),(1589,1035933472109625382),(1590,9150670554527931424966),(1591,65288783368158364753363089),(1592,292766414190911514),(1593,72846193301955953345216706),(1594,126454441304094),(1595,8486466158036507517062),(1596,125906967576609),(1597,15503769766),(1598,936862535571259531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2396228,get4 s2396228 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2396228 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219e49c88670021 0x31fe1b5836d080d 0x32061b7836b08e9 0x320e27884f30ae5) (w 0x2a5c38681d9119d 0x3c43454c85872e 0x322617089c2990f 0x3ce16e80f303b9)) (q (w 0x77642d83e11181 0x2822169c31905a5 0x41c4c94a09821a 0x287449e81829917) (w 0x1c15b4c8d820e 0x24260828908991f 0x2982648c5c70b75 0x7cc3594c938a2e))) (q (q (w 0x163c18385c0992b 0x163e4e789cb0a2e 0x103a64bc9b50ba5 0x68434a4c99856e) (w 0x166c3964c9b8ce2 0xabc2cd8bc4993b 0x327e3d2871a978b 0x328637085510f9d)) (q (w 0x15da4eac22d13a9 0x9c23e4ca39472 0x6743ae402b8056 0x329e0ce8754994b) (w 0x32a63a881ad0ca9 0x196632c81ad0ea9 0x136a655c1ad0cbd 0x329c3614cad855e)))) (q (q (q (w 0x329665286c8995f 0x1ae2189c3250625 0x63634b8673031a 0x275a658c1950ccd) (w 0x6ac34149d7855e 0xabc26c4cb38eba 0x26a617d89a889b3 0x1d7264ecc9d0fa5)) (q (w 0x1e2265ac7510aae 0x1be265bc7ab0aae 0x156c3ad46f987ce 0x30443264cb98ea2) (w 0x32843c74cbb958a 0x1fc31f46e18dc2 0x32fe4b6863e997b 0x33063c685a50e41))) (q (q (w 0x330e3e385a50e59 0x25961808965162d 0x228a0c7c18f1961 0xbfc6214b1780ee) (w 0x20461ca88109887 0x4da658c29b0999 0x2f22662c0d90206 0xddc4df4bc9863e)) (q (w 0x17c42fa875e937f 0x315e3218c56998f 0x1f12664c5ed0f29 0x17b447f47c58bda) (w 0x332e2f687b091ff 0x33360c58b9d0c8d 0x27aa53fc7ed14fd 0x2ed43a84ccf85da))))) (q (q (q (q (w 0x202e405875e976b 0x1a2a668ca290c8d 0x6340c786690342 0x63e1008a9c831b) (w 0x14320d0c1ff0e45 0xc32391c39d0402 0x7e43974a9d837a 0x47c0b54cd38f92)) (q (w 0x335e14488b299ab 0x1aaa11dc2af0475 0x6743674cd9834e 0x33760ce86b499b7) (w 0x337e2cd85a10fb1 0x337c39885950e65 0x338e2ab87d299c3 0xfdc26d4ce58f2a))) (q (q (w 0xfde15784af055e 0x1372233c2af08cd 0xabc40644db855e 0x12be15784ae89bb) (w 0x11a2236c2af08d9 0xabc2584469855e 0x203615788208963 0xffa1fec2af07f9)) (q (w 0xabc1fd43ff855e 0x1006157840087f7 0x27b2410c2af1141 0xabc00e48a1855e) (w 0x25ee157897a803b 0x2aea166c2af0599 0xabc57f49ed855e 0x244e15789129577)))) (q (q (q (w 0xcca0fbc2af03ed 0xabc3104333855e 0x209615788248c43 0x158a525c2af1495) (w 0x2b43ea42af855e 0x12ba57fc5f10ac7 0xbec42c44af878e 0x339e2ea846890b3)) (q (w 0x170e2e1836b1925 0x33a62eb83850801 0x285c1d180070dcd 0x285e07a8ce68dcf) (w 0x21da014c0290409 0x9aa673c30105f6 0x1c925edc26917b6 0x1e5e3d487971062))) (q (q (w 0x96e2ed85d704b5 0x43c46c84111099 0x2f442ea8a9708fa 0x20c64ad8b2f072e) (w 0x20c424089990f5d 0x1e4a418cbd10baa 0x2f44356883118c6 0x17540dc81bf0382)) (q (w 0x7cc28548318316 0x9c2894a978a1e 0x2b9c0138ab08a27 0x1c4ad8b2f072e) (w 0x2f4466b866295cf 0x13945478aaf011e 0x2a1c0d582eb0faa 0x2974610854b0d0e)))))) (q (q (q (q (q (w 0x1e043e08497093e 0x2cbc1cb8cdf0baa 0x9aa631cae712b6 0x17742ea856904e2) (w 0x143c547804f00aa 0x273c3ea84e514e6 0x260c2088cdf1836 0xdf45738781190a)) (q (w 0x2cbc1cb8c631446 0xcb40e14c6392b6 0x23c131835d06ae 0x2a3c467885d155e) (w 0x127c610854b09ca 0x1f043128c85092e 0x219a2a5c3970f02 0xe0454788f510b2))) (q (q (w 0xf3c02784e514ba 0x318c3b084c90a96 0x337c3c087c115ce 0x152e4ad8b2f072e) (w 0x198a42cc02b1909 0x1a1c21287d509ba 0x125c24f8a5d18e6 0x337c3c087c10902)) (q (w 0x256c2a5885b072e 0x13944a044dd965e 0x13740158859154a 0x1e041cb854b128e) (w 0x1d8226ec95b165e 0x152e138827d14c6 0x18ca42cc2cb179d 0x243a16ac27d05aa)))) (q (q (q (w 0x17742ea86631722 0x17542b4485d89ba 0x70420a854b0bba 0x143c26e879310ba) (w 0xc0c2d687d514ca 0x337c4ad8b2f093e 0x284c0558a628a97 0x41c0db8973027a)) (q (w 0x2162487c303093e 0x192c53183590516 0x127c18185bf12b6 0x1eba42cccdf165e) (w 0x2e445e886ad0982 0x21640e081b7037a 0x16b43ea854b059a 0x17842ea87c10606))) (q (q (w 0x2cbc24f84dd12b6 0x12e43d744c199be 0x216635684c70a97 0x50c2f085d503ad) (w 0x75e3a486ad115a 0xea41ec844d0841 0xffc1fe87fb195a 0x198c60c8bd100ea)) (q (w 0x1dfc3df81bb035e 0x169c2cd85dd0baa 0x1d8408a84dd0f26 0x1d82226c18b0982) (w 0x32b23fdc4c103ae 0x6d433184170a96 0x113435687fb0d9a 0x62c26e87930baa))))) (q (q (q (q (w 0x1fee02c816c889b 0x256c509c4e5145d 0x1b32552cb2f19be 0x2cbc24f81d7191a) (w 0x337c22684c10ec2 0x1e043e08aa5143e 0xa3c27282ba954b 0x2f3c1c085491066)) (q (w 0x1f044e7858d0b16 0x2b9e4ad8cdf0f02 0x288c3d783831421 0x2e4626e8793165e) (w 0x294c2df82fd179d 0x256c30a87810f82 0x318e66f8b2f093e 0x318c2c58b910fa1))) (q (q (w 0x1054260876103ae 0x256c30a8ae70faa 0x1e4c5978cdf093e 0x5c40eb4b9189ba) (w 0x9441c084e3140a 0x28542a48253049e 0x1f5416a82cd1722 0x1e4c2f0878115ce)) (q (w 0x1134260876109ba 0x18544328bcf154a 0x337c597849f12b6 0x2cbc4ad8a130f82) (w 0x12c31241d799be 0x28740c3818301aa 0x1b34128ca51020e 0x2cbc24f895b03ae)))) (q (q (q (w 0x256a0ebc44d19be 0x337c597849f04a2 0x6745e84251889a 0x13043b081d704a2) (w 0x9462c589ce83af 0x15e41f48a5d0702 0x145c13884cd1066 0x9ec3ea88b30cc6)) (q (w 0x17543c087c105aa 0x1e4c4ad8b2f19be 0x1a1c0ca82eb09ba 0x13942c7425383ae) (w 0x15e41f48a5d0702 0x145c658829b1066 0x2cbc66f87810f82 0x94c16681d7068e))) (q (q (w 0x9ee4ad85e117a2 0x1a1c0ca85d514d9 0x124430c42d583ae 0xc6c3a4444d891a) (w 0xd322a4ca710983 0x163e0ca85e10baa 0x1bcc22685491615 0x1a1c175858f0baa)) (q (w 0x15263df877f03ae 0x187c26383d90039 0x2c2a00ec4150bba 0x7453885d50982) (w 0x163c37985a7032a 0x75c34382eb0faa 0x1efc2d284dd0f26 0x75c34384910a92))))))) (q (q (q (q (q (q (w 0x1f5420a84db0faa 0x13743c985d504f6 0x2f440eb8687032a 0x9ee1638306803b) (w 0xe0c4e785ad0342 0x335c3ea83ff05aa 0x743318c1900ea 0xbac0ca8253059a)) (q (w 0x17742f085d5068e 0x13743c9895b19be 0x760eb868717a2 0x337a0cac4e50a09) (w 0x30bc6734253815a 0xb34483835d031e 0x1d843e0806d00fa 0x152c35642d58cc6))) (q (q (w 0x94c3ea81bf1062 0x1f6a260c01d0ec2 0x9d428a85650a5a 0x178445e825f04f2) (w 0x21ac67342758bba 0x9d4166890706ba 0x18d430e838b003e 0x124430b83730c5a)) (q (w 0x131c26d83d9091a 0xb540cb83ff07fa 0x1f0432584c1082a 0x17842ea877f0f7e) (w 0x166c66f85a50bba 0x13743c9895b0b4e 0x94c3ea81d70d0e 0x198c5e8801d0ec2)))) (q (q (q (w 0x9d42408a3c84eb 0x1a1c26e87930baa 0x1d8412987d503ae 0x15a13acbd1003a) (w 0x6c05380a50506 0x17fc30e838b0002 0x12441ec861906e6 0x136c2638157091a)) (q (w 0x1a1c3bf87bf0386 0x2f3a000c4190146 0x152c35688690626 0x1f040d08001098e) (w 0x169c66f85a50baa 0xffc1c183fd12b6 0x1d40eb86870326 0x94c3ea82750832))) (q (q (w 0x17745e8801d0ec2 0x22f2000c4dd0f26 0x1c5413f885d152e 0x10641ff83830002) (w 0x1f5413a80a300ea 0x177400e876104a6 0x2f4426e879312b6 0x43408586248003)) (q (w 0x6e0d98817030e 0x25b40e9810b030d 0xe0c356850d0362 0x1c8c3d78a111732) (w 0x10543c084e50fa2 0x18944b68858803b 0x15e0c3810d0216 0x1a1c0dc8a430ec1))))) (q (q (q (q (w 0x1c5402b800103ae 0x44ad8b2f003a 0x1d8200ec4dd0f26 0x2e64356801b0fe6) (w 0x175400e86630f5e 0x1a1c26e87930bc2 0x1b4597800103ae 0x17842ea87f2803b)) (q (w 0x137426387928147 0x27543a440a58a96 0x9c45e7886b0e2a 0x26943e88a910602) (w 0x29435689a9065a 0x13743c985e10f82 0x7666f801d0002 0x740d980a50d59))) (q (q (w 0x6c4456401d8002 0xd24166808b00ae 0xbac2f085d51486 0x743b080a30cc6) (w 0x75c3438b2f0002 0x2f3a00ec4dd0f26 0x1ab44d48c05182e 0x1d840d481a30cc6)) (q (w 0x337c3e0801d0356 0x7600081d70d0e 0x8ba02bccdf0ac6 0x120452e89e70a86) (w 0x289c57380a38baa 0x1e4c3c087c109ca 0x15c3b081ab09ba 0x337c00e87d512b6)))) (q (q (q (w 0x2960eb8687165e 0x1f0427280a31395 0x6ac26e87930f02 0x1f544ad80570ec2) (w 0x1a1c5978cdf003a 0x29e200ec0a503ae 0x15e2e085bf0a42 0x28e20984b71959)) (q (w 0x12052c4111959 0x1514567400581de 0x3be2908578814f 0x64e4f0824f12fd) (w 0x1cc20d0c20d0c5d 0x52c312401d803a 0x265c58d81d38306 0x21403f862483af))) (q (q (w 0x8be2a98932841b 0x1ab40d681d70cc5 0x1b340d58687034e 0x24ca0ebc18b033a) (w 0x25b43124253803a 0x198c0eb8101020a 0x6b436686870d5a 0x75e0ce81ab034e)) (q (w 0x8ec3ec83031349 0x157c51f801d04eb 0x6a438a87930d0e 0x205c33180910126) (w 0x75c3b0818b12da 0x414080862484f3 0x20bc63d87ca8507 0x211c51487d90faa)))))) (q (q (q (q (q (w 0x2694601832d05c2 0x62c00e87c109a6 0x2d5c34381a90cc6 0x286216ac01b0f46) (w 0x20bc3e588d90822 0x13143c985f105e6 0x26a431e43d9803a 0xf643ec8c0517fe)) (q (w 0x1cc43438a290faa 0xcec00d87a316ae 0x24c431e401b8e92 0x6c194832502be) (w 0xb4010802f05aa 0x62c1068625030a 0x6a433181d70ec2 0x6e13c82830d0e))) (q (q (w 0xcb40b580a9133d 0x6c06280cd030a 0xa0c34381a90cc6 0x75c3b0818b04f2) (w 0xaa44d78bec8037 0x8ec2a9871484f3 0x7453187d904d6 0x8be2f8822e85ab)) (q (w 0x1c521ecc01d0676 0x1f5416a8297045e 0x1143a4833b04f2 0xa0c03f818500a2) (w 0x68c0d286870cc6 0x62c00e801b0d5a 0xd7200dc1d70ec2 0x1d8448380b5024a)))) (q (q (q (w 0xa8c31e42d58cc6 0x47c06f80b5181a 0xf643ea4413823a 0x2f921ecc7610552) (w 0xf6405a8037024a 0x12c3a482d50e2a 0x1a1c3b087c100b2 0xbe431e42d58cc6)) (q (w 0x1306262879287b3 0x5521ecc2ff07b1 0xb5635680cd05aa 0x1ab2269c3d906b9) (w 0x1ab403083d91502 0x18f415189b289bb 0x104c0b58329064a 0x4fa209c6ad09ba))) (q (q (w 0xeaa26ec16d0fc6 0x2a4151863d01be 0x335460643ab89a6 0x104c1d580610652) (w 0x1a1c33186ad05aa 0x1b340cb819b0322 0x75c3b0818b0036 0x1f5421284c08037)) (q (w 0xcec1dc844b0702 0xdc3a4813d017e 0x38406f863d0546 0xf6400e87810f82) (w 0xdc60742d59372 0xf6416a813502d6 0x312c31e42d59372 0xf6406f81650757))))) (q (q (q (q (w 0x2bc618863c82cb 0xb540b28135006e 0x198c35689b907b2 0x60c366819b0322) (w 0x6c0eb87610316 0xdc55c863c82cb 0xeaa16ac3d9026a 0xf6416a815b01be)) (q (w 0x64433186ad182e 0x75c3b0818b0336 0x9d216ac1650036 0xcec38a87930abe) (w 0x18943a480970132 0x61c025801d0296 0x2fb426287d484eb 0x1d2419d8c0307b2))) (q (q (w 0x694331808d0f26 0x1b340c382750d5a 0x62c00e816505aa 0x59600d81d70ec2) (w 0x60c0a5820d030d 0x68c36686630d5a 0x59434381970352 0x24ca00dc18b0036)) (q (w 0x24455141658abe 0x8360418aea83af 0xf213ac00f16f1 0xcec129403d8782) (w 0xeae0db818285ab 0x104e2f68aff0fb1 0x11b2260cab1081d 0x99426044d381da)))) (q (q (q (w 0x15261c1846c8a5b 0xf922a5c225130d 0x104455d45638902 0x2ce05984328b1f) (w 0x10ce086810b0db5 0xb9617282ef0959 0x18da256c4b31391 0x29d43b045ff8566)) (q (w 0x187615886ce8c2b 0xc5a2a0c6310a81 0x2c5be461f8282 0x1044508462f8022) (w 0x2e402483f08c63 0x32c07543f18816 0x72c50e81070276 0x21ec065847881d7))) (q (q (w 0x18d60a580150216 0x5e443d862f0555 0x3a4222847902f6 0x320407581af0c6a) (w 0x3ae2fa8af881d3 0xf3c0f080d91135 0x71c0e4806507e6 0x200464085c701d2)) (q (w 0x2642074cb1f01d6 0x5e625e8171158e 0x1d7432880730d71 0xb940fe40738bea) (w 0x19cc38d88511196 0x1b643ad875d0ec2 0x17d411e83d50ac2 0x29c12681791492)))))))) (q (q (q (q (q (q (q (w 0x3ac14782cd01d2 0x2c7c40083810076 0x2a2429085230ada 0x2d2c2e085ad0b7e) (w 0x3aa074cc810bb6 0x5e62a285bb163e 0x1d720bdcb770a42 0x17d40e4c75b0c2a)) (q (w 0x175c2ea8a230706 0x150c2b9850f150e 0x2a2410c817b0702 0x22540748c811696) (w 0x102c0368b6e81d3 0x15dc29083a483fb 0x2d2c54480e90af2 0x3a66638c81112a))) (q (q (w 0x118c08f80c501c9 0x232c38d40e588f2 0xb962fa875b0ec2 0x101413583a5859a) (w 0xe9230ac8510bb6 0x176c1838109127e 0x11f442880eb05c2 0x173c072843f0c2a)) (q (w 0x294c053824b048a 0xde416180eb0a8a 0x16fc17089791902 0x331c44a82510b16) (w 0x2c0c1d240e581d2 0x200442881e3040a 0x15142b6856b01d6 0x176c21f84530ba6)))) (q (q (q (w 0xb844bc85bb1902 0x2254128858b0b7e 0x17540e44307998e 0x11d41c185f50bae) (w 0x16ec28780e5060e 0x331c44a858b04a2 0xbbc52640e581d2 0x8fc15f84390b12)) (q (w 0xc5c2c285811386 0x52426f82b31676 0x1c6c07888530ec2 0x1ae436c87570baa) (w 0x29746638a870eb6 0x1d7424f86730eb2 0x3a62d480e50bea 0x3aa0e4c0a70555))) (q (q (w 0x8fe0f781e903da 0x27457684710311 0x7f2177c957155e 0xaac05385d307c2) (w 0x16d429182ef059a 0x15dc2b980e904e2 0x29745448543150e 0x8fc66384970bb6)) (q (w 0x17d43a740e581ca 0x3a4072885081d3 0x17bc39a40e5912a 0x2e8411c41fd8e96) (w 0x1a5c4e3876085df 0x25455444398bea 0x10fe11b8239000e 0x174a2c4c5f50eb5))))) (q (q (q (q (w 0x1d8230ac545048a 0x210a2f9c7d50be6 0x1d72182c30505fa 0xfbc34b462f8bea) (w 0x294c31ac5f50ec2 0x21442df82c301d6 0x39449285750a46 0xe042c58b0510a6)) (q (w 0x8fc21380e90846 0xe042c589b5112a 0x3a411f84270846 0x287c21c4663912a) (w 0x26d42e988510966 0x214c07289250cc6 0x109c21183810b16 0x10e644a80e9047e))) (q (q (w 0x2802331c5231515 0x25fc2bc85430a42 0x3aa379cc7f0aee 0x174a053c0a70586) (w 0x145c2b685b70dce 0x16de3798c7f0a42 0x15ca373cb1f0b75 0x39405385b702f2)) (q (w 0x5e644a84390cc6 0x1c6a3bfc56d0b81 0x21442fa87611726 0x2494429862f0b12) (w 0x1bcc0bc877f13c2 0x331c44a80e50872 0x214458c83a482f3 0x1d8221cc2e10bb6)))) (q (q (q (w 0x198c053477f8bea 0x12ac0bc4663912a 0x1f2e21d8a168f7f 0x2f1c46f82631289) (w 0x64c2a1838108b6 0x102c379851713c2 0x8fc44a80e90746 0xe8e07281790f7e)) (q (w 0x1dfa0cac5170329 0x12040ca838307ca 0x5e442980e5124a 0x18d631a8850832b) (w 0x3a43df854514a6 0x116c42980e5124a 0xcbc31a47db82f2 0x148c2b580eb0ba6))) (q (q (w 0x135a31ac9250b7a 0x1fce16180eb0432 0x2c6451c802904d5 0x15bc428843f074a) (w 0xb842dc87f30ba6 0x214c2ed87db0c6a 0x3a4544845b0fc6 0x5e411f83a3032a)) (q (w 0x1c02014c89501ca 0xa466343a381ea 0x137c57087348053 0xa41e385d70be6) (w 0x148c0e485d2887f 0x150c37985730b6a 0x7260bc80e50846 0x27fc3aa88df0c69)))))) (q (q (q (q (q (w 0xe0422d80e5056e 0x1efc3ac8a850392 0x135c0bc802906da 0xcbc19880110a46) (w 0x39463b804902e6 0xe0422e82b7000e 0x1d6454282570392 0x5e4014836d0f7e)) (q (w 0x17640c286b889af 0x104426b81cb0d2e 0x1c0278c7713fe 0x72425082b70ce6) (w 0x3943a9836d087e 0x1d64542875b0eaa 0x95c3df81790052 0x50444441c9912a))) (q (q (w 0x2abc3848ac1005e 0x12e4609884a887f 0xcbc21d8697087e 0x2c7c2e988510efe) (w 0xa5415b80eb0a86 0xf1c37989ff051e 0x2a143aa80e50ea6 0xb343df81790052)) (q (w 0x176c3ac875d0392 0x1c58040e5998e 0x3942118403056e 0x7241668029198e) (w 0x17d444a85db0eba 0x22540ca8cc68053 0x10ac66340298052 0xb8417240e58052)))) (q (q (q (w 0x225442889e10b7e 0x171c2bb829b059a 0x39401485db0b96 0x198c2e94179998e) (w 0xa840758b1f0b7e 0x5e444a87990aee 0x656663802901ca 0x16dc162830708c5)) (q (w 0x3ac1c085bb0b7e 0x15142a185cd0b8a 0x22543cc817b032a 0x39463f802902f2) (w 0x24920bcccc7047e 0x260c52e838307ca 0x8fc0728c7f0a86 0x1dfc42981790902))) (q (q (w 0x26720bdccc7112a 0x260c52e8709191e 0x2a4205419598fe 0x65429d83c707e6) (w 0x162416684df045a 0x5ec2bb89e10536 0x2254428862f0efe 0x39401485db0bae)) (q (w 0x2a60bc8cc7047e 0x18bc166806d103d 0x9c414d840b10a2 0x12ac0548233150a) (w 0x31fc663823f02f2 0x176c2eb802901ca 0xa42fa87508053 0x175c2ea84f88153))))) (q (q (q (q (w 0xad42c240e589be 0x15020bcc5d5087a 0x261c0bdc2310456 0xe1c3f085d702f2) (w 0x175c2ea80e506c6 0x137c0548cc70ac2 0x150c2b9850f0a6a 0x26f44928a5d07aa)) (q (w 0x331c24085d709be 0xf2c44a80e9047e 0x396429877f0152 0x18ba0e4c5f50d2d) (w 0x396428858901ca 0x150c52e84e514c1 0xa4072851713c2 0x3a411f8cc7112a))) (q (q (w 0x137c2eb8bcc81cb 0xa42fa891e845b 0x176c4ea862e8463 0x324c2c442e58152) (w 0x175c5258852860f 0x39431784110152 0x12044de83068807 0x214c24b89250152)) (q (w 0x3a4225877f0052 0x225411f8cc701ca 0x100c118830789ca 0x262414780ea8807) (w 0x225428b883311ea 0x2624075443f998e 0x22542b8828f052a 0x1b41fe44ab998e)))) (q (q (q (w 0x152c26bc5d704d6 0x18bc26f88530796 0x139421f85890956 0xc1c21883e90efe) (w 0x1f8c1dc8403059a 0x3a405480e50822 0xa42ed85d7047e 0xc1e2eb8b0881cb)) (q (w 0xf2c183822509ad 0x100e28b8370860f 0x135e33980f50e35 0x2cea2a0c2f7193d) (w 0x17bc38d454b863e 0x135c38045b98e66 0x17be2c3895e8bb3 0xc5a2f9c5c50b75))) (q (q (w 0x32043b546358566 0x273c5a885ba8cc7 0x145c21f8a668de7 0x17142e38a33138a) (w 0x39423a80290de6 0x7f42a089c2887f 0x11e4076843f0b72 0x198c02084e5143a)) (q (w 0x10ec21a8cc701ca 0x32420fec8530efe 0x8c221fc89501ca 0x18bc2c589d50896) (w 0x12ac16685bb10a2 0x10fc2b9857504e2 0x225466380e50bb6 0x110221fc0e9047e))))))) (q (q (q (q (q (q (w 0xc1c1d243a18742 0xb8405384110ae2 0xdf42c580570ba6 0x176c428862f0742) (w 0x3a411f80e50052 0x1624291852110a6 0x1dfc663843f0a2e 0x162c1d04057912a)) (q (w 0x15c22983a0814f 0xa421f85210a2e 0x15e44a8cc701ca 0x145c2c48a0b0efd) (w 0xf2c44a8cc70bae 0x8b43bf43a58c5e 0xe041c98440845b 0x8b42c482510a0a))) (q (q (w 0x150c31783a509ca 0x331c07280570a7a 0x214c074823f112a 0x8b62e289ce80af) (w 0x9c431789d510a1 0x3ac14782cd0462 0x163428b85c10432 0x112c2ed8833139e)) (q (w 0x944074822d13c2 0x8fc66380e5112a 0x2d444cd8924845b 0x39401485730a1e) (w 0x162431784df01d2 0x331c02b877f045a 0x2d4437489248727 0x162407480e50052)))) (q (q (q (w 0x112411882e4887f 0x12ac075858b059a 0x15d44c485bb04e2 0x3942ed8851087e) (w 0x10440748895198e 0x8b431788530726 0x10e42e0405780ae 0x15c291889501ca)) (q (w 0x12b46638895045a 0x214c0fe862f0796 0x14f450d862e80af 0x1dfc116858900ae) (w 0x6202bc5d710a6 0x19420fec013002e 0xc1c3bf422d8bea 0x112c12885890c5e))) (q (q (w 0x3a411f80e50822 0x8c6663829b112a 0x15e42bb853d0749 0x8b414d8231198e) (w 0x214c03e8075059a 0x15c66385db1096 0x8c61e5862e845b 0xe14172c40110a6)) (q (w 0x272a183c22d0bae 0xc1c2c4438589ca 0x39444a8385124a 0x288c1c182e4860f) (w 0x175c18389790b16 0xb9644a80e5045a 0x3ac2a282a10ae9 0x294c2c58448860f))))) (q (q (q (q (w 0x28343bf43938a8a 0xcbc31785d30796 0x16241d2c0eb163e 0x175c29085170726) (w 0x3a41728895198e 0x394373443990a6 0x331c21c8307087f 0xb32183c2e5112a)) (q (w 0x214413884ab00e6 0x3ac2a285730aea 0x15c66385db087e 0x1ce18382e5112a) (w 0xf2c5a88ce91249 0x1514529862f014e 0x3a411680e50052 0x145c2c4852110a6))) (q (q (w 0xe9444a8cc700e6 0x175c03985170b12 0x214c1728895198e 0x269c3f0817a8053) (w 0xe1c0bc85350a76 0x2af426584bf09be 0x21441e581490efe 0x15842eb85d50c5e)) (q (w 0x214c02b884b045a 0x331c28b85890a1e 0x5140e44073912a 0x288c49240a790a6) (w 0x12fc1c184b10876 0x3943bf88530bae 0x212c1168029014e 0x16ec2c5823100ae)))) (q (q (q (w 0x1cc429889501ca 0x225407285ba8053 0x29c265862e80e7 0x331c0398521143e) (w 0x212c074823f112a 0xa4259885300ae 0xff2014c0290b8e 0x52425840578822)) (q (w 0x232c58c82cc80e7 0xa405440a785c2 0xa3c3f587048053 0x112441986551952) (w 0xa43a8878b0a8a 0xe1428b837104a2 0x16b417089cf0b1a 0x150c1c781508153))) (q (q (w 0x2e3400a80110016 0x2a4544819313c2 0xdc41c284f50b1a 0x2a64e782510a2e) (w 0x14d2072c5f30ae5 0x167426f84f90dba 0x2e9c53d8c690c7a 0x151400a80110016)) (q (w 0x148c2878c830a7a 0x254c49940e981ca 0x3ae31e859d0052 0xd3455781990561) (w 0x13e42c082d10706 0x161c3098b0d09f6 0x2be428780290b7e 0x3ac31e84df0b3a)))))) (q (q (q (q (q (w 0x4400a800b0c7e 0x5462b08c830a46 0xb840d68b2b0699 0x3ac14d801902a2) (w 0x2c57c8a7b18d2 0x320c01480150022 0x15dc13880e50a46 0x256c49940eb81d2)) (q (w 0x1fdc16681f50052 0x3a40758577051e 0x3ae0fa893281d3 0x13e40fc84df0e61) (w 0x24b4340415189fa 0x1cb20bcc75b0e56 0x54627e81f902a2 0xa465180eb03ed))) (q (q (w 0x8142b6895b165a 0x1cd2075c0e50a46 0x5ee014834d1796 0x6340bd834d18c9) (w 0x5ee4ad8b2d0052 0x63648a809d136d 0x10340bc838302a1 0xaac0fb808d03ea)) (q (w 0x9c450f817b031a 0x81407585770ba6 0x148c28785b71002 0x256c170886503d6) (w 0x3a42c685bf0586 0x2a464180e50a42 0x168c49940e598fe 0x181c3bc85550cc6)))) (q (q (q (w 0x3a6014874f0eea 0xa421588870149 0xd2463240a581ca 0x546014893281d7) (w 0x24ca0bcc4f507ad 0xc64014895b01d6 0x10ac407888705c2 0x3a40bc8c970b7e)) (q (w 0x12e436140e98966 0x2a407480a481d7 0x51c25740a581ca 0x5ee3fb82cc81d3) (w 0x256c0c6cb2d02a1 0x1c260419983ea 0x9b45648ad50393 0x2bf40bc85bb0ae2))) (q (q (w 0x2940cc817b013a 0x1e1a052c0a901ca 0x2b5c2c384350de6 0xacc26f85810b0a) (w 0x1cec3c787890f26 0x1c84660878d0ece 0x1412054c0a9014a 0x1d42072c9cd0762)) (q (w 0x16ac1a6417996da 0x8b647289328333 0x8c6014880f1265 0x4da11fc42b0aed) (w 0x2f40ac82ab804e 0x15e20acc033017e 0x169c39642d18a36 0xb0c37e42e58f3e))))) (q (q (q (q (w 0x16ec13d85c08587 0x15e4202850884f7 0x139c136430784da 0x10321c3c09d15de) (w 0x156449943a58c72 0xf5e2ae89328763 0x223221cc5571709 0xcec38c443f85f2)) (q (w 0x112625c89d68883 0x24ca0a8c34702a1 0x155c1fe44ab8ab6 0x1c5c0c143fd8796) (w 0x12be20b8aba895b 0x102c20683b31509 0x1d2c1768734897f 0x1eb40a4874689cf))) (q (q (w 0x251c2b88c4c89eb 0x13ee048891514e6 0x148e0f285451185 0x2a822c0c5a11795) (w 0x2740038ba11592 0x2b5455745898472 0x145c2c4826f16a6 0x16260f581e7013a)) (q (w 0x22222d5ca310ce1 0x13622dbc0510732 0x12842d645b9890e 0xbac17686870fb2) (w 0xd343c087c105c2 0xd0e1a1884e8be7 0x2cfa303c04300d5 0xbac49046138376)))) (q (q (q (w 0x4e41e0894c8c5f 0x70405f43c1826a 0x8ce3f182328c73 0x1b7630d85550ef1) (w 0x72373c5f10d95 0x20743d546f38b3e 0xcdc58946fd8f5e 0x1c160148933066f)) (q (w 0x1bf62c1843b0df9 0xef23a9c4550889 0x1eb21dec00700b6 0x6dc1ae47598e02) (w 0x15e1e580568ed7 0x10c23bfcc3f1265 0x2b466447878df2 0x1e6663f87668f27))) (q (q (w 0x1df23dfc29706b9 0x233425347db8806 0x116e5e385ad08b6 0x1f860bb83431265) (w 0x44419a8ab71625 0x14449c892b128e 0x3340178afb04ea 0xcd4589883f030e)) (q (w 0x1d044b3809d15fa 0x308c65647f38676 0x1fcc0c581b30fef 0xcd458985db0676) (w 0x1fce427894f0822 0x1fda407cce706ad 0x193c3a3841f0bb6 0xa640c581b30676))))))))) (q (q (q (q (q (q (q (q (w 0x1fde19a8b13052e 0x61c029802d10a9 0x27419d87f7107e 0x61a121c09d0486) (w 0x1fde04e883f019a 0xcec0a089030e7d 0x42c61484da903f 0x6dc40fc81f1112)) (q (w 0x1a5420f81a50fee 0xf1c2ed824301ba 0x1d1c04e87411272 0x2c4c14b864f0532) (w 0x2bba06ec33b066a 0x9b419d88550062 0x27406e826b00aa 0x1d1c56a85788487))) (q (q (w 0x207c208841f081a 0x6cc0db864f0d2a 0x90c3fb818b0372 0x1fcc1e380dd04da) (w 0x213c2ed833b013a 0x1bb45d683351626 0x20fa06ec4410682 0x2bf40dc829704ea)) (q (w 0x37652c80dc8487 0xd061b5836d081d 0xdb620783df0819 0x1e421efc1b90dfd) (w 0x31407346ed8be2 0xc9c46982cf08ba 0x17b433240c58b1a 0x1fce24384da8dff)))) (q (q (q (w 0x1d743ad881d0ec1 0x207e48687d2903b 0x2961fa8a5d0149 0x16c2417c4f31429) (w 0xbfc1aa4831890e 0xfd465048438546 0x62d08000908f 0x2a2209c4130051)) (q (w 0x1e4c01440a9815a 0x210e0e088428f27 0x75a13ac01304e9 0x6bc5de41d7846a) (w 0x1b7600686dc9097 0x2042386cc810e19 0x29a4119481186ee 0xef60f283bc8467))) (q (q (w 0x2712427cc8312a9 0xdc453048519902 0x179e2f380dc90a7 0x275212fc34504bd) (w 0x167c49948598676 0xd161a287e890bb 0x8ea072c37101c9 0x6ec0ac423b8b32)) (q (w 0xdc62d184aa82b3 0x30ba157c5f5055d 0x175c1fb44ab83ca 0x31617d80c487ef) (w 0xd2a053c33b014d 0x4c36e43398672 0x1b761bd88108b47 0x12aa288c5eb0a21))))) (q (q (q (q (w 0xbe400544ab851a 0x245c35a45eb85fe 0x1c610870c8fd3 0x25044678803072e) (w 0x1f94378840a9007 0x1bc621d8c128817 0x1f96145892906b5 0x1d0a408c0431815)) (q (w 0x1bf445446e98dd2 0x1140ba46fd8b06 0x21a20a7c155029e 0xb423d4895837a) (w 0x24ca1cec39d0a1a 0x52439d447b8b36 0x55235fc6bf0f12 0x5c42f4489b8096))) (q (q (w 0x336c3b148a98316 0x1fa63f486ce9167 0x1f5a273c4e70e31 0x22f6397875f05da) (w 0x230e38c85a50e85 0x3312466c10318b1 0x8044db48d98fea 0x10c44d81729207)) (q (w 0x53e0a7816e920f 0x191c486cab915b9 0x247e0d484da922f 0x24963af854f0eb5) (w 0xcf614b82fb0679 0x1c2e22c87e30e15 0x24a63af84150ea1 0xe345448c7d12a1)))) (q (q (q (w 0x3fc07c88ea871b 0x89457140f985e2 0x33e06782b881ff 0x15ca368c6d10ba5) (w 0x15343a248eb8b96 0x207c396492d8e8e 0x27dc3a1481f8eba 0x4f416281369263)) (q (w 0x5143f68694927f 0x2f20a2c1fb0e7e 0xc7c3a841fb8c0e 0x276c59d46078d3a) (w 0xfe423647ed9386 0xbac3aa43f98962 0x2a9c392446d8cfa 0x12c42998ad6928b))) (q (q (w 0x1a840a2843b062e 0x1a5415986a90d16 0x54429783ec8963 0x18ec306832305da) (w 0x8ac10585fd0c02 0xc5c4e182df057e 0xcec34686a314fe 0x1a2c0a286a10002)) (q (w 0x1a5435682b30d52 0x10340278c848003 0x19920a8c80110b6 0x89c2fd422b835a) (w 0x89e17182e904e6 0x9ce41983e912fd 0x3be1c08a8901dd 0x19ca191cb4315b1)))))) (q (q (q (q (q (w 0x2eea1f6c667034e 0xc8e1f683230356 0x722299c9e30e59 0x274137892b0062) (w 0x263c08089ee8063 0x7264c98bbf175e 0x1d741e58b150801 0x10061fa8cb90eaa)) (q (w 0x114441982110575 0x60c0a586da8bfb 0xf5e1eb875a8c03 0x18363378a830d25) (w 0x163a1e1c2230785 0x105c48f458f890e 0x1a362438aba8c77 0x1c121ebc02907ad))) (q (q (w 0x121c23346a38ab2 0x1c165448c6c88cf 0x200601485ed17b9 0xd1c19b81991575) (w 0x854102419984fa 0xcec34a42158046 0x247e2a686a8866f 0x25360a6807f0301)) (q (w 0x2d3a224c3cb0891 0x250448a8b5d09f6 0x7227dc10d14e6 0x41c1d549518b42) (w 0x21840d4801892a7 0x1142430c10b021a 0x141a4aacb8f171a 0x15c41d249799786)))) (q (q (q (w 0xe961cb8a73119e 0x250453e802d13e5 0xdb41c04987919e 0x250c04e8c2086db) (w 0x265e4a188029323 0xdb61cb894306d9 0x205a4cdca990d51 0xca400a499d8366)) (q (w 0x25c42a49a7864a 0x24ea4d7c18510fa 0x6cc4fa493b8822 0x26ce08681870312) (w 0xe624dac1b3100d 0x195c5ed49b7833e 0xe5c2964657848a 0x13ec4d8452d919e))) (q (q (w 0xe1c28082750b6e 0x14065c4809d10e6 0x241c0b9804704d5 0x1d222dbc00f04ea) (w 0x3d42f349078676 0x94e48382529363 0x1f424dcc21b06b9 0x241c00e89330ab2)) (q (w 0x94e2098252937b 0x1c524e2c2c502d5 0x4aa38ac413137a 0x2644d949bd8442) (w 0x1fce3f987a29367 0x263c304828303a5 0xc1a0e9c715035e 0xa0e28d81ff052a))))) (q (q (q (q (w 0x1f54141828f0c79 0x13943e8860b0a9a 0x74c2db42838e2a 0x1a1c3d180e1190a) (w 0x2a43ec8493090e 0x188c50f84db0902 0x30dc2ab84271512 0x1f0420887d10c16)) (q (w 0x260a183c7150f02 0x182c61b85430a06 0xc1c2bb85791946 0x140e18c8715115a) (w 0xf645c488c101e5 0x182c61b854303e6 0x15dc2bc8ca31122 0x1cc40568907003a))) (q (q (w 0x3ce38a888d05c2 0x104418389711959 0x140c3b080f30f5e 0x16442e940f38632) (w 0xc1e2138a89143e 0x182a1ecc5f30e61 0x1e043e0856f060e 0x1c5414a828f0c7a)) (q (w 0x1f646678730860f 0x140e48385d30b1a 0x140c50f8937186d 0xa643b087810f82) (w 0x1c5414a828f0c7a 0x150c1ec8c368adf 0x1d8445683070ade 0xc6407982710532)))) (q (q (q (w 0x3ce38a8907062a 0xb5218aca1f0ba5 0x79461c42d581e6 0xb5620982d487b3) (w 0x16b22b7c0fd0e61 0x2d5c24387d905fa 0x145c07245b78902 0xa643b541938326)) (q (w 0x103c02a84c08be7 0x16002844c8983 0x1032226c1bd1885 0x1fd231ec26d15aa) (w 0x2b242038c8507c6 0x9dc3d7476b95aa 0xe943b087a30b6e 0x153414187d50532))) (q (q (w 0x13943e8860b186e 0x1d82460c2530e2a 0x1f5414c873113ca 0x6c38a87d10a9a) (w 0x1a1c13882530826 0x230646086ad03a6 0xb5449bc1470f5d 0x1c5443982250036)) (q (w 0x18f42bc49718d5a 0x6cc47b87608c7b 0x25c40a0883f1702 0x1f54398874905aa) (w 0x9b40f987d10a9a 0x74439809d044a 0x94c00d8715120e 0x94c30586871182))))))) (q (q (q (q (q (q (w 0x1f5411280f291ef 0x1f44305854d10e6 0x94c209801b0e2a 0x1d2449b87491182) (w 0x3ce47b81d30d5a 0x1d2416a81490f5d 0x1f5407986cd0036 0x89412987d10a9a)) (q (w 0x1d8405687d883a7 0x3c416e82eb05e6 0x3cc3668907003a 0x145c202850485ab) (w 0x138c3f946ad92fe 0x1e043e084111512 0x15da3a4c4130036 0x1d8417083570b9a))) (q (q (w 0x3cc3668b4709a2 0x1e8c3b585768f5f 0x7cc3c087c10f5e 0x143c38a87310c46) (w 0x139435687d90e92 0x7cc39882d50d0e 0x188c29f862504d6 0x1f5461b871504d2)) (q (w 0x94c30587d10a9a 0xe0c24384ce85ab 0xb5453985050f46 0x1cc407986cd003a) (w 0x1c5413586ad0fb2 0x30dc3e8854d0faa 0x74c12984e50c16 0x11ac54a84da83a7)))) (q (q (q (w 0x182c209801b003a 0x1f442a687d50b6e 0x1b340e982830ade 0xb561298c3701e6) (w 0x12cc281856d0a11 0x11ac26c83070706 0x98c19c8319115a 0x742db856f05aa)) (q (w 0x3cc36684130036 0x30dc14184e504e2 0x15343ea82990ec2 0x74c38a82530fa2) (w 0x6c1d287a28037 0x182c61b854d0faa 0x94c0e984e50fa2 0x874108850a8037))) (q (q (w 0x3ce4088184803b 0x5420e9c3790719 0x15643414151872e 0x19aa141c66d04a7) (w 0x22c0c380cd15d2 0xb561418609177e 0xc1e0a6814b03a9 0x21d2113c2270d65)) (q (w 0x19aa19cc4b5096e 0xe364b68a09100e 0x19bc1c688a10cf5 0x2fdc2fa818b1746) (w 0x2fdc1a383ed05aa 0x1a1216ac18b0c86 0x17b42f88689015a 0x104e6028ba487db))))) (q (q (q (q (w 0x19e44a38bf91795 0x132e03f86830996 0x19b4267c2971409 0x14433884cb04a6) (w 0x1fc54681850282 0x12e41f686770cd6 0x27b2129ca090cfa 0x157c1f6866f12a2)) (q (w 0x22c046866d0cf2 0x94c0858671030e 0x19cc0c5866717f6 0xc4c5d2425385aa) (w 0x1a22265cc05182e 0x19bc12984cb178a 0xb54339818b07da 0x193403a87208997))) (q (q (w 0x140e2f8872e80eb 0x1426367819b0cc9 0x1eb2285c2fb059d 0x3d4397456f8be2) (w 0x17d63ac85b78d0a 0x23fc05685f117d5 0x2b4330460b83ee 0xd142f685f10cca)) (q (w 0x20021a2c1f70c16 0x182c01446258be2 0x10ec020460b84ae 0x19de1df88ea8cdb) (w 0x2eaa1f6c3ed0051 0x175c12c467b8a1e 0x96a12cc2710bb6 0x51418b468784e2)))) (q (q (q (w 0x19ee33d88ba8d5b 0x6a366c5ed0e95 0x13c4095471585ae 0x227a3a4c0290e63) (w 0x7ac0f28bf3153a 0x280c1a24759815a 0x175455c83ed1242 0xd16014832d0bae)) (q (w 0x1d641a289dd0f89 0x6c15986ad065a 0x224c44c812b0d9a 0x182c12b8029015a) (w 0x51407887ec868b 0x6c0e081bf07da 0x224c44c83271452 0x2b41a282a90d9a))) (q (q (w 0x1b41f841bf8052 0xa42eb8a8104be 0x88411188bb03f2 0x15140df87c502c6) (w 0xaa417a823f0856 0x22643058893068a 0x58e3c98029015a 0xd5a0dfc5ed0f09)) (q (w 0x146c095422185a6 0x29c110425f8052 0x6c01482a50566 0x1b3401480ad1132) (w 0x2b4305825f1176 0x109c63640a78052 0x1e4c0958529076a 0x88601480ad014e)))))) (q (q (q (q (q (w 0xf9212fc5ef1131 0x15b41ab82f9145a 0x2b43d8825f0ba6 0x224212fc0290082) (w 0xe0c12f87c5053e 0x2b45f384ff151e 0x1d244c3812b0036 0x1644186425f8052)) (q (w 0xd5c1ad85d3036e 0x97c2b88a890ad6 0x2f9c3a481bf0256 0x8842728029015a) (w 0xa405682570d9a 0x58e053879302c6 0xd6444f82f90f89 0x88601480ad036e))) (q (q (w 0x22641f68a2d0f95 0xc9c3e2425f8082 0x6dc110889f05a7 0xb4a110c029015a) (w 0x58a169c0290656 0x9641ab41638bda 0x22ec0fc88cb05c2 0x182c12b89b31282)) (q (w 0x2b444c82d30f26 0x332a12cc4e50052 0xa4056825904be 0x2b400d86cd0442) (w 0xacc4e942598052 0x226431286cd1996 0xa405682591126 0x2a4c33d42598036)))) (q (q (q (w 0xa405688990c22 0x141c109835684bf 0xbd601482a50a36 0x174417a85e31175) (w 0x2b431285d70a7a 0x964272801b0052 0x6c12f860b02c6 0x1bfa0b1c62504b2)) (q (w 0x1f403b8893133e 0x175c29c42598052 0x97c1e58cca84bf 0x2b431281630c16) (w 0xaa437f425f8052 0x966014807704b2 0xb4c12c860b0d0d 0xa40568163014e))) (q (q (w 0x15dc02b8cca85eb 0x2b416982590bae 0x97c29e82f50052 0x15e0b18625014e) (w 0xa415289bd06ad 0x58e305825a814f 0x1aaa12cc5f10e8d 0x17c45d9425b8be2)) (q (w 0xbd60a3856e84bf 0x6cc0c2806d02c5 0x96c2b781490dce 0x964138814105ea) (w 0xacc18b80570052 0x15c00d860b04b2 0xd160a3831682c7 0x63338c870001))))) (q (q (q (q (w 0xa407881490fd9 0x96c17a8316876b 0xed437381b307cb 0x182c00d82b30ade) (w 0x15c014830307da 0x58c1ad835704b2 0x15c28180570052 0x109e02b850282c7)) (q (w 0x96227fc5f10ef9 0xc6402b860b0e2a 0x15c464842702c6 0x58e17d825e80af) (w 0xd7e0c5835f0c8d 0x58e014830102c5 0xe044cf8501166d 0x174c1da86f91126))) (q (q (w 0x226421f82c707da 0x14a42bb8a69111a 0x6c0538575146a 0xa640df8ccb0d9a) (w 0x176c02b82cd1192 0x1e1c2e941bf8052 0x18dc0208b83183a 0x8840e081311126)) (q (w 0xacc0df830d0246 0x29c294801b0d9a 0x22642ba8577146a 0xa641ad888d05c2) (w 0x176c02b82cd1192 0x325400d40a78052 0xb8444c86cd1472 0xa4053888d0532)))) (q (q (q (w 0x23242ed8057059a 0x1c1c2f88820814f 0x143442d806d0706 0x8940f9804104de) (w 0xf8c18b82df0e02 0x287c2e9864107a6 0x17541f681c301e2 0x5dc27f84e50bae)) (q (w 0x12041ac81ef052e 0x16342de83bf0a4e 0xacc0a480c902c6 0xa2c5ca825f04b2) (w 0x6c2ed8057059a 0xa405380ad0a06 0x127c4368040837f 0x140c0648481037e))) (q (q (w 0x2e54145801b04be 0x2b42ed8057059a 0x9620dfc029014e 0xa40568503076a) (w 0xd5c18183ed0036 0x15bc01481bf014e 0x6fe01480a7015a 0x26a4548828b04bd)) (q (w 0x176c02b82cd172a 0x325413442218052 0x2d6417085030603 0x15c166828b015a) (w 0x6c05380290bb6 0xa405380ad04b2 0x1b9c11083e4876b 0x2b428182b3037e)))))))) (q (q (q (q (q (q (w 0x89400d8029014e 0x29c0568259076a 0x284437643b58052 0x32c383847f0706) (w 0x117425380e71322 0x2b4110850b018a 0x15c1668029067a 0x13dc053858d0bb6)) (q (w 0x1c1c52586ec818b 0x34c0c4888900da 0x149c06280cf0572 0x6dc2de856f077e) (w 0xd6419e858d0192 0x175c1da816304be 0x176c02b82cd172a 0x2b40df86e70c4a))) (q (q (w 0x97a053c029014e 0x15c16682990522 0x29c193832b0bb6 0x257c02040c58052) (w 0xb4c1ec812a819f 0x176c02b82cd1192 0x15e0628029014e 0xbd405383110035)) (q (w 0xcb402b80ad04b6 0x140a02bc029014e 0x15c0148899015a 0x15c056825880af) (w 0xa602b86cd0052 0x15e014822d0599 0x29e3908b6914ed 0x24ca062c5550fa5)))) (q (q (q (w 0xa441240d38052 0x58e0148bca81cf 0x135a0b2c02902c9 0x19ca0dfc0f505aa) (w 0x27f457b422185aa 0x1d603a8912845b 0x160212cc0290fc1 0x104459a425b8052)) (q (w 0x16fc28783bf12d6 0x1b5416582c3008a 0x28240c38359019a 0x6e44b9872f030a) (w 0xbec3268bd10552 0x1c84053807700fa 0x338437985a10082 0x1de03682710036))) (q (q (w 0x295a053c02908f5 0xa41a6425f89ca 0xb4e01484da8587 0x16ca17ac02909b1) (w 0xa42b3433d8052 0xed60148cac869b 0xd221e9c02909a9 0xa42b443498052)) (q (w 0xf96014884c87c7 0x281a1f6c0290ff1 0xa44bd44278052 0x129e01489e488f7) (w 0x2d0226ac02913d9 0xa419944d78052 0x136601489988667 0x1faa26dc02909d9))))) (q (q (q (q (w 0xa414244ed8052 0x28e01480a2850b 0x16aa27fc02910b9 0xa45e445038052) (w 0x146e0148a308a17 0x16e21b8c02906e1 0xa43bf45398052 0x15a6014881e8acf)) (q (w 0x6622b7c02911f5 0xa431d41998052 0xa601483b08ae3 0x1d1a1d8c8fd0ca1) (w 0x6ac62745819016 0x16ae0c582c28b23 0x60c046814b1649 0x25222d9c18b030e))) (q (q (w 0x6cc30445b9813a 0xcd619a8b128bab 0x168406945d781a6 0x17b637080d28bb7) (w 0x34a2f7cbd301a5 0xcd407345f18b4a 0x189619a85668c17 0x18ee3708517187d)) (q (w 0x4233dccb501a5 0x240a146c293051a 0xed2149c6db160e 0x53444146878822) (w 0x315402a88728d5b 0x1d12366c09d128e 0x1bb639d86e78aae 0x9c413a89271105)))) (q (q (q (w 0x7cc2d083350586 0x41c3598c9a8de7 0x1bcc0c581870c12 0x21f2379c1f30122) (w 0x9bc13880510b56 0xcd404886f31606 0x1bce1a3818c8b57 0x41c17586850aa2)) (q (w 0x16ac17586791106 0x1bfe4418107068e 0x3b408388630ce1 0x17b238ac5a1066a) (w 0x1d262d08347066a 0x72c069883519c9 0x1ab4028874918ce 0x7cc38a8189030e))) (q (q (w 0x29cc17082ed05d6 0xcd404885ab0a0e 0x1bfa0e5c5a1068e 0x7cc13788cf00a2) (w 0x72c159851705be 0x150433586710122 0x42c076872305d6 0x16844098347020e)) (q (w 0x16ac4e188548397 0x42c07687230396 0x14424141cb868e 0x251c21c87208907) (w 0x1c8432089148b57 0x16ac102843904da 0x1cb4003853d03ce 0x16ae41e84fe840b)))))) (q (q (q (q (q (w 0x814020844708c6 0x3c38c87250676 0x1e342f1878e840b 0x1ecc29b4463987e) (w 0x121c3d845378872 0x89429e85368bc7 0x14f41128463187e 0xe861d0885088c7)) (q (w 0x118c5f781630e89 0x72c3964463987e 0x18d229bc4e51106 0x1cb431ac745044a) (w 0x118c29b86c90292 0x1d14124823700a2 0x1d140a486348a6f 0x48c16746358e5a))) (q (q (w 0x21f444183990236 0xae449a86350d92 0x139427985371622 0x3c003877908c6) (w 0x8dc2e285cd00a2 0xd14354411b8492 0xc5a15cc7ab0baa 0xacc15c86c90292)) (q (w 0x1d1408d875d0e5a 0x1eac1248225046e 0x34a08dc2490472 0x10e439f42b999c2) (w 0x1acc10242cf8e76 0x146417082c50702 0x894279812b111a 0x134009846307a2)))) (q (q (q (w 0x172c2e68249046e 0x1d42102c5430b8a 0xb3c10287550872 0x14f427981f3126a) (w 0x3c009811b044a 0x816124823708c6 0xd1651c856d0a0d 0x5ca1e8cce101cd)) (q (w 0x2db435940e381c6 0xb3c1e8c3d10e42 0x89429e82051026 0x13941a281f30236) (w 0x8162318249046e 0x25fc4e78a5d01c9 0xd1413082050a2e 0x118c27284f30a86))) (q (q (w 0x171412482370026 0xd1638382d2840b 0x120c05c88830bd2 0xb14240803d08e2) (w 0x16f42dd830519ce 0x14400384f30a0a 0x17142e6804d008e 0x118c27288f5105e)) (q (w 0x172c124823704c2 0xb161028b3307d2 0x10e639085650e05 0x21f4383818b05a5) (w 0x127c01e810f0172 0x2b54511847f0902 0x11c0288007058a 0xdf422283e9009a))))) (q (q (q (q (w 0x23d400782051666 0x8dc130846309ca 0x203c596403d8492 0x98401e804109fe) (w 0x1734124823709e6 0xb3a01ec2050dc2 0xf4283843904b6 0x13dc27282250a7a)) (q (w 0x814370811b08c6 0x2cb40cf8356807b 0x9841cf82b9106e 0xddc01e852b0ffe) (w 0x13cc10286e11666 0x134003846309ca 0xf62e68249046e 0x220c0db89b706ad))) (q (q (w 0xcec41b8b2d135e 0x339c15c40b9801e 0x13cc09583570dc2 0x139428382610b9a) (w 0x816124823708c6 0xae416783d11969 0x714454834484b7 0x2974441854307d2)) (q (w 0x1204429891d12fa 0x14f412d85bb060a 0x134023811b044a 0x2ab428285c50b96) (w 0x81400984f303e6 0x118c28382610172 0x92411b85cd09ca 0x71601e850f00a2)))) (q (w 0x8140e285bd04b5 0x141c0f982610172 0x17342e2803d0a1e 0x924112853d046e) (w 0x14408d846309ca 0x7b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,711654513232502812),(2,16617155269953007911884985071055224838),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,114),(14,127006882013353),(20,64878367195183),(21,118761685377159),(24,1035941725494132895),(30,1067466372861223027),(32,1753174),(43,1080977171944489022),(57,409872651033993247),(58,62264992867892623007203359),(59,7600927850411183169551),(77,932341341274325127),(81,50033081294880),(82,616566985757434843652125376704),(83,66527835963447),(84,136905372663886),(86,16712081601),(89,8855378519866314465441),(98,136347495817319),(100,136903694753973),(103,7895728944332489056311),(105,7919747134),(110,639039),(113,66498779238556251163148428),(114,8560329705974331482318),(115,64878367334462),(116,914281307998478365),(117,86867659964445),(119,616566985757421332853243265200),(121,3813538712263556332951467646402699),(124,164713282704414588596787910232872816140298),(127,770174366729855055),(149,16175136961),(162,86871887831067),(167,66497856775239131735425170),(168,8523368657784785199298),(172,534852967607865303783185719431),(177,7919747131),(178,64876488146991),(180,66801121396443998319747208),(188,1117005970171084857),(189,12886327342),(198,12885868654),(199,1040428282691068039),(201,75264524642109967228846253),(202,75264118800224598531629260),(204,36574175502943134731853856),(207,118209916428351),(208,297137347494716231541116469282),(223,7084234319280275202071),(228,72844938756699913473695889),(229,4685796232327512740683547532599351),(230,14905428604010761609222),(231,481917598943272974),(232,163355144567727868511113725296057621217314),(233,72846193315466752160186507),(234,873792345753075846),(235,1085463729074856075),(236,124804368777350),(238,1040453024387563727),(239,873791246241448070),(240,873793445264703622),(241,873797843311214726),(248,107214464712872),(250,15435948079),(251,1425454),(253,4219246330294658346999938901188744),(254,107212048482320),(257,95668787273862),(259,126455515504774),(260,8855432564711244300430),(262,62871780292669494613074056),(266,15436406921),(272,105563317084184),(275,528137343345048567517703436395255072866338),(276,4353683833214512390166),(277,1116971880478679073),(278,477899263172476097389095157793),(279,64878769848367),(280,105563720433774),(281,1085489020795371696),(283,11678351531),(284,11544125578),(285,66527836168254),(287,1085497266461343889),(289,7637821337461775802507),(291,3570132469184064351383507946291334),(296,1121528813870317781),(297,7932802596809591758872),(300,64878568464415),(303,127558852395176),(307,7084337941660231131169),(313,1121528813870227632),(314,96768768565387),(315,50033685176349),(316,596745435509996935711961497740),(317,9187523502581048737944),(321,95667713073176),(322,292764215100571665),(326,8412526042863006523531),(329,69822550420686495070371904),(341,65287897906425678936473735),(342,8855504605810728960144),(343,35667481039144724510212128),(344,1121528809910419486),(347,13691871370),(348,16643899454),(349,9187564043226314031272),(350,19940813545863404787735146536871985218),(352,869291496448450713),(353,292768064398032928),(358,11677450286),(360,1085494517749383337),(361,5906235424),(362,83567246057496),(363,517946946456313898),(370,14362271850),(375,114363102232747),(378,6174736416),(379,136349642924089),(384,53199193189144644561600567),(387,7158106903557298151558),(389,932353985255563403),(391,136351858401432),(392,851243555451494426),(393,1121502422235349149),(394,73753182886625849789350045),(395,32438948806682),(401,864776900563370017),(409,64878367170607),(410,12885418039),(411,10469498908),(412,14315123812294747291714),(413,516155),(414,545000433077911608),(415,927827294809628700),(416,13893132430),(417,10603716663),(420,292768064666533920),(421,292768064666468384),(422,508967238280806448),(424,4353949547791886106646),(425,213862125977699),(431,72844901921771755282825249),(438,571993285735001815661434486886),(440,56630687948862),(441,14499591248083033849922),(450,136904701575337),(451,74961997931187249117126794),(452,106994141388998277467815978),(453,12027736550504451858438),(454,64985666478548567813398552),(455,1121523315976560841),(456,1085481323139948679),(457,75264524502480783842451601),(460,117657945956491),(461,1040455772629491847),(462,8523413694331284504711),(464,8486475169637634523336),(465,4243161012903638130713),(466,8892371099301170503857),(469,869282149592932502),(472,1116998270368292880),(474,6174670880),(478,53199119357152700186869899),(480,4624936620792319960538468557439124),(481,128102769434758),(482,65289669010057027776749704),(484,2028466290842674116885172300431366),(486,1085497268072161446),(489,6174736464),(491,8486367029910330392623),(492,128104917229737),(494,32947139713123221101887532),(495,932351236409311377),(497,508967238012370992),(498,50582903848991),(501,435806883542358030672054009992),(502,48383880593439),(503,517963990765625373),(504,586846450401634976841080094856),(507,4095591565562319470618),(508,292187400320543330503789592598),(509,495439944778072134),(510,481935193277063182),(511,495439944778039310),(512,8486466149785069420558),(513,136905372786883),(517,71637267482341324170477710),(521,616552476876518354750654259224),(525,16617155297192223428673112734328700945),(528,2434136767347830231678982132613144),(531,531483586009358398),(532,8412670175645416308881),(537,7932964730244871307328),(543,8892199941622327533721),(544,516150),(545,117661972979858),(546,14228807826),(547,14363025554),(548,481935193209790493),(549,8892357580805304238225),(550,869290946692620441),(552,1121528813870399654),(557,75264524642103368145567896),(563,545000431937011782),(564,531473140380483606),(565,531473140380385302),(566,864774697379110967),(571,68916704763853643288092819),(573,66528171900990),(581,1117010365533331514),(586,96768768704678),(592,9187505488733100589209),(594,136354006221005),(595,292764215570333721),(597,52896887902249042893193350),(598,5903674262249538633782),(599,544983938725314577),(600,5829873752061845626908),(607,8412710712440176369806),(608,113812742430862),(609,47833453879321),(610,64878769987646),(611,62128581632032),(612,136903627759817),(613,64985371267567148912091160),(614,1085494517279621265),(615,58640023482745370541441169),(616,391843957598109727),(617,680108420758126662),(618,64878568497199),(619,4464630040274106179646),(620,50033684897821),(621,66528373153880),(622,310372248648528833011484091986929035346056),(624,13282155690358707970088),(625,118211795427475),(626,227),(627,136352327221305),(630,292764765259038737),(634,131948911779867),(637,5030609578316005951336709367120011),(639,63229301284926),(640,5030634339233002139087514570580120),(641,684594977485307936),(644,1116979578671136801),(645,292766415130460189),(648,544997684231733304),(649,14429577351),(650,13282196222757367775272),(653,47834124779545),(657,1117025214175510701),(658,1085481872895901865),(659,1080992019110232232),(660,1117020816129196200),(662,69823804979453882640195722),(665,126451555524662),(668,66526628208672),(671,932341891634380939),(672,136352327991353),(675,537328847096122237376208683148),(676,896281202871910422),(677,4243043903368260198426),(689,977344347165614150),(690,62129655578703),(691,126457662586942),(692,9150449809966670151712),(695,797172872333688864),(696,48383813427217),(704,1080969474155085885),(708,75264524651106718908276895),(711,114907085987872),(712,105562780213273),(713,136355885252788),(721,126456924618863),(725,977344346896973878),(726,1121528813870317752),(727,16108011631),(728,545000433883217976),(729,7637816825065451446305),(731,1080947480969535511),(732,69823878766430177478303894),(737,75264524642109967430238414),(740,136904768463032),(747,105561036013623),(748,58034047669664598922551360),(749,63229301080119),(751,69517477788854081183932474),(753,136345482371159),(755,463919145969770518),(756,105563720744993),(757,8412584594056007590023),(758,131955220725822),(759,126451555614782),(760,60480052248631),(761,8892199939422901493913),(762,8855121765753380601943),(763,14351864145614343323654),(764,8486466158039661658246),(765,14315123789751604543522),(766,9187564045975429071022),(767,4243142982560129671199),(768,475417337985142373782020735040),(769,3187043),(770,3187015),(771,7600923335263932358715),(772,788217906391654539),(773,864756006822469687),(774,9187347846793156329496),(775,711649014735487006),(776,1085497268139204777),(777,65289410557456870878118033),(778,1099010814994915499),(779,14942313105852063088706),(780,15052993570294320398402),(781,1035908187906162790),(782,1085462078800461854),(783,85216110985258),(784,64877025058838),(785,1040445325188653191),(786,1035941176878743607),(787,1080944184179867760),(788,702641815480746012),(791,4353724365611158724633),(792,941311152100073542),(793,508942495779250208),(795,391843957598208031),(796,62871263855890825760309384),(797,136904835711087),(798,8892267506061763010702),(799,80273610948714),(800,15906513073),(801,83572547919905),(802,85772108693537),(803,86871620321313),(804,544971292731129894),(805,1121523315305357481),(809,396364600662482975),(811,75264524651096822968082605),(812,105562780680225),(817,14497112150),(822,117655462436947),(827,1085489020795486409),(829,927847084273958974),(835,14026506272),(838,66526292607008),(839,517964540790104090),(840,783712107270357025),(849,105561035989039),(854,788217356501565579),(856,64987400589595533726965899),(857,517946396499173414),(863,113260301500443),(864,131948845293658),(870,571993285550394749589646360710),(872,75264524664624667032158396),(874,80273610948662),(875,12416393279),(877,864771402066083904),(878,118210990121095),(879,927821796849270862),(880,16107815023),(881,963869287847886934),(882,98967590600794),(883,7449731130),(884,69517182640948351605530682),(886,13825335354),(888,4243165518152532975647),(889,7919747137),(890,584376614251204040031361687691),(892,132505983885488),(894,8486033762441816105010),(896,517963990832963606),(898,614091105752709608941301579970),(899,131955220938833),(900,1035947225669755014),(901,72846340947973834647601346),(902,972895730300936330),(903,716158662683549838),(904,927827294809686074),(905,13825335350),(907,716158662817660982),(920,16175112385),(926,117655865073722),(937,16443400338),(940,132504104575133),(952,684613669988286496),(965,927840490828922958),(971,8486466101407296118831),(972,13960241230),(974,1080977166172602400),(978,1116998270905163831),(979,136349643120698),(991,869295894897623185),(1005,136904701403248),(1006,1080959577744744497),(1007,131956832059503),(1009,1026942225639678146),(1010,869290946961080462),(1011,131956831797359),(1012,1116998271307816990),(1014,58337164568266199873568790),(1015,1117024659184681049),(1016,932357836364963985),(1018,8412692696941886718105),(1019,932341340871843987),(1021,66496823744058005491163275),(1022,83570333442072),(1025,69823878815974173909311662),(1026,8412692695292820635790),(1027,968361891486474387),(1028,131951865233501),(1030,299615645720110159724353552416),(1034,131956831281259),(1035,720663362090942603),(1036,16644751479),(1037,16644882551),(1038,8486367029913820069938),(1041,932354531118497878),(1043,936862535705477259),(1044,1121528814205796553),(1045,7121294485151041167390),(1046,9150665981100053446694),(1048,545000433883209784),(1049,1121528814205984944),(1051,1294399),(1052,968361891486441614),(1053,927828394320977935),(1054,14563532854),(1055,932341340871843994),(1056,113259899117592),(1057,869298093518168209),(1058,716150961068228654),(1059,16107036751),(1060,1085473625417785504),(1061,87421711753363),(1063,9150670557827942711496),(1066,80273610948666),(1067,716158662817660986),(1068,3947959048583220944910),(1069,1040449725382910154),(1071,136355885293748),(1072,7932816107058651807777),(1074,136903694655641),(1075,68915892971990466314748043),(1076,869290946961080477),(1077,106114617548960),(1078,4243161012903638130719),(1079,136353803870262),(1080,932333094467510411),(1081,932341891634380959),(1082,14315123807345938333762),(1083,8412526042313250930856),(1084,1080977170870689822),(1085,923333041904107668),(1086,788217906391629963),(1087,720663361889706131),(1088,62128313196576),(1089,788217356300238987),(1090,14430003350),(1091,105563720646689),(1092,932341340804694166),(1093,136352327721024),(1094,1085473625686343855),(1095,15906463915),(1096,132505111232685),(1098,869290946961055897),(1099,1085494517078286505),(1101,86871821664399),(1102,1085473624679514269),(1103,132504104575136),(1105,463901001410535438),(1106,131951999442974),(1107,1035941174596984862),(1108,66498004475292510776819745),(1109,113260301770782),(1111,927847088032440384),(1112,15503745190),(1113,1116998271308333089),(1114,516143),(1115,121508115734677),(1116,131957033476281),(1118,1117024661869035577),(1119,66528238559257),(1121,15436013626),(1122,16107036775),(1123,792729753228730503),(1126,64986551913254707258335368),(1127,1040455773166624934),(1128,16107552879),(1129,136903694680245),(1130,131955691233424),(1131,4464503913093844484121),(1132,4624921765511848427887129443590280),(1133,896279553872953431),(1134,968361341596418201),(1135,7084382987553988771984),(1136,118761685803158),(1137,35667591841229449202196535),(1138,131955220668463),(1139,113812742193233),(1140,58337054090517623562469515),(1141,132506722214096),(1142,75264635363109004216041640),(1143,55616823422433217888854151),(1144,455612715245090992391564951686),(1145,1116998267818156087),(1146,1121523315976298665),(1148,571996609764109536384279568406),(1152,62871226962395530910769183),(1154,5756041755717075517473),(1156,932333094467477639),(1157,8892393606303452627088),(1158,7121258450856128413729),(1159,616566683046265496742223143065),(1160,3624263723),(1161,7600554004360494235662),(1163,869294244489199649),(1164,1116999922856960055),(1165,4353949569234174959671),(1166,119310837670039),(1167,85769491177500),(1169,36574359754197344811474969),(1170,1080990367291924544),(1172,1080977173152145472),(1173,1035924132972314758),(1174,16107036730),(1175,927827290380263451),(1176,8486033762441816064058),(1178,571997214079711165617330774162),(1180,8412584591307564245134),(1181,132498466873425),(1182,14832787611),(1183,7969808679346279465096),(1184,8523413693780991524998),(1185,125908511481958),(1186,3624132635),(1187,1040449725315760270),(1188,8523422700980246069390),(1189,770203507882049675),(1190,5903674262249538723979),(1191,936862535503962271),(1192,974903),(1193,968380033428308121),(1194,75264524642111064458494120),(1195,8412683685342639022215),(1196,932356186828955783),(1197,1884279),(1198,3984978655114472939567),(1199,4280162589091381600311),(1200,136903694032953),(1201,96768767647783),(1202,1121515067424448672),(1203,932356186829086879),(1204,106115020226720),(1206,87421711687819),(1207,106115221528736),(1209,968380033428299918),(1210,4464643520833666670617),(1211,932333094467453067),(1212,1044962122311016622),(1215,1121528813870252208),(1216,869298094524833945),(1217,114363102494918),(1218,132505110650929),(1220,1121526065158389941),(1221,72846340898429289400500397),(1222,968383331963191431),(1223,788217906391621767),(1225,788217356233130129),(1226,737343),(1227,69823804979456633566773350),(1229,702619822093647931),(1230,869282149794168971),(1231,869298093987979409),(1232,869295894494970001),(1233,616567892008640794358029500486),(1234,106115221414045),(1235,8412584596254762442899),(1237,55616491349509745386070151),(1238,106115221397657),(1240,3800425643784360353817),(1241,968387732291444871),(1242,968380033428332691),(1244,869295894494969993),(1245,118761685926023),(1247,14832705692),(1248,932356186828890247),(1249,517946396499173398),(1250,56826339632434347766923404),(1251,4243165518152532975645),(1255,1121530463808970968),(1256,4787193422950786419168146399404172),(1260,11677458487),(1263,1040450275608510671),(1268,50583642456090),(1269,596758433233301061579059953696),(1272,68915413320611903751454753),(1276,106113609998385),(1277,6641602578040793268257),(1278,58337017233056073467043871),(1284,968361891486376071),(1287,4381495706021261461097490666356870),(1288,481935193277063238),(1294,972895731106177177),(1295,1026942224498704541),(1296,70427898814747242860322966),(1297,118761685942470),(1298,1085494518957547718),(1300,1085473625686147217),(1301,1085473623807074449),(1303,1121523315976626377),(1305,132506990485703),(1306,132506990485680),(1307,1085495067505336465),(1309,8412584596254762442891),(1311,1425471),(1312,1040450275608019079),(1314,14430118089),(1315,127008090284233),(1319,1085473625417687185),(1320,1040450275608092807),(1321,9003074067446503940253),(1322,9150666051479267893455),(1325,10604470407),(1326,9187505488733838868674),(1327,98967590600758),(1329,1121502421899804825),(1330,1121523865061171353),(1331,9187523510829668040878),(1332,16175112368),(1333,8892393620597372199057),(1335,16107036726),(1336,123616834470152191827386402),(1337,1044962122311327951),(1341,1035926881885814886),(1342,95668787273871),(1347,9187564043225576104141),(1348,8892357580805304344770),(1351,1040455772025503878),(1352,869298093987979421),(1356,50033282474013),(1357,1040449725315375251),(1359,1085463728873414798),(1365,1085463728604979342),(1366,1044962122311000233),(1368,932356736584630410),(1369,66498483964537087903039633),(1370,869287647553724561),(1371,106115020095641),(1372,106115020071065),(1373,66526359715872),(1375,517963990765748250),(1377,932341891634348177),(1378,869298643206905910),(1379,8117414157133615882380),(1380,128108541042822),(1381,869295894964723857),(1382,1040428282691289257),(1383,1085497266528559277),(1384,62871780211568413543907354),(1385,716150963417260086),(1387,4243192539750297198647),(1388,864776894657339417),(1389,869296444452053046),(1390,86871888756769),(1391,9150670557827942441133),(1392,4058765635257266298927),(1394,98967590600762),(1399,932353986262196362),(1400,517972787932479526),(1401,96218408771726),(1402,55617118610871343442477204),(1403,810742502202261534),(1404,864790096045736000),(1409,96768768655499),(1415,752189109372567687),(1416,8523413693231168536710),(1419,3800385093794521276433),(1420,12416573609),(1421,87421443252359),(1422,1117025214175502509),(1424,85768148836410),(1425,62265546463902608049389646),(1426,105563586428961),(1427,1040455770549117063),(1428,6457072074813548388382),(1430,1572927),(1432,98967590600767),(1433,131957301805227),(1434,508963937866612783),(1435,117112015798416),(1436,932325396946477086),(1437,517946946456313882),(1438,8892141388778314014750),(1442,14832722075),(1443,544992735355478071),(1444,86869405491230),(1446,35738087718941),(1450,117657945587801),(1452,106115221545133),(1453,8892199937224012447774),(1454,128104850071694),(1455,52896666536813259746492494),(1456,896308694488260742),(1457,106114214731921),(1458,1085473625149415478),(1459,131955220422710),(1460,869293696008462390),(1461,8154420235271450837128),(1464,83572547862561),(1465,716156463526002742),(1466,614088687900872197106937569428),(1469,932341339932188702),(1471,896281202939060246),(1473,1117027412192166038),(1475,72845492303137862524829848),(1477,13825335343),(1479,1026919682631073959),(1482,1121502422705234089),(1483,869298093920854161),(1484,508956790973792285),(1485,8412710711340798935190),(1486,869298093920878737),(1487,5829689091832739512346),(1488,114363102224523),(1489,10201063448),(1490,810742502202212376),(1491,98967590600810),(1492,810742502202245148),(1493,4243233079294842822703),(1495,1085463728873529489),(1496,869298093786661009),(1497,1080962878159519856),(1498,927847086824210465),(1499,5866771765803084726378),(1500,927847086958428193),(1502,720663362091032723),(1503,788217906391629969),(1504,1121528813870252237),(1507,1121530463808970936),(1513,15436013683),(1514,85765799551007),(1515,132504104140906),(1516,292766965087731744),(1518,106110926061674),(1519,4464643547224429158422),(1520,869296444452053111),(1521,16643973210),(1524,869298093987930257),(1526,1085473625417654417),(1528,1085497266461581488),(1529,132504104665261),(1530,105563720712225),(1533,86871888822305),(1534,136347495161883),(1535,869298093786652817),(1536,810742502202146832),(1537,106114483216529),(1539,927827295346475041),(1540,1080949682677350433),(1542,869295894763380881),(1544,1085473625686122641),(1545,414381199000559647),(1546,8892371093253386789040),(1547,106114483200145),(1549,1103508916796055759),(1550,1040450275608486038),(1551,481918149437284378),(1552,69823878775441777262977166),(1553,10469744698),(1554,65289853522526062416937096),(1555,1080981568514555993),(1557,963856092365529116),(1558,720663362091008139),(1561,1035913683047768091),(1562,544998782938046486),(1565,15435948090),(1566,15435948122),(1567,15436726383),(1568,136353803870266),(1569,869290946692645017),(1570,136347495669789),(1571,86871888060443),(1572,106114483224721),(1576,105563317288993),(1577,508965587872505926),(1578,7637740263871517638790),(1579,105563317993505),(1581,68915413320603656676008073),(1582,56825306493165181198278796),(1583,1035933478015516705),(1584,7084261373319203307553),(1586,126456723005504),(1588,1035908187906162799),(1589,1035933472109625382),(1591,65288783368158364753363089),(1592,292766414190911514),(1593,72846193301955953345216706),(1594,126454441304094),(1596,125906967576609),(1600,14497276099),(1604,833229156942012438),(1605,968370137823649937),(1610,752164363649351735),(1612,932357286340444298),(1614,16643973226),(1618,105563720335393),(1619,105559156334623),(1620,927847086018904097),(1621,79171951271969),(1623,105563720204321),(1625,105563317682209),(1626,113262583472192),(1627,13825335386),(1628,1035941176878686272),(1629,8892199930625599651856),(1630,5866722220709424185450),(1631,5866771760855215292522),(1633,15436013674),(1638,7121289985399704453153),(1640,72844901921758561143291937),(1641,1080990361922691111),(1644,1080949679992610849),(1646,86865781112865),(1648,2031735),(1649,136347495817295),(1650,136353267253359),(1651,75264044855604722401665196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2396228 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3205ccb8b01a5 0x8e208dc5e50ab2 0x34a01ec249007a 0xf400d41c592a2) (w 0x1c9418f82d6807b 0x81639f86a10eaa 0x96e3a58a990d5d 0x152a130c4b90a71)) (q (w 0xacc32442c5828e 0x98434a86930d2e 0x2a212dc43b04b6 0x2c94102825b0ac6) (w 0x251c49a804101c6 0x173400d83f5044a 0x11c028800f0b96 0x10ac00984f30816))) (q (q (w 0x223c026840f0706 0x2c0c0f9856b0256 0x8e401e8ba10c82 0x31c2071c249046e) (w 0x2bc43534205828e 0x81461d425b8d52 0x816635825b01a6 0x1caa12dc2dd0e59)) (q (w 0x3b412d8af105ba 0x115c07084790a82 0x5ce40d817308ba 0x8143d58af11045) (w 0x1194052881b02e6 0x2c0c0f980e30bf2 0x15ac32083830256 0x1345d0840f0816)))) (q (q (q (w 0x1c0098051008e 0x150c11c8237111e 0x13cc00d85cd0b96 0xfd406e8249044a) (w 0xfa4177404d807a 0x92401e804d1666 0x13636087aa807b 0xf62052c1c10f7d)) (q (w 0x1340e240e3843a 0x5ce392873f0676 0x120427288db0a19 0x70600d81730082) (w 0x38e1df80e30a4d 0x81621d859f1261 0x15fc37e82b30a65 0x10ec2cf8587040a))) (q (q (w 0x16bc06942058036 0x6c11bc0410b3e 0x1d0c5d587188493 0x28fc124425b8e8a) (w 0x70410285bd01c6 0x8da0e0c04102e6 0x13940e088b90a0e 0x177c06e42058036)) (q (w 0x22e428382050676 0x6c27280410382 0x20da0e0c48102e6 0x256c0694205833e) (w 0x70410282378b5e 0xb3e0d582d48493 0x2f4c38d82b31039 0xb5e5d5871a85ab))))) (q (q (q (q (w 0xb760f3858d11d9 0xb5e3ad82d70eb9 0x6c5e985af0319 0x17245ca8b30831b) (w 0x8dc51f80e316b2 0x126c12482dd031a 0x22043a340e38382 0x1e720c6c33b01ba)) (q (w 0x6360c686e1038a 0xc9c195832d13f5 0x6360c6818b06b2 0xb3c3a889291421) (w 0x71211bc1731966 0x8dc3ce8b2d0dc2 0x147c45c8383031a 0x38c283850d119e))) (q (q (w 0x139424081c1093e 0x1cbc629872081c7 0x644364418d8e5a 0x133c16641c18d52) (w 0x42c0a9833300a2 0x8de19d8187030a 0x8dc045833303ed 0x1a4c34d86a90b42)) (q (w 0x191412981a30d2a 0x8de0c5801b17f6 0x264c34e833f1421 0x1a5419982cd013a) (w 0x4d2124c6a1066e 0x310c4f8803b05f2 0xcec19982cd10d6 0xb760c5865b0c9e)))) (q (q (q (w 0x1cfc3a584d70e75 0x7dc08d8a3f0666 0x69416e8993011a 0x12c0a980c70492) (w 0x92600d8ce10756 0x92216ec83d01a5 0x11fc24f849d0706 0x12c0a980d508f2)) (q (w 0x25cc08383ab0a26 0x2fb44684237846e 0x10456d84ff014a 0x1ad432682371806) (w 0x68c0c881a50cde 0x1c6419d801b0d26 0x225446880d2814b 0xcec55c8adb16ca))) (q (q (w 0x143c12f42378e32 0x2e5c288833d0e56 0x6a465d864d0e5e 0x1ccc43782370cde) (w 0xd641ad821905c2 0x1b5211bc18b065a 0x1934403896d1412 0x62c0cb81a90d6a)) (q (w 0x2d9453780d28493 0x19bc3068ab919c2 0xcb40ab87190676 0x167c17d823682af) (w 0x924326804116d2 0xd641ad81570352 0x62c00d80a5065a 0x2c6c5b984ac814b)))))) (q (q (q (q (q (w 0x3374326869312da 0x1c6c0d682cf034e 0x12fa052c18b014a 0x120417a415782fa) (w 0x8de20b82d282fb 0x92638c8ce102c5 0x1c9212fc83d0571 0xbd434982ef8972)) (q (w 0xbee3498481034e 0x68c24082ef05e9 0x2fb439743058d26 0x300c4b98adb15a6) (w 0x6440d286b50c9a 0x19bc17782f507a6 0x120417d871b060a 0x11042d542ef8d26))) (q (q (w 0xbbe17782fb8082 0x34a182c83701a5 0x4bc05b43378882 0x22042bb872e825f) (w 0xcfe24082d30822 0x1cb21a2c4610b25 0xa745f440a5814a 0xf460c58968873f)) (q (w 0xf4a1ecc6ed01a5 0xcd40e243e98822 0xa3c58b817a8817 0x10bc535443984e2) (w 0x32dc4af86ec885f 0xec150823f01a6 0x10409c813f0042 0x7940f58309066a)))) (q (q (q (w 0x31440df89c28043 0x86020818b0042 0x2d146398b8b09fd 0x2c940bd85d302d6) (w 0xa84147824b049a 0x15140f68a351466 0xde40c5889f0082 0x841bc859308bb)) (q (w 0xcd44a8854503d6 0x34a010c18b113e 0x29f41e6846383ea 0x5ec2e9815d030a) (w 0xa3c1258b25110e 0xde42c98a350542 0x25442a281e503d6 0x11fe0c5889f066a))) (q (q (w 0x2c9421682a10aed 0x7ac2c9838114a6 0x62c44f854503da 0x1d8c0d386ae8907) (w 0x5ec11f80b88937 0x92c59285e9175e 0x11842e9861514a6 0x8423f848308be)) (q (w 0x227c19a89510a8a 0x2e40bd40218316 0x11fe5c5823a8173 0x2ebc0c7808b048d) (w 0x11fc0bd8adf0392 0x17a424d82a1047e 0x15140f28a53164a 0x62c44f83350082))))) (q (q (q (q (w 0x1e32123c0210b0e 0x1f1c3d48705084e 0x1b453e88a3079a 0x5ec2e9815d030a) (w 0xa3c1258b25110e 0x28cc22e82710542 0x161c1238379146a 0x15140f681e50042)) (q (w 0x62c44f833512a2 0xee447585d28043 0x15145298331077e 0xe020aec1eb10be) (w 0x116425282478cee 0xcf21bcc1ed0fc6 0x92c2ba83b98a1e 0x57424d83790ba6))) (q (q (w 0x7ac010848110be 0x62c44f89510a8a 0x10ac0d681fc8043 0x1d3c21387670f32) (w 0x84006876f0ef2 0x62c44f833512a2 0x8ae11587628043 0xc8a010c0210035)) (q (w 0x2872191c2210926 0xdd43fa813908ae 0x1ce21bac1070316 0xc8c1ba844b02c6) (w 0x5ec216849b0abe 0x8fc5d78acf176a 0x15140f68b250bd2 0xc24122824b0662)))) (q (q (q (w 0x25440f281eb0656 0x287c5198a228647 0xd140ba43758976 0x2c940ae83750ba6) (w 0x7b40f582a1049a 0xef20aec5450316 0x287408581e10dea 0xd160f681e503d6)) (q (w 0x17a40308ac7029d 0x306c1ce8b37068a 0x217c23084551706 0xdd60c581eb0ba6) (w 0x17a41ce834508f1 0x12ec1198453164a 0x148c272848306ea 0x15140ae8891146a))) (q (q (w 0x41c442415d8316 0x5c3a78c61059e 0x5760ae800d0026 0x62c0108323113e) (w 0x126c4a6822a8043 0x1c0400d42338316 0x1b6407c8755068b 0xb9c24387570e9a)) (q (w 0x78401f823305da 0x24640ae8041047a 0xfe0c5889f0042 0x5e40bd855f09a9) (w 0x1514150823f0392 0x1e94273891912a2 0x3e60c5889f0042 0x52c43d83c102dd))))))) (q (q (q (q (q (q (w 0x7b407c8b2501b2 0x8448c87a505c2 0x6a07cc18b113e 0x15142e9858712be) (w 0x8ee457823a8467 0x139c1198a1f0722 0x2c941158659035a 0x10419a81ed0762)) (q (w 0x1e944c7891902ba 0x2c6c010818b113e 0x227c3d280f9007e 0x95201fc0210316) (w 0xa8403f805b1296 0xf341eb405b8a8a 0x53402e8171143e 0x16c1d88b25035a))) (q (q (w 0x7840eb817b0406 0x79401f81050202 0xcd44a8854503da 0x227c01089190f4a) (w 0xf2c1c4403f8316 0x8941b886030e02 0x1b642fd8cb50eba 0x121c12a81790eae)) (q (w 0x67407e82f105ce 0x32bc03082a1047e 0x17a444387e91166 0x10419a8545047a) (w 0x62c44f802102ba 0x72411d403f807e 0x2c942f482ed047e 0xcc40c585450936)))) (q (q (q (w 0x24643d283350496 0xc8c02080210656 0x69c34a4021807e 0x5940bd403f8e6a) (w 0x2c9411f8baf176a 0x2b419a89510a8a 0x84122824b0662 0x8405683310bd2)) (q (w 0x8fc419862480b7 0x840568b250542 0x95202ec54512a2 0x8fc030876701fe) (w 0x6b426f81fd0542 0x1f6c3bc874f0eea 0x2b42b0800d0ede 0x10ba07cc5450036))) (q (q (w 0x3fe2a283930a42 0xccc0f0898f02f5 0x5765638171029a 0x93403280ef1215) (w 0x174c2c58cab02ba 0x221c0c5854503da 0x102077c0ad01fe 0x20cc2bd86fd148a)) (q (w 0x5c62c385210036 0x10d421d8a1d0081 0x14842dd85870b06 0x3bc25e8a1f0942) (w 0x6ac110864f0566 0x221c00d81ed035a 0x16c07c80ff0cb2 0x84056805d12a2))))) (q (q (q (q (w 0x160c523866c81df 0x161c0b884390eb6 0x128429080a90b76 0x19640f684bd143e) (w 0xacc2c882210ca2 0x3e407f80ef0e6a 0x6c056895100ba 0x5c6010854500b6)) (q (w 0xb540ae824d1065 0x5c42e985870eba 0x3bc2c887350442 0x3fc44385450036) (w 0x2b402d805d01f2 0x16e0c589510042 0x1de43ba88e30e71 0x1764a885610fb6))) (q (q (w 0x262c544828f0171 0x25440f685b50da2 0x1742c580ad066a 0x151400d85d30b0e) (w 0x2e652283a080bb 0xacc3a286e90e7d 0xfd405c80410dfa 0xa3c15d40b98822)) (q (w 0x96a077c1e51066 0x1040bd879712be 0x15cc1d0828f0a1e 0x3bc05c88290aee) (w 0x139402e80a907ea 0x25442e985870b16 0xcc42a2801b015a 0x2a41fa856680bb)))) (q (q (q (w 0x2e42e389ce8173 0x174056833512a2 0x1f6c2d180d28173 0x2e207cc7e3002e) (w 0x16c02e84b302fa 0x174c25982f480bb 0x15140f5848110be 0x2e602e833100b6)) (q (w 0x1bc435e842716bd 0x1ce433188b1151e 0x4c00b876f0ef2 0x3fe4a8800d06d6) (w 0x287a0aeca331449 0xcd40f684b301fe 0x13940ae80b90eb2 0xbb44e140ff8a8a))) (q (q (w 0x3b44ef85d7196a 0x1cec31889ea82e3 0x5c439a84e70e8a 0x34a0b8c9df066a) (w 0x11e44ef8171196e 0x31042d84171866a 0x1d644a8895f09ce 0x3fc2e9805d0b0e)) (q (w 0x5f623285450662 0x5f43aa82ed1061 0x174c2c3875912a2 0x5f62a2833101fe) (w 0x10423a838302e1 0x1d6402d895102fa 0x7ac2c984550172 0xcc407f85d300ba)))))) (q (q (q (q (q (w 0x339406941718a8a 0xe1a0bec33513be 0x5f406741fd83ae 0x11540b887b10e96) (w 0x3fc2e985870b26 0x1d642a2895103d6 0x2e605c805d0662 0x2e458e846302f5)) (q (w 0x1744a88759066a 0x1be42e9405d8036 0x7b40f585930702 0x1d2a05cc545146a) (w 0x2e7a067c6cf0bfe 0x3fe1598c470c6e 0x1cfc39e84d90d6d 0x3ac34541718d2a))) (q (q (w 0x5c415980ff0c6e 0x2e2067c041019e 0x238423c85d308a6 0x6dc09180cf1706) (w 0x2fcc170830d0262 0xcac14f889f0036 0x15140f281eb015a 0x309423c40b980ba)) (q (w 0xacc19a82da81d7 0x1fd407540ff8036 0x3fc07688850896 0x15dc058842d07b2) (w 0x7b40e382a1047e 0xcd402e89510a8a 0xf0c07540b18172 0xc2405840eb9482)))) (q (q (q (w 0x2c605c81e503d6 0x111406583c30275 0x41c50e8a5101d6 0x34c19e8ce481d7) (w 0x12043fa842301ff 0x15dc2ba850f01d6 0x25442a281ed0a46 0x2e40f28309066a)) (q (w 0x3ae083888503d6 0x213c0ee850f01fd 0x26fc24087e30e16 0x24f44c68a0e81ff) (w 0x11f422984450196 0x174c4df80ff143a 0x2e0c44280eb0496 0x7b405881b5020e))) (q (q (w 0xcd402e89510a8a 0x2e40f281eb0612 0x1aa41f787448163 0x1042eb811b0f56) (w 0x134435986b68197 0x32541ec40eb83e6 0x33c0eb83871622 0xa3c56f8b270aea)) (q (w 0xcd402e89510a8a 0x2c400d84e50172 0x1744a880b10196 0x2b5a058c01b0172) (w 0xc7c3aa875d0a5e 0x12c40698b3b062e 0x32e62382b3066a 0x71a067c33302f5))))) (q (q (q (q (w 0x155c0bc823f03fa 0x5ec147857501a6 0x2c427388f30666 0xcd402e89510a8a) (w 0x2e420540b18172 0x48e2808b8681ff 0x1bb465a850b0d39 0x2b7c2bb85750246)) (q (w 0x3fc2ab811b051e 0x150402e805b0a8a 0x1d1207fc0b90162 0x48e354875d0a16) (w 0x16c058854101fe 0x24ba058c0b900ba 0x46c0a08c47107e 0x3fe0698b3b0aae))) (q (q (w 0x155c08d809d0c0d 0x4c619a818501a6 0x5ec112828f0601 0x4c40a08333062e) (w 0x254407f831f0002 0x17405c8123066a 0x2c400d82b300b6 0x19ea000c0b90a82)) (q (w 0xa3c0eb8575070e 0x248c19986b902f6 0xacc00087630ce6 0x48c19a89510a8a) (w 0x17405c801b0a82 0x308c3b8400180b6 0x17402d80010e96 0x151434385768003)))) (q (q (q (w 0x15bc02e8c2300b6 0xcd402d873509ce 0x181c1a440ff8172 0x4c619a85d70aae) (w 0x5e209dccb502c5 0x254409d813101ce 0x2e419a805d00b6 0xa3c067413181fe)) (q (w 0x24242028a8e8277 0x5046238185107e 0x14b4065804082e3 0x13941c3806704aa) (w 0x32e11a853e80cf 0x5ec065831100cd 0x8fc21181710666 0x148c2bb85750262))) (q (q (w 0x25442a280ff0276 0x6c27280b900ba 0x48a000c0010162 0x17402d800111e6) (w 0xb143a240018172 0x1743d586a90eba 0x174a02dc01b0172 0x182c05485b501f2)) (q (w 0x25440f685610cae 0x16c00080b9066a 0x33c2a285750aee 0x4ec02d80b912a2) (w 0x16e02d80b912a2 0x3bc02d8c3b01a5 0x25442a284e50002 0x1ec2000c0b9066a)))))))) (q (q (q (q (q (q (q (w 0x1d0a02dc6af028e 0x182430d405d8676 0x69c62f86a70fee 0x1a02033c75b0316) (w 0x19c62f81ab1212 0x2fc2033c3470316 0x104428d40b18a86 0x1dd452e81950082)) (q (w 0x128434080b10f6a 0x19c3da87750162 0x155c0548c3f0236 0xbac39540cb8f8e) (w 0xb0c2d780ad0eb6 0x9c461f80670bca 0x16bc056875b0196 0xc52033c7c70236))) (q (q (w 0x1ea413b86a7065e 0x1a0425184a10a86 0xa3c53d858d00ce 0x1d6c24080cb052a) (w 0x1dd43da80ad0152 0x1f1c08d85570b5e 0x1cac2aa80d280cf 0x33e48b88868197)) (q (w 0x3182077c3271451 0x10207cc00d0026 0xb8423a833d090e 0x2dd428783bf1166) (w 0x28cc2b988291036 0x3e450f844b02ba 0x172c0f781e7088a 0x2fd406f84bb09ca)))) (q (q (q (w 0x62c2e78a290bd2 0x2d1c16b40ff819e 0x282091ca9f059a 0x10409187050536) (w 0x143c1df88b31446 0x28cc51a85731052 0x112c11c80a502ba 0x2400b800f143e)) (q (w 0x28a42f484bb01fe 0x172c2e780cf09ca 0x7bc0f5818b0036 0x5c46c40ff906e) (w 0xa8403080be8247 0x5415385248263 0x112c01c80ff0262 0x221c63c8bf5143e))) (q (q (w 0x4ee25d80170316 0xf0417c82ff0029 0x3343988147802e 0x191c03480d902d6) (w 0xcb405280211456 0x62c25e813b015a 0x644352413b801e 0xe431c415d8d8a)) (q (w 0x5c6154844b0702 0x1a7c34a86f10035 0x36c0a3417b8206 0x1ac0b886a102f6) (w 0x5ee00780170966 0x5ea0bec2a90df1 0x5f40ae8bfb0322 0x2b4010818b15ba))))) (q (q (q (q (w 0x5ee09d85e9014a 0x40c02084870689 0x36c0a386c301da 0x5ec30e8bfb02e2) (w 0x840ae817d00d6 0x17a456e80ad014a 0x62c00b800f0276 0x17ac019813e81b7)) (q (w 0xbe417f80108277 0x4fc1938c5a828f 0x4ec307814706aa 0x7ea0bdc45908be) (w 0x112c1c081710072 0x36c35e8bfb02f6 0x2b740be82a902ba 0x29405680210316))) (q (q (w 0x88c09f417b8bd2 0x71e0a3835c832b 0xfaa0ebc1910c51 0xcc0b88b6b004e) (w 0x71c03581d7001a 0x294010817b17f6 0x57405682a902fa 0x36c0c585e915ba)) (q (w 0x2154199863e80d7 0x2e741aa82cd0bd6 0x620aec9510552 0xa941aa41718336) (w 0x37c0b885eb0016 0x5540ae806902d6 0x12f406d88370316 0x2b4010806b065a)))) (q (q (q (w 0x51c1ac4069814a 0x1ac196818b00d2 0x1a605280ad0042 0x62c035832d19a1) (w 0x1002034c06902ab 0x9c5dc8613093a 0x1640368c610112 0x133448080bd02ce)) (q (w 0xe403580db0316 0x5760ce888717ea 0x57415380ff15f1 0x2fd401c8131033a) (w 0x112c0c5806b110e 0x36c07c8381110e 0x1a403584bb097a 0x112c25e824680d3))) (q (q (w 0x1ac44384bb0d7a 0xaac050413180d2 0x59c02c8b391652 0x2cf2050c0bf017a) (w 0xe409880a101fe 0x62c4438bf50896 0x1a435e838101b6 0x28603584bb097a)) (q (w 0x183a07fcab916b5 0x3fc0e383550bd6 0xcb40aa80a50042 0x62c03480a1015a) (w 0x31e2010c06b01b6 0x8601084f10256 0x16845728333174d 0x1a0c199867080d3)))))) (q (q (q (q (q (w 0x1a62d080691572 0xb345ce89fd1999 0x864052834300d2 0x62c196835b06b2) (w 0xccc1664069832e 0x21ac32f864f00d7 0x62c0cd8069182e 0x1a605285a10686)) (q (w 0x168403488a501a5 0x2941a180210036 0x2866218af680d3 0x13fa06dc55304b1) (w 0x153434140ff9746 0x3fe34280ff0263 0xa64341811b01a5 0xcb41ad8ba301fe))) (q (q (w 0x3fe2cf818b0442 0x13fc08d81a90cbd 0x2a44514829913b2 0x294196818b0042) (w 0x1c02010c04101fe 0x2dc20aac7ad184e 0x2e741ac82e11386 0x17940aa8553059a)) (q (w 0x29407a832d0316 0x2e745b841558082 0x5760c5833b147e 0xcb4010815501a6) (w 0x8602080ff0b3e 0x270c23681170e01 0x31440528041037e 0x86010804101fe)))) (q (q (q (w 0x201c4b68a090db5 0x62c5fa82210b22 0x8bc31340ff8042 0x25b45048a29059a) (w 0x26d42d0832d173a 0x2e6a08bc9a5033e 0x26d422284bd10c2 0x8405281170976)) (q (w 0x6a432d41558316 0x271407941678cfe 0x5540a688170086 0x26d44d2811702ce) (w 0x29419680210316 0x6ac07f402180d2 0x2b62010c0210442 0x84021c2210356))) (q (q (w 0x3024117869080d3 0x62c19380ef173a 0x22c0b2869081df 0xf7c0c3833b180e) (w 0x16840c5810b0d2a 0x87c56540f38346 0x3bc4fd82a3016a 0x61402286950676)) (q (w 0x2824079862900fe 0x300c05285a10316 0x30ac1d140ef8346 0x68c35080ef0082) (w 0x1a40108bfb014a 0x19c44e3867c80d3 0x1a433382530082 0x8432280210966))))) (q (q (q (q (w 0x30040d28ba88043 0x55c59d871080d3 0x40448280130fc6 0x62c0a088b7026a) (w 0x1c1c1e940ef8902 0x61408089050126 0x5a424080ef0756 0x7a4477821b054a)) (q (w 0xc64195832700d2 0x12cc0c5835906ba 0x2c9456e80a50042 0x21ac46885da81df) (w 0xbe436b80690172 0x2c9405280ef05fe 0x34a010c0210316 0x168406d40ef91ca))) (q (q (w 0x3ce2d0822e81b7 0x10207fc41105a5 0x1c7c2cf8ce114ba 0x110441e80d30e52) (w 0x10445a84fe822f 0xaf20aac6fb107a 0x14ec20e84b50952 0x2f4c29982d305ea)) (q (w 0x1cb4052871d0e4e 0x265c11b872082af 0x1394488815709ee 0xf541be86fb014a) (w 0xa9c19f41578b52 0x150c368832f14be 0x29420a872f0726 0xbbc25e83770e3e)))) (q (q (q (w 0x2f4a0b3c411022e 0x139416e859d132e 0x1c8451f811706fa 0x20f40ab864d02ce) (w 0x28fc392825f0902 0x1204169811702aa 0x23c6104155814a 0x105420f87210c9a)) (q (w 0xb4c2088bc10e5e 0x29424080d317a6 0x45c1be883d0e52 0xae417d844102aa) (w 0x17d208bc83d0882 0x1acc3764155984e 0x59e052879c82af 0x59a0b4c5510e5d))) (q (q (w 0x6b436d417b90de 0x2a64355417d8032 0xd409a419f8e8e 0x37c197816a806b) (w 0x11e02382350022 0x16b44e782c712a9 0x34a0dfc295051e 0x4c434241c78a9a)) (q (w 0x6e4257864e8263 0x2dc411b41b98316 0x75e19d864f01ba 0x34c0eec33b0e81) (w 0x7ae2a687bc83cf 0x1ca20fdc11b0f71 0x77403541fd8b42 0x1e6a035c7b903fa))))))) (q (q (q (q (q (q (w 0x34c2cf859d1286 0x15cc534829b0862 0x13c41bf837b00d6 0x1d0400d81dd09e6) (w 0x6bc5a686a480d7 0x3b407e86c5030e 0xe0c261867f05be 0x141437181f304c6)) (q (w 0x15543da89430a0e 0xacc14d84310f72 0xdec277874103f6 0x7bc0f48af906fe) (w 0x15cc2ee81dd03da 0x29a413884f309e2 0x1ae00d872900d6 0x7761768487055d))) (q (q (w 0x1ee43de854d03cd 0x1ae00d81fd00d6 0x13c43dc812b03d5 0x7b459880d300d6) (w 0x1ca44a881e903de 0x221c0418c6080d7 0x7a62438b7e83cf 0x1fea0f5c4630599)) (q (w 0x1f741a541ed8376 0xbc0038c9883df 0x110c1be8113004e 0x6f40b641fb81a2) (w 0x80e0b8860e83fb 0x87e35b81970ce1 0x31d435a85f10d8d 0x8c2111c3f501ba)))) (q (q (q (w 0x229452a886510ce 0x14fa115c06b09ca 0x2dec260822b074a 0xb410b810f1282) (w 0x2d2446785050e1a 0x344111801b09ca 0x88e0fd847308de 0x8ae39280730e31)) (q (w 0xe9404a84c10a7d 0x24aa118c4e51282 0x8c410380950982 0x1cc02642318e1a) (w 0xf942d08c2301a6 0x2504103422b8456 0x17a414b853e840f 0x14c0f682070456))) (q (q (w 0x20c20783c700aa 0x260c208823111aa 0x374386802d021e 0x344111843507ea) (w 0x114c22b837d09ca 0x7ec23784731446 0x254260826e8107 0x11cc1fa80dd03d6)) (q (w 0x7ec04188cf17a6 0x137c48d41ed89ca 0x1b5431f861b10aa 0x10d40f682b71382) (w 0x11cc511837d01a2 0x20c4678bd308de 0x20e00d84e503f6 0xe6404c802f1561))))) (q (q (q (q (w 0xbe04180d10222 0xeec36680b310f9 0x288a059ca731282 0x7b6017846f08e6) (w 0x33840a889cf0165 0x145c05941fb97a6 0xdbc0a88a7309f6 0x24c237810d01a2)) (q (w 0x24ac0f540b38106 0x14c02a81fb0166 0x6c15b84e50126 0x3740f6837d08aa) (w 0x434068836f07ea 0xbe017846f0106 0x20c0178107088d 0x9c547402f81a2))) (q (q (w 0x6bc3044055881e 0x34423984468167 0x9c04981d882a3 0x259c0688055081e) (w 0x156041802f02a2 0x186c2ae85f10da9 0x259c16680d100aa 0x374041802f02a2)) (q (w 0x24c207405587ea 0x24e041802f02a2 0x20c049895900a9 0x11a017c151005e) (w 0x277c49580511886 0x25401781bd000e 0x1264402404780d6 0x11c02ac06b08e2)))) (q (q (q (w 0x36c3e44047812a 0x20b2041c6c70e56 0xb7c28782b314ca 0x20c19b81f909fa) (w 0x12c104408397a6 0xa740b58175053e 0xd6c08f8147049a 0x24e03581bd1302)) (q (w 0x24a041c0830035 0x24e003810f065a 0x37423a83830105 0x7d407689df07ea) (w 0x3740878047059a 0x44c01789df07ea 0x6543084047800e 0xca42e881470022))) (q (q (w 0x3840b581fd064a 0x12402381d30702 0x4c0498053079e 0x1c089810f037a) (w 0x1374413404780d6 0x1ac02f8013037a 0x12402580548093 0x48409481270fea)) (q (w 0x44c009804708e2 0x11e0358007021e 0x26040b0832d029d 0x1f7c2f74049837a) (w 0x20dc00d835d003a 0x5ac19283290022 0x4c3fa805f037a 0x484094804900d6)))))) (q (q (q (q (q (w 0x1c0878113123a 0x26e409f401d808e 0x4940de89b88093 0x28ea02fc007021e) (w 0x24e4c0808380d6 0x1c087812500be 0x4fc474814680bf 0x1c08781bd00be)) (q (w 0x25ba02fc06b003a 0x29946704095837a 0x28fc16688e501a6 0x254008821d0522) (w 0x7402381bd06aa 0x43c02f80df023e 0x17e196806b000e 0x20c0ad81470091))) (q (q (w 0x12603581bd0652 0xb341358ab91271 0x20dc182806b11ca 0x11c02f804b00a2) (w 0x3382023c007021e 0x11c003810f0606 0x7402f80491302 0x212200ec007021e)) (q (w 0x1260de804785fe 0x124049889d028d 0x1c08781bd003a 0x225443b401d80d6) (w 0x32040f0404980d6 0x270c39f405f8212 0x24e1be84448107 0x1fd204ac06b0701)))) (q (q (q (w 0x1ac23b40d180d6 0x56035801481b7 0x2a008c06b0021 0x1ac52e400b80d6) (w 0x47e03587e2821f 0x255a090c06b0941 0x1ac50f412780d6 0x4fe03589488253)) (q (w 0x24e20a8c06b10ed 0x1ac5cd415b80d6 0x656035844a82c3 0x10a20e9c06b19cd) (w 0x1ac5c741e180d6 0x7b6035880283d7 0x1c2a0fcc06b0bd5 0x1ac4aa41fb80d6))) (q (q (w 0x81e03589a683fb 0xa32104c06b0b71 0x1ac091421d80d6 0x4ee035813a8247) (w 0x6fa0a3c06b028d 0x2c640a8406b80d6 0x4420dfc96906ba 0x3c13a88830d62)) (q (w 0x21cc1368239118e 0x2ae40504223813a 0x2b82050c1bd112a 0xda41b281f70236) (w 0x1cc3b6422b8e6e 0x2b423387828463 0x1882119c36706c6 0x8ca11ac6bb01fa))))) (q (q (q (q (w 0xbc60e423392a2 0xd94118402f93be 0x8de35d823186ce 0x42e104810b0d99) (w 0x1cdc1198769046e 0x1d92119c2990c46 0x2544115823301ce 0x712073c7370676)) (q (w 0x1d9407383350aae 0x2a1c087802e838b 0x166c2d387830ed2 0x2a643b6423386c2) (w 0x61c33a81af0d32 0x1cdc1b380ed01ea 0x18840e2822b013a 0x8cc11a81c50466))) (q (q (w 0x8c439b4233838a 0x190c25386748463 0x824138829b020e 0x8c435d81270216) (w 0x1d3411582330ed2 0x122073c1c501ce 0x12614c844d1572 0x14d2073c0e70eed)) (q (w 0xd8c27c83fb1276 0x16942aa836906ca 0x42e3bb80e70ee6 0x1ddc2aa80dd0be1) (w 0x39e08580e70ee6 0x1dda085c33b0e6d 0x39c3bd80d30a9a 0x9b2073c9510216)))) (q (q (q (w 0x39c38e410b852a 0xbc08f885a81cf 0x42e0ff810a824f 0xfc20e2c49305e9) (w 0x5c07c422b811a 0xe5c329804081f3 0x125c1b642318706 0x17ca119c4f7005e)) (q (w 0x6e44b442358dae 0xe0c02e88971662 0x10407a84c317be 0x19c414c80dd0bc2) (w 0x1e9c3a587190172 0xcec0568837046a 0x81456581d68173 0x8d43d382990172))) (q (q (w 0x28fc19d80ad106e 0x6e61488b308173 0x2d641ac835d064e 0x62c59084c683af) (w 0x8144ca89a503ae 0xcec51f8747106e 0x26c2102c0b901ba 0x6e211ac6710912)) (q (w 0x1720dcca3f0516 0x20dc47a82c1046a 0xcec38c8a3f0082 0x62c20c8502846b) (w 0x2d64435864f0dae 0x8d4598832b17fe 0x28fc41b804101ba 0x139419d80b90e8e))))))))) (q (q (q (q (q (q (q (q (w 0xc3211ac2050372 0x8de0f28b590dae 0x3d42f38acd00b9 0x2cc416086710916) (w 0x20dc0dc8235046e 0x81438c8a3f0082 0x1c1c281405d8676 0xfd44b4899f0316)) (q (w 0xcec02080b901ba 0x81441b805d064e 0xc9c0ae85028373 0xa5c327841900ba) (w 0x37451f80410372 0x2e419d82050e8e 0x1b5c0db81d680bb 0x2cb441b805d147e))) (q (q (w 0x17ba05cc0d300bb 0x17416d40dd80ba 0x6e624083b882bb 0x75e3af819d0d95) (w 0x816017849f14a9 0x2e211ac2970ebd 0x64436542378aba 0x17427f423b8d56)) (q (w 0x91e2d780b8847b 0x6060da808d0301 0xed417183210835 0x13b40f7828505ea) (w 0x198416687bb0dde 0x1aac404805d01ce 0x60443f818b035e 0x1cbc08083ab0ebe)))) (q (q (q (w 0x169c16680ef0f42 0x3be02e872f0f42 0x7be38388090769 0x264c0c1818b035e) (w 0x3be08080ef1112 0x60c46e818b03dd 0x3bc08088891326 0x15e02e805703df)) (q (w 0x1c42fb82270e8d 0x1f9c66988a300de 0x30400d8c1d0f92 0xb3408087bb0dde) (w 0x1be073805d0e5e 0x127c45e81ad09d9 0x60433087dd00de 0x7bc166895100ae))) (q (q (w 0xeac3af872f01de 0x202202bc05d0202 0x1d1a037c0570296 0x1c646885a702c6) (w 0x6943af83df0cc1 0x1352060c6ab19b2 0x25cc04e82cd0fce 0x2cec00d40ef80ba)) (q (w 0x1d1c0a080ef0b02 0x254402b8a9b0296 0x253a077c72f0f42 0x1c41da841101d2) (w 0x1cbc35587470f5a 0x4040a580c101de 0x17b202bc05700de 0x1cbc4a8806f80ba))))) (q (q (q (q (w 0x309c235405780ae 0xe5c3d085b70f42 0x3c3708aef0706 0x23442d785dd00ae) (w 0x1c60d88bbe80af 0x34a060c18b100d 0x1cbc4a8805d00ae 0x34e4a880b880af)) (q (w 0x572074c5af02c5 0x16843a380ef8566 0x7be02e825c8303 0xd2a113c05d0585) (w 0x174406425580ba 0x96e02e82d884b3 0x131212ec05d05bd 0x39c30b425f80ba))) (q (q (w 0x9be073887484c7 0xdca13bc0e70c31 0x39c2fb428581ce 0xa8602e847a851b) (w 0x235a151c05d11f1 0x39c1ee42ab80ba 0xabe02e82ae856f 0x29a15ec0e70841)) (q (w 0x1742b440a780ba 0xa602e80288587 0xce20b2c05d02c9 0x39c00242c581ce) (w 0x39e02e822e800b 0x32a0eec05d03b9 0x17407940cb80ba 0x71e02e81c681e7)))) (q (q (q (w 0xae2117c05d0bb5 0x5dc0a2405d80ba 0x76007801c828b 0xcca15cc5a704b9) (w 0x231c24a42c78b42 0x7762cc81dc859b 0x2e216ac11b0171 0x8f402042d783ea)) (q (w 0xb6e46880b885b3 0x2e216ec81b0171 0x3f41a842df914a 0x1c2408f840885c7) (w 0xbbe11780a485cf 0xb4c20883b90af1 0x167405c42f185e6 0xc0621a807285f7))) (q (q (w 0x572182c18b030d 0xc2617685b10afa 0x2e2188c271044d 0x2e2c05c43158ab6) (w 0xc86076825c863f 0xc8e2d088c50171 0xcce17580f10301 0xcd60398531062d)) (q (w 0x814020843b047a 0x8f615987cf09ca 0x1bca191c3230f91 0x168419182050dc2) (w 0x104199868509ca 0xc8e3a382b30c6e 0xcce32e81a90d01 0x195219bc96902a1)))))) (q (q (q (q (q (w 0x315219cc08b013a 0x19543fb8871161e 0x25a4600433b8672 0x19840ff8299113a) (w 0xcec2ad85510666 0x4540c58c570c8a 0xc1c0c243338352 0x25a465c874f031e)) (q (w 0x63e045826b07ea 0xc1e1fa81ab1969 0x84c0ff8a4f0f91 0x54444e88468677) (w 0x62c0c783070676 0x15442ad83330356 0x8d614d8234831f 0x154411a818f0d51))) (q (q (w 0xccc0d581a30aae 0xf7c0168c54831f 0x301c3fb8243060f 0x68c08a818b0d2e) (w 0x21c4183433b8356 0x57c60843078fee 0xb43ef80b502fe 0xa5c04582010046)) (q (w 0x74c1864023860e 0x12ac1ae89690426 0x8e04582970046 0x1fdc438829318c9) (w 0x63c19d80230ea2 0x6ac08a818b0666 0x8d42a68cb28047 0x2d6045826d052e)))) (q (q (q (w 0xce432a8af3107d 0x8c05a81a90316 0x197a0afc1150356 0x8c05a815f0aae) (w 0x8e0d581a9022a 0xa5c136808f1155 0x30440ff882a816b 0xcda0afc879114e)) (q (w 0x45410081ff0956 0x31d414b815f011e 0x2fd43238bfb016a 0x65c08a818b0046) (w 0x23441968c108047 0x8c08d81a30d52 0x8c08d81151966 0x6a4011811b0cbe))) (q (q (w 0x1a0c425863e8047 0x46c0c588710046 0x2d44848682816b 0x2d6011818b0236) (w 0x61c62a802d0135 0x2d404dc09d0fee 0x2e9205ac18b10e2 0x42c14c889d12d2)) (q (w 0x15440fb86810d0a 0x45633c855f0ab6 0x157c4ce8b23030d 0x1b820afc70f03ee) (w 0x45608a815f0092 0x57e36f85510c4d 0x12404880971096 0x1e2c15282c0812f))))) (q (q (q (q (w 0x157c472889d1572 0x210404bc09703ee 0x8c0c580b5022a 0x2ae4023822c816b) (w 0x456323818b113a 0x5fe330819b0d95 0x2ae44348c431801 0x7dc323818b0336)) (q (w 0x2d408a817f0aa6 0x5fc2a981f70142 0x28605a8647022a 0x46c2ab83390fc9) (w 0x21cc34e40b58cbe 0x694354811b0aae 0xa7c1ad8245016a 0x191402382f900d2))) (q (q (w 0x2d60c580a115ba 0x241402081e90615 0x1abc0768101020e 0x1a9c4848bc711e2) (w 0x191456e818b0d3a 0x4540d2865e822b 0x157403482cb0592 0x7dc08d829f0abe)) (q (w 0x2d42f9835d06b2 0x19142ee818b008e 0x197a034c0a115ba 0x2d603486610a9a) (w 0x69408ac91f0d55 0x1a60508069016a 0x21c448487f718a9 0x263c5de80188143)))) (q (q (q (w 0x2c94443818b0166 0x6408085b2816b 0x221c0c588711212 0x7dc2af8655164a) (w 0x1a40118221016a 0x2d62d986da8033 0x2cc0bfc98f0c01 0x2c94443818b115e)) (q (w 0x25dc48480b4831f 0x2d6443818b031e 0x1b6c43880b3115d 0x6b405a81050202) (w 0x8844438b250032 0x66011818b00d2 0x2d639a819d0d6d 0x3b407e81890d79))) (q (q (w 0x8940f9825d0c3e 0x4160ea82b30b42 0x764082836b0a19 0x215436a801b03aa) (w 0x41413288b0820b 0xc84442410583aa 0x414020850d03e6 0x7642d082b3151e)) (q (w 0x1c7c0ea885506d6 0x30d2082c01b03aa 0x254438f418981fa 0x31a40ea885502c6) (w 0xebc0d04105820a 0x9541138881057e 0x1e242a887ac831f 0x1d440bc8226832f))))))) (q (q (q (q (q (q (w 0x68615989748337 0x6a63248963062d 0x1c8415987950ea2 0xb840f9825a8357) (w 0xc64112835704d2 0x74e1598b3b062e 0xb420eac22f0e41 0xadc2b241e9854e)) (q (w 0x80614382810a2a 0xf8c1a68241031d 0xe2c001820104aa 0x9bc14286050c56) (w 0xffc1fe80a3076a 0xe20a8491091a 0x28e50882b70699 0x28c0ed851507c5))) (q (q (w 0xa14302862b0716 0x124424684b7058a 0x28e001807b082a 0x1cd2061c0d70185) (w 0x24fa06bc7550292 0x1ada0edc1090066 0x8c05c420197aa 0x88605289510047)) (q (w 0xc4a079c0f30149 0x191c2098bfb0316 0x191c60b822117f6 0xc3c606422597f6) (w 0xa5c07381f6845b 0xc941af868506aa 0x1a242cd89a1174a 0x894116818b014a)))) (q (q (q (w 0x39e1108bfb0c8e 0x1a242cd82830171 0x333411080a5044a 0xa0c5618678846b) (w 0x2e9426582130ffa 0x8d4192834f0ce2 0x894116822101ce 0x1912073c64717f6)) (q (w 0x1a405c422584a6 0x62c1c680a50b42 0x6c0738221044a 0x88605380a481cf) (w 0x2ae460b8b6303e1 0x42400e81de83e3 0x62c55a80e683bf 0xcb45f480e6844b))) (q (q (w 0x8d608489aa845b 0x2bc06884bd158d 0x37c08188cd0272 0x90624e8128815f) (w 0x7402c813902ea 0x37c11a80af03c6 0x2f8401440af85f2 0x7c40578981174e)) (q (w 0xa74112818b01ce 0xa6116829703ee 0x1b940a48c1f174d 0xc64192882b15ca) (w 0xa5c14e81f70052 0x2bda014c225045a 0x2ec2057cba90322 0x39c42180af0316))))) (q (q (q (q (w 0x89405741918052 0x2be0c8832b0052 0x39c05782f917d9 0x2be1e880ae8323) (w 0x64411d80f30035 0xa4057829703ee 0x2be073890d0053 0x15609f8055005d)) (q (w 0x4c00b81710d79 0xd400540f3801a 0x80a01ac10903f2 0x2b740738103003a) (w 0x27f441541718052 0x64656e832905fe 0xbfc09a821b06a9 0x48c5b080da83c7))) (q (q (w 0x3540f1801500ca 0x11452d81710406 0x39c0c5816f02ea 0x196057802915ba) (w 0x19410382ff1371 0x62c073802915ba 0x6600c80b881b7 0x4e424f85090b36)) (q (w 0x36c101814702df 0xca401a8171014a 0x2bc0148add00ca 0x4d206dc18b01ce) (w 0xd40b880db0322 0x39c0c580650652 0x196057802915ba 0x36e24e83b708f9)))) (q (q (q (w 0x36c01d82ff02dd 0xa407380a50316 0x90409b403b82e2 0x39c0c581710076) (w 0x19401480f315ba 0x93452d816a8077 0x62c05780350652 0x39c01d802915ba)) (q (w 0xec01a832906b6 0x39c0c58add015e 0x4410140358052 0x77c510403b8016) (w 0x19624f8a650606 0x4f423e80250785 0x9400e805e804b 0xc0c53280650076))) (q (q (w 0x2bc079818b093e 0x2b74073803501b2 0x29c284401d8052 0xa4034801d014a) (w 0x228c4fc8b3a803b 0x7644a0861b10aa 0xbfc57a402583ee 0xa606380150582)) (q (w 0x12c03689090049 0x964a981411072 0x7e400589a511dd 0x41c0148025013e) (w 0x964a988390096 0xd6c5c182ad0ba5 0x794195889f121e 0x582012c107004a)))))) (q (q (q (q (q (w 0x9449e8021097a 0x2adc0838953014a 0x6c0c580e7003a 0x27404b80b88043) (w 0x84435802902a6 0x41c052801b0b42 0x2adc4a988390096 0x860c580e7003a)) (q (w 0x2340fb8b8b01a5 0x41c05280211326 0x39c00e818b1072 0x740b28ca8803b) (w 0x263c05281f712a2 0x61c0c58099010a 0x315a010c10d0316 0x8400e8305010a))) (q (q (w 0xe541e24021821a 0x18c03080950016 0xac05b400b801a 0x74443818b0066) (w 0x8400e8bf50042 0x8400e8bf4804b 0x4dc070800a8053 0x221c01981db027a)) (q (w 0x62c01280290212 0x742f48021003a 0x884459400b8042 0x7dc2af8025893e) (w 0x2dc0448bb9010e 0x344031818b0066 0x7444385e9001a 0x745fa80210016)))) (q (q (q (w 0x74443400b8042 0x2fd201ac0210053 0x8400e80350066 0x26ec0498094806b) (w 0x4dc07080090dba 0x2fd401a818b0212 0x3400e80210bd2 0x75c2a880248013)) (q (w 0x221c0f08bb9032a 0x2c0048499001a 0x26010801d17ea 0x157c005c0d30149) (w 0x264c0fb808d176a 0x740218107164a 0x10c083818b030e 0x1204017400d803a))) (q (q (w 0x9618f81f68043 0x18fc0fb82c70035 0x61c403885704ce 0x2400e818b0306) (w 0x10ca01ac00d014a 0xd400e8107059e 0x7da01ac00d12da 0x3040be4043846e)) (q (w 0x62c616801d0012 0xd400e8c57020e 0x2ebc0fb400d801a 0x1b7c082855f02be) (w 0xcc41978010806b 0x1962a882a080bf 0x345dc85571949 0x2944a880b9003a))))) (q (q (q (q (w 0x2162a780b880d3 0x75a043c5a50149 0xbc62f8087010a 0x109421580d1003a) (w 0x745fa888701f2 0x14a2042c069001a 0xa6c047857916ba 0x153c2ae81d703ee)) (q (w 0x165c04280290172 0x740068c5f1166 0x8340918c60810f 0x17a404383770072) (w 0xa4004801d0316 0x745fa800d010a 0x165c18a4029801a 0x2ee400e88b318be))) (q (q (w 0xa600e800d0052 0x3e42f484c90251 0x156c1774087803a 0x6c04380899772) (w 0x317a043c01d18be 0x2aca044c01d0112 0x138c23c809501aa 0x268a046c10301b2)) (q (w 0x11e423e87530706 0x17c0a740938b3a 0x155426f8093023a 0x31841068ca5006e) (w 0x2404484c9011a 0x317c07c88870bd2 0x62c0438bf5093e 0x340428029003a)))) (q (q (q (w 0x49c03440298036 0x138c00b809507c2 0x127430940698052 0x32942ab8220810f) (w 0x127c54d88b31772 0x1a4031808d02da 0x740c58087012a 0x138c0818017001a)) (q (w 0x7444380d90052 0x3400e85e9001a 0x198c5238128802f 0x342f4802908ca) (w 0xa6c0fb4063803a 0x2dc01b805e80d3 0x5b40a7889b010f 0x318402c80850316))) (q (q (w 0x221c2f48009002e 0x226031801d001a 0x1b40fb88591949 0x2fc05b8271043a) (w 0x2d4042818b023a 0x164014802f1772 0x221c004801718c2 0x742f4808901be)) (q (w 0x86409e4029801a 0xa402f8037017e 0x318402c80850316 0x17a44438009002e) (w 0x2742014c00d003a 0xe40088095049e 0x226c05b80bb006e 0x37c07080291152)))))))) (q (q (q (q (q (w 0x318402c80630112 0x119433185e9110e 0x34004801d0316 0x4ba008c017010a) (w 0x62c45481751136 0x902014c8870bd2 0xa400e85e901f2 0x5c6308059010a)) (q (w 0x4444385e90012 0x17a2014c01d001a 0x329201bc0f90252 0xdc1f9853d12ba) (w 0x221c2f48059016a 0x13c0408bb903ee 0x254657808503ce 0x318407c8499093a))) (q (q (w 0x444438009002e 0xa4043801d001a 0x17a44438c6100b2 0x2400e818b002e) (w 0x345fa8085001a 0x34c36a4009803a 0x254411b861a801b 0x1b5462a894103ee)) (q (w 0x32008ca0903b2 0x201c4b68011006a 0x32fa006c1b11412 0x18fa008c1830202) (w 0x2c6c008814d0296 0x32cc65581a70d52 0x460c5875d194a 0x5e0138cbd0225)))) (q (q (q (w 0x6543c7825f0f9d 0x2ad45d3401d83c2 0x440c583250652 0xa5c15482da804f) (w 0x1845d382f906aa 0x210c00482e50316 0x151a014c011004e 0x8c42064017802e)) (q (w 0xcc05586c905ce 0x1de400b813507be 0x44a00bcb450e5a 0x303409d8139176e) (w 0x5c12f878e8067 0x5d40198481023e 0xaa406f87cf18ba 0x1de46068355174e))) (q (q (w 0x210c00482e50316 0x5e0148011004e 0xce08f81330c71 0x2ec0ac804b0c7d) (w 0x5d4259803307d2 0xa40c5877918ba 0x10418187d3090e 0xbe45d3829d0012)) (q (w 0x440138843002e 0x4b400e80be8067 0x2e9c14e803301c2 0x62c3bc801705f2) (w 0x9c421800905ca 0x2e9a00bc0290022 0x7642182f9073e 0x7409c84810689))))) (q (q (q (q (w 0x33436487ab01fa 0x5c06c8c5d0296 0x1040c580270052 0x5e008872d0012) (w 0xb9400b80230d05 0x2417280190012 0x1e3c12182da802f 0x2417287cf04be)) (q (w 0x440e081a50cbe 0x11413c80170d52 0x62c03f8185030e 0x69432f80110382) (w 0x5c35481a30d06 0xf7c4c980248033 0x2c6c00c863f0202 0x68c341800905ca))) (q (q (w 0x70400881a50cbe 0x8aa008c0170d52 0x10ac11f83df024a 0x23445c582a917da) (w 0x4040a9401783ee 0x2efc14b899304ea 0x5e05c81b7002e 0x5c58d884b197d)) (q (w 0x2e9a00bc72d12a2 0x11c3968ab70002 0xb4c20f87cf036e 0x5e00b865f0022) (w 0x16fc4b282cb174d 0x35431f401986b2 0x92c00c401d8096 0x6dc1818a6306b2)))) (q (q (q (w 0x254c015801c8033 0x121c3cf8839143a 0x12040db80190fa6 0x25443964017802e) (w 0x16ba00ec0b90033 0x299431d802f015a 0x8e00c80b9093e 0x9601182a10fa5)) (q (w 0x1d14013c14303a5 0x7dc14c80490d52 0x1cb40fa85af0053 0x9400c80170d92) (w 0x2e2c01486e08057 0x1cb4012802b005e 0x9600c80170d92 0xa6402480270d51))) (q (q (w 0x6400b86c90e5a 0x7b40b2878e804f 0x139400c802703ee 0x1e3a014c0250932) (w 0x443e782051102 0xa43a2402b89ca 0x9601284810056 0x1f1c00c80270085)) (q (w 0xa8200cc745004a 0x943e38019118a 0x6600d80230fa6 0x12e417089ad0d51) (w 0x1d141598c130c6e 0x1e7c3d5801b0876 0x5c364872d0032 0x2f))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16174653495),(1,10962522421826679997360606968808541920881956560910),(2,2028461336663004930983957629059078),(4,1761313),(5,901153),(6,118208171581585),(8,868385),(10,98967590600851),(11,12953264234),(13,114),(14,901226),(16,127008023109721),(23,127008090284239),(24,1035941725494132895),(29,54408008319311277563445281),(30,1941675),(31,105563585724449),(32,1753174),(36,1085473624813707417),(38,16107036762),(42,1040449725315358862),(43,131952066846832),(45,1116978477548396571),(46,2031726),(50,66528171925583),(51,136904633606246),(52,132503030603822),(53,9187564043225642967215),(55,16107815030),(56,788217356501598353),(57,409872651033993247),(58,62264992867892623007203359),(59,7600927850411183169551),(65,517963438929403926),(70,36558151416934245607417879290962927761),(74,116561924391106),(77,932341340871843978),(80,7637740264422146023577),(81,735682426303317299514725679598419874450886855307202650137),(82,442401),(83,8121073719),(84,136905372663886),(86,16712081601),(88,132505044361392),(89,788217356501590155),(90,105563719942177),(92,966766),(97,24784934882165987991535635),(98,136347495817319),(100,136903694753973),(101,126451756916790),(103,99516406693921),(104,977399330331181209),(105,901175),(107,105557411487771),(110,15435980910),(113,136905305563302),(114,8560329705974331482318),(116,131956831338555),(117,6161924152587872305207),(119,4353949547791953354774),(127,14026473504),(133,1085494515534733454),(135,1121515618656944322),(138,131951865225244),(139,14563565622),(141,11677851755),(144,1121515617918664857),(148,121509458231453),(149,16175136961),(152,131951596789784),(159,1040449725315334286),(162,10469236763),(167,66497856775239131735425170),(168,810744701695393960),(170,8855401009271444209751),(171,7600576533352136761382),(173,869293696008708238),(174,531455546046693398),(177,7919747131),(179,131955220480054),(180,131948845064246),(185,1966170),(188,1117005970171084857),(189,1117024663346200630),(191,3894655971277770160843957770207296),(192,8854955130914142085142),(196,4464630029828477083679),(198,1080977166374060086),(199,19940712109057189505523366729491955744),(201,75264524642109967228846253),(202,1085484072456175761),(203,131955220668506),(204,36574175502943134731853856),(205,9150512907641527074848),(207,1080949679992823890),(208,36574359992890324420911129),(212,435807788797466829043660111898),(213,5030547671036733225421484849586202),(220,1049458018310078520),(223,869291496851210400),(226,66526627758105),(227,7919771755),(228,72844938756699913473695889),(229,4685796232327512740683547532599351),(230,14905428604010761609222),(231,481917598943272974),(232,163355144567727868511113725296057621217314),(233,477898054357111743575000277018),(234,113257416081486),(238,4464621020428722692128),(240,954878033860771985),(244,1085494517749325969),(245,98967590600871),(246,8523413693781327339694),(247,495422350444249102),(250,15435948079),(251,1425454),(253,8892375600152152965314),(254,9187564043223227007144),(256,86871888052257),(258,8855477611153751400601),(260,8523364149784896331926),(266,15436406921),(271,86871619616801),(273,62568737253094085553807512),(275,35737886392352),(276,4353683833214512390166),(279,7718420535),(281,75264155635160452699799694),(284,11544125578),(286,326709457901316846739336619137668313505818),(291,16108011638),(292,16643899446),(296,1121528813870317781),(298,35738154827808),(300,36574175502943134731862048),(302,531454995955236886),(303,7919771727),(304,544985588529627165),(305,1824012830304206920),(307,7084337941660231131169),(313,1121528813870227632),(314,96768768565387),(315,1837523629186318408),(317,9187523502581048737944),(326,1751918947952836614),(336,8121114734),(337,69823804902845401987997718),(341,544983387358937113),(343,4353940556536221204512),(344,1121528809910419486),(348,391843407506751510),(349,9187564043226314031272),(350,297135835857889432578000748568),(353,1116998267818082336),(354,1747451637243011144),(358,96768768704647),(361,5906235424),(362,11677909099),(363,15436005423),(364,14362239086),(366,16644882542),(367,131951999500318),(369,35667554821614120716255263),(370,14362271850),(376,596740296136259875161009029145),(378,6174736416),(379,136349642924089),(381,7718420583),(384,950309554120777759),(388,299617157061888157440742449174),(392,97311141593120),(401,72539792432453599831187487),(410,274855030844705861381560459290),(411,7121235942205115662496),(414,545000433077911608),(416,13893132430),(425,213862125977699),(450,136904701575337),(455,1121523315976560841),(460,117657945956491),(461,1040455772629491847),(465,4243161012903638130713),(466,8892371099301170503857),(472,1116998270368292880),(474,6174670880),(484,2028466290842674116885172300431366),(497,508967238012370992),(498,50582903848991),(502,48383880593439),(503,517963990765625373),(507,4095591565562319470618),(508,292187400320543330503789592598),(513,136905372786883),(543,8892199941622327533721),(546,14228807826),(548,481935193209790493),(552,1121528813870399654),(557,75264524642103368145567896),(564,531473140380483606),(565,531473140380385302),(586,96768768704678),(609,47833453879321),(612,136903627759817),(617,680108420758126662),(621,66528373153880),(624,13282155690358707970088),(626,227),(627,136352327221305),(634,131948911779867),(645,292766415130460189),(672,136352327991353),(676,896281202871910422),(690,62129655578703),(696,48383813427217),(708,75264524651106718908276895),(711,114907085987872),(726,1121528813870317752),(727,16108011631),(737,75264524642109967430238414),(748,58034047669664598922551360),(753,136345482371159),(762,8855121765753380601943),(766,9187564045975429071022),(767,4243142982560129671199),(771,7600923335263932358715),(782,1085462078800461854),(787,1080944184179867760),(791,4353724365611158724633),(793,508942495779250208),(795,391843957598208031),(798,8892267506061763010702),(799,80273610948714),(805,1121523315305357481),(838,66526292607008),(839,517964540790104090),(849,105561035989039),(854,788217356501565579),(857,517946396499173414),(863,113260301500443),(877,864771402066083904),(880,16107815023),(883,7449731130),(886,13825335354),(889,7919747137),(896,517963990832963606),(905,13825335350),(907,716158662817660982),(1005,136904701403248),(1010,869290946961080462),(1012,1116998271307816990),(1014,58337164568266199873568790),(1015,1117024659184681049),(1016,932357836364963985),(1034,131956831281259),(1036,16644751479),(1037,16644882551),(1049,1121528814205984944),(1053,927828394320977935),(1054,14563532854),(1055,932341340871843994),(1058,716150961068228654),(1067,716158662817660986),(1076,869290946961080477),(1077,106114617548960),(1078,4243161012903638130719),(1079,136353803870262),(1081,932341891634380959),(1086,788217906391629963),(1091,105563720646689),(1092,932341340804694166),(1093,136352327721024),(1094,1085473625686343855),(1106,131951999442974),(1109,113260301770782),(1118,1117024661869035577),(1119,66528238559257),(1121,15436013626),(1128,16107552879),(1129,136903694680245),(1133,896279553872953431),(1135,7084382987553988771984),(1138,131955220668463),(1139,113812742193233),(1145,1116998267818156087),(1146,1121523315976298665),(1161,7600554004360494235662),(1170,1080990367291924544),(1174,16107036730),(1186,3624132635),(1187,1040449725315760270),(1192,974903),(1197,1884279),(1200,136903694032953),(1204,106115020226720),(1212,1044962122311016622),(1215,1121528813870252208),(1218,132505110650929),(1220,1121526065158389941),(1223,788217906391621767),(1229,702619822093647931),(1241,968387732291444871),(1242,968380033428332691),(1249,517946396499173398),(1255,1121530463808970968),(1268,50583642456090),(1303,1121523315976626377),(1307,1085495067505336465),(1315,127008090284233),(1322,9150666051479267893455),(1327,98967590600758),(1331,9187523510829668040878),(1335,16107036726),(1336,123616834470152191827386402),(1337,1044962122311327951),(1356,50033282474013),(1365,1085463728604979342),(1366,1044962122311000233),(1371,106115020095641),(1372,106115020071065),(1373,66526359715872),(1375,517963990765748250),(1378,869298643206905910),(1380,128108541042822),(1384,62871780211568413543907354),(1399,932353986262196362),(1401,96218408771726),(1403,810742502202261534),(1420,12416573609),(1426,105563586428961),(1434,508963937866612783),(1437,517946946456313882),(1450,117657945587801),(1455,52896666536813259746492494),(1459,131955220422710),(1477,13825335343),(1483,869298093920854161),(1484,508956790973792285),(1491,98967590600810),(1497,1080962878159519856),(1500,927847086958428193),(1502,720663362091032723),(1504,1121528813870252237),(1507,1121530463808970936),(1513,15436013683),(1515,132504104140906),(1516,292766965087731744),(1518,106110926061674),(1521,16643973210),(1534,136347495161883),(1546,8892371093253386789040),(1555,1080981568514555993),(1561,1035913683047768091),(1565,15435948090),(1566,15435948122),(1567,15436726383),(1568,136353803870266),(1569,869290946692645017),(1570,136347495669789),(1572,106114483224721),(1576,105563317288993),(1579,105563317993505),(1586,126456723005504),(1591,65288783368158364753363089),(1594,126454441304094),(1604,833229156942012438),(1605,968370137823649937),(1610,752164363649351735),(1614,16643973226),(1619,105559156334623),(1626,113262583472192),(1627,13825335386),(1628,1035941176878686272),(1633,15436013674),(1648,2031735),(1649,136347495817295),(1650,136353267253359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2396228 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1cb400882f117b9 0xa643e780170d06 0x2e5c32f841f0f9e 0xb4c25c86a9065a) (w 0x663d5801105ea 0x1a0c2498bd700dd 0x91a011c019002e 0x124c5eb8023005e)) (q (w 0x1a0c00c848116aa 0x663968951002e 0xbc24b84e503d9 0x330c16b40238032) (w 0x8e00c81f70046 0x8e01182e50171 0x6401180ad11a1 0x8c5c5801c8047))) (q (q (w 0x2e200ec01903ee 0x83c131862d09c2 0xcf41d683db089e 0x46455d82f5117e) (w 0x443db849305e6 0x1f4c64e801903ee 0x1cb400b8683003a 0x26cc2b8878e8033)) (q (w 0x60c32f814d0c7e 0x1b244da800d0366 0x3b407a80f10f3e 0x124c39686a90032) (w 0x5c341801d0fa6 0x740e287d28033 0x5e00880170d06 0x6400b84b90f55)))) (q (q (q (w 0xb0c4c2833c802f 0x10442d480170022 0x4415787cf05a6 0x662d080170eba) (w 0x8e38080830e49 0x2e2012c31d17b1 0xc2423440278e26 0xae380873e8053)) (q (w 0x5243e182c513d1 0x178c24384850876 0x7743d640338082 0xde06287cc806b) (w 0x10201cc5550e59 0x5401d404387de 0x1cb40e3872e802b 0x11613581f68077))) (q (q (w 0x11e2023c4db0f85 0x120424783c90602 0x3b407b80fb0082 0x12d40ae86370032) (w 0x1c4c1fb82b305da 0x17741fa86eb0f6e 0x338c65a81490aae 0x12e02e86e707ea)) (q (w 0x52405280fd07f1 0x2402080b50876 0x1742ee81770096 0xfd402e8cb70036) (w 0x8601080408097 0xf1c20888db080d 0x13e21d807305a6 0x7dc0d582710335))))) (q (q (q (q (w 0x5dc39d86bf1716 0x34433840598096 0xa8c60a80f10846 0x1ce40178397074a) (w 0xa202fc7190e96 0x10407e874b1882 0x1cd438c84e700be 0x139402e80590bba)) (q (w 0x18624083ec80bf 0xbc1d28c150822 0xacc19a406389ca 0x10ec0a487330fa6) (w 0x1b4243804e80db 0x16402f80630082 0x29ca02cc01b00ba 0x10202fc02f0372))) (q (q (w 0x1e24272805f0c6e 0x1ec41768be30096 0x1cfc39282b30eaa 0x2ee202cc01b00b2) (w 0x67402c406382ee 0xf1c2a4840680db 0x10ec03680d7157e 0x12c031842b194e)) (q (w 0x3f440c8177110e 0x1640048041014a 0x23940cc404b8036 0x1cec12f874680b3) (w 0x15440b1406399c2 0x53a036cce10fae 0x291c046844508ae 0xc8a03fc1bb08f2)))) (q (q (q (w 0x206025872f117a 0x196025806d00ca 0x1954036c289044d 0x3b4523812900fe) (w 0xc6430380410902 0x774157815d0cf2 0x5e415981a11676 0x1e443b387950e42)) (q (w 0x524670817700ca 0x2e2031c04b00c6 0x12c6708063032e 0xa2420f825880c7) (w 0x12040178c4080cb 0x20e017804080ff 0xaba042c481090e 0x12040b1808789ce))) (q (q (w 0x338403182d9005e 0x1fc04340898102 0x23615981d0810f 0xc6c04682e9044d) (w 0x13dc1448255063a 0x16141a98032811b 0x3384020843b10da 0x182019c7330566)) (q (w 0xcc017839711ce 0x1ccc0468665011e 0x153427b87c30dee 0x21c044855303ee) (w 0x1860318ce10102 0x107c017868d0081 0x24e17683b1022e 0x774010c021055d)))))) (q (q (q (q (q (w 0x3384049806d0c9a 0x1a4c0708c6e80db 0x2b4454c80ed03c2 0x104437843b0e02) (w 0xbb417b811700aa 0x24e1a0814905c2 0x4fc08b80ed01dd 0x121c1574097805e)) (q (w 0x23c04980970082 0x7dc043806100da 0x18c04080890aa6 0xbb4010406199c2) (w 0x1ec43d6872503ba 0x3384031804b00c2 0x15343ae4021833a 0x1863af873502c6))) (q (q (w 0x8602580211116 0x12e20a818f07c5 0x12a010c0210035 0x1c82012c0250aa2) (w 0x13ac2b2404b82d2 0xbb402f406389d2 0x1b62ca802f022e 0x2063e9854d0fad)) (q (w 0xa82043c99b0f55 0x226010874b1876 0x8440d803702c5 0x25e065872c8127) (w 0x6a204cc0211036 0x524176822704e2 0x30f40fa81f70566 0x8440d80930de6)))) (q (q (q (w 0xb72044c0890132 0xe439540938042 0x22463280928073 0x674044c01b0042) (w 0x2aac10a80bc8133 0x10ac0fb808f0536 0x249465c855d110e 0x62c04c875b0126)) (q (w 0x2260bb80210112 0x100c08782510129 0x7dc41d81ee8127 0x8444c481eb051e) (w 0x2f042a183e704e2 0x5dc517809304e6 0x22422881f30a2e 0x16b403588de8127))) (q (q (w 0x3940c985c312fe 0x22427280930a2e 0x7a414d82ba8127 0x125c128409992fe) (w 0x145c04c819501ca 0x22427280930806 0x2562c580948127 0x2d9a04cc5a10de5)) (q (w 0x1cba04fc093045e 0x8bc38c40998132 0x2be11789448157 0x29c421e82b50185) (w 0xb1413b8005051a 0x1ec1da80a3096e 0x1244001848d00f2 0xaf41d4818c8007))))) (q (q (q (q (w 0xc1f284b5096e 0x13dc2d485a10da6 0x18c16980b908ca 0xc11787248007) (w 0x27c04c80ab015e 0xb640ea80930112 0x2e2001c0dd0036 0xc00d40059186)) (q (w 0x20cc2a28a5e8007 0x16b4035827b05fa 0x18e28b8117070a 0x1932012c2890049) (w 0x2d9c20b8517146e 0x1d2035c7210822 0x1f44894075972e 0x1a4c562807503ee))) (q (q (w 0x192c03583e50972 0x1c9439081170492 0x8ca035c01b01a6 0xbc16c40758682) (w 0x1ac1178079822e 0x163c31e406b8036 0x1cb4537811b0532 0xf6c13181cc80f7)) (q (w 0xbd421b83a7003e 0x11a4023846b05a6 0x3f411482e30416 0x2e2c0fb401f8566) (w 0x6243eb404780d6 0x121c019407d8f5a 0x15342a9801f0bc6 0x17740208a6f00fa)))) (q (q (q (w 0x7c2728a54803f 0x1ac496806b09ee 0x13c392401f8036 0xce020871910de) (w 0x12433e82f30045 0x2ff40a28149090e 0x8e07e82990fda 0x8c024c11b002d)) (q (w 0x104035801f0066 0x8c03f802a8047 0x8e020803301fa 0x13941d280ff1829) (w 0x8c00f802f0902 0x8e023801f8036 0x1b82015c71300d5 0x10fa019c06b003e))) (q (q (w 0x7ac33c8047864e 0x4ac24a81a1042e 0x339400b85570002 0xac03582990bba) (w 0x1bb40118033003e 0x7e00d801f00d6 0x97446981f301c5 0x1fb4170828b1766)) (q (w 0x8f434280f10302 0x52447a854d0566 0x139400e892d14de 0x1ac46885dd009a) (w 0x2b403586e1003e 0x2c00ec01b003e 0xa2c0678014803f 0x62c1ae8291052e))))))) (q (q (q (q (q (q (w 0x5414b81508047 0x62c4348ab91886 0xae08d8010802b 0x8a005c01d0016) (w 0x3f40bb800b1912 0x740048041014a 0x54015801e8017 0x5dc0058201043e)) (q (w 0x372005c01b003a 0x2c07440158b5e 0x742ce801a803b 0x16bc069800b0e56) (w 0x2c06e401d8016 0x2c0a48c3c803f 0x7414c81d3003e 0x2f4c04b800b17a6))) (q (q (w 0x15d200fc01b0016 0x2b440d4023807a 0xbec395402b8172 0x23c31e40338072) (w 0x30fc069403d8856 0x7c08d802a809f 0x7600e800b002e 0x2c00e8c3b0009)) (q (w 0xc4028809a800b 0x26c024400b907e 0x2c640008af6803b 0x46c14c835d12d2) (w 0x254405c8017114a 0x2adc088401f800a 0x2c0c3815b128e 0x21f4048827500a6)))) (q (q (q (w 0x7408d8007001e 0x7c4a880b9002e 0x1f940858336800f 0x20a005c09d0532) (w 0x6c007c1170b3e 0x6a00ec03b12b6 0x5a00fc0070066 0x7c005800f05aa)) (q (w 0x1c00e80050d6a 0x168403780078036 0x414c81be8017 0x2c00b822f0236) (w 0x1dc0e7400b8036 0x19341ad81f704fe 0x297c624832b10d6 0x2f4c67080c90c96))) (q (q (w 0x5c38c872f004e 0x2b402e401d822e 0x1c0058713003a 0x132403a40078036) (w 0x168400282de8017 0x7e1cd8626803b 0x1fbc52a85f50081 0x2c0aa8040804f)) (q (w 0x20542a6809d004e 0x5c11784e511a2 0x1bc003801d036e 0x2e2005c01b0b42) (w 0x76002895118ea 0x223418c8c331675 0x46c61d82990446 0x6dc00b80d30aaa))))) (q (q (q (q (w 0x4003801d0366 0x76027801b0016 0x9e00080a70c39 0x139402f82ab0081) (w 0x22ac14c849503e6 0x19a417980270236 0x7400b8007037a 0x4002861d12a2)) (q (w 0x11c0e140278016 0x125401e81ff03d6 0x34c08d88ab0532 0x5c0038005004e) (w 0x9e0058001003a 0x2234170822302ad 0x7cc0ff81eb064e 0x34c08d8299092a))) (q (q (w 0x1c01381b70036 0x2c000801d002e 0x7614a81f68017 0x7da013c08b03ed) (w 0x95c468402b813a 0x11e3f881f68063 0x7da024c25714cd 0x263c0fb404f95de)) (q (w 0x14e5af81f680a3 0x7da02ec88903ed 0x95c15d406b859a 0x1de47a81f680df) (w 0x7da03ec87303ed 0x322c0fb4083907e 0x23e2c481f68117 0x17f2048caad03ed)))) (q (q (q (w 0x7240fb409384ae 0x26612b8978812f 0x7da04dc0b303ed 0x8240fb409d892a) (w 0x28e1cd81f6813f 0x7da053c1cb03ed 0x99c0fb40ab8d5a 0x2ce57981f6815f)) (q (w 0x7da038c07103ed 0x2840fb40b782fe 0xf601e81f68143 0x7da00fc01f03ed) (w 0x24020406380c6 0x147404a85be8177 0x2f60078162812b 0x2c38c895b02c5))) (q (q (w 0x2fc05e801a817f 0x1cca05ec00b0e32 0x211402080ad00f6 0x29bc01c8559005e) (w 0x2941fa80bd107a 0x5c00580050d6a 0x1c8422487248073 0x6cc34980170072)) (q (w 0x2c38c86b5000e 0x7cc15c4005800a 0x6bc050400781da 0x5e5de8b248017) (w 0x14405b81010db5 0x193c42b80708073 0x314401f81ad00a2 0xfe0c580050e6a)))))) (q (q (q (q (q (w 0xc4201ec0690079 0x6d404b405185d6 0xd601a87b080d3 0x1aba038c3990155) (w 0x10ec0cf8a9903ba 0xe201ac041006a 0x1a3a01cc09b035e 0x170202dc7b100b6)) (q (w 0x2d203dc121012a 0x91a01fc005007e 0x1403040958b42 0xf1c02340618b42) (w 0x1c60058070808f 0x77402b801f006a 0x844528081125a 0x139452a8041000a))) (q (q (w 0x8bc03080950dc2 0x229431781308043 0x168410280750056 0xd627286e1071e) (w 0x23403980470cbd 0x1b842d0804d0876 0xd402088a50b52 0x18449682b30042)) (q (w 0x153437587b7012a 0x1ec3414047845e 0x17fc170804705d6 0xd4020854d0ef2) (w 0x18449682b30042 0x11e11788a5012a 0x13d4436823d184d 0x1b844528047009a)))) (q (q (q (w 0xacc01080350082 0x254030822f125a 0x1a0c5aa83a2808f 0x10ec37080870016) (w 0x2a6408a404d8082 0x15c00f8071125a 0x5cc21d804d0a9a 0x10437084e5008e)) (q (w 0x24b41598021006a 0x7e04a8061045e 0x62c057801718ad 0x6744524017804e) (w 0x61c00380b28043 0xacc010802b0106 0x2ec11786e1125a 0x1e030801f0316))) (q (q (w 0x168400380310171 0x2cc02e40078036 0x10c34b401f8056 0x86015803900aa) (w 0x150402f85d90081 0x32d404287550042 0x1cd44a880d318ca 0x1404486b90ec6)) (q (w 0x1d74351801b09ca 0x1cfa010c951000a 0x15434a804104c2 0x9e015803f0016) (w 0x112018c0a7013d 0xa201ac23900a2 0x19c4018804101ea 0x30ec376807f004e))))) (q (q (q (q (w 0x1394010895101a6 0x1404486b70e96 0x4075809c804f 0x1b402087e9000e) (w 0x31d4367802109ca 0xc4400280891156 0x34c455803d110e 0x8400280890fd2)) (q (w 0x2b240114029800e 0x403e809d00d6 0xbb41138271000e 0xa40108037187e) (w 0x325404e402381a6 0xbb401380070002 0x8417683110042 0x1abc622805a806f))) (q (q (w 0x1c4357400b8016 0x1504344850b006a 0xac01880410016 0x14011803719ca) (w 0x139401080070002 0x2e0698029004e 0x4c04d80691649 0x2cc01680530222)) (q (w 0x61c0c28557019a 0x62c0048011002e 0x1401480d30016 0x6a004c01b000e) (w 0x2143e988f30032 0x7d42ac8b8b0fa6 0x26004800501a6 0x84c03d810f08b5)))) (q (q (q (w 0x1bc04c8543070a 0x2e28b85070126 0x163435982e1178d 0x1dc28381fd03e6) (w 0x4628b800109ca 0x3c4020849f0d05 0x30ec15989c30c6e 0x155400d855b0152)) (q (w 0x4e003800900ce 0x270c0f980ed003d 0x400982b10d66 0x6c61f8c3b03ea) (w 0xac2009c0070012 0x1eac5d3886d011e 0x2c4211801d0ae6 0x127c09080410a86))) (q (q (w 0x6c00982eb0d06 0x155405487790902 0x7d40338c3f0ab6 0x1c000800518ca) (w 0x19c2009c0d30012 0x43c02080110986 0xbf40fd89890a86 0x16344e78bc70766)) (q (w 0x1414048838303fa 0x1f6c00084e50016 0x1c00485170ac2 0x6a000c0130036) (w 0x29bc16c4007802a 0x40038117005e 0x401940078036 0x2a2005c01b0013)))))))) (q (q (q (q (w 0xe0c2694011822e 0x1c438b804f00ba 0x1c9421d8a990d26 0x45c0178041001e) (w 0x4404486b50146 0x141fa80070e32 0x6c272800b0002 0x1cac2ae82dc8017)) (q (w 0x403c800b0002 0x1cb400d800b0ab2 0x4400d400b8002 0x1c005800107ea) (w 0x1ad40258002800f 0x1c00080050e36 0x4002871a8007 0x1934045866e8017))) (q (q (w 0x5ec0b380650926 0x4397804b0e66 0x3e0058003000e 0x1932008c0010075) (w 0x2e64349800d004a 0x1c8436987190b52 0x16740b98001000e 0x2c397800f0022)) (q (w 0x12c16c80010006 0x2cd2001c0070002 0x45c13e863312c2 0xc5b380590e66) (w 0x1cbc002871b000e 0x4052801b0002 0x2e0038c3e8007 0xc000800500c5)))) (q (w 0x1ccc38982a0800b 0x372003c0070002 0x140058007000a 0x13940244005800e) (w 0xc00081170a2e 0x6c00380050012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h48 h91 h95 h112 h117 h125 h126 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u136 := (R Z3392 u206 206)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2396228 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z962,(R Z1984 u167 167),Z3488⟩,⟨Z329,Z1197,Z2223,Z3934⟩,⟨Z539,Z1438,Z2624,Z4020⟩,⟨(R Z772 u111 111),(R u98 (R Z1745 u66 66) 98),(R (R Z2934 u61 61) u185 185),(R Z4098 u121 121)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1011 82),Z2034,Z3690⟩,⟨Z352,Z1224,Z2265,(R Z3951 u109 109)⟩,⟨Z595,Z1514,Z2690,(R Z4038 u91 91)⟩,⟨Z789,Z1795,(R u63 Z3031 63),Z4120⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1094 18),(R (R Z2111 u109 109) u121 121),Z3868⟩,⟨Z406,(R u82 Z1323 82),(R u63 (R u48 Z2385 48) 63),Z3970⟩,⟨Z618,(R u63 Z1571 63),(R Z2779 u62 62),(R Z4058 u93 93)⟩,⟨Z820,(R u98 Z1840 98),(R (R Z3122 u123 123) u128 128),(R Z4148 u121 121)⟩⟩,⟨⟨Z287,Z1156,(R u98 Z2163 98),Z3914⟩,⟨Z498,Z1394,Z2511,Z3995⟩,⟨Z707,Z1659,Z2859,(R Z4076 u121 121)⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u63 Z3243 63),(R u82 Z902 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z971 18),(R Z2006 u111 111),Z3505⟩,⟨Z333,Z1202,(R u48 Z2230 48),Z3938⟩,⟨Z547,(R Z1442 u91 91),(R Z2643 u119 119),(R Z4024 u109 109)⟩,⟨(R (R Z776 u95 95) u111 111),Z1768,(R Z2991 u62 62),(R Z4104 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),Z1027,Z2044,Z3765⟩,⟨Z382,Z1228,Z2281,(R Z3956 u117 117)⟩,⟨Z601,Z1540,Z2697,(R Z4043 u91 91)⟩,⟨(R u48 Z795 48),(R u34 Z1801 34),Z3071,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1109 82),(R u34 Z2119 34),Z3899⟩,⟨(R u65 Z440 65),(R u82 Z1331 82),(R u63 Z2394 63),(R Z3976 u117 117)⟩,⟨Z634,(R Z1629 u160 160),(R u126 Z2799 126),(R (R Z4062 u93 93) u121 121)⟩,⟨(R Z828 u112 112),Z1854,(R u126 (R u125 Z3210 125) 126),Z4154⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1177 u95 95) u119 119),(R Z2193 u171 171),Z3919⟩,⟨(R Z509 u66 66),Z1399,(R u34 (R u18 Z2557 18) 34),Z4006⟩,⟨Z716,(R u34 (R u1 Z1669 1) 34),(R Z2884 u184 184),Z4081⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 Z909 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z997 82),Z2011,Z3632⟩,⟨Z340,Z1213,(R u48 Z2241 48),Z3943⟩,⟨(R Z562 u91 91),(R (R Z1469 u61 61) u157 157),Z2652,(R Z4029 u117 117)⟩,⟨(R u48 Z781 48),Z1779,(R u126 Z3010 126),Z4110⟩⟩,⟨⟨(R u65 Z130 65),Z1043,(R Z2059 u112 112),Z3810⟩,⟨Z397,Z1235,(R (R Z2302 u61 61) u173 173),Z3962⟩,⟨Z610,(R u126 Z1546 126),Z2716,(R (R Z4047 u91 91) u121 121)⟩,⟨Z805,(R u98 Z1826 98),(R Z3094 u188 188),(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1120 82),(R u98 Z2145 98),Z3903⟩,⟨(R u65 Z447 65),Z1343,(R u63 Z2402 63),Z3982⟩,⟨(R (R Z668 u93 93) u109 109),Z1646,(R u63 Z2814 63),Z4067⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1901 u117 117),(R u126 Z3223 126),(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨Z306,Z1182,Z2205,(R Z3924 u93 93)⟩,⟨Z518,Z1403,(R u98 (R u82 Z2583 82) 98),Z4010⟩,⟨Z721,(R u98 (R u65 Z1695 65) 98),Z2904,Z4090⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1950 98),(R u63 (R u48 Z3272 48) 63),(R u82 (R Z916 u66 66) 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1007 82),Z2021,Z3641⟩,⟨Z344,Z1217,Z2253,Z3947⟩,⟨(R Z590 u140 140),Z1500,Z2679,(R (R Z4034 u91 91) u93 93)⟩,⟨Z785,Z1790,(R u63 Z3024 63),Z4116⟩⟩,⟨⟨Z185,(R (R Z1074 u93 93) u117 117),Z2070,Z3848⟩,⟨Z402,(R (R (R Z1287 u91 91) u93 93) u121 121),(R u48 Z2333 48),Z3966⟩,⟨Z614,(R u63 Z1563 63),(R (R Z2724 u61 61) u181 181),(R Z4052 u93 93)⟩,⟨Z811,(R u98 Z1836 98),Z3117,(R Z4144 u117 117)⟩⟩,⟨⟨Z275,(R Z1151 u151 151),(R u98 Z2154 98),(R Z3908 u109 109)⟩,⟨Z486,(R Z1363 u155 155),(R (R u48 Z2458 48) u176 176),Z3987⟩,⟨Z702,(R (R Z1655 u95 95) u128 128),(R u63 Z2821 63),Z4072⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R u63 Z3235 63),(R Z4165 u121 121)⟩⟩,⟨⟨Z315,Z1189,(R (R Z2219 u111 111) u123 123),Z3928⟩,⟨Z528,Z1432,(R Z2615 u179 179),Z4014⟩,⟨Z751,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),(R Z4094 u117 117)⟩,⟨Z935,Z1970,Z3318,Z935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z964 u91 91),Z1988,Z3491⟩,⟨Z330,Z1198,(R u48 Z2224 48),(R Z3935 u117 117)⟩,⟨Z542,Z1439,Z2630,Z4021⟩,⟨(R (R Z773 u95 95) u111 111),Z1746,(R (R Z2935 u61 61) u185 185),Z4099⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1012 82),Z2040,Z3726⟩,⟨Z353,Z1225,Z2269,Z3953⟩,⟨Z597,(R Z1526 u62 62),Z2691,(R Z4039 u91 91)⟩,⟨(R u48 Z790 48),Z1796,(R u63 Z3035 63),(R Z4121 u121 121)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1103 82),(R Z2112 u109 109),Z3895⟩,⟨(R Z429 u137 137),(R u82 Z1325 82),(R u63 (R u48 Z2388 48) 63),(R Z3971 u109 109)⟩,⟨Z621,(R u63 Z1572 63),(R u126 Z2793 126),(R Z4059 u93 93)⟩,⟨(R Z825 u112 112),(R u98 Z1841 98),(R Z3123 u128 128),Z4149⟩⟩,⟨⟨Z288,Z1161,Z2166,(R Z3915 u121 121)⟩,⟨Z504,Z1395,Z2512,Z3996⟩,⟨Z712,(R u34 (R u1 Z1663 1) 34),Z2869,Z4077⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R u63 Z3244 63),(R u82 Z903 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z3524⟩,⟨Z334,Z1210,Z2233,Z3940⟩,⟨Z551,(R Z1443 u91 91),(R (R Z2645 u119 119) u123 123),Z4026⟩,⟨Z777,Z1770,(R u126 Z3003 126),Z4107⟩⟩,⟨⟨(R u65 Z127 65),Z1032,Z2047,Z3794⟩,⟨Z385,Z1229,(R (R Z2297 u61 61) u173 173),Z3957⟩,⟨Z604,(R u126 Z1541 126),Z2699,(R Z4044 u91 91)⟩,⟨(R u48 Z796 48),(R u34 Z1811 34),Z3091,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1113 82),(R u34 Z2125 34),Z3900⟩,⟨(R u65 Z441 65),(R u82 Z1332 82),(R u63 Z2396 63),Z3977⟩,⟨Z645,(R Z1630 u160 160),(R Z2802 u117 117),(R Z4063 u93 93)⟩,⟨(R Z829 u112 112),Z1866,(R u126 (R u125 Z3211 125) 126),(R Z4155 u121 121)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1179 u95 95) u119 119),(R Z2195 u171 171),Z3921⟩,⟨(R Z510 u66 66),Z1400,(R u34 (R u18 Z2560 18) 34),(R Z4007 u117 117)⟩,⟨Z718,(R u98 (R u65 Z1689 65) 98),Z2897,Z4082⟩,⟨(R u82 Z910 82),(R u98 Z1944 98),(R u63 Z3269 63),(R u82 Z910 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z998 82),(R u48 Z2013 48),Z3633⟩,⟨Z341,Z1214,(R u48 Z2242 48),(R Z3944 u91 91)⟩,⟨(R Z564 u91 91),(R (R Z1470 u61 61) u157 157),Z2670,Z4030⟩,⟨Z782,Z1780,(R Z3015 u121 121),(R Z4111 u121 121)⟩⟩,⟨⟨Z172,Z1046,(R Z2063 u112 112),Z3813⟩,⟨Z399,Z1248,Z2329,Z3963⟩,⟨Z611,(R u63 Z1557 63),Z2719,(R Z4048 u91 91)⟩,⟨Z806,(R u98 Z1827 98),(R Z3096 u188 188),Z4141⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1121 82),(R u98 Z2148 98),Z3905⟩,⟨(R u65 Z449 65),Z1345,(R u48 Z2451 48),(R Z3983 u91 91)⟩,⟨(R (R Z669 u93 93) u109 109),Z1649,(R u63 Z2815 63),Z4068⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1903 u109 109) u117 117),(R (R u126 Z3229 126) u128 128),(R Z4160 u117 117)⟩⟩,⟨⟨Z308,Z1184,Z2211,Z3925⟩,⟨Z519,Z1404,(R u98 (R u82 Z2586 82) 98),(R Z4011 u121 121)⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u119 119) u128 128),Z4091⟩,⟨Z917,Z1955,(R u63 Z3273 63),Z917⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1008 82),(R u48 Z2026 48),Z3642⟩,⟨Z345,Z1218,Z2257,Z3948⟩,⟨Z592,Z1501,Z2680,(R Z4035 u91 91)⟩,⟨(R u48 Z786 48),Z1791,(R u63 Z3025 63),Z4117⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1075 u93 93) u117 117),Z2076,Z3849⟩,⟨Z403,Z1288,(R u126 Z2374 126),Z3967⟩,⟨Z615,(R u63 Z1566 63),(R (R Z2726 u61 61) u181 181),(R Z4053 u93 93)⟩,⟨Z814,(R u98 Z1837 98),(R (R Z3118 u123 123) u128 128),Z4145⟩⟩,⟨⟨Z276,(R Z1153 u151 151),(R u98 Z2157 98),Z3911⟩,⟨Z489,(R Z1364 u155 155),(R (R u48 Z2459 48) u176 176),Z3988⟩,⟨Z703,(R (R Z1656 u95 95) u128 128),(R u63 Z2823 63),Z4073⟩,⟨(R u18 Z890 18),(R u34 Z1916 34),(R u63 Z3236 63),(R u18 Z890 18)⟩⟩,⟨⟨Z318,Z1190,(R Z2220 u123 123),Z3929⟩,⟨Z529,Z1433,(R Z2616 u179 179),(R Z4017 u91 91)⟩,⟨Z755,(R u98 Z1737 98),(R Z2911 u128 128),Z4095⟩,⟨Z936,(R Z1979 u167 167),Z3327,Z936⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z967 u91 91),Z1991,Z3495⟩,⟨Z331,Z1199,(R u48 Z2228 48),Z3936⟩,⟨Z543,Z1440,(R (R Z2641 u119 119) u123 123),Z4022⟩,⟨(R (R Z774 u95 95) u111 111),Z1763,(R (R Z2938 u61 61) u185 185),Z4100⟩⟩,⟨⟨(R u65 Z118 65),Z1023,Z2041,Z3730⟩,⟨(R Z375 u136 136),Z1226,(R Z2270 u112 112),Z3954⟩,⟨Z599,Z1538,Z2692,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u48 Z792 48),Z1799,(R u63 Z3036 63),Z4122⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1107 82),(R (R Z2115 u109 109) u121 121),Z3896⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),(R u63 (R u48 Z2390 48) 63),Z3974⟩,⟨Z622,(R u63 Z1573 63),(R u126 Z2794 126),(R (R Z4060 u93 93) u117 117)⟩,⟨(R Z826 u112 112),Z1850,(R u126 (R u125 Z3208 125) 126),Z4150⟩⟩,⟨⟨Z293,Z1167,Z2170,Z3916⟩,⟨(R Z506 u66 66),Z1397,(R (R Z2539 u117 117) u121 121),(R Z3998 u109 109)⟩,⟨Z714,(R u34 (R u1 Z1666 1) 34),(R Z2880 u184 184),Z4079⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),(R u63 Z3245 63),(R u82 Z906 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z985 18),(R (R Z2009 u111 111) u119 119),Z3601⟩,⟨Z335,Z1211,(R u48 Z2236 48),Z3941⟩,⟨Z556,(R Z1444 u91 91),(R (R Z2646 u119 119) u123 123),Z4027⟩,⟨Z778,Z1777,(R u126 Z3004 126),Z4108⟩⟩,⟨⟨(R u65 Z128 65),Z1038,Z2053,Z3799⟩,⟨Z388,Z1231,(R (R Z2299 u61 61) u173 173),(R Z3958 u121 121)⟩,⟨Z605,(R u126 Z1542 126),Z2710,(R (R Z4045 u91 91) u117 117)⟩,⟨(R u48 Z797 48),(R u34 Z1812 34),(R Z3092 u188 188),(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1114 82),(R u34 Z2128 34),(R Z3901 u91 91)⟩,⟨(R u65 Z443 65),(R u82 Z1334 82),(R u63 Z2398 63),(R Z3978 u121 121)⟩,⟨Z646,(R Z1631 u160 160),(R u63 Z2808 63),Z4065⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,(R u126 (R u125 Z3212 125) 126),Z4156⟩⟩,⟨⟨Z300,(R (R Z1180 u95 95) u119 119),(R Z2196 u171 171),Z3922⟩,⟨Z512,Z1401,(R u34 (R u18 Z2561 18) 34),(R Z4008 u117 117)⟩,⟨Z719,(R u98 (R u65 Z1692 65) 98),Z2898,(R Z4083 u109 109)⟩,⟨(R u82 Z912 82),(R u98 Z1948 98),(R u63 (R u48 Z3270 48) 63),(R u82 Z912 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z999 82),(R u48 Z2019 48),Z3635⟩,⟨Z342,Z1215,Z2247,(R Z3945 u93 93)⟩,⟨Z565,(R (R Z1471 u61 61) u157 157),Z2671,(R Z4031 u121 121)⟩,⟨Z783,Z1781,(R u63 Z3019 63),Z4112⟩⟩,⟨⟨Z175,Z1052,Z2064,Z3816⟩,⟨Z400,Z1254,(R u48 Z2330 48),(R Z3964 u91 91)⟩,⟨Z612,(R u63 Z1560 63),(R (R Z2721 u61 61) u181 181),(R Z4050 u93 93)⟩,⟨Z808,(R u98 Z1828 98),Z3111,Z4142⟩⟩,⟨⟨(R u65 Z239 65),Z1126,(R u98 Z2151 98),Z3906⟩,⟨(R u65 Z450 65),Z1350,(R (R u48 Z2456 48) u176 176),(R Z3984 u91 91)⟩,⟨(R (R Z670 u93 93) u109 109),(R Z1653 u95 95),(R u63 Z2817 63),(R Z4069 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R u63 Z3233 63),(R Z4162 u121 121)⟩⟩,⟨⟨Z309,Z1186,(R (R Z2217 u111 111) u123 123),Z3926⟩,⟨Z522,Z1406,(R u98 (R u82 Z2587 82) 98),(R Z4012 u121 121)⟩,⟨Z723,(R u98 Z1732 98),(R (R Z2907 u119 119) u128 128),Z4092⟩,⟨Z922,Z1958,(R u63 (R u48 Z3274 48) 63),Z922⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1009 82),(R u48 Z2029 48),Z3644⟩,⟨Z346,Z1222,Z2258,Z3949⟩,⟨Z593,Z1502,Z2681,(R Z4036 u91 91)⟩,⟨(R u48 Z787 48),Z1792,(R u63 Z3029 63),Z4118⟩⟩,⟨⟨(R Z191 u66 66),Z1076,Z2083,Z3854⟩,⟨Z404,(R u18 Z1297 18),(R u126 Z2375 126),Z3968⟩,⟨Z616,(R u63 Z1568 63),Z2753,(R Z4054 u93 93)⟩,⟨Z815,(R u98 Z1838 98),(R (R Z3119 u123 123) u128 128),Z4146⟩⟩,⟨⟨Z281,(R Z1154 u151 151),(R u98 Z2158 98),Z3912⟩,⟨Z491,(R Z1366 u155 155),(R (R u48 Z2460 48) u176 176),Z3992⟩,⟨Z704,(R (R Z1657 u95 95) u128 128),(R u63 Z2824 63),(R Z4074 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 Z3241 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z320,Z1191,(R (R Z2221 u111 111) u123 123),(R Z3930 u109 109)⟩,⟨Z531,Z1436,(R Z2619 u179 179),(R Z4018 u93 93)⟩,⟨Z761,(R u98 Z1739 98),Z2922,Z4096⟩,⟨Z940,(R Z1982 u167 167),Z3328,Z940⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z969 u91 91),(R (R Z2005 u111 111) u119 119),Z3496⟩,⟨Z332,Z1200,(R u48 Z2229 48),(R Z3937 u121 121)⟩,⟨Z545,(R Z1441 u91 91),(R (R Z2642 u119 119) u123 123),Z4023⟩,⟨(R (R Z775 u95 95) u111 111),Z1765,Z2965,Z4103⟩⟩,⟨⟨(R u65 Z125 65),Z1025,Z2043,Z3756⟩,⟨(R Z378 u136 136),Z1227,(R Z2271 u112 112),Z3955⟩,⟨Z600,(R u126 Z1539 126),Z2696,(R Z4042 u91 91)⟩,⟨(R u48 Z793 48),(R u34 Z1800 34),(R u63 Z3037 63),(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1108 82),(R (R Z2116 u109 109) u121 121),Z3897⟩,⟨(R u65 Z437 65),(R u82 Z1329 82),(R u63 (R u48 Z2392 48) 63),Z3975⟩,⟨Z628,Z1606,Z2795,(R Z4061 u93 93)⟩,⟨(R Z827 u112 112),Z1852,(R u126 (R u125 Z3209 125) 126),(R Z4153 u117 117)⟩⟩,⟨⟨(R Z295 u66 66),(R Z1176 u95 95),(R Z2191 u171 171),Z3918⟩,⟨(R Z507 u66 66),Z1398,(R u34 (R u18 Z2551 18) 34),Z4004⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),(R Z2883 u184 184),Z4080⟩,⟨(R u82 Z907 82),(R u98 Z1942 98),(R u63 Z3246 63),(R u82 Z907 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z986 18),(R (R Z2010 u111 111) u119 119),Z3613⟩,⟨Z336,Z1212,(R u48 Z2240 48),Z3942⟩,⟨(R Z559 u91 91),(R Z1445 u91 91),Z2647,Z4028⟩,⟨Z780,Z1778,Z3007,(R Z4109 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),Z1039,Z2056,Z3800⟩,⟨Z391,Z1234,(R (R Z2300 u61 61) u173 173),Z3959⟩,⟨Z606,(R u126 Z1545 126),Z2713,(R Z4046 u91 91)⟩,⟨Z804,(R u34 Z1813 34),(R Z3093 u188 188),(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1115 82),(R u34 Z2134 34),(R Z3902 u93 93)⟩,⟨(R u65 Z446 65),Z1337,(R u63 Z2401 63),Z3979⟩,⟨(R (R Z667 u93 93) u109 109),Z1643,(R u63 Z2811 63),Z4066⟩,⟨(R u18 (R u1 Z836 1) 18),Z1882,(R u126 (R u125 Z3213 125) 126),(R Z4158 u117 117)⟩⟩,⟨⟨Z303,(R (R Z1181 u95 95) u119 119),Z2200,(R Z3923 u91 91)⟩,⟨Z513,Z1402,(R u98 (R u82 Z2577 82) 98),Z4009⟩,⟨Z720,(R u98 (R u65 Z1694 65) 98),Z2901,(R Z4084 u109 109)⟩,⟨(R u82 Z914 82),(R u98 Z1949 98),(R u63 Z3271 63),(R u82 Z914 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1000 82),(R u48 Z2020 48),Z3639⟩,⟨Z343,Z1216,Z2252,Z3946⟩,⟨Z584,(R (R Z1473 u61 61) u157 157),Z2678,Z4032⟩,⟨(R u48 Z784 48),Z1789,(R u63 Z3023 63),(R Z4114 u109 109)⟩⟩,⟨⟨Z184,(R (R Z1071 u93 93) u117 117),Z2067,Z3817⟩,⟨Z401,(R (R (R Z1283 u91 91) u93 93) u121 121),(R u48 Z2331 48),(R Z3965 u93 93)⟩,⟨Z613,(R u63 Z1562 63),(R (R Z2722 u61 61) u181 181),(R Z4051 u93 93)⟩,⟨Z809,(R u98 Z1829 98),Z3112,(R Z4143 u117 117)⟩⟩,⟨⟨(R Z272 u2 2),Z1129,(R u98 Z2152 98),Z3907⟩,⟨Z462,(R Z1362 u155 155),(R (R u48 Z2457 48) u176 176),(R Z3986 u93 93)⟩,⟨Z671,(R (R Z1654 u95 95) u128 128),(R u63 Z2820 63),Z4071⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R u63 Z3234 63),Z4163⟩⟩,⟨⟨Z310,Z1187,(R Z2218 u111 111),Z3927⟩,⟨Z524,Z1413,Z2594,Z4013⟩,⟨Z724,(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),(R Z4093 u117 117)⟩,⟨Z934,Z1961,Z3317,Z934⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1010 82),(R u48 Z2031 48),Z3651⟩,⟨Z349,Z1223,Z2259,Z3950⟩,⟨Z594,Z1503,Z2682,(R Z4037 u91 91)⟩,⟨Z788,Z1794,(R u63 Z3030 63),(R Z4119 u117 117)⟩⟩,⟨⟨Z194,(R u18 Z1081 18),Z2094,Z3866⟩,⟨Z405,(R u18 Z1299 18),(R (R Z2377 u109 109) u112 112),Z3969⟩,⟨Z617,(R u63 Z1569 63),(R Z2778 u62 62),(R (R Z4055 u93 93) u109 109)⟩,⟨Z817,(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),(R Z4147 u121 121)⟩⟩,⟨⟨Z282,(R Z1155 u151 151),(R u98 Z2161 98),(R Z3913 u117 117)⟩,⟨Z497,(R Z1367 u155 155),Z2499,Z3994⟩,⟨Z705,(R Z1658 u128 128),(R u63 Z2826 63),Z4075⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R u63 Z3242 63),(R u82 Z901 82)⟩⟩,⟨⟨Z328,Z1192,(R (R Z2222 u111 111) u123 123),Z3933⟩,⟨Z532,Z1437,(R Z2620 u179 179),Z4019⟩,⟨(R Z771 u95 95),(R u98 Z1740 98),(R (R Z2933 u61 61) u185 185),(R Z4097 u121 121)⟩,⟨Z950,(R Z1983 u167 167),Z3380,Z950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
