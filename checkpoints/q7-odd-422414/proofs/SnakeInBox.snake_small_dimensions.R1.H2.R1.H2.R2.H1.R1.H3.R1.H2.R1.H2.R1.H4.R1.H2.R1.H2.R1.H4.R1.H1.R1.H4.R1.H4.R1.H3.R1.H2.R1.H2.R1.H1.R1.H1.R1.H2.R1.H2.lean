import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548875) (lf 129204361715851) (lf 16443416787) (lf 102264782405656)) (node (lf 2951695242168969052172) (lf 837768498751226002) (lf 1843297) (lf 16241279011)) (node (lf 828750302635262088) (lf 103916399599773) (lf 110016382146554406048989228) (lf 16107044931)) (node (lf 88521357631641) (lf 128657491853515) (lf 16712007864) (lf 88521357631641))) (node (node (lf 11208417415) (lf 12684992653) (lf 53332287348821) (lf 10469425180)) (node (lf 5570224147) (lf 16443154581) (lf 1053968771944571042) (lf 131953073193006)) (node (lf 120409073885339) (lf 35738154827808) (lf 843855) (lf 128657222615126)) (node (lf 7084274890716363292816) (lf 15906611405) (lf 3326245) (lf 7084274890716363292816))) (node (node (lf 9597722763) (lf 62126769446959) (lf 50583642456090) (lf 10603642910)) (node (lf 117108525703317) (lf 66524816023577) (lf 127558852821158) (lf 16643981366)) (node (lf 121508719730837) (lf 1876173) (lf 63779392733266) (lf 133055940280416)) (node (lf 1482925) (lf 132506252353737) (lf 3309929) (lf 1482925))) (node (node (lf 112710479126669) (lf 132503030833297) (lf 6510321749) (lf 442403)) (node (lf 118208171532423) (lf 32438948806682) (lf 9150634525732254580904) (lf 117660629778496)) (node (lf 18144022437905) (lf 7047028745) (lf 136905641320629) (lf 133057014022256)) (node (lf 15637749927) (lf 118211795902611) (lf 105562780467216) (lf 15637749927)))) (node (node (node (lf 1335431) (lf 3288703019) (lf 16443416725) (lf 117657945423896)) (node (lf 97316511015049) (lf 7852171315) (lf 53332488618016) (lf 11677384750)) (node (lf 50031738724379) (lf 1581243) (lf 132507057627309) (lf 827470)) (node (lf 123705863954577) (lf 5436448843) (lf 7785381948) (lf 123705863954577))) (node (node (lf 13745036271623) (lf 1433647) (lf 53332287348761) (lf 10469621788)) (node (lf 14161191059) (lf 30790016876566) (lf 860261) (lf 12885426230)) (node (lf 120409073868939) (lf 12953526433) (lf 7584194609) (lf 123159932829786)) (node (lf 1368227) (lf 5436465223) (lf 3350935) (lf 1368227))) (node (node (lf 10403045515) (lf 62126769446953) (lf 121510733439131) (lf 10603839518)) (node (lf 30238650343447) (lf 136901614280857) (lf 66528037642343) (lf 117660227125306)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 134706483716307) (lf 16107044965)) (node (lf 1368103) (lf 1080987069898653896) (lf 3285391) (lf 1368103))) (node (node (lf 43431850270727) (lf 132504104607889) (lf 123709890978005) (lf 12886237248)) (node (lf 3246879176145877778452) (lf 846779546229620890) (lf 7315742763) (lf 126456722931776)) (node (lf 53328528793617) (lf 15638077641) (lf 1103514964915290292) (lf 53328528793617)) (node (lf 12416524425) (lf 120410953375891) (lf 119856431841296) (lf 12416524425)))) (node (node (node (lf 89070240874630) (lf 7315365933) (lf 48384350765078) (lf 126454038577176)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 123709823778976) (lf 11677581358)) (node (lf 50031738740763) (lf 1532063) (lf 1080994217999302828) (lf 16107044942)) (node (lf 123705863938201) (lf 7315628109) (lf 3326211) (lf 123705863938201))) (node (node (lf 110511187370119) (lf 11879702699) (lf 53332287332377) (lf 15369207836)) (node (lf 12013756563) (lf 66524279136309) (lf 1908965) (lf 14630469686)) (node (lf 8043618172539877081226) (lf 614467) (lf 132506789224625) (lf 128657491050586)) (node (lf 434221) (lf 53331750412365) (lf 3260741) (lf 434221))) (node (node (lf 13624369291) (lf 132503030849709) (lf 120960977617050) (lf 15369224222)) (node (lf 47830836371463) (lf 136901614182553) (lf 132506789404841) (lf 15369453626)) (node (lf 10805829783) (lf 127007083520135) (lf 134156727894194) (lf 16644874360)) (node (lf 127005338427527) (lf 63227757764691) (lf 3219847) (lf 127005338427527))) (node (node (lf 87420906365063) (lf 63225878454323) (lf 121510733389981) (lf 14630469667)) (node (lf 101715631349911) (lf 33539064504349) (lf 129207851638955) (lf 136352327729216)) (node (lf 53328528777241) (lf 1663051) (lf 66528238960728) (lf 53328528777241)) (node (lf 1400875) (lf 1089988771796639890) (lf 131951059927056) (lf 1400875)))) (node (node (node (lf 13355786375) (lf 15906218155) (lf 14430126278) (lf 136349643374616)) (node (lf 7674638256168252850312) (lf 12416622741) (lf 123709823778976) (lf 11677769774)) (node (lf 102814874558611) (lf 35738222010417) (lf 925743) (lf 123159664394326)) (node (lf 106113677861009) (lf 13758980237) (lf 3178789) (lf 106113677861009))) (node (node (lf 110512261243017) (lf 1450033) (lf 66526426767385) (lf 133051376877596)) (node (lf 10182981059645553156114) (lf 66524279136297) (lf 128108608643271) (lf 15435874358)) (node (lf 103914386186389) (lf 1679561) (lf 132506990543024) (lf 15369764960)) (node (lf 1482915) (lf 62128917192721) (lf 3318163) (lf 1482915))) (node (node (lf 24740957921293) (lf 132504104607919) (lf 53332555817037) (lf 133051511095326)) (node (lf 87421443301511) (lf 33539064487963) (lf 136905372803241) (lf 133053390143546)) (node (lf 18144022470681) (lf 1646665) (lf 8121131123) (lf 136354877866086)) (node (lf 7046832169) (lf 102158438002440724053245970) (lf 10939924496) (lf 7046832169))) (node (node (lf 783713206245908618) (lf 102816485367955) (lf 1008927827197329564) (lf 15436374118)) (node (lf 720660063086346376) (lf 4362575925) (lf 129758144315562) (lf 15033172035)) (node (lf 35736342700049) (lf 129207314784459) (lf 16712106216) (lf 35736342700049)) (node (lf 102815948431499) (lf 7852466261) (lf 86871619387416) (lf 102815948431499))))) (node (node (node (node (lf 9518817198302440800262) (lf 129205167022219) (lf 14295916693) (lf 105563317338136)) (node (lf 2951695242168969052168) (lf 1089970077883973778) (lf 53332555800609) (lf 16241680498)) (node (lf 1269787) (lf 106115557138589) (lf 132507057873101) (lf 14362001486)) (node (lf 88521357631633) (lf 119860459298954) (lf 7852499005) (lf 88521357631633))) (node (node (lf 13355901063) (lf 15906349229) (lf 66526426882133) (lf 102265050841116)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 1089997568963535010) (lf 133052584837166)) (node (lf 120407194820755) (lf 35737886392352) (lf 843823) (lf 131955757547606)) (node (lf 352291) (lf 14832738445) (lf 3244331) (lf 352291))) (node (node (lf 10403029131) (lf 35737416605713) (lf 50583642390554) (lf 102265185058846)) (node (lf 954862087250813074) (lf 66524279021593) (lf 127558852591782) (lf 105565599039546)) (node (lf 6936696433977169445004) (lf 1876181) (lf 63779392733234) (lf 136354475212896)) (node (lf 1876141) (lf 123709085524113) (lf 3342697) (lf 1876141))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 6510321741) (lf 1335350)) (node (lf 711652314142883974) (lf 12550824107) (lf 9150666052578913616040) (lf 119859653066816)) (node (lf 35736342749209) (lf 14027399367) (lf 134706483601589) (lf 136355548954736)) (node (lf 12416589993) (lf 133605361361107) (lf 9664225296) (lf 12416589993)))) (node (node (node (lf 1204363) (lf 7315234859) (lf 1098999269653364884) (lf 119856968712216)) (node (lf 97316510998665) (lf 3825639445) (lf 53332220182560) (lf 102266258800686)) (node (lf 32437673615379) (lf 1581231) (lf 1080994218402152652) (lf 1876046)) (node (lf 123708011454623) (lf 6241787981) (lf 7248511036) (lf 123708011454623))) (node (node (lf 22541666230281) (lf 3288719399) (lf 66526426882121) (lf 117658213859356)) (node (lf 10403111059) (lf 30239925518358) (lf 893029) (lf 548918)) (node (lf 6862900449933387776138) (lf 12953460897) (lf 7583965233) (lf 14630559834)) (node (lf 1400995) (lf 5302214727) (lf 3178821) (lf 1400995))) (node (node (lf 11476787339) (lf 91882494649641645491191848) (lf 120410684874907) (lf 117658348077086)) (node (lf 47830836387863) (lf 106115288604825) (lf 108807456308923179341512744) (lf 119859250413626)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 134706483585203) (lf 16108003440)) (node (lf 30239724199943) (lf 1008921229187940496) (lf 3309941) (lf 30239724199943))) (node (node (lf 43432789811215) (lf 7084346957107568115856) (lf 123709890977997) (lf 639011)) (node (lf 3246879176145877778440) (lf 1548349) (lf 130307900334283) (lf 128655746220096)) (node (lf 53330676293663) (lf 14027399305) (lf 1117027413064843444) (lf 53330676293663)) (node (lf 15637881001) (lf 133605092909203) (lf 123154966773776) (lf 15637881001)))) (node (node (node (lf 2617319431) (lf 11879686315) (lf 48384350666774) (lf 128653061865496)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 15101296800) (lf 117659421818926)) (node (lf 87421711769747) (lf 1433759) (lf 925803) (lf 16241279054)) (node (lf 106113677893777) (lf 14027432139) (lf 3350935) (lf 106113677893777))) (node (node (lf 92919001391241) (lf 11879702695) (lf 66526963769417) (lf 126454307012636)) (node (lf 14161240211) (lf 35737953558569) (lf 1941733) (lf 15033172022)) (node (lf 3394471143134332141588) (lf 680003) (lf 132506990739664) (lf 131956025983066)) (node (lf 10773348927599370633250) (lf 53331750412361) (lf 3293509) (lf 10773348927599370633250))) (node (node (lf 13624500363) (lf 97318524493969) (lf 120960977551514) (lf 126454441230366)) (node (lf 47832447049751) (lf 864792845361676440) (lf 136904835915977) (lf 126456320278586)) (node (lf 10671579287) (lf 127008023044231) (lf 134156727763122) (lf 128658296356966)) (node (lf 783718705347707014) (lf 63228026200147) (lf 83572547584016) (lf 783718705347707014))) (node (node (lf 96216999387271) (lf 63225878470707) (lf 123709890928797) (lf 14631067738)) (node (lf 101715094462601) (lf 33539064438813) (lf 129758144512202) (lf 639043)) (node (lf 35736342732817) (lf 50033081294923) (lf 66528238960696) (lf 35736342732817)) (node (lf 58827831894059) (lf 1089990970819895442) (lf 133050571571216) (lf 58827831894059)))) (node (node (node (lf 10134610055) (lf 12685025453) (lf 118211594469526) (lf 86871887822876)) (node (lf 7674638256168252833928) (lf 16443187381) (lf 1859683) (lf 15369355310)) (node (lf 120407060603027) (lf 292766964886405152) (lf 876647) (lf 14362124374)) (node (lf 123705863905425) (lf 14832771277) (lf 3195173) (lf 123705863905425))) (node (node (lf 900812294115631238) (lf 35737416622125) (lf 1794139) (lf 136349911810076)) (node (lf 86321931657363) (lf 66524279136281) (lf 128108608643239) (lf 15704342582)) (node (lf 103914386186381) (lf 1745097) (lf 132506722107568) (lf 126458870415456)) (node (lf 1417385) (lf 132506252353741) (lf 3309923) (lf 1417385))) (node (node (lf 86321394720907) (lf 132503030849681) (lf 6510321755) (lf 136350046027806)) (node (lf 118208171548823) (lf 32989308665898) (lf 132506789159081) (lf 136351925076026)) (node (lf 18144022470673) (lf 5436416071) (lf 8121131093) (lf 131957099724906)) (node (lf 7046897705) (lf 102158438020455122562727954) (lf 95667175669776) (lf 7046897705))) (node (node (lf 783713206245908614) (lf 133603213615283) (lf 1008927827197264028) (lf 15704809578)) (node (lf 828750302635278484) (lf 4362575917) (lf 129207784521898) (lf 827459)) (node (lf 53328528744465) (lf 120410282221707) (lf 136905574121656) (lf 53328528744465)) (node (lf 129205167038635) (lf 5973385237) (lf 10939990040) (lf 129205167038635))))) (node (node (node (node (lf 1138823) (lf 6862972516324592599178) (lf 16443482325) (lf 10201096216)) (node (lf 79724190736521) (lf 1089973376418857106) (lf 53332488683600) (lf 16643981347)) (node (lf 32437673631771) (lf 106115557073053) (lf 132507057873069) (lf 14630469710)) (node (lf 123705863954589) (lf 128656552321162) (lf 7785513052) (lf 123705863954589))) (node (node (lf 13356032135) (lf 15906218125) (lf 53332287348809) (lf 105563585773596)) (node (lf 10403094675) (lf 30790016974886) (lf 1089999767986790562) (lf 136351119769646)) (node (lf 120407194820747) (lf 12953559225) (lf 647215) (lf 133055269191766)) (node (lf 417827) (lf 8707854109071898132620) (lf 3211569) (lf 417827))) (node (node (lf 11476770955) (lf 62126769446957) (lf 50033282596890) (lf 105563719991326)) (node (lf 954862087519248530) (lf 106115288703129) (lf 127008761233574) (lf 12482797626)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 63779392602162) (lf 15436914790)) (node (lf 1876149) (lf 132505178546321) (lf 3244397) (lf 1876149))) (node (node (lf 918828891648401546) (lf 132504104607913) (lf 6510321693) (lf 12482723875)) (node (lf 963857191810515078) (lf 12550824091) (lf 1925227) (lf 123158187999296)) (node (lf 53328528793625) (lf 15638012103) (lf 136905641074869) (lf 136355683172466)) (node (lf 11879653513) (lf 120410819158163) (lf 9664315408) (lf 11879653513)))) (node (node (node (lf 1335435) (lf 3288702989) (lf 1761367) (lf 123155503644696)) (node (lf 114908697043081) (lf 7852236853) (lf 123709890896033) (lf 105564793733166)) (node (lf 32437673615371) (lf 1581215) (lf 1080994218402152620) (lf 15435874382)) (node (lf 88521223381137) (lf 7315529805) (lf 3162371) (lf 88521223381137))) (node (node (lf 40133852274697) (lf 3154468903) (lf 66526426882073) (lf 119857237147676)) (node (lf 12013723795) (lf 1515577) (lf 958565) (lf 639030)) (node (lf 8043618172539944263826) (lf 869298094524989600) (lf 132507057856721) (lf 15369715802)) (node (lf 1466531) (lf 360331405865566222) (lf 3195205) (lf 1466531))) (node (node (lf 13624270987) (lf 91882494582086001678942224) (lf 120960977617098) (lf 119857371365406)) (node (lf 47832447000599) (lf 136902151184553) (lf 136905372803303) (lf 123157785346106)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 133605898215603) (lf 16242221170)) (node (lf 127005338443943) (lf 1080978823225868432) (lf 3252619) (lf 127005338443943))) (node (node (lf 87420906365067) (lf 1466419) (lf 123709890977949) (lf 1335374)) (node (lf 84122774184073) (lf 35738222026781) (lf 130307900334251) (lf 131954281152576)) (node (lf 18143888220177) (lf 15638012041) (lf 2039929) (lf 18143888220177)) (node (lf 15637749897) (lf 133605361344659) (lf 15369109520) (lf 15637749897)))) (node (node (node (lf 10134560903) (lf 12684992683) (lf 47834259308566) (lf 131951596797976)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 123709823778976) (lf 119858445107246)) (node (lf 87421711769739) (lf 105565599940766) (lf 925799) (lf 16643981390)) (node (lf 123705863938193) (lf 14832738507) (lf 3178773) (lf 123705863938193))) (node (node (lf 110511187435657) (lf 11745452199) (lf 53332287234073) (lf 128653330300956)) (node (lf 14161436819) (lf 35737953558553) (lf 2007269) (lf 827446)) (node (lf 3394471143134332141580) (lf 811075) (lf 132506990739632) (lf 136354072559706)) (node (lf 1384611) (lf 62128917192783) (lf 3342661) (lf 1384611))) (node (node (lf 7453250302387237781643) (lf 132503030849705) (lf 120410617757850) (lf 128653464518686)) (node (lf 87421443301523) (lf 1116998273120764072) (lf 136904835915945) (lf 128655343566906)) (node (lf 720663361889681550) (lf 117661167575174) (lf 133605831098546) (lf 131956831289446)) (node (lf 1035923583015338118) (lf 63228026216531) (lf 85771570872336) (lf 1035923583015338118))) (node (node (lf 96217938927759) (lf 92487031301390908245950482) (lf 123709890863261) (lf 15033720928)) (node (lf 101715094446217) (lf 4094124077) (lf 129758144512170) (lf 14362001475)) (node (lf 53328528777233) (lf 58829979639883) (lf 66528238829624) (lf 53328528777233)) (node (lf 90068884478223274941366282) (lf 1744981) (lf 136349106503696) (lf 90068884478223274941366282)))) (node (node (node (lf 11208351879) (lf 11879686285) (lf 14430126230) (lf 10940022812)) (node (lf 1204243) (lf 12685058197) (lf 106993846205060452603936802) (lf 126455514972206)) (node (lf 102814874558603) (lf 35738154893360) (lf 876623) (lf 15369683030)) (node (lf 123708011454617) (lf 15906513101) (lf 3227941) (lf 123708011454617))) (node (node (lf 900812294652502150) (lf 35737416622121) (lf 51133398278171) (lf 10940039198)) (node (lf 117108257235091) (lf 35737953542169) (lf 127008828350631) (lf 16107044918)) (node (lf 103914386137229) (lf 1876169) (lf 1990771) (lf 128657893703776)) (node (lf 1482921) (lf 123709085556881) (lf 3342691) (lf 1482921))) (node (node (lf 95118293049483) (lf 106114751766673) (lf 53332555816989) (lf 11677319203)) (node (lf 118207768879239) (lf 32989308665882) (lf 136904835670185) (lf 12885450816)) (node (lf 35736342749213) (lf 5973352521) (lf 112434528969722038816768052) (lf 133056611369066)) (node (lf 11879653543) (lf 120410953392339) (lf 9664118800) (lf 11879653543))) (node (node (lf 783713206178758790) (lf 133602810945683) (lf 995415378645057692) (lf 16107044899)) (node (lf 828746454143238280) (lf 4362575901) (lf 1941613) (lf 15435874371)) (node (lf 53330676293657) (lf 129206375243915) (lf 16712106168) (lf 53330676293657)) (node (lf 129204227498123) (lf 7852433429) (lf 95667712540696) (lf 129204227498123))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 14832803989) (lf 10201186328)) (node (lf 97316511015053) (lf 3825639475) (lf 53332488683552) (lf 16644333688)) (node (lf 50029859676187) (lf 864795044787683500) (lf 130307900154029) (lf 15033172046)) (node (lf 123705863954585) (lf 1679437) (lf 7785513020) (lf 123705863954585))) (node (node (lf 7305658333200028598407) (lf 8707709976289488486540) (lf 66526963769431) (lf 10469531676)) (node (lf 12013707411) (lf 30790016974870) (lf 827491) (lf 12482723894)) (node (lf 120409073868947) (lf 12953526449) (lf 1974385) (lf 136353804124246)) (node (lf 811043) (lf 5436465227) (lf 3162419) (lf 811043))) (node (node (lf 13624254603) (lf 35737416572945) (lf 121510733439179) (lf 10603749406)) (node (lf 1237015) (lf 136902151184565) (lf 1908841) (lf 12482887738)) (node (lf 8117414157133615939732) (lf 1630279) (lf 63228495937586) (lf 15705350250)) (node (lf 1026919682631073954) (lf 132506252353681) (lf 3309933) (lf 1026919682631073954))) (node (node (lf 918828892453732493) (lf 132503030800529) (lf 6241755165) (lf 12483584058)) (node (lf 1253401) (lf 102816351084699) (lf 7315742795) (lf 15369502784)) (node (lf 35736342749201) (lf 13490512009) (lf 1117027414004498644) (lf 35736342749201)) (node (lf 15637815465) (lf 133605361377491) (lf 117657408552976) (lf 15637815465)))) (node (node (node (lf 1335443) (lf 7315267629) (lf 48384350765126) (lf 15369175064)) (node (lf 114909770817677) (lf 12416622771) (lf 15101296848) (lf 11677491246)) (node (lf 50029859659787) (lf 1532079) (lf 1067481769849749676) (lf 15704342606)) (node (lf 106113677893785) (lf 5436448781) (lf 3187075) (lf 106113677893785))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 66526963769429) (lf 123155772080156)) (node (lf 14161207443) (lf 35737953558581) (lf 1876195) (lf 14362001462)) (node (lf 8043618172539944263818) (lf 581699) (lf 132507057856689) (lf 126458467762266)) (node (lf 1859747) (lf 1712209) (lf 3227973) (lf 1859747))) (node (node (lf 11476885643) (lf 97318524526737) (lf 990912328639266970) (lf 123155906297886)) (node (lf 47830836371475) (lf 136902151184537) (lf 132506789404873) (lf 12483076154)) (node (lf 1302559) (lf 118210990497927) (lf 134156727894226) (lf 16643981413)) (node (lf 127004935774343) (lf 1728595) (lf 3187075) (lf 127004935774343))) (node (node (lf 96216999387275) (lf 63225610018867) (lf 121510733455517) (lf 14362632278)) (node (lf 101715094462613) (lf 4362575931) (lf 130307900137643) (lf 133053792796736)) (node (lf 35736342732825) (lf 1044949476249747592) (lf 66528305946681) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 981902380739747986) (lf 126453501706256) (lf 8560118009301034123400)))) (node (node (node (lf 11208302727) (lf 11611234445) (lf 118211661586583) (lf 133051108442136)) (node (lf 7674638256168252850316) (lf 12685090997) (lf 15101198496) (lf 123156980039726)) (node (lf 120407194837147) (lf 1581121) (lf 925775) (lf 119861129461846)) (node (lf 123708011454621) (lf 15906480331) (lf 3277077) (lf 123708011454621))) (node (node (lf 110512261177481) (lf 792729753094504590) (lf 66526963769369) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 1892455) (lf 1876022)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 1085497268139327664) (lf 15033213024)) (node (lf 1417379) (lf 53331750412305) (lf 3162451) (lf 1417379))) (node (node (lf 15944059559947) (lf 106114751783057) (lf 1810525) (lf 131951999451166)) (node (lf 118207768879251) (lf 1531963) (lf 136905372803273) (lf 131953878499386)) (node (lf 1318945) (lf 126457260597382) (lf 2007157) (lf 133056342933606)) (node (lf 3825606697) (lf 63227757748243) (lf 86871082516496) (lf 3825606697))) (node (node (lf 711647915559436422) (lf 92487031319405306755432466) (lf 1008927827197329612) (lf 1876131)) (node (lf 6789122479188201341064) (lf 4094124061) (lf 1062978719843958954) (lf 14630469699)) (node (lf 53330676293661) (lf 50033081278475) (lf 66527433523256) (lf 53330676293661)) (node (lf 129204361732267) (lf 6241853525) (lf 85772107743256) (lf 129204361732267)))) (node (node (node (lf 13355835527) (lf 15906250925) (lf 14430027926) (lf 95667980976156)) (node (lf 3422724115) (lf 16443220149) (lf 133606435250403) (lf 128654538260526)) (node (lf 120407060603019) (lf 35738154893344) (lf 876591) (lf 126458199326806)) (node (lf 123708011454609) (lf 14027432077) (lf 3309861) (lf 123708011454609))) (node (node (lf 2885902347) (lf 35737416622097) (lf 50583642456138) (lf 95668115193886)) (node (lf 99516339658901) (lf 66524816023605) (lf 127558852821190) (lf 16241279030)) (node (lf 121506572181645) (lf 1745101) (lf 64329148424243) (lf 131956428636256)) (node (lf 1876137) (lf 132505178579089) (lf 3211625) (lf 1876137))) (node (node (lf 95118293082253) (lf 132504104607917) (lf 6241869853) (lf 11678277678)) (node (lf 118208171532435) (lf 32989308600346) (lf 8855486620552901755048) (lf 12885540928)) (node (lf 53328528793629) (lf 7047159881) (lf 136905641320661) (lf 136355146301546)) (node (lf 12416524455) (lf 133605092925651) (lf 102264245534736) (lf 12416524455))) (node (node (lf 1187857) (lf 133603213598867) (lf 1008927826794610844) (lf 16107462768)) (node (lf 828750302635278472) (lf 103916399665309) (lf 7584194667) (lf 15704342595)) (node (lf 53330676293649) (lf 129207314768011) (lf 136905574121656) (lf 53330676293649)) (node (lf 129205167055019) (lf 14832804051) (lf 10200989720) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c323b3c3e70831 0x1a723b4c5150a2e 0x1a823b5c7550a32 0x1dae3b585150a46) (w 0x1d0a3b6c23f0645 0xc823b7c73b0992 0xadc2b9477185da 0x1dd624f84be8ee7)) (q (w 0x138a3bbc16b0915 0x1524279477983c2 0x1df612083228ef7 0x190a3bfc2ed0c6d) (w 0x15c23c0c63f03fe 0x37420f4783898e 0x5ac0b385ea8f0b 0x6b413f80108f0f))) (q (q (w 0x169e2e785a68f13 0x9d60d982750b32 0x15aa3c5c2ef0639 0xd8c20f478d8536) (w 0x1e4626485768f1f 0xc7a3c9c28f0501 0x1e5e0b5879585de 0x1e66186830b0c7d)) (q (w 0x125a3cdc1910c9d 0x19cc008479d8782 0x19a633480108ce7 0x4233ac6750021) (w 0x2c09646678cce 0x19dc008412d825e 0x9b416e412f868a 0x1e7e13982aa8cef)))) (q (q (q (w 0x1c9a331c6630021 0x1e8637086af056e 0x1acc35784270d81 0x1e9616781008f47) (w 0x1acc37282b70e85 0x1c7433781c68f4f 0x195c28b86488cdf 0x1eae28b86de8f53)) (q (w 0x164c2d047ad8dda 0xa2c2da85938366 0x2bc228428b866e 0x1ebe18886a68b43) (w 0x420ffc1ff09f1 0x127c27a47b18162 0x1ed61ea84408f67 0x1ede39184cd0e3d))) (q (q (w 0x1ee634e84cd0d41 0xa7420381410189 0x194c29086488f77 0x192428e86548f7b) (w 0x1f0617e861e8f7f 0x1a343e1c5250dbd 0x1f1e32f80108f8b 0x1f2638185210e3d)) (q (w 0x153a336c66d0021 0x10723e5c4af096a 0x78429d47cd87c2 0xda427047cf83ba) (w 0x15ea3e8c5390a6a 0x1a823e9c4b1096a 0x1a7a3eac75b0a3e 0x1f563ea85190a26))))) (q (q (q (q (w 0x1f5e02884f90949 0x1f6634984270d49 0x1f6e34b851f0e79 0x13e23eec4cf06dd) (w 0x14423efc2150446 0x15d23f0c4b3073a 0xbf418f47e38ab2 0xbdc0f982de8fcb)) (q (w 0x1f9e216857483e7 0x2423f4c27305b9 0x14d23f5c0450096 0x78c13547ed89fa) (w 0x1fc621b85748fdf 0x143a3f9c1eb06dd 0x173c2c647f58966 0x6cc00185990fef))) (q (q (w 0x1fe62ac865a8b33 0x16223fdc2390a71 0x163400147fd85ee 0xaec3f8458d8b1e) (w 0x1fc627f858a8b1f 0x15123ffc5570b0d 0x9cc16d48018ab2 0x201609186749007)) (q (w 0xc82403c1570641 0x72415448098472 0xad415b86189017 0x1a2415b868c901b) (w 0x204615d8574901f 0x162a409c2bb0bf1 0x12bc251481589fa 0x14427d44a3835e)))) (q (q (q (w 0xda41e54817809e 0xc8a40cc5350a72 0xbb418f481b856e 0xa9613982a4903b) (w 0x151a40fc2b70c89 0x324153482184e6 0xa9a412c2bb1047 0x98c048482784e6)) (q (w 0x16ac2e785b69053 0x173e15d86f08b6f 0xd12415c3e708a9 0x11ac226482d88d6) (w 0x20c617b8624905f 0x20ce01080250835 0x155c2ac85790de1 0x20de1f4841c906b))) (q (q (w 0x14cc29c81e709c1 0x112e225841c89c3 0x11423fdc4fd0ff5 0x13f42c24839872a) (w 0x20f61ff83449077 0x15e42c0829b0ad1 0x2106059841c907f 0x1512416c4691059)) (q (w 0x544249484384e6 0x15f40f584de82a3 0x74c26044df8af2 0x17ee2fd8010908b) (w 0xcdc00187f70b55 0x1fde14f856a8b57 0x211e20e83ff0925 0xd120dac1b50021)))))) (q (q (q (q (q (w 0x12d441f48498782 0xe6c249484b8af2 0xad42fe484d892e 0x117c2c5484f8d12) (w 0x128625784a090a3 0xde0df80370689 0x11e623c833f08f5 0x153a23dc3e70839)) (q (w 0xf8c2288853880a 0x215e236845090ab 0x21662bc81eb0af9 0x115242dc457090d) (w 0xbbc16e48399072 0xac16180ea90bb 0xdcc1bb85aa8057 0xdde24f854e8587))) (q (q (w 0xe122d5c10505bd 0xe16228844d00a2 0x123c24981950799 0x143a42fc33f0676) (w 0x105c205450f8742 0x218e132853490c3 0x110a432c4cd0a75 0xeec42448678222)) (q (w 0xdd408384429093 0x14cc10f850e90d3 0xedc245450f8a76 0xd141ee838290d7) (w 0x174c0ad85f690db 0x21c622d844290df 0x138a439c1e90075 0x158c2af81c70a0a)))) (q (q (q (w 0x21de22e848690eb 0x122a43cc4d10981 0x116c243487b8766 0xbac0a5861e90fb) (w 0x21fe2c2858708be 0xcda440c5210d39 0xbc07b45b58b6a 0x14440e788789107)) (q (w 0x942604879838e 0x21e40dd8875097e 0xcfc24f854f0ac6 0xbbc0be831e910b) (w 0x22261d78488910f 0x1a2a445c52d0af1 0x1e22446c68d05de 0x1484348488f8406))) (q (q (w 0x2c10248918d3a 0xd5c20c48938502 0x11c028887e912b 0xbdc08482dc912f) (w 0x1064011841c9133 0x2276088885c9137 0x223244fc2ad0ae5 0x223631f87990622)) (q (w 0xa02450c42d1021 0x225c27d48a3911e 0x107405680111146 0x197c34d888509fa) (w 0x101420485630aae 0x224424f854f0aaa 0x6ec43a8844912f 0xd5425f4845893e))))) (q (q (q (q (w 0x211428881c709a2 0x221419f8695112e 0x153c2b1865f0d36 0x1ec2422c891093e) (w 0x211442a844d00a2 0x22142a78555080a 0x1a6c32f8891093e 0x211644d88948f63)) (q (w 0x1ec41a285030ed5 0xe8424748758d36 0x223c4494885873a 0x135425f84c1004a) (w 0x13ec14a81c70ad6 0x21d424f854f0aaa 0x1ec41a283970a0e 0x11023d8c69b0cbe))) (q (q (w 0x77c2c048758222 0x13ea449c4d50982 0x16bc19b4895840a 0x130401283548b5f) (w 0x131c451c4bf112f 0x1a8428b8690914b 0x12fc3bc84c4914f 0x22a626685788ef3)) (q (w 0x131244ac3831129 0x2254002835503a6 0x228c26881c704f6 0xf7c2008551093e) (w 0x1414281834507c6 0x1ec434d865f114e 0x10fa3d8c891093e 0x6742fe489588b6)))) (q (q (q (w 0x22ae344880f0576 0xb82456c7e50d19 0x24a457c68b0222 0xde441748b1805e) (w 0x16ce2d98336905f 0x153c2aa82950ad5 0x107406b85fc9167 0x16dc19b48b5886e)) (q (w 0x1a3413485da8b6f 0xa9a45bc16b02d2 0x4a422a48b981a6 0x22f608484429177) (w 0x9b40f882e3115d 0x1a2c44682da915f 0x9b40f882e3115e 0x102e060840a915f))) (q (q (w 0x13d427980530705 0x23060698688917f 0x114405882e70501 0x1014029865f0706) (w 0x153c2aa8295067e 0xe541c9848e9187 0x1a6c4618345118b 0x22443d9849f09e6)) (q (w 0x1f643c148c38f62 0x4444d86a51146 0x155c32f88550162 0xe0c2a7855f0aaa) (w 0x197e34b833f00a6 0x1eca3c1c8af0d29 0x1ec424f84f30cbe 0x1e0a32fc8c31122))))))) (q (q (q (q (q (q (w 0x1a6c32f834506f2 0x1ecc24f855509e6 0x14ca32fc7b11122 0xad41914783899a) (w 0x12860d784a0915f 0x7520e9c1a903a5 0x12d42b341d58352 0x15a625a85688acf)) (q (w 0xa0a252c1af0949 0x6ac1024283835a 0xa160d68284840b 0x1e32140c1ad0501) (w 0x12d42b5478d896a 0x138e25884e28ad7 0x142a288c4b30a21 0x12cc286450b8966))) (q (q (w 0x1e4e0d687928a1b 0x7d23fbc4050fed 0x12a426541f58346 0x1576256855c8997) (w 0x140213bc1a504ed 0xccc1ed45018956 0xf6619983d887b7 0x1f320d3c1a70939)) (q (w 0x69413a449d81ae 0x9d6239885e834b 0xb0a3ebc1af0fad 0x2443c42c38662) (w 0xe2c8800290bf 0x6ca2c8c59b0365 0x167c0d9459b8b3a 0x16762d683368367)))) (q (q (q (w 0x164219bc5b1066d 0x17442ce45918ba2 0x166e2e6859a8b3b 0xcda2cfc5cd0b5d) (w 0x16e42d943378b92 0xe2d480028b5b 0x420d4c1a90021 0x6bc00841b98372)) (q (w 0x6ae0d58010835f 0x420d6c1ad0021 0x18f400841b7836e 0x16be33c80108b53) (w 0x422d8c6830021 0x187400845b38cfe 0x172634380108b73 0x422e6c67b0021))) (q (q (w 0x240e340118bb2 0x3600681c68013 0x69a007c00f038d 0x12920d3c4a7066a) (w 0x12d43fb41c7895e 0x129e02787d6894b 0x217a2e8c16910d5 0x108c2d645d98966)) (q (w 0x97c10244238856 0xd141f183828c3b 0x704140463d80a6 0x19e605a82e3040a) (w 0x197c3d988c50c79 0x1ec424f84f30d36 0xd4c1f7463d9122 0x1a7a33dc0b5035a))))) (q (q (q (q (w 0x240d6467f8a36 0xb043f24683801a 0x1f5e1d085388d0f 0x1fde1f780b50aa1) (w 0x214a42fc2ef0641 0x10042aa485387fe 0x1474348486b8aa2 0x147434f48798d3e)) (q (w 0x1fd231ec63d1123 0x230e299853b043e 0x164a31ec63d0d21 0xbdc42848c785f6) (w 0x23262af88a890a3 0x2292465c45f10d1 0x243e348a58936 0x154a466c00d001e))) (q (q (w 0x133428748cf879e 0x1334404853a91a3 0x2306460879891a7 0x187c17781210d15) (w 0x162246ac7e5063e 0x1a2a46bc68d0f82 0x235c18488d98ffa 0x150246bc61f08ae)) (q (w 0x156446b48db8936 0x1a6c1a284730d4a 0x22b246bc63d0d46 0x22fc33f48ad8652) (w 0x128c34e84691116 0xd14202863d1152 0x55c456467f8d36 0x15f4156867f092e)))) (q (q (q (w 0x101445384730c3e 0x19fe46b869b068a 0x10b4445c0cb0821 0x6142fe863f115b) (w 0xbf42c448d78322 0x156446fc45f11bb 0x156446f868c91c3 0x238e064882691bf)) (q (w 0x17f434488ab0d16 0x23960ce87990612 0x13ec473c2190a21 0x23ae33f849291d3) (w 0x10b40c5888b0c7d 0x14b4451488b8bfa 0x155c2a048ed917e 0x16b42e048ef8936))) (q (q (w 0x1504452857091e3 0x15644088688914b 0x34406782c291e7 0x41c22283ab082a) (w 0x61c0c8863f0c3e 0x1a64216842b0bfa 0xeac20740d18cba 0x18fc30f8107088a)) (q (w 0xb0e06881870322 0x17f420880cd0d11 0x1a441ea80d10586 0x187c40787e481a3) (w 0x55c0ce81910d1a 0x14042d685c68587 0xdcc3f2c2110857 0x232c22185890b0a)))))) (q (q (q (q (q (w 0x187c31f810708be 0x1a3c34c81970316 0x132c1b988f091eb 0xc8c1238573075a) (w 0x12dc0a8863f00d6 0x106420e8845068e 0xd141fa868f0d32 0xebc34885270d36)) (q (w 0x19fc24783c70bb6 0x156447a868d0582 0xb0c2fe81570a4e 0xfd40688693079e) (w 0xd1431e86a30d22 0x31c07543738d36 0xdcc0168439083a 0xf3c16185fd0582))) (q (q (w 0x176c472868d02ae 0x344349848f078e 0x19fc34d834507ea 0x1102016c63d0d46) (w 0x187c068c10708be 0xb0e0c381910c7e 0xdce2c885bf0995 0x15cc121824705f2)) (q (w 0xb042908323063e 0x55c32e86990ab2 0xb416185fd0a4e 0xf1c2ed88e50d1a) (w 0x1a8c33f8691091e 0x10e4479465d8c7a 0xb416185fd0cba 0x229c475863d0d46)))) (q (q (q (w 0xf3c207402d8d4a 0x226c05587c68587 0x11440288439883a 0x23c61ee865d889a) (w 0x235247ac5170d41 0x19fc24981571156 0x1a8c22888e50d1a 0x22ae33f84930c7a)) (q (w 0x23ca445c19d1115 0x16ea472c5fd085a 0x22940d384670846 0x156420685410b12) (w 0x147434e868f0d32 0x222c34682fd0a42 0x64430f863d0d46 0x22ac1e788e50d22))) (q (q (w 0x19fc249863d0d46 0x108c47886928847 0x1a9433f869b068a 0x1ff2016c02d0d2a) (w 0x23bc476442388be 0xf54290869d1152 0x1a4431e86a30d26 0x19fc2478695114e)) (q (w 0x13f443f4467805a 0x8e40dd80650a6a 0xb4c0d0800b0232 0x38c3468323062a) (w 0x226c156832901e2 0x10242b28581083a 0x22a426685570802 0x55c23385210d3a))))) (q (q (q (q (w 0x229c1e3869111d6 0xd1433f848f0d2a 0xc7a233c02d0d36 0x62c446868d109e) (w 0x119c0ab814f030e 0x1a320c5c87911d6 0x1144156832911aa 0x22a426684010b02)) (q (w 0x55c45385210d3a 0x19fc0c5802d11d6 0x62e348869b068a 0x62a194c5570af9) (w 0xcac46f4467909a 0x187c28b86a10a72 0x62c1d084750736 0x18f435186950d22))) (q (q (w 0x62c1dd88f48a83 0x1a943488541091e 0x294061446788ce 0x23322a0c14d0292) (w 0x16dc1ec45bb8d36 0x10fc1d3848487b3 0x76e0ed84ca8cff 0x1072427c3d50cfd)) (q (w 0x126c2a3487981b6 0x222e1e7843e90ff 0x1612452c2610b75 0x2bc1f948a78ab2) (w 0xd34455c41f0832 0xcb4263889e919b 0x5ac45b868d0a6a 0x16241088500913f)))) (q (q (q (w 0x171428042118b0a 0x235626784be916f 0x55c24448df869a 0x23ae24d854291cb) (w 0xbac2ac889f1119 0x15642c2858909fa 0x1714108488d8912 0x1a641d8889f8b3e)) (q (w 0x2232476c51d0d1e 0x1a842ac88ed11ca 0x1a9421784330a2e 0x239601081d2911b) (w 0x17142cf83d3087d 0xe9c1d983b10422 0x1a6424285590a3a 0x223428b86a50d1e))) (q (q (w 0x69e0d385428423 0x12fa108c45b0421 0xd3420f43d3869a 0x171624f88de8b3f) (w 0x1a7c35187b11102 0xd8c299488d8a3a 0xa8407e48ed86ca 0x5c13d85510f1a)) (q (w 0x134426282050b76 0x14cc1a980dd0426 0xe4c1f587c70a72 0x22fc32f837d067e) (w 0x1ecc24f85c509e6 0x1a7c44685210d3a 0x1a8c3ec843b0a3a 0x1a9421b85fd0422)))))))) (q (q (q (q (q (q (q (w 0xd4c3c2488d91ea 0x23ce134853a91df 0x220447bc49f1165 0x1a8c34d87b10676) (w 0x223433f83cf0422 0x127c34e48f99122 0x197c19c88bf0a42 0x19fc1e786a30876)) (q (w 0x223410888f91122 0x19fe24f84f28423 0xf6a108c45b0421 0x28620784130142) (w 0xf6e3d884cf0ee9 0xcec1a382c31165 0x1a4c34d87b107b6 0x147434f849f0fb2))) (q (q (w 0x2862db80a08f63 0x197a2dbc3a90766 0x223634d834507c6 0x1dd41f683510f8d) (w 0x223419d84cf1166 0x1ecc33f805306f2 0x1a7c34d849f0f62 0x76c2ba47b18a3a)) (q (w 0x76e2ce85bf0ae2 0x118c293868f0d32 0x2304346459d8ab2 0x114408b863f02d6) (w 0xf3c3ec86930916 0x1f64349840f0826 0x115c2ce83b30692 0x1a9435187d90d26)))) (q (q (q (w 0x1a543d884650c3e 0x118410885210d3a 0x15640ed459d91ea 0xf9c2e2865e8f63) (w 0x11441bf84389183 0xde42794439889a 0x20cc26148f98a06 0xdfc08d87c706a6)) (q (w 0x14da419c44d08a2 0x174410985db077e 0x45c090863f040a 0xde427c8453009e) (w 0x20cc1ee83450a06 0x1ec41ac8571098e 0x119423185590c3e 0x115c34786990d36))) (q (q (w 0x147434f88c10d46 0x148434e85170d42 0x84435284610d2a 0x47c3e343598b3a) (w 0x1746226845307d2 0x24a419c3030019 0xd343c248fb8732 0xde41bf83450f8e)) (q (w 0x23bc2e848fd8d36 0x10e447883e911fa 0x148428e869d0d3e 0x115c34a84650c3e) (w 0x1a941ac84370bfa 0x19721acc2110b3a 0xf44207443987ce 0xea41d983b10f62))))) (q (q (q (q (w 0x1a3c34c84850a42 0xd6428b86930d4a 0xecc29081da881f 0xb0c47b41db8762) (w 0x76e1d481db07ea 0xec40ed855b0b6d 0x1a9434786990d36 0x145c28e869f0d26)) (q (w 0x148434e840f0d46 0xde444641db8422 0x1dd41ed84cf0cfe 0xd640ed84848587) (w 0x131c479880e83b7 0xedc2ed85710aea 0x12142ac86a1075e 0x147434f88c10d46))) (q (q (w 0x1a5435085210d3a 0x47c23f43db8d4a 0xd3420c43f59056 0xd6428b83da881f) (w 0xc7a0edc21103b6 0xcec32f43db82d6 0x187a2adc69b11ee 0x115408f812911b2)) (q (w 0x22d444d87c706fe 0x236c46f45718ab2 0xf7444f8387068a 0x1a6c2728571079e) (w 0x10bc219868f0d32 0x22442ac85270d2a 0xfd21c3c8810d46 0x197c1bf83390676)))) (q (q (q (w 0x226c3e3889107ce 0xe1c1f38439116a 0x1a543ec83590902 0x76e35281db0422) (w 0x23d2108c2150409 0xdfc22941db83b6 0xe1e14a828086b3 0xfd626283650981)) (q (w 0xc7a217c3b50915 0xe5445f4439855a 0x107a2b8c49f0cfe 0xc24346459d86a6) (w 0x114c05983f08b6f 0x11ac1bc882f07e3 0x212424745d1867e 0x197619d869b0bb7))) (q (q (w 0x76c34b802d11ea 0x11b43fe861e805b 0x1a5c352855908ae 0x1a5c2e8802d03b6) (w 0x1a5a016c6a303b6 0x124a32fc1db08ce 0x1a4c34a83d511ae 0x187c35281db0d2e)) (q (w 0x1a9434a85590846 0x110416c85888847 0xf5421184570a8a 0x1564349802d0d2a) (w 0x1a2c44886a50d46 0xb6632e863c805b 0x108e47a81db0d2e 0xbdc161881511d9)))))) (q (q (q (q (q (w 0x115c448863d1102 0xb4211846d0c3e 0x23d434581db0d2e 0x187e46b84968847) (w 0x1a4c352855b079e 0x18f419d869b1092 0xb64345c47d1102 0x18f419d84230672)) (q (w 0x224401681db0d2e 0xb661b8888a805b 0x108e1c1800b07dd 0x197a016c02d11e9) (w 0x76c34b818b0ba2 0x197434b465f9122 0x1f042db465d83b6 0x197422b846d0b12))) (q (q (w 0x1a8c2ac81db0d2e 0xb6016865f0d4a 0xf5432e861f08f9 0x1a8c349802d0d2a) (w 0x1a5c1e083390d4a 0xb632f833b03b6 0xfd41a887cf03a5 0xf04440849f0586)) (q (w 0x22440ed86970c7a 0x1a2c24742c3805a 0x18f41e0833b0672 0xb0c0ed8697005a) (w 0x62a016c8f51122 0xb0e24783c10776 0x16de19d83631155 0x23d230fc33b1199)))) (q (q (q (w 0x11ac161465d8586 0x76c34b818b08ce 0x107c3e788e48587 0x1a74267834d0986) (w 0xb416183c10a42 0xb647a81db0d2e 0x76e19d84d7107d 0xb0e238846f0689)) (q (w 0x239a233c4d3107d 0x197e27984fb0742 0x7d2345c88911a5 0x16720fac59b0b46) (w 0xed424445a381c2 0x12fc01281d28d1b 0x100441f46998982 0x1a62352c4cd1152))) (q (q (w 0x22941e547b19126 0x1f0629a853303c6 0xcfc2b2844d09d6 0x20fc2c086a50676) (w 0x1a6c26687b11152 0x148428b869d0d42 0x135c1a246a5805a 0x1a9635286948f8f)) (q (w 0x141c3ecc04f0409 0xf4a3fec4f309f6 0x101441f43d389a6 0x205626688a9101f) (w 0x2112417c02d0d36 0x20bc4404889907a 0x222e2818532905f 0x1a96352882f11e9))))) (q (q (q (q (w 0x16021f8c3f10899 0x46c228482f859e 0x1a963528890911b 0x227e19d8369107d) (w 0x220232ec65d0d49 0x11a4235818b08ce 0xb435286950cba 0x14142dd44678d36)) (q (w 0x16042b287c105a2 0x133445481db107e 0x148428b869d0d42 0x133441f446b8d36) (w 0x11ac34e86a1067e 0xb434d85210a2e 0x116c42784290bfa 0x11ae34b86a308ce))) (q (q (w 0x159419f883b0f81 0x22a441f85810aae 0x1a74350861f099a 0x1a4c34d85210a2e) (w 0x10ec34b845b08d6 0x15a2233c02d08ce 0xcc07f446b853e 0x1976109826a8b77)) (q (w 0xcfc41f84cd1101 0x119c34d81db0316 0x1ee20c5c8f5005a 0x2242233c5210a2e) (w 0x2124445418b8316 0x1a6e24f87b08d2f 0x1a2a350c3ed0aa9 0xe5c22646a585de)))) (q (q (q (w 0xe6c1a247b98742 0x20fe22b858a8f83 0x1a7a233c4670059 0x148428e869d0d36) (w 0xb6016818b08ce 0x153a0c5c05f0121 0x127c1e944678fee 0x1a7e1b4848e8d3b)) (q (w 0x16923fbc2190409 0xd12126c24d0b22 0xb4348484f8802 0x1a461618452805b) (w 0x162205ec0bd016d 0x9242c948818ab2 0xa1c0d24245848a 0x16b42e5855c834b))) (q (q (w 0xa1e14683f90493 0xf7c146c55f0a9d 0x162c143858487f3 0x222e1f5841c850f) (w 0x14ea34dc4cd0d35 0xa44140489183c6 0x22d62688862914b 0x2232460c3951079)) (q (w 0xb442c0488d87da 0x1042469c4d5119b 0x44c0aa48d787aa 0x236e06588d691b3) (w 0x1062472c3030285 0xb342c048e7888e 0x23c61cc8064859b 0x15ca3bcc49f0ef1))))))) (q (q (q (q (q (q (w 0x70428848f38f4e 0x2bc0d448f58ad6 0x216c22948fd8042 0x1aec28e86ac90b7) (w 0xe3c1fd828a91ff 0x4d409981d7041a 0x4d608986628267 0x1b02106c5530d7d)) (q (w 0x127c27d428b8582 0x4d608a81348583 0x8362ab85590419 0xc821c7c4290915) (w 0x43400143fb8482 0xbe418f40038216 0x11cc1a2410b857e 0x34331410d88ea))) (q (q (w 0x188215fc6b7001e 0x1102480c47505fa 0x2415f445d88ba 0x240e29086ac857f) (w 0x3da482c23f10bd 0x2cc2264907852e 0x734260490988a6 0x243628185389217)) (q (w 0xc0c15fc6b7057d 0x2940a6490f860a 0x127c47440a58292 0x1e2435048e98cfe) (w 0x15842a846a18cc6 0xdd4221491184f6 0xb1416582be9227 0x245e055841c922b)))) (q (q (q (w 0x15e248cc2f70c35 0x245c228480f901e 0x106447e841e922f 0x202e40584c49237) (w 0x6b248ec3930795 0xffc3e0491f815a 0x153a22ac45508a6 0x15523e0c555070e)) (q (w 0xa542aa492187ce 0x1552491c3e70a9e 0x24961f389230502 0x74a493c1c90555) (w 0x24a625f84c503c2 0x3ea3b8c1730ee1 0x494402492b8176 0x24b61b48580900b))) (q (q (w 0x1fde27d87f709e5 0x1302497c34d0689 0x1642cc4931899a 0xe5c27d405780ae) (w 0x21f4371405989ea 0x19140b485e08b33 0x41431b49338dca 0x13d249ac6d70cae)) (q (w 0xd5449449378a0a 0xf8c1878383000a 0x24dc26f834507f2 0x1e4c0fd84fb00b2) (w 0x21642be828f0d06 0x153c05a85790962 0xc3c3b543f98aa2 0x7ec49b83f909a6))))) (q (q (q (q (w 0x15f414786830f26 0x2d42bc84b110b2 0x16c21fcc5510a9e 0x24e63a6800d0012) (w 0x1b4400680090ccd 0xf542a2493b801e 0x11241ff83f2927b 0x2400685a8927f)) (q (w 0x2506328800f0ca2 0x24006800f0cd1 0x21ac3c649438dce 0xe743fa49458aa2) (w 0x251e29a853b0feb 0xd524a4c3b70911 0x127c262494b87ea 0x253e24f84c0929b))) (q (q (w 0x3e24a8c3ff07dd 0x212429d40318062 0x25562ac871292a7 0x255e249884d08f9) (w 0x233a4acc49b0989 0xcec23e48cf8aae 0x226c071495b8672 0xf0c1a2495d883a)) (q (w 0x14b41e443bd877a 0x25024afc39d06d2 0x141427c49618432 0x25960fb893692c7) (w 0xdfc4b3c11f08a5 0x25ae19f83ca92d3 0x1f3a4b6c853091d 0x136c26084bf06c6)))) (q (q (q (w 0x25c601a80f892df 0x21ac1a249738332 0x25de266853492eb 0x19124bcc0510255) (w 0xf542a3497b8612 0x25f61e283448a8f 0xfcc455800706ad 0x260624f83f892ff)) (q (w 0x734140800b0fed 0x158444789411307 0x261624f854f0aaa 0x13024c3c8931281) (w 0xbac0a5498989aa 0x260c260498b8c36 0x864447894109a2 0x127c33f84fb11d2))) (q (q (w 0x263627186989307 0x155c07e88130ae5 0x7b432d849f0a9e 0x73426084c703d6) (w 0x14c24f8941040a 0x263e20e83549027 0x6ec0fb869906ca 0x29c05686411026)) (q (w 0x127c00380b504fa 0xcfc33d88b29027 0x14c328867b8706 0x52c48c4991893e) (w 0x153c2b182809233 0x26441bc834507c6 0x194440985a906a2 0xd12409c053093e)))))) (q (q (q (q (q (w 0x127c328837910aa 0x1e2417383510cf6 0x14c24f86511026 0xd5400383ee85cf) (w 0xd4c1f585a88cf7 0xd141bc867a9027 0x22fc1f685a89323 0x204c4c8833906a2)) (q (w 0x14c173855510d6 0xb9e24f865109de 0x264e1f6837f0b51 0xd4445984238846) (w 0x164328833b069a 0x263a4cac49f05ce 0x138a4c7c007015a 0x176445181bb126e))) (q (q (w 0x158c4c785a906a6 0x13d41bf83e30a9e 0x1644ca834510d6 0x263e24f865105ce) (w 0x16142c3845f1315 0xf7c2a785570812 0x14023805106aa 0x214c4c7864d0706)) (q (w 0x16427e8995068a 0x127c32882e709ea 0x153c2b1898285cf 0x127c19f886b07be) (w 0x262e0de898c9307 0x262c2b582810aa1 0xd544c183450a06 0x1400582010406)))) (q (q (q (w 0xb9c27d867f0ca2 0x260c459498b893e 0x127c32883531026 0x19ec459498385ce) (w 0x221c322467b893e 0x25b418582bb0c9e 0x81432080fd0bf2 0x9ec14782930c86)) (q (w 0x86447485d90a5a 0x21ac19f84fb0cfe 0x64011867b093e 0x262c4c188a306aa) (w 0xb9c32d849f0ca2 0x153c2b185d88033 0x1ea233dc33f07c6 0xd5433d834511f2))) (q (q (w 0x13ec33f82190ca2 0x19ee00c849f05ce 0x19ec415804f1305 0x127c17384fb0032) (w 0x804292863e8033 0x127c17384fb0c92 0x19ee1f688b285cf 0x17e421688110c81)) (q (w 0x1e3447e80a901fa 0x19ec23385571166 0xfd432582e70b52 0xcec1a6835106ce) (w 0x127c328865b0032 0x13ec10c89868033 0xce41a884230cfe 0x642b0855f093e))))) (q (q (q (q (w 0x19fc26a89608153 0xd144c888a300b2 0x127c32888130152 0x2a600c85610abe) (w 0x135426080251309 0x127c33f82191282 0x1e0c3d442e78032 0x1641738393072e)) (q (w 0x15842af8651068a 0x2462173c49f0032 0x88c2c2858708ae 0x7dc27a84fd044a) (w 0x261c24f81bb0d32 0x1e2405880a70c86 0xb9c26983510b52 0x155c2b080a90aaa))) (q (q (w 0xa02054c019093e 0x2a41fc42e7816a 0x1ec2054c019093e 0xd142698467861e) (w 0x1584140888f00b2 0x1424f86510abe 0xfe400c80a90016 0x108a33dc019093e)) (q (w 0x13ec02c8345069a 0x155405480050ca2 0x108e24f867b10d6 0x158421181fd130d) (w 0x64054867b0aa2 0x133c1a24019893e 0xce447440a98a06 0x24a2211c0a909c6)))) (q (q (q (w 0x6424f80050402 0x2d40e885a88cf7 0x24442a78551040a 0x74410247b18ac2) (w 0x154405a827b0b52 0x158c21148118a9e 0x13bc4a087b11022 0x13140f086510432)) (q (w 0x19ec00c8775093e 0xc243b986448847 0x155c3ba84c7040a 0x1ec440886410cb6) (w 0x64262867b0382 0x1e6c0a34813893e 0x42422b845b0c36 0x22842fc8445087e))) (q (q (w 0xfac059864d0c96 0x7443c085a91326 0xf3c32088130452 0x158c14f82a11166) (w 0x1ec4408865b0aae 0x127c26286510382 0x19fc1b8867b0032 0x1c49442a18846)) (q (w 0x7dc20083ef06e3 0x1dd40f082a11282 0x246c24f8019098a 0x15ac269834506f2) (w 0x1944173855110d6 0x7ec211867f0cf6 0x13140f082a11282 0xb9e00c8775093e))))))))) (q (q (q (q (q (q (q (q (w 0x15521b8c3710501 0x7dc0fd837105ce 0x13140f082a11282 0xa8600c8775093e) (w 0xb9e0e0830f0501 0x154417385190c7d 0x784271833b0ad6 0x195c00c8775098a)) (q (w 0x13d402c85110382 0xfe2173c49f0542 0x1dd426983450abe 0x127c15080590032) (w 0x202a173c2e70ca2 0x3f42fc82bb019a 0x13144948021002e 0x52a07ec64b0c82))) (q (q (w 0x7442d4804700a2 0x1934428861b01fa 0x153c32183df07c6 0x9ec148828f0526) (w 0x2504429886b0ac6 0x133449b80a90cb6 0x13140f0865105ce 0x13f427d80190eea)) (q (w 0x3f624f82a109ea 0x2a44a0827d10d5 0x13140f08651126e 0xa8427a80190eea) (w 0x1de2149c0fd093e 0xd12173c33b0abe 0xb9c459837189a6 0x1dd432880b50a9e)))) (q (q (q (w 0x127c15080590032 0x23d205ac29301fa 0x1544435834509a6 0x13d402c8293016a) (w 0x127c00c87750542 0x14409840198ca2 0x1b6c2168600816b 0x1b0421685fe81fb)) (q (w 0xa861b484e28527 0xb9e213842d0c19 0xb9c30c84290e85 0x1c6421b860885cf) (w 0x1c0a173c2e70e4e 0x2112211c6070852 0x250221fc41906ca 0xe1a31fc3050606))) (q (q (w 0xf7c20e854f015a 0x6432c438790d6 0x175c0bf864e8cf7 0x57c43b47818f0e) (w 0x97413182be8f0f 0x1ec623684928f37 0x202e1c9839d09f1 0xbdc408c10505b9)) (q (w 0x214605f81009027 0xc2c43bc5250d11 0x54c0a148878d5a 0x2fc42880f9052e) (w 0x35406c866282a7 0x23d6202846a911f 0x23c248cc0b3127d 0x1e0449948f1808e))))) (q (q (q (q (w 0x1a0e00786828f03 0x76a253c4af094d 0x12cc05441db867a 0x22ce3e588b28153) (w 0x9221ecc33307b1 0x6040a94249895a 0x1e4002807a82a7 0x1ee368893a80f3)) (q (w 0x606435856b0aa1 0x1142256c45f1101 0x127c44b493388ae 0xbdc44048978eea) (w 0x24fe1c983829277 0xd044a0c4b3117d 0x12cc29a4961895e 0xd5c20f49838962))) (q (q (w 0x261e0b88624930b 0x262e26083f509c5 0x17242d987910b5d 0x13cc02982048f23) (w 0x84c102498d89ea 0x263e3d9867f00a6 0x1442034c0690105 0x1d92041c4f500b2)) (q (w 0x1722264c7570992 0x1d44004800d001e 0x252e4a584c48eaf 0x38a4c8c5590e49) (w 0x15643a649938156 0x156449c47518ea2 0x24006800f0b92 0x3c0d745c98ea2)))) (q (q (q (w 0x1d462578009001a 0x15a24cac00f0351 0xa4c35744018802 0x26661f3854e932f) (w 0x114a4cdc3e71135 0xbf43f8499d8242 0x22ee1bf88ba8fe3 0x1f8a4cfc5090a71)) (q (w 0xf3c499442d885a 0x110446785888fc7 0x24ce440865a919f 0x19644d0c0190ca9) (w 0x13fc2ac85869347 0x26962ac88dc89ff 0x17ea46ec8dd0c05 0x24307800d001e))) (q (q (w 0x40c17049a78c1e 0x242e649a988a6 0x26ae3a3800f001a 0x26b600780090355) (w 0x3c00680090cd9 0x41431649af8e16 0x26ce26686989363 0x219a4d8c1111361)) (q (w 0x20f444d437586ea 0x34c0648608907b 0x3c00486748c13 0x10c0324867801a) (w 0x186a032c14d028e 0x1aba4dac1090222 0x32e30485ff0196 0x26de0b081650bd5)))))) (q (q (q (q (q (w 0x219a008c00d0021 0x242d748678e72 0x16be3a2800d001e 0x1d9a49cc00f1271) (w 0xd8c3b349b986ca 0x1d9c25c843e9377 0x20e44dc834510a6 0x107221fc3e708a2)) (q (w 0x58c18f49b9923e 0x18423b49bd856a 0x132a4dfc1470286 0xf5442149c186be) (w 0x270e26685809087 0x271625a84b10af1 0x271e292851f0e1d 0x26ba4e4c00b0501))) (q (q (w 0x125a4e5c2c905a2 0x87c04b49cd830e 0x11842d649cf844a 0x231e17c88c693a3) (w 0x274e23184610b69 0x21ea4eac37f09f5 0x118c4e8487b8866 0xae4158859293a3)) (q (w 0xae602d81428563 0x217a4ebc1c10301 0x55c3e889d98472 0x1c74229849309de) (w 0x44438b846d0206 0x1f460f882ef05be 0x1c922bdc4cd0af5 0x15f43d048039006)))) (q (q (q (w 0x276e3708797055a 0x5ac17787a1063d 0x7344c449dd8dc2 0x1f244efc49f1313) (w 0x276c4ee85610cde 0x22da4edc72103ee 0x276c401459b8b36 0x7c437082ef0d5e)) (q (w 0x154424f87c8916f 0x16ac31549db8e42 0x1c7c28a87230fa2 0x16ae39081f105de) (w 0x262c42480a90a71 0x127c11a82310982 0x158c390871d0b56 0x192c37081bd0ac2))) (q (q (w 0x127c4ef81808b57 0x7dc2d5866f0f92 0x192c45b871913b6 0xbbc35788030e42) (w 0xc822d5c1f10dc2 0x14e2337c58b0ff6 0x147438147d1878e 0x16ae36485ab0ff7)) (q (w 0x18ac1ff84750689 0x55c0ae84930f3a 0xf6c38c871d063e 0xf6e2a982ef0c96) (w 0x15cc2c384c70fd9 0xf6c2ab878b0472 0x20a1edc72705de 0x145438f47ed93ae))))) (q (q (q (q (w 0xf6c39187ed093e 0x12621edc6e10f42 0x1ffc1fc471f877a 0x1f243d9849f09fa) (w 0x1c8437082ef07b6 0xe44294842a87b7 0x161c10783f706be 0x1e2c2ba85731102)) (q (w 0x1bd439387a11322 0x1c9437082ef0e36 0x155c47588a287ef 0x9cc26688a903b6) (w 0x20fc249442b8e4a 0xc7c3c581570a52 0x10ac39187970e32 0x13e2215c7c905de))) (q (q (w 0x161a38dc50306f2 0x1c8c19085290652 0xca6177816b1386 0x115c29488070925) (w 0x1edc2ab85890b0e 0xca438c85810afa 0x12dc1fb842b055a 0x1abc37082ef0f92)) (q (w 0xf6e1ed864b0653 0x125c24984730779 0x10ae2f3862b07ef 0x1b242d587fb07b5) (w 0x574215871887b7 0x1c740ab816b02ce 0x15e02b80808857 0x2062aa886b07dd)))) (q (q (q (w 0xf6a2d5c2b70f29 0x232442443db8626 0x18ae0cb84928bcf 0x15f2357c11105b9) (w 0xf6a163c561058e 0x10ac19043db8616 0x1b2437082ef0472 0xd8c29d47198c96)) (q (w 0x21541a284cf0eea 0x217424f810311f2 0x147428b87210e46 0x1abc38b87030f92) (w 0x1b84177826d0e3a 0xf6c32587190d92 0x1abe1de849687b7 0x1b241ed87fb0651))) (q (q (w 0xca618583130c96 0x12621edc21d0285 0xbb44084717878e 0x1c7626b89528e33) (w 0x10e2120c24110bd 0x1494381472185de 0xca619486938d26 0x1a62381c3c7092d)) (q (w 0x8ac152452f8a5e 0xbdc08287e8854b 0x1e2e065864a8e4f 0x1fa23d0c2cf0af9) (w 0x44446747b785d6 0x127c4a547c988b6 0x44433b87c88fdb 0x84c10f84f88cef))))))) (q (q (q (q (q (q (w 0x14ec28487c68f93 0xefc4be45098a72 0x25a284c5090f8f 0xf1429d47fb80be) (w 0x66c24947ff899e 0x11cc42484969007 0x204615b831e900f 0x20fe3ae851d0e25)) (q (w 0x1cd242ec2b70c41 0xc0415f48b788b6 0x21f4358494b85fe 0xcbc199841492fb) (w 0xacc12383229323 0x276e22d858893af 0x1ef2283c50709f1 0xfe200cc7bf0032))) (q (q (w 0x25da2a6c54b0a9a 0x104a4eec2230436 0x1c1a1a4c349084a 0x144c38849e18a4a) (w 0xdb401d49e38a3a 0x1494291870c86db 0xee4213876293cb 0x130a1dcc489090e)) (q (w 0xa2c2ff49e789aa 0x173c301428b901a 0x3342fc45cf901a 0x184a406c40d0196) (w 0x24da4f4c6070a3a 0x344d649eb83f6 0x27b606988d6935b 0x1a0a4f7c2b71171)))) (q (q (q (w 0x24e24f8c26104ce 0x146438849398e9a 0xdfc27c49f38a4a 0x18dc083873293eb) (w 0x1904408865a93ef 0x27ee11682e093f3 0x42431442ab8556 0x79c13541098e0a)) (q (w 0x16241c687e493fb 0x9843fd438d8b0a 0x8ae11582a88b0b 0x21f23f2c05f0291) (w 0xcc04847fb884e 0x280646389d293ff 0x46004800f0021 0x18ea501c2950d05))) (q (q (w 0x127c3ea4a0585fa 0xbac1134a078ed6 0x282e03081449413 0x2d61d280a50169) (w 0x283623780c10289 0x3ea507c4d10a75 0x16c0494a11817e 0x2d605a81489427)) (q (w 0x175250ac03301ed 0x18ea50bc17702fe 0xadc38a485d90ba 0xadc3ab4a198d5a) (w 0x3c2d94a1b857e 0x18a250ec00d0012 0x9cc2a34a1f82ee 0x288608a85cc8a8f))))) (q (q (q (q (w 0x288e29a8223128d 0x289618382210289 0x1892513c91d0f05 0x84c4d64a2982be) (w 0x262a0f3c1e71457 0x1a0c0404a2d83a6 0x28be0b4887c8103 0x28c60b581650c05)) (q (w 0x28ce0b5817d0bf1 0x20600787510101 0x3c00680090ce5 0x5940af85f68ce7) (w 0x17e40b8861a946b 0x1d2c50e4171946a 0x19ce3968672943b 0x2872008c5ed0021))) (q (q (w 0x17e251ac25d04d2 0x174a0bdc16902f6 0x5ee0bd85d702ca 0x28de0c9825d0659) (w 0x19ca51cc3031271 0x28da51dc3050606 0xc144194a37860a 0x28f610184fa9067)) (q (w 0x265600680091329 0xcb251fc193028d 0x18da520c18f1066 0x197c1f84a439026) (w 0x1c8a522c33f06f2 0x273a523c6150852 0x142e286850b073a 0x28d221fc4b1087d)))) (q (q (q (w 0xd0434b450d84c6 0xcf619e889e8d2f 0x1c72255c4ab0b35 0x6341fb459b8676) (w 0x1db60b3876c8e3b 0x142613081c30a11 0x25aa44fc8f91489 0x8644d6496b8676)) (q (w 0x82e10582da8433 0x188a256c2f70959 0x17524e7c6cb08be 0x21bc2fc4a3582c2) (w 0x195c0ac863690df 0x29261818866948b 0x28d2525c3030659 0x1bd251ac86f02b2))) (q (q (w 0x109c36649919322 0x148438846c98d92 0x235a3aac7690eaa 0x14843834769884e) (w 0x291430a4a4d8e76 0x293e0ac862e948b 0xef2528c3e70899 0xbac16f4847908e)) (q (w 0x2956207834494a7 0x1c3252bc3cf1089 0x5b42eb470d8a3a 0x21be51a886f0c36) (w 0x1d8c39184270e7d 0x1b2636486da946b 0x20a52cc2630659 0x28cc3224a5b8356)))))) (q (q (q (q (q (w 0x5f43004a5d9462 0x63415c4a5f8d86 0x2ec0c680f68573 0x28a6514864494c3) (w 0x50a4eac20113a9 0x14ac1914a63831a 0x5ac30d452b8916 0x1922514ca2902ee)) (q (w 0x194a532c6df02d6 0x16a2533c6e902d6 0x26122d4c66902d6 0x261620e83f30676) (w 0x6bc0dc81ad0301 0x1b4c29086c6835b 0x1c36386875294d3 0xde26d803706dd))) (q (q (w 0x1c3428d85210e1d 0x2c4059855489b7 0x1c360bb85b88a37 0x17823a9c85308ed) (w 0x5d650b862502ea 0x181a33bc2ef0ced 0xf7c20e4a1782c6 0x29b61ee884494d7)) (q (w 0xf32537c40301f1 0x12cc2994a71867a 0xdfc2264a738962 0x55c42f4a75870a) (w 0x29e6139880094ef 0x1e2a53dc0c7104d 0x5c0e9478b901a 0x130c1b787cf0466)))) (q (q (q (w 0x174a00bc4cf0a76 0x5e42ea480d82e6 0x37c4454a7d82de 0x203640685f69117) (w 0x106a52dc1b714b5 0x6bc52d441b869e 0xd66092835894b7 0x1d9a53fc28b0645)) (q (w 0x145c35e492f925e 0x124a541c6ad1503 0xf7c4224a85830e 0xb4c2c04a879192) (w 0x22a444984cd0aca 0x2a2e08684929513 0x209a546c3630831 0x127c3e04a8f819a))) (q (q (w 0xa040c04a91908a 0x3fc14c80c49527 0x29f440640c581f2 0x173e2e786a8901b) (w 0x1d6a1c0c3950701 0xc6a54ac9e30a2e 0x206c36d431b85de 0xc6e18d86a7152f)) (q (w 0xc6c53e81730bed 0x188a11fc28b047e 0x1b2c36386d51196 0x6c20f431b8c86) (w 0x21a431148cb803e 0x190c36586c70daa 0x19be177866e94fb 0x244a54cc28b063d))))) (q (q (q (q (w 0x5742ea4a9b936a 0xdd43a345d582ce 0x2124396870b0ca2 0x43426784da86eb) (w 0x115c1ba8a730a1e 0xbbc54c474788e6 0x18344db864e9533 0xadc3cb417b82f6)) (q (w 0x29965328706936f 0x2a7639e816b0dd5 0x179254fc16b0dc5 0x2a8638386df02fe) (w 0x195254fca9f0c99 0x5743164a9d953a 0x5643224aa38c9a 0x17da0acc6250c06))) (q (q (w 0x271c0164aa582c6 0x1e72554c313154f 0x11f2555c10d030a 0x15c424f83a110a6) (w 0x14e426c865c955b 0xe5434b84e109f2 0x12340c48341110a 0x21141ff895708fa)) (q (w 0xc34189895b155a 0x12bc4e28a928313 0x2aa40c48aab038a 0x3420c4c2d71116) (w 0x28642c084cd14ae 0x3460ae8795055a 0x1b7c18581f30059 0x18a4084870f01a2)))) (q (q (q (w 0x16aa068c7050c92 0x18d43af86bb02ba 0x19ba084ca9b0caa 0x2a1c1ba895702ae) (w 0x115c4ad80d10212 0x244c37541098312 0x256c06889b50212 0x1cc2084c4570312)) (q (w 0x256c06881090a3a 0xc2c55340d18312 0xc52068c0d10213 0x13e429c832b0462) (w 0x11f42468885072a 0x2ab442283ff12ae 0x62416b895b01a2 0x181c4de86ac81a3))) (q (q (w 0x434177879d0322 0x7ce38586490dbe 0x160412a856105a5 0x2a6426b859b0af2) (w 0x12340c88a73021a 0x166e257894086eb 0x1ba21bac15706e9 0x17141ba865d8a42)) (q (w 0x1cba1bac10d0f3a 0x166c1ba466f8a42 0x7cc16b831508ea 0x65c06881890e8e) (w 0x1d1c2cd810d0f3a 0x3460c480d108ea 0x62619c833b08ed 0xa2c50d80db1421)))))))) (q (q (q (q (q (q (q (w 0x162415685570afa 0x158445441f3863a 0x14cc10989fc86eb 0x11dc1d084f90a72) (w 0x29cc0c483ff1182 0x1a5e4458a908427 0xe6c1d089d90a71 0xb5c34b83ff08ee)) (q (w 0x1cbe55480d10312 0x8e43e4826703e5 0xe841ca82130a72 0x1a5c1ff84770736) (w 0x11e416b84570626 0xbbc55480d10312 0x1f120f9c72f02ae 0xc340f982138626))) (q (q (w 0xb5e292802c83e7 0x1a5e36f851d0dd5 0x1cbe398851d0e09 0x1cf23a3c6770e0d) (w 0x1a5c3a3851d0cee 0x2a7c39447478032 0x3443a3872e8f93 0xe843a9474783e6)) (q (w 0x1f5a3a9c571093e 0x197436f47d78736 0x222e33787048cbb 0x1ef4526865d0cee) (w 0x3440f987470ea6 0x1d1e185802c83e7 0x13861cd83a109c1 0x1d1a4a0c3ff1089)))) (q (q (q (w 0x4243a989d993ca 0x295e270847693fb 0x34606889fd03e5 0x1c3a0f9c7cb14a9) (w 0x1f2e4f1870f952a 0xb6432f49e381a2 0x1d5424f88531166 0xb6447449fd88ae)) (q (w 0x3444fe42d991ee 0x145c38249fd93c6 0x27f40688a558e66 0x27141b8857893fb) (w 0x17321b8c47308ea 0x12cc0864a9180da 0x15c434e8aad0ea6 0x125a4f1c9fd13c6))) (q (q (w 0x278c3aa49fd82ae 0x271426f40d181a2 0x15e425c854e89bf 0x22c646588b093c7) (w 0x2a92549c3c3092d 0xd3400b4a9582ba 0xf0c0cd84969533 0x19240b385e49537)) (q (w 0xd3c3c24aa58dbe 0x18bc0ae864e955f 0x1552558ca290dca 0x2ace20e87c1015a) (w 0x1a363998a9f0d19 0x2ad6383851d0e79 0x3e255bc25b0ffd 0x16a255cc0bb01ae))))) (q (q (q (q (w 0x844944abb80de 0x127c1a683f5083e 0x2a4e0cf8a92957b 0x1bb250fca1f0dbd) (w 0x1a1c300477f8efe 0x1a1e31186db0d86 0xc3c11c8a7f0f89 0x11f406886870fae)) (q (w 0x1a1e23c895702ae 0x1bac31288690c89 0x206c50248698dbe 0x8e443483211202) (w 0x1a1c0c384570fae 0x11e423e895702ae 0x1b0c11f85de8d0f 0x38c1898311005a))) (q (q (w 0x89410e8534847f 0xb8c03c805500ce 0x21e453e830f05ca 0x12e446183c7047e) (w 0x1064422891f015a 0x214c41e8553083a 0xd0c19f83ff080a 0x256c06884570d0e)) (q (w 0x186a033c4790702 0x56454a85f902de 0x19e03387ca80f3 0x22220acc7f10cad) (w 0x1d5411fc96109c2 0x256c0338aad0703 0x1932343c72f00cf 0x18f41fd815d0622)))) (q (q (q (w 0x11f41d0839503fe 0x2ab411f89410e66 0x18b437182fd0d0e 0x256c06880670d96) (w 0xc3418d406788f2 0x19c184806701a2 0x2ab44ad838080cf 0x234426d406780ce)) (q (w 0x19c54389c51092 0x1bb211fc95b08f2 0x8fc3e5431b8a2e 0x8c44f2863c847f) (w 0x211446084f90fae 0x250423e83a1138a 0x19c4ad823f155a 0x1dec26f438188f2))) (q (q (w 0x230423e83a10702 0x8fc55688451282 0x19e4ad8067138a 0x8fe363851d0da9) (w 0x29cc468438181a2 0x2a9c187838087f7 0x15241e9810c8703 0x11d41b881f3138a)) (q (w 0x7344f341f388e6 0xd4c0e884c4839b 0x1b5c28b86c686e3 0x11e618782d687a7) (w 0x21240868a9914d1 0x29a226fc6d108e6 0x18b606883810ea6 0x137e068806709be)))))) (q (q (q (q (q (w 0x1b4416c85150da5 0x115c23984750dae 0x34426f838100ce 0xe540ff42d98c5a) (w 0xc3c16c41ff8742 0x137e4f2802c85b3 0xe042cd810d157a 0xb66033847505b2)) (q (w 0x1d4c0c4894114ad 0x1d5223ac38105b2 0xb6423a83810ea6 0xd041a1847688eb) (w 0x29a216cc2d908ea 0xd0603381f301a2 0xc3c01681f313c9 0xb6616c80670682))) (q (q (w 0x7fc26f43418c5a 0x1d4c4a0834108ee 0x7fe1c082d90312 0x654326876d0bd1) (w 0x1cb4086879d1556 0x19c187869513e6 0x1b8c15b80d10d96 0x1a3216cc1ff0d62)) (q (w 0x250423b84e10622 0x1b2c382872d08ae 0xe043a9818901a2 0x1cd416c81ff0e52) (w 0x344365830903fe 0x7cc33740d183fe 0x7fc068870500ce 0x19c3a9866e80cf)))) (q (q (q (w 0x19e0ff87050702 0x2522068c0ef0285 0x5cc2eb41f382d2 0x287c38341ff8c36) (w 0x1d0c0b5865a85b3 0x1acc0b586408683 0xe0619186de8687 0xf1c0ffc5d503fd)) (q (w 0x25fa23ac157092e 0x138603388451282 0x1d7a2cdc9550e29 0x4322eac7150a3a) (w 0xe9c24445e98c3e 0x20b427043a78886 0x18b6186865889c3 0x13e2166c4d90599))) (q (q (w 0x1161be83a5008a 0x32e065878b0c81 0x104231ec45f1179 0x14b445f466f879e) (w 0x8dc01646878776 0x1a56189802c8d1b 0x22a44e1829b0801 0x1b4e02d81448da3)) (q (w 0x17a2396c30f0059 0x10d42da45e988da 0xc2c37747538862 0x1e2e18686ee8ef7) (w 0x16042be84d7109d 0x206e11181488fe3 0x20f63c1821f10c9 0x1c4a427c50512ed))))) (q (q (q (q (w 0xc4c434c6a30a4a 0x1212444c16b0cb2 0x1f1c0494485875e 0x24e245ec0ed0182) (w 0xc14181813b1052 0x1e2e444878a8277 0x24451b82631271 0x20a607680ef017e)) (q (w 0x1bbc13485190ec1 0xcc0798a409183 0x1dec35188c10122 0x1bbc3a6805b0092) (w 0x24e23bdc5f30c2e 0x98c08088c1858a 0x20a4048825d1187 0x4dc02f88c291a3))) (q (q (w 0xb2c46048c38c72 0x17c461832d1183 0x6c00a813b11a2 0x1bbc055877b0b62) (w 0x5631c85f30c2e 0x24e409dc0330201 0x23041968303027a 0x214449c477b80be)) (q (w 0x23043bd82630116 0x27fa3bdc63900be 0xc14181893904c6 0x18e43bd88290286) (w 0x13e428f875c8ef7 0x12c02687e10d46 0x3042d887c700de 0x1d3404d81010146)))) (q (q (q (w 0x4f4080475d8036 0x24e4019875d0fc3 0x1d76460832d0606 0x98c49c80bf11c9) (w 0x28da043c75d010e 0x21c02f830501a2 0x17cc31c80150ef6 0x5940b4815f0c2e)) (q (w 0x1bbc0ab878b0cb2 0x145c38940159112 0x1f1c068c761010f 0x50c20380f50136) (w 0x17c1828a370292 0x24e2203c74d04ba 0x101c46080bf0b76 0x50c0198a388b77))) (q (q (w 0x101c46085bb01ee 0x4f452c89388b77 0x24e23aec8c1017e 0x3dc019808b1496) (w 0x101c46085bb0eba 0x5a40af85f30c72 0x1bbc0ab830d0cb2 0x15da045c0151112)) (q (w 0x1c9426184270992 0x16c4465801f003a 0x24404d80490542 0x1d8415680f50176) (w 0x1464351401d8eca 0x25c024807c880f 0x1c942138485029e 0x246407c802f083a))))))) (q (q (q (q (q (q (w 0x26a264c14d08ae 0x3d4060801d0f8e 0x28dc16787650992 0x6ec12e805f060a) (w 0x24e200ec30b0e9a 0x23041818139142a 0x98c50889388993 0x7446084c9065a)) (q (w 0x5a40af85f30c72 0x5444486ef02ae 0x2224377862d0116 0x185c0b2862c802b) (w 0x5644486ef002a 0x1d0200ec15b0c59 0x18e2045c01513fa 0x17cc249810d003a))) (q (q (w 0x1d343ce808b078e 0x7600a874102ae 0x743b0830b080d 0x4343ce80d0803b) (w 0x55c3a681730c72 0x7437780150e82 0xc4c203408b8be6 0x1c7431c815d0cb2)) (q (w 0x1bbc00a87410e9a 0x27f2068c08b003a 0x3443b08407878e 0x22e04580150e82) (w 0x22c00a84930e81 0x11cc357408b82ae 0x543a081570e9a 0x5bc31c81790be6)))) (q (q (q (w 0x74377808b0c2e 0x543a081570926 0x16c08a8144802b 0x22e0de84e2803b) (w 0x233a068c1610c05 0x37c33444c988be 0x9cc45c40e181c2 0x16ee1ca83828b63)) (q (w 0x17ce2c084d91121 0x1fa2145c28b0b9d 0x1fa435445cf85da 0x18b626688a28c2f) (w 0x111231cc4d91199 0xe4c45f46a38222 0x58c457472589e6 0x228c1b184be8e83))) (q (q (w 0x1d7650c86de8e9b 0x1d863e5849f0ea9 0x2623bdc15d0c51 0x192a3c5c073005e) (w 0x10ae21583290622 0x10ac37083090651 0x192e3ce8a8a8857 0x26409b801b01f1)) (q (w 0x26a370c02f0136 0x512414c061077e 0xc3c19448898176 0x228e04280f89123) (w 0xdca457c4b90af1 0x644325437383b2 0x160414d88a88c97 0x224434948c1899a))))) (q (q (q (q (w 0x152c17284508d27 0x112405983ee8a97 0xd8c4ba444987fe 0x16d2448c775093e) (w 0x1b02461c421084a 0xbbc2c548cd9102 0x23961e0882c91a3 0x2406226897908a1)) (q (w 0x207248cc4e1091d 0x2a8c371481d82ba 0x1b6c15b86c29273 0x1ccc08886d69283) (w 0x255e51886e492ab 0xb21c8c3910955 0x121a255c30b0a32 0x34c20a495b884e))) (q (q (w 0x1624107839092c3 0x1d942be85570b0e 0xab40eb82af056e 0x54340885f0f2a) (w 0x20fc27286bf05de 0xb5a00ac6d9010e 0x1bbc38980878616 0xe4c47d4015802a)) (q (w 0x1afe05585a08d03 0x208a36cc18d12e1 0x4640a146ef856a 0x1d960cc809a8e27) (w 0x1834327816312ad 0xbac4ed483f94ba 0x121c3f1841091f7 0x255e1be84f88fc7)))) (q (q (q (w 0x2ac43c0811d0da5 0x2443c0497182ae 0x2714357497582ae 0x142646485088d5f) (w 0x179e0e185e71079 0x92e2c885a50495 0x122a23fc40508fd 0x285c32445a5884e)) (q (w 0x25fe0e883f492f3 0xcb210cc4b30431 0x17824f3c2630596 0x7fc312864502b6) (w 0x6660cc89e693ff 0x143a00ec1830039 0x2714407450f94e6 0x68e0d181f4901f))) (q (q (w 0x1b820fac4a906e5 0xcec01b4373831a 0x12a60c688bc806f 0x2201bc3c5006d) (w 0x1fd2370c2cb058a 0x14264bb88650a12 0xb7a3fac81f0c81 0x1454329481f8206)) (q (w 0x297c36645158cae 0x278e2af89e2917b 0x279e0b88a4f0c19 0x22fa502c107074d) (w 0x79c2994a158a22 0x16428187250a72 0x4b4021814c83cf 0x28940a340438262)))))) (q (q (q (q (q (w 0x1c1408886c6825b 0x27241024a178c92 0xfac13f85549393 0x28960248130943f) (w 0x1de003800b00ed 0x28c60ab81491561 0x1cfc3a1876f11e5 0xd061a086f08edf)) (q (w 0x1a9a479c7f50cb5 0xadc3b149419282 0x298251cc6bd0dda 0x155c47d4a4b81ae) (w 0x2de06b80b691f7 0x293e17782fd0c45 0x1060208a250295 0x1c12021c043028d))) (q (q (w 0x14843ac4a5788b6 0x86427d47598e2a 0x48c334421989e6 0x84427c44f3824a) (w 0x1b940b985ea8423 0x1b7a0bac1750c5e 0x86227dc6ed076a 0xfe22f5c49f1126)) (q (w 0x6bc2aa45618ac2 0x1074228891f0156 0x29441f3889b06fe 0x297e2b0821894b3) (w 0x121c24583b313a5 0xfc10481a28767 0x4ca01fc2dd05b6 0xc2c41f413386ba)))) (q (q (q (w 0x196422b893285b7 0x1c4e05d87129267 0x562530c02f0315 0x1944086861b08ae) (w 0x1f440ff41598c8a 0xc7418f84fd0472 0x155c2bd41ff8b16 0x7fc15688f30b12)) (q (w 0x115c18b82fd02b2 0x2684328810d0c36 0x268428f879882b3 0x190a0acc1590c8a) (w 0x205449941ff8612 0xc7632887a902b2 0x190c18e82fd12f5 0x1ea440a865b095a))) (q (q (w 0x20b432681590cb2 0x1ef4328810d0c36 0xc76290860682b3 0x186e07f829901f1) (w 0x1b2c08389b50c45 0xeac20a41079362 0x1341d24415888a 0x194628e89aa888b)) (q (w 0x196632b815d0c6d 0x1dda3ccc9790dbd 0x121a3bbc4130752 0xc8418f84890266) (w 0x14f40ed413385da 0x25dc1ce886483b7 0x146e24f851a8fa3 0x127c1a6891b07e9))))) (q (q (q (q (w 0xf7c4dc886a91e7 0x79e47c81e69237 0x163a317c16f0c5d 0x1aa437886030ab2) (w 0x35c06e86689267 0x25ee54d882c92f3 0x24c44bb81dd1365 0x7b60f6836c9343)) (q (w 0x1bb42f881670cad 0x178432580d086db 0x17b432540d18dce 0x3440b181670ba6) (w 0x1c406c815481a3 0x30c14e814881b3 0x2822061c00b00b6 0xa76191831f0472))) (q (q (w 0x18c11383a10291 0x1b9c0ae86309363 0x125c249884702b2 0x1e44ff81571536) (w 0x145c31b46319562 0x2ac423a86e78c52 0x7ac4c54475862e 0x145c31441eb8982)) (q (w 0x14a6294858a908f 0x129645284a50aa5 0x5524c5c28b0f29 0x1f024dac11500da) (w 0x253a4dcc929082e 0x2826266869b0466 0x29ce4ca87511261 0x21122f9c4d90be5)))) (q (q (q (w 0x60c4da4a7d951a 0x22be4578418936b 0x29fe1818305001d 0x278e1a289e30831) (w 0x2a1e20c84b91565 0x106454384b9143d 0xa60148068950f 0x125a034c19507ed)) (q (w 0x52545c49311ca 0x4fc0804015861e 0x5600a8868951b 0x21a641e84cd0e99) (w 0x2a56266874d10c9 0x185254dc9dd060d 0x2a9e3038aa38a2e 0x19a18ec31d0c21))) (q (q (w 0x5c4164aab8ece 0x10641ff8aab1156 0x13f44534017891e 0x2aae29285fc914f) (w 0x2386470860304b2 0x186447088a70a71 0x182c0338015102a 0xd34086882d0bee)) (q (w 0x183c2478457002e 0x237200bc31d0c0e 0x5422f85590616 0x229e3038aab0c32) (w 0xb4187898b0c01 0x17dc31586030a4a 0x181c0ab848d114e 0xc24301448d802e)))))))))) (q (q (q (q (w 0x229e17b82fd0c02 0x115c23985f71102 0x212430c848d0926 0x123600a80170c1e) (w 0x117e22f88a70b11 0x1e543b6872d0c01 0x18ac0c286030bf2 0xf1c2e9845f0bee)) (q (w 0x155c2498157002e 0x270c4548815055a 0x117e18e860f091a 0x226c53a86bf0bf5) (w 0x182c41683dd083a 0xf04307884908be 0x25721e0c0170776 0xe1c4298151143e))) (q (q (w 0xf7c20e89e9093e 0xc7400b88490782 0x26ec41640178c1e 0x2a9a1e0c06702a3) (w 0x68c16f4017802e 0x117e1cd8a708347 0x22043f4843d0a89 0x181a21ec55904e6)) (q (w 0x15162fe848d8a4a 0x253400a45f78626 0x30e061801c8bf7 0x17de30685f71465) (w 0x522a2c30b0a89 0x151430145fd9242 0x1ac35645458bee 0x33435e460f8bba)))) (q (q (w 0xf0440a40cd8c2a 0x280a270c9c509c2 0x32400b44b5896a 0x15562aa8014914f) (w 0x21d246ec30d0c81 0x9c416e48e188ae 0x15c400a427185e2 0xc2424f898c85bb)) (w 0x15c6184898c85e3 0x1bb2304c8a70c11 0x27fc0ab87ab0e06 0x7ab9562))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123615100291544634567647238),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,1982578),(11,123709487775768),(12,16308748318),(14,8117283551094550700171),(20,24181431194046605580967943),(21,36573252854964684002082833),(22,1425454),(24,7416311777694326096007),(27,8892249488366194991249),(31,2150183024130998385228195511517224),(32,36558191914900458220800452084559372427),(33,4462669911486872350414054800654482),(34,8707921669663579807883),(43,9135277352969270286453754396185645645999775006726),(44,129207784546474),(50,544755279439118145865691332752),(51,133605495619799),(52,125359426347153),(59,86871284777103),(60,864778000343957537),(61,837768498281513018),(64,73450656238788712510881960),(65,1080993118353195178),(67,1581135),(69,1117024664621220021),(80,18943527403751223005433429638244778050),(82,8117414157133615882380),(84,8892398125847945208020),(90,321263112565330333312722423503567937839244),(91,64987511238522682488291475),(94,64383048328715367900954771),(97,4462655047742924050855373231497355),(98,64078972100324597892792456),(101,117658348617751),(102,1080947480969535511),(104,72846082531392026856136735),(108,5903674260600472608903),(112,7932964730244871307328),(126,9150422813659485626426),(131,8043618172539943247899),(132,1917121),(133,66524815990816),(134,1026944424931295389),(150,544751652587908354480348020884),(151,7822338331537795268742),(153,16617317568843919526204783753802522650),(154,716158662817660982),(157,6789163015433339699345),(168,73450656270317760810770641),(169,6678437513345541177480),(172,1013431425616298014),(184,711654513232846881),(186,1008911880117420065),(189,1008893188151312417),(192,1117026313418735794),(196,123160135155913),(197,53199119357155448965939336),(204,869298093518168209),(209,17614299333681138771771360482657779722),(210,282280554205729115229634494482),(211,13060817284972170494002),(212,91819019944070),(213,94018043199622),(214,1117026308049682566),(215,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(227,16242262243),(230,1121523314097250473),(233,95668787273862),(234,126455515504774),(237,136905372541043),(243,8892389114799929794740),(245,9150666051479267647654),(246,128102769434758),(249,436899746691670033),(250,277330306866150144393750085666),(255,106113475756062),(258,837765199746654346),(261,490925348692049965),(262,945853786403807286),(264,71335294236808805858263178),(265,12886204480),(268,1058470170803470504),(277,252231818991230998),(287,15704997946),(288,508942495980576800),(290,123616834470152191827386402),(292,297140974714950986839901093940),(293,2271877482961575959456478019256354),(294,2271877479334687806636249575604240),(312,517946396297633818),(314,131956496572573),(315,11289920815357093109778),(320,102266662445202),(321,133052988022930),(322,133053390676114),(323,2434171435411844410366175868420162),(325,136352327991353),(326,1121529913046376658),(329,1116976276444995638),(334,71333006696401531641987104),(336,1117024664621293736),(338,4243016880121228697647),(341,2176963526168177491990),(344,123617129618052973334986786),(348,56825306493165181198278795),(351,98967590600758),(352,1094503917571096746),(353,1026942225773822109),(355,136905506693301),(358,136905372475561),(363,1425487),(364,1008911880116879393),(365,1008902534402867233),(366,8707921675711766282354),(371,1117015867252736089),(376,73450951463264432250273964),(397,131954280882240),(398,15436283928),(404,14362820694),(411,14794739153262386675778),(414,136905439715529),(416,9150593972440189042721),(417,1008893182312103969),(420,436896997912944662),(428,1058466873409265803),(438,8855301933380123099169),(440,1040455773166362759),(441,62870636581025026764054663),(442,1121529914053157045),(443,1099011915513651410),(448,864734013167108128),(450,1053963273782313164),(451,1094498968695120058),(454,2353036844632617677339224235900994),(455,436896997979717657),(456,277331515939638287204440408098),(467,3579082731498452025370),(473,123314123386404465399054368),(476,74962255690162136645107729),(478,1026944424327389329),(480,8966144564247773503697),(489,16107651130),(492,282280555275775397087943393298),(493,56826044448500371395133588),(504,8929215044004330766538),(506,127008761258150),(507,1026944420837302417),(508,1121530463943221474),(509,9187564044875917402320),(512,134706416476340),(515,132506251829281),(517,9003002017000365203609),(519,127008023134409),(522,3357699279667998179350),(525,968389382095683719),(529,963853889651286094),(533,14362001441),(534,544998782669357081),(535,508960090113040416),(540,101709188136992),(542,4464630029826665177143),(543,1094502817254269082),(546,71334740861516985543000203),(548,121510397894811),(549,986406529518493846),(554,8412701700842472407194),(558,436899197137166362),(559,9187568551773408469136),(563,1121523866068074683),(565,134706416484541),(570,711654507393851420),(572,1531983),(573,133605361377430),(575,1103505068840812700),(578,114905475416152),(582,10200932376),(590,118211795427475),(592,15705358563),(593,16242229475),(594,74962366929137810728763538),(595,1090000867430719627),(596,4888625262593950509262858871750796),(597,1581169),(598,544998782937817117),(602,134702188298408),(612,8965919310588319866906),(613,13282160193960348811304),(621,1917158),(623,1884334),(624,75264524615085620752687304),(625,1117024664621220008),(633,8080538682834816122944),(637,1080969470195408960),(639,544998784414605372),(640,13429734148749316948012),(643,1058458625931321514),(644,75264598474126657527873681),(645,8855504637145870639246),(646,869293696008462448),(647,1085496168627806416),(648,131957301805228),(650,131956831666206),(653,1094503917570711699),(660,62128581476401),(661,4169401058205087760416),(663,72846525428928116719730856),(672,544757697290793403921059741836),(674,123155503128600),(675,4243192539750297198647),(677,9039999091788108751027),(678,1121529913650340019),(682,124258908258418),(685,74962366992199751793229870),(686,13724918087124272185396),(688,1121529913650462901),(691,136355885498580),(692,134706416484532),(693,136355885252788),(696,8707921672961107804332),(701,1121530463808970936),(706,72845455256526777952116878),(710,14351864145614343323654),(711,544999333096251417),(712,14499591230488700059682),(713,15089887040847405711394),(716,8043645160598039691296),(717,136355683147854),(718,127008022642823),(719,127008023060630),(720,990912324880752787),(721,127008022716551),(722,544988887064903712),(723,3186995),(724,58034269170230913495998497),(725,544971292999606304),(726,14942313105852063088706),(727,1035926881885814886),(728,4243142982560129671199),(729,1080944184179867760),(730,15052993570294320398402),(731,1089990971021205705),(732,702641815480746012),(733,121510666264714),(738,8966203116541158547657),(740,9150675030637351862389),(742,1053922586415644778),(743,4243043903368260198426),(744,8929282601297611768013),(746,16644915320),(748,71637378225854510466957447),(749,1085492869623152852),(755,9187573055923462873261),(756,73148535509391543813988509),(757,9187573052624927801524),(761,136905372598441),(763,1008889883777048600),(765,1058472919313989746),(766,1017933926738837618),(772,1013393482733314071),(775,79168461332495),(779,7084067673450014531610),(781,815239503753166984),(782,72844901912760708811284618),(783,1089998118048161993),(789,123709823656093),(790,9187564043226314358984),(791,8264843959344669401113),(792,7932964729695451136033),(796,136905372278937),(798,50032745603101),(799,7121294485151041167390),(805,1085492869622636697),(808,1053941280395296847),(812,8855148809891133005857),(814,15436611648),(815,1080993118353596618),(817,80273610948662),(819,837749804301860922),(820,864771402066083904),(822,80273610948686),(823,116004383023126),(825,981883686357368922),(826,1008886590141939808),(827,8965554519018838646815),(828,950357939344203914),(829,1058472916629209118),(831,1094504467595583690),(832,7564079388915934544008),(833,1026919683100868776),(835,72846451650959024357851345),(837,616566985867583820107105140768),(838,792727004046802990),(840,8412701696994047139994),(841,1753174),(842,1302574),(843,15705047104),(844,1044962122310992040),(845,9187573055923731357870),(846,9187573052624927908041),(847,128108205932745),(848,73450582456301171074187318),(849,409872651033993247),(850,616566985867583820107105132576),(855,1121520016501768337),(863,120960977133715),(868,9150593984536695742522),(872,1121529364297343187),(873,66496823744058005491163275),(876,7416298266895443984529),(880,8412584594056007590023),(883,16107405340),(887,292764215704543257),(897,132506251952273),(902,47153494035810483368894497),(903,16108044394),(905,56826413324833400894414988),(907,1085491220019675281),(908,292766414727798813),(909,1085496717511073962),(910,1026944420635943057),(911,8412728728488221343889),(912,101709188128800),(914,1062978719844090065),(915,517946396431867933),(918,1531950),(919,15705260122),(928,292764215570325529),(931,1581102),(934,1044962122311319761),(936,124806650757288),(937,123314123386405014953541657),(938,1966310),(939,1116991675178483832),(940,16644882552),(942,136352327385145),(944,16309420259),(946,62871263855890825760309384),(947,133605361377478),(948,4464630033127280664598),(949,16108011694),(950,292764765259030545),(951,74962256289213461899935840),(952,292766414593564689),(953,544999333566095415),(954,1094503917638443206),(955,29319698144468333020569622),(956,614091710584585833374241325254),(957,702604427185627167),(958,508942495779250208),(959,8855301932278463569979),(960,1008911880251637793),(961,1121528814205984976),(962,118210788794503),(963,436899197539835933),(964,1094477525801844870),(965,62870636662092568835793031),(966,136355885252793),(967,118211527385238),(968,614090803520885369427733446712),(969,102266997989522),(970,35738087784480),(971,436884901942722591),(972,864778000074915873),(973,869293696008462390),(974,132506252288160),(975,517946396431925270),(976,136905573802137),(977,1117015867252219958),(978,9187347831406638301320),(979,1117015865775882297),(980,16107421726),(981,864778000343236641),(982,16107700288),(983,10670784566),(984,123709756276893),(985,1094504467595583658),(986,517964540790104090),(987,851243555451494426),(988,130306826453197),(989,121508719665298),(990,15436333086),(991,15704768542),(992,1094498968359354514),(993,12885426223),(994,12886327360),(995,1085492868750647441),(996,8265123235304366096417),(997,1966314),(998,118211795402899),(999,132505111175335),(1000,1121528813870227632),(1001,16711983288),(1002,16108044462),(1003,132505983885488),(1004,837765199746654363),(1005,128657894260832),(1006,8892371089404626256008),(1007,129206173802669),(1008,57128534099272615930732680),(1009,66194370657973198062354454),(1010,66497856833787026402918545),(1011,544999332425170969),(1012,517946946456313882),(1013,6494024117452704669832),(1014,8966176092743229816966),(1015,7084382987553988771984),(1016,9187564041576040202424),(1017,7674750867052342616200),(1018,864777997994369054),(1019,8670987639222433071242),(1020,1116979576859156510),(1021,544988887333396512),(1022,71032730754029767500349595),(1023,1085494517279621265),(1024,66528171671602),(1025,123709823328401),(1026,8265127720761850642528),(1027,8892357587952934846621),(1028,97311141625888),(1029,129206643695786),(1030,702645114417717281),(1031,136905439903965),(1032,544971293066715168),(1033,32438948716573),(1034,9187568552323835527389),(1035,129207784136843),(1036,8892393616199057277072),(1037,71636972158769917806723212),(1038,292766415130451997),(1039,85216178167850),(1040,517967838720778295),(1041,252231819058208793),(1042,544965794837291033),(1043,517946396499173398),(1044,72845344589573134576918664),(1045,1094495120404332698),(1046,1026944424931451080),(1047,136904768495769),(1048,864776894657568827),(1049,8412584596254762442891),(1050,1044940674518900800),(1051,120410952876179),(1052,120410617782426),(1053,15905751132),(1054,1121528813870252205),(1055,1008911880251703329),(1056,118207903088787),(1057,4280162589091381600311),(1058,126458267320520),(1059,10469908508),(1060,1085492869623087313),(1061,136905439903956),(1062,15101173920),(1063,9187564045425672847533),(1064,6789217058629136621704),(1065,133605831188693),(1066,1094498968963555482),(1067,1013430326775750810),(1068,16712106153),(1069,8080583716078418067488),(1070,1116978473857392668),(1071,35738087718944),(1072,73752592532275843088703636),(1073,1085497268139204777),(1074,1121528813870252208),(1075,1008905284121591904),(1076,9187564043226314358957),(1077,133605831123122),(1078,68916704768357243251392650),(1079,711654513233231905),(1080,53332421459994),(1081,900821639964467334),(1082,414381199000559647),(1083,11677589558),(1084,118211594150041),(1085,544988886527975456),(1086,53332421574688),(1087,124802287943730),(1088,66528171753532),(1089,55616491349509745386070151),(1090,15906644173),(1091,1581110),(1092,66496823744058005826723980),(1093,15436824666),(1094,1094495670428213395),(1095,716156463526002742),(1096,601709892044926880138495885490),(1097,136904701657257),(1098,53332421525578),(1099,8966176093294126874824),(1100,50031738896413),(1101,14430126215),(1102,409863304178450463),(1103,8929282601847367581901),(1104,544999332425162777),(1105,48362678163893039809028237),(1106,103916332540050),(1108,136905574195431),(1109,1089990971021230278),(1110,544983389170819097),(1111,9187577554025263587538),(1112,64987437370481044064665735),(1113,1117026313418997970),(1114,1085497268072095913),(1115,1117012562409168989),(1116,391843957598208031),(1117,1058466323049701515),(1118,8265006138415116664865),(1119,1062978719844090060),(1120,136905372786869),(1121,123314123386405015691821122),(1122,15101173963),(1123,15089887047995372142626),(1124,1121529914053157077),(1125,14429577351),(1126,1116955935680987190),(1127,8965919311140156309530),(1128,59379802447931),(1129,136904701190297),(1130,1085494518957547718),(1131,517963990832963606),(1132,5903674262249538740366),(1133,4243161012903637934105),(1134,12952453150),(1135,1085494518957662409),(1136,995345550931353631),(1137,4243016880121228550169),(1138,8892357587952935330001),(1139,995415928602190022),(1140,8966198612941531087050),(1141,124802355322930),(1142,132506990485703),(1143,127008022667399),(1144,111611974123661),(1145,8966176092743297212554),(1146,134706416558269),(1147,74962366992199753001500882),(1148,1085496717980950733),(1149,134702858772571),(1150,116009685147786),(1151,1916982),(1152,66499000698567076326113426),(1153,843830),(1154,292766414526480401),(1155,57128423418805974448898184),(1156,120960977551507),(1157,1044962122311000233),(1158,1085496716772876464),(1159,869298643206905910),(1160,1121529913046163637),(1161,481935743771074586),(1162,869296444452053046),(1163,990912328974876819),(1164,8486529218330922451144),(1165,8966135551550423122054),(1166,1008921229120831632),(1167,98416425255046),(1169,1094498968963571893),(1170,8966135553749580988562),(1171,91812912316438),(1172,1040455772025503878),(1173,6789122481387425939603),(1174,136903225057464),(1175,73450766964291902170104012),(1176,1121528813870399654),(1177,9150449835258994761792),(1178,8855274911783164182555),(1179,1085496717980573866),(1180,8043645194137707954209),(1181,544998783004925981),(1182,522480784801194034),(1183,119860794843274),(1184,1116998273186873401),(1185,864790096045736000),(1186,1117026313418776754),(1187,1085496168627437740),(1188,436899746691678225),(1189,851283145185796150),(1191,1094503917638443174),(1192,995415378779332754),(1193,8892375604000980631728),(1194,8855419042361449373723),(1195,1062978718434410635),(1196,127006881923171),(1197,544988887400505376),(1198,968389379210018962),(1199,130307766091985),(1200,391858252256043039),(1201,1085496716369961130),(1202,1085496717980590253),(1203,990912328102027403),(1204,1058466873409249419),(1205,123159598211216),(1206,1094498969366208720),(1207,1085494518957547689),(1208,554663635604321152065554440225),(1209,7416460396482029322385),(1210,554655172533157426116802183201),(1211,1121528814205984944),(1212,7932964726946336424000),(1213,8412728729038446862481),(1214,981838050986737696),(1215,1040455772226838663),(1216,1121530463943221479),(1217,16175112368),(1218,73148498570861897797746822),(1219,7084252339176946802713),(1220,1121523315976298665),(1221,9150449835255639007264),(1222,8707921672960638042284),(1223,73450951463264431780536494),(1224,14361845782),(1225,711653963477475462),(1226,1026919682631073959),(1227,1117010365533331510),(1228,1099011914909573335),(1229,133605361377415),(1230,990912328102273181),(1231,1085481873164337325),(1232,9187564045975429071022),(1233,1040418382992457758),(1234,544998783004975133),(1235,810742502202212376),(1236,8117553791805231087658),(1237,1053941280395296874),(1238,1026919682631098536),(1239,98967590600782),(1240,507612242114560930430376452250),(1241,9187564043226314031272),(1242,716158662482206859),(1243,4464548950739654205471),(1244,4929197530297747504649627273150598),(1245,1094495120404390089),(1246,292766964819157017),(1247,4543799557155107736773363735101585),(1248,13282160193960348950568),(1249,136905372786872),(1251,1916975),(1252,6862999541770848927915),(1253,1121498023584800846),(1254,123709018071193),(1255,981886983817895994),(1256,14942313113000029519938),(1257,15052993577442286829634),(1258,1058470171944280203),(1259,292764215100571665),(1260,1884353),(1261,63778184716348),(1262,1121528813870096557),(1263,9187573052624927580329),(1264,15033172015),(1265,616567590331083666602575102152),(1266,1884207),(1267,8264852999535111446559),(1268,15704719384),(1269,1085496717980688557),(1270,4243161012903638130719),(1271,4464503914743112024095),(1272,8892357563211104788625),(1273,1966127),(1274,1062978719373934731),(1275,8855419025868774957083),(1276,9150296665039216836638),(1277,265739868959989786),(1278,15101198369),(1279,864778000343892001),(1280,2028481148842970340628111674376226),(1282,29319845736435318991872029),(1283,133606770761902),(1284,9187573055923731357873),(1285,66498483964537087903039633),(1286,66196547657538609962229900),(1287,1085494517749383337),(1288,6789217058629136621718),(1289,62870046285209169762017416),(1290,8855495625552462184620),(1291,981886983951990811),(1292,136344676868153),(1293,9150395803062139101241),(1294,1080962878159519856),(1295,1094498968694907027),(1296,70728027219221609805037674),(1297,1085496168627544240),(1298,8043618172539877081231),(1299,616566986052654815771297906832),(1300,864778000343506977),(1301,1026919682966642856),(1302,74962256293718159831400582),(1303,436899197539835921),(1304,554663635604325655665584472097),(1306,9150666047630171045977),(1307,869295894763380881),(1308,1117024661869035577),(1309,8043649714780571410522),(1310,1058470170803527819),(1311,66498041368780108440174737),(1312,564558995374124356240726499467),(1313,8855139778499065561119),(1314,8855148809893817745441),(1315,8855401009271242760281),(1316,67706967192906584519057504),(1317,64986551913254707258335368),(1318,15436873824),(1319,102265050898493),(1320,1094495670428688586),(1321,103907808591898),(1322,16107913306),(1323,119853277749326),(1324,1094503916833038551),(1325,1080993112984207494),(1326,864778000075071521),(1327,9187573052624592257192),(1328,435807185773817442327222927495),(1329,56825306493165181198278796),(1330,1008911880251097121),(1331,8486367051903113371681),(1332,15436562490),(1333,133605092925590),(1334,1035948325248606408),(1335,7859263322892843270280),(1336,9187568551772603121808),(1337,75264524642111064458494120),(1338,990912328639283339),(1339,88515048595504),(1340,544998782333837367),(1341,680106769611423799),(1342,126458267320529),(1343,8412584596254762442899),(1344,16106774582),(1345,1966134),(1346,123709823377561),(1347,8966167085544042545299),(1348,75264524642109967161622680),(1349,1085492869623144608),(1350,66799940656189649328382088),(1351,4243142982560129671193),(1352,70728027169676516144496746),(1353,123708548587665),(1354,9187564043226314358960),(1355,74960263297668294092652576),(1356,1085494518219407561),(1357,75264524642091273853288628),(1358,8634085138376321482785),(1359,8043645194133748531233),(1360,1008911879311573025),(1361,131951596527640),(1362,864777999538044961),(1363,16107372568),(1364,1917087),(1367,118210990121095),(1368,1008911880251736097),(1369,1094498968695095482),(1370,15705309280),(1371,1085494517279613073),(1372,7932820613957418115208),(1373,3894655970672827581642032573849633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229e41e837514e5 0x11d63d6815d08e9 0x1ea23bdc77b0dbd 0x564401447588ea) (w 0x101c23a49218f3a 0x180a203cab113fe 0x59c37444758bee 0x7f409845ef8bde)) (q (w 0x1ba605282270292 0x1ab436387270c51 0xe7c03247278c92 0x253614c8297029a) (w 0x174e2eb81630ba5 0x174c0bc81670bf1 0x174e17787e882cf 0x175e24f8687112d))) (q (q (w 0x17e647b856306ed 0x75c13982af007d 0x1ece3d98014807f 0x524e2c49f0ac1) (w 0x9ec00a43e787ce 0x9f613e801484f7 0x522b1c5630029 0x153c00a45518aa2)) (q (w 0x154e2a980148a9f 0x159a24fc49f0029 0x14f42b445678a7a 0x1e263c480148ad3) (w 0x520e3c53d038d 0x14f414145498a92 0xfce29e83f28507 0x521efc3df0029)))) (q (q (q (w 0xfb400a43e387c6 0xfae1f5801487db 0x52142c53d0509 0x9fc00a455f8abe) (w 0x129e29e84a684ff 0x128a415c82b0029 0x14f442544a38a7a 0x215642a80149097)) (q (w 0x52459c8b30029 0x14f445548f791ee 0x232646480149157 0x522e2c5c50029) (w 0x156c00a47758eea 0x214e42980148ab7 0x2052435c86b0029 0x1a7400a48158a7a))) (q (q (w 0x1a6e34d80148d3b 0x187a33fc67f0029 0x1d9c00a461f8a7a 0xfc629e83f08ecf) (w 0x16da19ec53d0679 0x14f42e845b78a7a 0x1de63bc80148ba3 0x52446c88d0029)) (q (w 0x248c00a4925924a 0xfe61fc80149247 0x52474c8e90029 0x14f423549119222) (w 0x1a86350801488d7 0x23d2407c53d101d 0x260400a48f58a7a 0x25b64b680149303))))) (q (q (q (q (w 0x524a2c9450029 0x225c00a41818302 0x266e4cd8014912f 0x17224ccc9990029) (w 0xe1c00a45c98a7a 0x1f063e08014870f 0x5221fc43f0029 0x11ec00a49bb9376)) (q (w 0x263e4c7801488f7 0x52467c8cf0029 0x277c00a42c18582 0x6600c801493bf) (w 0x52501ca070029 0x14f444f437786ee 0x281e29e8a70913f 0x26120d6c1ad0029))) (q (q (w 0x19c00a49858a7a 0x28ce559801480cf 0x52528ca510029 0x24bc00a437586ea) (w 0x15362a68014925f 0x1b422cdc53d0b35 0x20400a46d18a7a 0xb1e16380148103)) (q (w 0x52200c53d0801 0x253c00a48919122 0x152e2a58014929f 0x52284c5090029) (w 0x132400a45e78bce 0xa3614680148993 0x5252cca590029 0x158400a45eb8bd6)))) (q (q (q (w 0x287e50f80148ac3 0x5233bc6770029 0x23cc00a4a5f94be 0x146e28d801491e7) (w 0x52504ca090029 0x278c00a44a5894a 0x26e64dc801493c7 0x5248dc91b0029)) (q (w 0x2a1c00a4a6b94d6 0x17a629e85e894e3 0x523f6c7ed0029 0xf0400a415182a2) (w 0x117e29e845e8783 0x52178c2f10029 0x1d8400a453d914e 0x175e2eb80148ec3))) (q (q (w 0x522fcc5f90029 0x25ec4014015938a 0x25ee3bf86d6914f 0x324e2c5570b11) (w 0xb2127c253049e 0x4c40a442538a3e 0x6743044131814a 0x17de0be85f6950f)) (q (w 0x18d631a815f0ca9 0x24ea32ac4fd0b0d 0x57c46e446588ca 0x190418686a891bb) (w 0x1ebe17b87ae9557 0x164a556c8870d51 0x1ac2559c587041e 0xd141c9869113b6)))))) (q (q (q (q (q (w 0x4e409e80c10eca 0x216408084dd0aae 0x188448780330b02 0xc34175864102be) (w 0x55c35b82cf065a 0x5940be8aaa8273 0x24c02d888e8d23 0x2374359476582aa)) (q (w 0xf1c54148dd8c42 0x237424b815b0bba 0xc34320862102ae 0x1ab4189887691bb) (w 0x1aa40ae864113b7 0x124246ec62111ba 0xd0c5564a8d951a 0x55c07b888f155b))) (q (q (w 0x1d941a186a8957b 0x2af405f81370f36 0x24c04c805b151a 0xd0a3b2c8dd02ae) (w 0xcb433186a901b2 0x55c09e81370176 0x40209ec8dd00b6 0x1f1c5414abd82ae)) (q (w 0x2af4560c0c1157f 0x1d9646e86b70eca 0x2b0e03680710cc5 0x2b0635b8ac111b9) (w 0x124055801b0cc5 0x55c5608100958b 0x2b1e38e83429583 0x237435b879b0d52)))) (q (q (q (w 0x26c546813c9593 0x2af456088dd02ae 0x237405f8ac8827b 0x2af405d8ac3027a) (w 0x198a09ec8dd0eca 0x3e405d813701b2 0x237402d8157111e 0x30409f871e8ecb)) (q (w 0x1aa43b28ac68e3f 0x237435b805f122a 0x1adc1fb4765827a 0xc1a48ac8dd02ae) (w 0x54c53183078436 0x1b408a80910622 0xc5c48a8343111e 0x3bc3b288dd02ae))) (q (q (w 0x2b140a14153827a 0xb2c3cd890f0122 0x3bc46e8157058a 0x2a361fb8342922b) (w 0x4f448a81530d51 0x2afc049413d8eca 0x3e406087650d6e 0x54e46e8157027a)) (q (w 0x1adc0a98ac31519 0x55c09e80f90176 0x2afc04d415391ba 0x186c0a986a90f36) (w 0x3e406086b70eca 0x4f646e8157027a 0xd14331804b1361 0x1adc0a180c10176))))) (q (q (q (q (w 0x24aa0a9c8dd02ae 0xb541a18ac301aa 0x7040a9890f0d52 0x3ea0a9c8dd02ae) (w 0x1aa41a18ac301aa 0x2fc53182970606 0x23740ab8153057e 0x8343d1857482a7)) (q (w 0x243c19682ad083a 0x1aa405580b30162 0x4d402483430cc6 0x23740ab86c102a6) (w 0x224019802f006a 0x1aea0a9c13d010a 0x3ea106c7df0a3e 0x16ec10682bf0592))) (q (q (w 0x1a2453181450586 0x1b409a80d50176 0x1aa41a18ac300ea 0x1adc35981530272) (w 0xbc01a88dd02ae 0x4f404280890066 0x1d646e86b70e3a 0x2372044c29705a9)) (q (w 0x126209cc6b70e3a 0x23601a810d011a 0xd1410d839b012d 0x129414f855f057e) (w 0x54e45286b70aa6 0x54c47a857d1199 0x16c22b82c312a2 0x36c44780d5003a)))) (q (q (q (w 0x4d40aa80f301da 0x243c4a586a90686 0x23740ab86b705d6 0x4f4019802f006a) (w 0x223a00ec13900ea 0x4d40aa80ed0572 0x4f401788dd02ae 0x4e4556801d00ea)) (q (w 0x1d63258a80803b 0x1aa40bf81358d66 0x742ee86b7061a 0x4d209cc6ad11ba) (w 0x177409c864102d2 0x1ab435b88dd003a 0x4d638f80f8803b 0x17740b081791555))) (q (q (w 0x124c24b810d0786 0x17fc46e81570d6e 0x1a443594139803a 0x7600e85ff0272) (w 0x4e600e898b0d51 0x2a0a0a9c76d0e59 0x124c24b84731092 0x1ae20bcc1850d6e)) (q (w 0x1c844e1420d9206 0x1aa409c801d0573 0xd0e187862b0d4e 0x1494344820d0bd2) (w 0x1ab428b86bd0c96 0xd0c10643c38d6e 0x1af432585250d12 0x236a1a1c6b70a2e))))))) (q (q (q (q (q (q (w 0x11b440a86b1132e 0x17fc1e186930686 0x1af410686b70c96 0x5e432086ad0a2e) (w 0xf0e23680668687 0x179c1ba89df057d 0x149435c86bb0d12 0xd0c35685210a3a)) (q (w 0x1adc03a44999506 0x1a9c24c81390d5a 0xd0c1e1862a80eb 0x1aec47b86b88273) (w 0x147429083cf08e6 0x192c2ff88ad0926 0x4e434985170d7a 0x190435b8075032e))) (q (q (w 0x1264360834302f2 0xc3c34c40758d5a 0x1ab418788768273 0xde44ce417980ea) (w 0x126608187e888e7 0x1c52252c8ed11a9 0x402344c75d0ae6 0x32348c6e1005e)) (q (w 0x18ba38fc2c50596 0x261c372462f82fa 0x193a317c4750c5e 0x27cc016417182e2) (w 0x11ea3b2c3130e43 0x1db649285fd015a 0x1af42ee89f10129 0x122435b83b5076e)))) (q (q (q (w 0x1ebc2c44095803a 0x160424b80f112ba 0x1acc0bc86211166 0x1ab40268047012a) (w 0x266c3b3866306ce 0x20e41a284571376 0x10fc42a84511056 0x26642ab892307ce)) (q (w 0x12843b685fd04fe 0x152c4cc40958d6e 0x2521dac76d0bfa 0x266c49786631176) (w 0x9fc1f3847b1072 0x25635b876d0bfa 0x1db4094899b0d41 0x4a442980948253))) (q (q (w 0x148435c4095876a 0x1ab404a849f0253 0x25428e86ba812b 0x77c15f40958d5a) (w 0xdd449888691386 0xe2c23080a084ff 0x1ad44ad887b0916 0x1a4c21d801d0d56)) (q (w 0x9fc36087a3012a 0x4a42408095093e 0x204a050c5170d7a 0x90c123881d034a) (w 0x6742ee86a90ee2 0x1adc35a8a8b114e 0x1a4c067814f0196 0x1a9c0bc8621012a))))) (q (q (q (q (w 0x28605086b31502 0x12d400389651251 0xf8c43583770f82 0x2a0447c84cf068a) (w 0x127c2fd877503c2 0x2841a3834b0d72 0x25604a86930d6e 0x1b5a050c25b0fa1)) (q (w 0x1fec38a40cf8a2e 0x22820d2c7050e0e 0x9fe29287150b36 0x18a215fc17f0645) (w 0x1c34334434b88ba 0xdde211870686eb 0x270c454829b14e5 0x1cfa128c25504a2))) (q (q (w 0x108e38383b58a2e 0x26ba21dc8b70e85 0x9563e582550ca2 0x199a21fc1db0c59) (w 0x20c222ec123024a 0xab42bb4461949e 0x152e17584fe8943 0x9aa2fec5210e15)) (q (w 0x6fc2998983078e 0x9ae25984b10386 0x18b615687d31435 0x1d12328c1110fd1) (w 0x12c425785fd0982 0x9ac28c874a8bfb 0x145c385426b805a 0x13d412a46638e96)))) (q (q (q (w 0x9ac3318983045e 0x70c25781c50bfa 0x148c2d742558966 0x12c4257802d0d32) (w 0x9ae0e181c5037e 0x8e412d82bf0bd9 0x70c0e281bf1286 0x18b44c182550e72)) (q (w 0x70c0e281bf1286 0x109c29541bf84d6 0x6fc33141c3856e 0x19d20dfc26b0616) (w 0x1440a241c58b52 0x6343694047808e 0x9ae0b586ec84ab 0xafe2308a4f0d85))) (q (q (w 0x11e0ab80471561 0x1d1a230c44712a1 0x6fc41944af93e6 0xa142b382a28963) (w 0xfcc03342858ece 0x1a60df80688967 0x7bc1ef80390689 0x6fc44881d514fa)) (q (w 0xe401983ca89eb 0xd144b4861e8073 0x7bc060814103aa 0x140c27a80390202) (w 0x144318a230a76 0x994196830b0c96 0xe60df818f0596 0xa0401c84d113c9)))))) (q (q (q (q (q (w 0xc2c01681bd0612 0x140f688508073 0x1401d88508283 0x106414284b283ab) (w 0xcec032810106ce 0x5042c081d50672 0x9a412f800d017e 0x12c40c78a410612)) (q (w 0x258c4e34065837e 0x1740a18051009e 0x12c403280ef0e3e 0x12bc185802d0072) (w 0x1407280e3031e 0xb5c3364039837e 0x146185803901ba 0x17603182251031))) (q (q (w 0x1f5c40c8505138d 0x62c325805d029a 0x39400d86e1060a 0x63c185802d00a2) (w 0xc9c0df80f301de 0x1760df81e680a3 0x1aca032c25f133d 0x123413f801d12fa)) (q (w 0xde41f840f3805a 0xb9c0794141867e 0x7560cb884c81e7 0x26bc29c825905ad) (w 0x26b43a884f70726 0x79e0df8503116a 0x14433f859d0281 0xe4c37481fd036e)))) (q (q (q (w 0xc3411380a50a82 0x18c03287d7065a 0xcfc0f3825f060a 0x18e28189d90612) (w 0x14e419683bf1299 0x19618181c10fae 0x1a6427c84a70409 0xe7c1cd85310292)) (q (w 0x70428188b50726 0x4c20f3c2590606 0x81438d84f90732 0x140c18680450a06) (w 0x1a4a022c3030382 0x112079c8ab01e6 0x70412c82f103ce 0xc244ec806300ca))) (q (q (w 0xcfc07940458a06 0x12e43ec84f681e7 0xb1414c814301e6 0x28420f6c3030382) (w 0x814079800b0072 0xc342b884f90972 0x11c41d1839503da 0xbc40f38533008a)) (q (w 0x18c0e0806504b2 0x140c4ec81d50612 0x13344258a08808b 0xcfc4ec80450fa2) (w 0x18e0df8344808b 0x2122032c1bf10d9 0x6fc47b40f3837e 0x3e0df800e83ab))))) (q (q (q (q (w 0x22006c1bf0019 0x6fc40a4009837e 0x7b60df82c283cf 0x11520f7c1bf0ef1) (w 0x6fc34141fd837e 0x89e0df83bc844b 0x254a12cc1bf0bb5 0x6fc38e425f837e)) (q (w 0x9fe0df89ac84cb 0x20b2142c1bf125d 0x6fc0864299837e 0xb0e0df87c6821b) (w 0x12a2040c1bf0101 0x6fc3f842f1837e 0xd160df864a864f 0x24621b3c1bf1455))) (q (q (w 0x6fc4724393837e 0xe8e0df89948733 0xfda1dec1bf0dc1 0x6fc4f143f1837e) (w 0x11560df8a7287ef 0x2a2a246c1bf14fd 0x6fc45344a9837e 0x14ae0df85e889eb)) (q (w 0x5421e0c1bf0781 0x6fc2fc4151837e 0x14ce0df853c8a63 0x93a29dc1bf100d) (w 0x6fc046424f837e 0x4d60df8134811b 0x1c7a29ec1bf0d21 0x6fc1284541837e)))) (q (q (q (w 0x9461478944837f 0x2642147c39b0a1d 0x1bca287c6f501a6 0x46c0a345678a3a) (w 0x65424b457183da 0x11b424745db878e 0x1b141d786a30dee 0x178c035830f075a)) (q (w 0xccc198832f0bb6 0x90c15781a280d7 0x1dc44eb881d05da 0x1b14082830b0dba) (w 0x437d815b061e 0xbf44de40018452 0x67c0cd86dd0c0a 0x42f183c7092e))) (q (q (w 0x62b3806b0c4e 0x1db437b845b10e9 0xc3c3628333093e 0x1b1419983351042) (w 0x1bfc00086f9061e 0x6379850f0ace 0x1ae19983351041 0x2664031840514b1)) (q (w 0x66e24f85c511f2 0x434785250de5 0x418886468003 0x1740e0898c8347) (w 0xc4c1c380630a06 0x127c00086470b8a 0xbb60d185670dfe 0x52c37b863d0c4d)))))))) (q (q (q (q (q (q (q (w 0x29c058885310aa 0x1740c080630502 0x26340e08215042e 0xcc43d984a51342) (w 0xc4c0d186c5093e 0x432385670dfe 0x24a44b78354814f 0x127c0c085d9044a)) (q (w 0x1bda0d1c5050a06 0x25b41f186f9112a 0x14c434c852d0152 0x29c34d81a3037a) (w 0x191c19983310626 0x159c37f849f0002 0x1b12035c06b05da 0x4323806b0622))) (q (q (w 0x1bf429086f28003 0x157c2be40018002 0x1c0428b86f280d7 0x13f446840018002) (w 0x435540a78cfe 0x86402c83828003 0x15543e0829505c6 0x143ba81e10a9e)) (q (w 0x68e2fd849f000e 0x25b42a6868703dd 0x1dd424f833b10d6 0x155c2928688842f) (w 0x14e433c832b0aa2 0x1641dd84930152 0x19c479806303de 0x131c0d1821707de)))) (q (q (q (w 0x14003849f0eea 0x2a62fd81d1005a 0x297c2af88c500c5 0x127c05483f909a6) (w 0x2a62fd877503c2 0x16403180670d3d 0x17ec1878235070e 0x2a424f89290eea)) (q (w 0x1f0410b83ee8347 0xb0402c83830016 0x24a42fd830f046a 0x2a60d180a9093e) (w 0xfbc3e0846703a9 0xd941a683830016 0x127c02c82c100c6 0x157c4c041a38152))) (q (q (w 0x141aa41e18346 0x16416083df0706 0x127c0d1833b0152 0x1d7415386ac83df) (w 0x107418480c70a4a 0x242c1aa87c10ab6 0x24dc25a85d909a2 0xcec05480590f66)) (q (w 0x153c0d1886b04da 0x7840f78531093e 0x138c09c87c0842f 0x1ecc10b85110376) (w 0x127c0d1833b00b2 0xe0a09cc1ef03c2 0x16416081390016 0xb742474139893e))))) (q (q (q (q (w 0x25b20d1c49f0e4a 0xb8c1c341e1893e 0x21ac47481e10bae 0x13bc24f833b067e) (w 0x1a620f0c1390346 0x7be140849f037a 0x7840d1888500c5 0x7741178698842f)) (q (w 0xfd41b288e904be 0x13bc054849f0672 0x85c0f081390346 0x4e62b280628153) (w 0x23f403284cf0985 0x19644d83530b3a 0x18a0d1c46d0921 0x89c24841dd86f2))) (q (q (w 0x85e3ae877c83c3 0x2f210ccaaf00c5 0x58432240bd87c2 0x5860b386030bc2) (w 0x8be37284270b31 0x18a14ac49f0301 0x246c0ea42dd8b3e 0xb8e24f800b07d6)) (q (w 0x1af43b185ab0dad 0x22c0f742ed8dda 0x6f4516408b8502 0x164100808b0302) (w 0x1f041ef82dd0672 0x16741718a5b093e 0x7be53582dc8117 0x296c1cb8a3d0115)))) (q (q (q (w 0xb8c0f7849f0a06 0x6ac029867f0b3a 0x7bc02c859d05c6 0x15842f54053893e) (w 0x14c24f81ef06fa 0x74c0dd89c880a7 0x15544a7827d046a 0x6ac1f58a1f14e2)) (q (w 0x7bc02c859d00a6 0x85c3884053893e 0x6ee114876a8117 0xe320c1c18311b1) (w 0x21f41ae84210aba 0x7be000845b0912 0x85e235833b14d9 0x219416ec96b1095))) (q (q (w 0x841a985fa85c7 0x7a407d40218b3a 0x7a605d81911572 0xc2c376897b1379) (w 0x1c6437642fd8cae 0x18dc09186570616 0x49c36b82730236 0x13d42f841238d7a)) (q (w 0x29140af815b0e7e 0x1bb2195c6370cae 0x13a416f432f8616 0x154c2ab82f70b0e) (w 0x2c4081851b0eb6 0x18dc09386d70166 0x1c82093c7550236 0x1cfa091c1270246)))))) (q (q (q (q (q (w 0x195c195816508da 0x10141428754824f 0x20e423d80ad0aa6 0xcc61f6812308a2) (w 0x48c0668a470fc5 0x15f2066c3310e46 0x4cc37682cf08fe 0x1d2433e8637126a)) (q (w 0x439f86d708ae 0xb3c3ca86ec8267 0x63401a8101055a 0x114409981ed0176) (w 0xfb409188390dae 0x17c44a487108267 0x1cfc06687650266 0xfb4091845108ae))) (q (q (w 0x9b44e28552819b 0xb4a099c2f71026 0x9f41868369139a 0x154c2be857910b2) (w 0xbdc0998657138a 0x33423682990c6e 0xfb4091845108ae 0xd43d240cd8dae)) (q (w 0x5a40b585f10dda 0x11b430a873f0176 0x195c195812703da 0x114406681570eca) (w 0x154a066c3ed0246 0x1b6408080ad0f1a 0x2b601a80bb0326 0x195c06981270fc5)))) (q (q (q (w 0x17c40b483b8824f 0x7b40938615015a 0x48c228845708de 0x1cfc391865707da) (w 0x256a056c331146a 0x115c39f80ad0656 0x1d8c1f6812308a2 0x18da056c3310e46)) (q (w 0x1b5c22b846d0266 0x26dc37641278cae 0x195c093873f015a 0x1b5c1f6812308a2) (w 0x1af406687650ec6 0x15541878a02815b 0xfb405680070f12 0xc4432b40ad8016))) (q (q (w 0x170c26540cd82d6 0x4ce5218656824f 0x10720c9c2b511c5 0xc3c39042d381ae) (w 0x236046813485ef 0x88404688f108a5 0x6442368147028a 0x4cc23685a10176)) (q (w 0x23617b86d70246 0x1ec40cb86ef0dd9 0xb209ac6bd04e6 0x185409a852505fa) (w 0x1c4435e8273011a 0x195c05682f70dae 0x5041f28062811b 0x212a09ac1ed08a2))))) (q (q (q (q (w 0x48c09a833b09a6 0x18dc3aa87cb015a 0x28d418586ed0e32 0x2b417b86d704e6) (w 0x1dda110c9f3005a 0xea4209432b81a6 0xcce069848b0663 0xcd616582c51439)) (q (w 0x1c44110832b065d 0x23439f87230cae 0x23635e89f3005a 0x1af417e840f03d9) (w 0xb422882d30c2a 0x2341f4875513e6 0x15a046c2f70246 0x232014c0010052))) (q (q (w 0x37c02940578eca 0x48e1e08492811b 0x8863aa80a90f95 0x11e438842f780ae) (w 0xbdc1ea88e085fb 0x195c17e86d70e66 0x64424980570eca 0xec1b584968657)) (q (w 0x35c01dcab903d2 0x644132832b0e46 0x14ac3aa41e9800e 0x1b5a195c2f70926) (w 0x195c22b887505fa 0xcac39183d50eca 0x124c02b873305ee 0xcae41386d685fb)))) (q (q (q (w 0xcac0ca81530be1 0x18540cb86ed056a 0x1af40f4860905fa 0x54e3b2865705ee) (w 0x1b5c185877f0fd1 0x195c0a989f7061e 0x1af439080570eca 0x89c1e6415385ee)) (q (w 0x125c426892d0abe 0x7a60ce82cf0f42 0x7ba17bc45b0e65 0x171c2e585010362) (w 0xe2414385ad09ce 0x1224212842110e2 0x1ccc3a482f7090e 0x42b687230e7e))) (q (q (w 0xb1c0198a1c8363 0x28dc05d82cf0202 0x18542f88637059e 0x5940b4815f0dda) (w 0x15c0d8815702d6 0x1d9432b81530e7e 0x63c05d813a8363 0x7be51785f08277)) (q (w 0x158c4df80ab01f5 0x123450e827d0546 0x63c05d81ef0276 0x6c451a87870c6e) (w 0x15c39981530e7e 0xf6a09dc7650cae 0xc1407d832d0156 0x18dc0c780bb0276))))))) (q (q (q (q (q (q (w 0x1cfc0d88a350f0e 0x195c02b873302a6 0x10142b5413b8eca 0x2c405981ef8aa6) (w 0x17c402f814d0286 0xcd4246887d02d2 0x63c09d82cb058a 0x28d43c386370176)) (q (w 0x1ccc0a9873f0362 0x4ee3b2865700ae 0x9f6376816b10f9 0x1854143c16510f9) (w 0x6c451a827d0276 0x1d9432b80570e66 0x110a09dc1530e7e 0x110424483d90712))) (q (q (w 0x594218843508b6 0x27420e80d70c2a 0x1d9432b87330e92 0xfac20681530e7e) (w 0x185204ec0570276 0xfac04e828705a6 0x195c02b87330276 0x2760a9873f0eca)) (q (w 0xcda09dc3eb016d 0x42da41538002 0x9f6000858c8363 0xa124c0010491) (w 0x44e840038002 0xa8e00089d2850f 0x230a163c0010ea5 0x41d942f78002)))) (q (q (q (w 0x60008a0085fb 0x33639f80cd0dd9 0x41a195c14f13cd 0x2c01c4107829e) (w 0x5c619581708073 0x2542195c4810bed 0x57c502432f8966 0xcde29d8492866b)) (q (w 0x1021aac165071d 0x3444ff40418016 0x185c36140d18f02 0x79c368844c86bb) (w 0x29bc43980fa86cb 0x34c3cf43878806 0x1b542d5875e8713 0x1ec21c6c6bb0dd6))) (q (q (w 0xf9c228438f82ae 0xefc134890c872f 0xebe0ab884c875b 0xadc2ba853f054d) (w 0x61e0c384a88767 0xb8e26681bf05c5 0x58c39f82650c29 0x195c32c836d02d6)) (q (w 0x1fa436b42658dda 0x14fc22043b992aa 0x54c13b810f08b2 0x16542cb85a704fa) (w 0x4c04f83fd0172 0x59407580e906c2 0x163c2bb82a90512 0x4e21b80c91046))))) (q (q (q (q (w 0x39c240831305b5 0x2e62928648813f 0x3a618680e7805a 0x5f43e28165013e) (w 0xc2c074409f813e 0x127c297898e81d3 0x3a40b485e481d7 0x43e185802d0a4a)) (q (w 0x127a0a9c3130f01 0x17920b2c49b0a8e 0x43c0a9802d0a4a 0x84c3c041538902) (w 0x5f6291802c82d3 0x43c0a9817f02d1 0x2a6c04441538902 0x228c53180fb052e))) (q (q (w 0xcc07c40898176 0x2ec0c1808902d3 0x149418886290226 0x22606a8313005a) (w 0x35633685250d29 0x272a0bfc75d104d 0x23d40bf857b13ba 0x74c16187ce82ff)) (q (w 0x5fc24f87ed10a6 0xc4406380db0d8e 0x26d41788143028a 0x1494314811500b6) (w 0x55c189802d003a 0x55c04480d500da 0x174c075408988ea 0xb02075c6c704ce)))) (q (q (q (w 0x62c49f82050ba6 0x18a408b80eb0132 0xc4408185250d8e 0xc4c06c813d005a) (w 0x2240028071005e 0x27c23a821302ee 0x160ab81530902 0x1d92038c49f0f81)) (q (w 0x9ac32b4005800a 0x1ce0398aba8113 0x1b0c13988350a85 0x127c24d801d02d6) (w 0x80411b84bb061e 0x145c044825b00e6 0x12045328525005a 0x190a06cc00502a6))) (q (q (w 0x40c06c86450ba6 0x12ec29a84eb00aa 0x7411b830f093e 0x1cc514805b0402) (w 0x54c292802d04b6 0x120453285170112 0x257c25f4055800a 0x25c02a89d50e4a)) (q (w 0x1cc0ab8a2900b6 0xb428b808904b6 0x142408a650a4a 0xbac2c5405582a6) (w 0x9540a184fd08ae 0x12f44ea88170e4a 0x25c16180c100aa 0x16a4100805b046e)))))) (q (q (q (q (q (w 0x28a404f847502ae 0x145c044825b00e6 0x2994292802d02a6 0x128202ac0050902) (w 0xd0426380f7084e 0x24c4260842b0046 0x3040178371098a 0x11d40ab878b0586)) (q (w 0x1540e88a29013e 0x54c28b808904b6 0x12045328525005a 0x19bc2264023800a) (w 0x235c54f40d983da 0x10ac063842701b2 0x12e41a08785004e 0x13c4276853512ee))) (q (q (w 0xf1411b8023093e 0x154017878b03a2 0xb4044825b00e6 0x55c53285250a2e) (w 0x120404f847502a6 0x190a011c0051452 0x402013c6c302d6 0x16c2d4405585a2)) (q (w 0x29740ab80970f16 0x12043c080731452 0x18e42b2845480e7 0xb0c03940d99152) (w 0x1da2039c4810f02 0x8044fa40eb81a6 0x4441d386de827b 0x116c52a417785de)))) (q (q (q (w 0x746139882482ff 0x74e19181f50ae5 0x1b0a0fac267141d 0x186a100c6e30222) (w 0xd02102c0dd005e 0x96c03942139102 0x8de3f4801c80e7 0x9ae240809f0a89)) (q (w 0x17d213bc0170c19 0x117a13ec63b02da 0xb2144c33d09c2 0x28dc52442db93c2) (w 0xc2c16d4361865a 0x247a135c26b077f 0x1a413543c18072 0x14c20b85fa84d7))) (q (q (w 0xf6624f8698879b 0x5c425587031489 0x5c6186815704d6 0x21bc1e1852b13c9) (w 0xc2c016817102f6 0x5c40bd8493061a 0x1d520b8c157061a 0xd1408683c30c3e)) (q (w 0x177a0bdc49308da 0x56c2fa893b0612 0x196c49d81fe84d7 0x125c14486e704d6) (w 0x5c40bd849308ae 0x56c31441ff82ae 0xc2c01685250bca 0x124c0ff879d02b2))))) (q (q (q (q (w 0x5660ab817102f6 0x55c0ac8123092d 0x125c1e384ae8247 0x6d2091c1570246) (w 0x292c07f80dd0072 0x55c0b880330596 0x1843c7812e82b3 0x24404c8541077a)) (q (w 0x30407a80ef0316 0x124097c32d0086 0x17c0a48131014a 0xcb416286730263) (w 0xc14098415b9476 0x116c1b082c510ce 0x55c0b8812302b6 0x62a098c45702b2))) (q (q (w 0x219c33a802f1196 0x5ee46581b682b7 0x26c16181eb0f21 0xab40a680c101ea) (w 0x4dc53d80f883d7 0xe8c3b681eb010a 0x5ec3a883bd00f6 0xcb416282cf055a)) (q (w 0x1fda09bc11f0236 0x16cc2e680510896 0xc2c01685190a3e 0x5c41628751077a) (w 0x6da0f5c11f0236 0x120c09b81eb14c2 0x48c08d811f02b6 0x4c422b8159003a)))) (q (q (q (w 0x5c40ab832d058a 0x264185807c826f 0xef4031841f06c6 0x16c06080f501de) (w 0x52451f806100be 0x55c0b8832d026e 0x17242ba407d88ae 0x3be15682cf0eae)) (q (w 0x15f413988010ead 0x114209bc3cf0802 0x120c07781370932 0x1d4403d88670eda) (w 0x1f41758303060a 0x5c400e84570262 0x85a03ec1590246 0x147c2e68a5b08aa))) (q (q (w 0xc2c167802d0afa 0x22043ab40ef8012 0x12343a8876d01de 0xbac18183050962) (w 0x3be03e815902e2 0xc2c0168525135d 0x3bc19682c502b2 0x62a098c17102ae)) (q (w 0x4de0db802f02f6 0x7b407a878f0135 0xe408f81490286 0x5c4098805f026e) (w 0x4c60ab80ef065a 0x35c05d89730ae1 0x55c0b880ef0262 0x17c4208a6281df))))))))) (q (q (q (q (q (q (q (q (w 0x4c606b80bb001e 0x10c20e83ff065d 0x28943f28750826f 0xfcc197812f0302) (w 0xb3c09b80c1083a 0xcb416281310f26 0x6dc2558a1c825f 0x4bc06e803900a2)) (q (w 0x5c419682c50262 0x146077815902ae 0x1ec0888651119d 0x18fc2468a3b114a) (w 0x1441758303060a 0x56400e807d01de 0x37444140518612 0x2fc06b80fa80f7))) (q (q (w 0x6e401c80fa80fb 0xb1405f807b00fa 0xe428c850c8073 0x95c016815702e2) (w 0xf3c2aa403980a2 0x314537841c80a3 0x48c0af83be80f7 0xb4292862880fb)) (q (w 0xe601c807d0616 0xe601c830b01cd 0xe4087812305b5 0x37401840398616) (w 0x1f61a680628063 0x2a8201cc30d0071 0xb401c80c58a4a 0xe7c04840e78626)))) (q (q (q (w 0x43424940998132 0x17840b6862481df 0xc4c26f4123901a 0x1fca098c5a3025f) (w 0x17c0318009069e 0x55c458413780c2 0x56424b878082b3 0x566098803902ae)) (q (w 0x5640adc497107d 0x566098803902ae 0x4c401c815702b5 0x43409f803082b7) (w 0x30409b40318922 0xbc10280ff01f2 0x56c06e80310f02 0x4c401c815702b2))) (q (q (w 0xc424b8ab08063 0xc6098803902ae 0x1b3209bca670e75 0x1a40b04027804e) (w 0x56641f813f80f2 0x55c3c080ef13fd 0xc41b581310072 0x20fc034807881df)) (q (w 0x4c401c80ef005e 0x4c401c813e81df 0x434197841a827f 0x1c060849308da) (w 0x55c09f80dd01f2 0x4fc06e807b01de 0x1e077800702ae 0x144c03dc4f91539))))) (q (q (q (q (w 0x78c1b3839d0d02 0x18c04c820501fe 0xb0c13288cb155e 0x3bc06e80f90182) (w 0x1e040188ab1107e 0x4c400381570072 0x2a742a58148800f 0x55c02d8969023e)) (q (w 0x113a018c7811562 0x71204cc3e90236 0x2ac4003809912ce 0xb0c1b740998072) (w 0x293439f84cf069a 0x1e0441f80350a2e 0xb206ec03914ca 0x145c292808900e6))) (q (q (w 0xe4532878101ba 0x2ac404c81ed08de 0x1b640f640738072 0x26403980d70176) (w 0xe43c08ab1107e 0x52405f830680e7 0x239c04cc05b04aa 0xd4049809106c6)) (q (w 0x1341bd8a0d00c6 0x2ac441f815700b6 0x2ae206ec0390f02 0x4b2077c1ed006a) (w 0x2dc07781470522 0x3740e280bb07d2 0x2ac441f800702ae 0x71205bc0390f02)))) (q (q (q (w 0x1cc05b811f0236 0x1ce00380391562 0x13d44ff40b7871e 0x2dc01c807980f2) (w 0x37c41b407380e6 0x117c440827c816f 0x11a42548151044e 0x55c249849708ae)) (q (w 0x107406d8857002e 0x37601c8857057e 0x16e400e85cf0ed9 0x45c279845d035e) (w 0xe406e8103024a 0x7206ec0b7000e 0x13cc22e85b90b9e 0xe40818125022e))) (q (q (w 0x3741f380b7000e 0x269c27a801081bf 0x6dc0da817302de 0x2dc00385b90372) (w 0x125c1b181fc8023 0x36c0aa804d083e 0x47e113849681df 0x55c00880ef101a)) (q (w 0x5b408f85e08023 0x189433480ef002e 0x2dc00380390022 0xf7406f87b102ae) (w 0x352008c15701ba 0x37603980b7000e 0xe406d89b50189 0x2782062c313005a)))))) (q (q (q (q (q (w 0xb423a80df813e 0xe406e80c50626 0x19d2062c0730022 0x36c0aa806d06ea) (w 0xe4062862f02ea 0x440ab80b7000e 0xdd440240c580e6 0x440628125022e)) (q (w 0x1c01c8073016e 0xb429282d88023 0xb6a039c0390626 0xcac07040b78626) (w 0x16ca062c03901b6 0xb544c289b30a32 0xcc1f081af0372 0x3e407d802d10f2))) (q (q (w 0x55c1898a6b0182 0x37606280070072 0x37419587cd0cd1 0x440038039018a) (w 0x11d206ec0b700e6 0x26d406d80e1813e 0x2dc039803901ba 0x25c0f2803c81bb)) (q (w 0x454061403d8126 0x6241cd803c8187 0x1b402d80c308ee 0x1c0ab80db018a) (w 0x1b601c80e0807b 0x1732061c1131111 0x6ac02c80c58a3e 0x1c0ab80c3035e)))) (q (q (q (w 0xc4c0168061136a 0x6ac27b80c481c3 0x8444e340c5835e 0x31408980bb14c6) (w 0xb407085bb0742 0x26d4003806d0626 0x18400880dd007a 0x30c45e406d80e6)) (q (w 0x1fda061c1570cce 0xfac13989c710fe 0xc4c20e802d079e 0x26d40088383003a) (w 0x3164da800701aa 0x30c0c180851571 0x55c0628667117a 0xf44da80070072))) (q (q (w 0x1b4039801101ba 0x374008806d08ee 0xebc01ec0e7016e 0x19c2db810c80db) (w 0xffc03140738926 0x21606d88790f1e 0x1cc0428123002d 0x125c0ab84930072)) (q (w 0xf4008815700da 0x216177843c80db 0xf403683c70ec9 0x1dea01ec03d13fa) (w 0x101a036c7a90a2e 0xfc205bc03d0072 0x2de05b80c382ae 0x27fc008815700e5))))) (q (q (q (q (w 0x2de01c803d016e 0xe6c1cf888907e5 0x147454e40c5867e 0x14c1e78a7881ab) (w 0x21403840db883a 0x20fc06d80d7082e 0x7400887c9004e 0x362042c039007a)) (q (w 0xe7403183c90a0a 0x79c060825481b7 0x3b44ba40dd8586 0x202c12a80990096) (w 0x129c06e83c90736 0x16c41f81570e4a 0x71403887811562 0xd0406d80d7082e))) (q (q (w 0x1c1ab8011010a 0x2dc01c883f06c6 0x2cc1f9404b807a 0x1b441e4833f018a) (w 0xd04025841d00a6 0x2ac441f8157010a 0x441b1800706ae 0x35401e80b70072)) (q (w 0xf401c80b714ca 0xffc3db80428097 0x444161801d07be 0x1064327873f05e2) (w 0xb4011806f083e 0x14742928137153a 0x20fc0ab85170a42 0x299400887c9004e)))) (q (q (q (w 0x1c0e2805b0096 0xf405b87811562 0xf7c20c40858072 0x21406b841e8133) (w 0xf405b883f0096 0xe418d404b8072 0x1e04161804b14ca 0x21601c803d016e)) (q (w 0xd72062c0390cb9 0x55c02182eb0072 0x2ac432280110402 0x2a7206dc039007a) (w 0x36c22b89130046 0x4410086e50f92 0x36e01e80390c8a 0x36a06ec0230d2d))) (q (q (w 0x30453280c5093a 0xf401c8ab1107e 0x10c47d840a818b 0x31403383df093a) (w 0x12c37280850182 0x2dc41f8ab10f92 0xf4008803902ae 0x4da042c9fd0097)) (q (w 0xf405bca650a42 0x5f2062c039010a 0x2fc076809b049e 0x2cc50540db80b6) (w 0x2ec24e841d00c6 0x147403d40e181ae 0x50c14b800f042a 0x107407d80330166))))))) (q (q (q (q (q (q (w 0x2ec06b81571572 0xe5401e803914ca 0x43403180610742 0x55c36c80e1093a) (w 0x1e0203dc0bb01ae 0xe40ab807b0076 0x18c406b803d000e 0xee01e803901ae)) (q (w 0xbbc3e48111046d 0x2140088067004e 0x1efa03dc039007a 0xec03d864f0046) (w 0xe401e8085018a 0x8c06e86e48047 0x31401c80850076 0x21428b8a648047))) (q (q (w 0xe4132803d0072 0x289440d407b807a 0x2ce13085850a72 0x51402181030f6d) (w 0x2fc0fa800c81c3 0x55c03d80b301c2 0x71402d80270096 0x1e0455880070076)) (q (w 0x8c01c803d010a 0x1ee00e80c50022 0xb204cc8610131 0xe94285851f04b6) (w 0xa5c07d809900c6 0x86c54e800d053e 0x25c1608033006a 0x10c512804f0126)))) (q (q (q (w 0x12c0ab8145008e 0x71402d80c50022 0x1e0455880070076 0x8c01c803d010a) (w 0x93c16b404780f6 0x12c0ab80ed0136 0xec0e2805b14ca 0x11c05f8781000e)) (q (w 0xf401c80851562 0x26c0f180fe809f 0x111404b407b8066 0x1ec00683070446) (w 0x13c20f834d00c6 0x16c062804b02ae 0x1e04003803b038a 0x11c06080bf0046))) (q (q (w 0xf401c80851562 0x18c10f80b4809f 0x25c0198035001a 0x13c5188a250126) (w 0x8c02380bf0182 0x2ac43c081c500b6 0x1c01c8157010a 0xec025803d0022)) (q (w 0x4601c803d02b2 0xd44dd804d1425 0x20ac16981ed038a 0x55c09083e7072e) (w 0x1e04558883f000e 0x522011c0110072 0x55c08e805b00ce 0x2ec09d403b8022))))) (q (q (q (q (w 0x1c0e287890232 0xe4558883f0022 0xb0c28c8264807b 0xb43c081570126) (w 0xb0c06d807a808f 0x13e41608511026e 0x16c0ab8047009a 0x34019806712e2)) (q (w 0x8c01d830105fe 0x2ac41878781107e 0x4401e82030072 0xb0429181368077) (w 0xc3c016803b06fa 0xe4008803d0406 0x30403389708077 0x44011883f0076))) (q (q (w 0x35401c8ab1007a 0x50a011c03914ca 0xba201dc0bf05fe 0x4740fc803d8506) (w 0x17c1808713038a 0x4400381570382 0xe43c08ab1107e 0xec01e40478046)) (q (w 0x20a201ec1570022 0x19544ab404b84ce 0x1362ac84ff153a 0x8c02688590681) (w 0x20fc019804b019a 0x2ac43c08047001a 0x15a4008803902ae 0x25c2025c023067e)))) (q (q (q (w 0x20fc47a85690182 0x115c109404d9562 0xcc0ab897100aa 0x4da027c781107e) (w 0xd8c1a6807b01b6 0x12c02780c100c6 0x11c006803d05d6 0xec3c080230016)) (q (w 0x4441f8ab1023a 0x1dba02ac03902ae 0x22043e4861f08b6 0x8c2b685590062) (w 0xc60088039019a 0xd0416884dd0afd 0x18c02a80370062 0x13402780c10f76))) (q (q (w 0x1e0401e82eb0096 0xec006800b0046 0xe441f8ab1023a 0x2e02381570022) (w 0x2a7413385130199 0xcc00582030fd6 0x55c08e803b001a 0x1e04558883f0022)) (q (w 0x3a005c0470072 0x35c05d803b02d2 0x55c00581c50232 0x2ac441f8011000e) (w 0x2e02380390f02 0x18c00782790179 0x35c05d86d90066 0x1840e28ab90232)))))) (q (q (q (q (q (w 0x1e04023800b00b6 0xe40ab883f1562 0x30c003c011000e 0x1ca005c039080e) (w 0x2c4ff84970f62 0x1e01c8157000e 0x1a005c073092d 0x2a72003c0110622)) (q (w 0x402007c4811552 0x2a4407240118176 0xb0c387401b8036 0x6c07b80c10047) (w 0x1c048809b0022 0x26ac16582630066 0x55c00783050606 0x26ac16580330fc2))) (q (q (w 0x3c0ab8303060a 0x95c13487d48023 0x17c4d582c5065a 0x3c008819902ae) (w 0x3ec51080e48037 0x2fc5318a370a7a 0x1c0ab8a371356 0x6c00780110332)) (q (w 0xdcc02485cc8063 0x53422b8485012e 0x109c00d815714c6 0x1c21582cf0ebe) (w 0xc416289ab04ba 0xde00780110332 0x30407a80230135 0xb144d5825d006e)))) (q (q (q (w 0x440cc81570062 0x7ba011c01b001e 0x115c16782c50f6a 0x3ec53181030892) (w 0x46c05880ab0e62 0x8c05d80a514c6 0x10ac0ab80110036 0x184a007c00f000e)) (q (w 0x3e0a9800f013e 0x3e0078aa90c69 0xbdc209835b0915 0xa12008c4630546) (w 0x160c243401b8676 0x1a8c1d589608047 0xc639a871507aa 0xb7a01bc1cd0059))) (q (q (w 0x24cc37240398412 0xf61d984108077 0xfa023c3e30519 0x1ddc361403f8632) (w 0x12606986c90d8e 0xf2025c3310b49 0x14a4190403d81a6 0x1b2c364887c809b)) (q (w 0x217c01f8794809f 0x1b6a030c24100ab 0x5e431040318062 0x1ce17784ad0fd2) (w 0x8fa027c04f0d99 0x1a5c2ea88ff0b56 0x21617789f880f7 0x25435640918c8a))))) (q (q (q (q (w 0x16ac359409381a6 0x1bc42e986c0812b 0x58c1a2860a812f 0x266371814f1272) (w 0x26e3a1843b074d 0xbe417d843303a5 0x156422d85890aea 0x199436186db1282)) (q (w 0x27e29384b70d9a 0x444052c45b074d 0x2ac2e986b28157 0x29437240ab8222) (w 0x27c08880ab0163 0x740698414813f 0x10ac01383d50222 0x27e0a7809f000e))) (q (q (w 0x15cc2ba85bf1381 0x9bc12182470b22 0x1a42ef86ef0646 0x1b3c29383450c02) (w 0x273c4d240698cca 0x25042ac80690c46 0x12dc36186db0d4e 0x44404b4069813e)) (q (w 0x1ce0888072812f 0x25a055c2bf063d 0xd14312407380e6 0x1aa40e884ad0c06) (w 0x27c034809700e6 0x55c38180d080d3 0x1a60a7809f00d2 0x12636680490651)))) (q (q (q (w 0x1bc12a805b05e1 0x35c0f981ad0bbe 0x12403380530042 0x40c08380130c02) (w 0x250422d83a7066a 0x199436d86d50d4e 0xb428e86cd0d9e 0x1aca009c52500d2)) (q (w 0x14c194405b814a 0x2c2033c0c701a6 0x44404d805b0b56 0x2a41c640138026) (w 0x4e034851d0026 0x242c1d180af0c35 0xfd401a81d507de 0x127c4b2833b099e))) (q (q (w 0xbc05780e480b7 0x2fc128810101f6 0x225c26880810a62 0x2a7424f896500b6) (w 0x101c0038157107e 0x4c0ab80d10e06 0xb428e814f00d2 0x16ac35840138a4a)) (q (w 0x1f2202dc7350d96 0x1b8c02d814f0132 0x16ac35640138026 0x16e36f86c70e2a) (w 0x1a617787e90d59 0x16a037c27313dd 0xd143bd40738026 0x2060a7879914ca)))))))) (q (q (q (q (q (q (w 0x1af2009c01300e6 0x4c1e981110ba6 0xf4c08880690a2e 0x1a60098a550026) (w 0x9c00e87a70b61 0x1c0b5842b029e 0x22e42b7884280e7 0x1a43d6409793da)) (q (w 0x7241e640698026 0x1c443e82a9146a 0x1af451c87cb00ce 0x255404e87330e7e) (w 0x4c11080690026 0x26e28b809980d2 0xaa420b81c90bf5 0x1d8403380531466))) (q (q (w 0x1d740e183290f96 0x26c38a87070d5a 0x88400980690132 0x4c3d680690026) (w 0x2a41da8a648133 0x4c3e5816b029e 0x1eb2034c09900d2 0x1222009c0690026)) (q (w 0xbf2034c3b108c6 0xaf42c98099858e 0x24142f2409b80d2 0x16240858390813b) (w 0x4244409f8b0e 0x1702000c5750866 0x1dcc2c484cb050e 0x10cc19182470002)))) (q (q (q (w 0x1b3c25b85590aea 0x250435386db0cca 0x177c36686c7076e 0xfc3cb40018a4e) (w 0x27a01fc74f0d82 0x177404fc243048e 0xbbc29384e50cc2 0xfc4db85590002)) (q (w 0xfe272800110be 0x272058c0950e85 0x4058803f0a4a 0x9340ec85728003) (w 0x1994367807f0a4e 0xc7c29282fb05f2 0x1a9c4a08559152e 0xfe00086c70db6))) (q (q (w 0x1b043a784e500a9 0x161a04ec7150a4a 0x1e540eb824d041e 0xbbc2ac810b10be) (w 0x14944db86b50cc2 0x403f803f013a 0xfc058805b0a4e 0x1d8a01fc3d30003)) (q (w 0x28e43ca407f8a2e 0x16c01f80010a2e 0x66c02486a68003 0xfe06780010026) (w 0xabc17b82491565 0x108418f806903ae 0x1b04177885f0eee 0x1261a4874f0d0a))))) (q (q (q (q (w 0x24c02484270eed 0x4009819b0652 0x19bc038409d807e 0x1db4194842700ae) (w 0x109c2178013093e 0x127c3b683290092 0x1db419480930026 0x424f8013013a)) (q (w 0x25401f4001807e 0x1e52000c0010e86 0x600086c70eba 0x18940f688eb11bd) (w 0x1aa413985591026 0x864334403f8d86 0x18940f889690e36 0x11341ee88131352))) (q (q (w 0x1bc4009803f1212 0xfe36186a904e6 0x12619484270665 0x1bc4354803b007e) (w 0xfe00086df0dca 0x19420e83e90cd1 0x34c025405792f2 0xec02b80488097)) (q (w 0xfc1bc837f0d52 0x1b7c37286f10026 0x12c354403b8002 0xec0cd8329084e) (w 0x1b7c37286f10026 0x436f831b0002 0xe6454c82988003 0x264c1a2812a8077)))) (q (q (q (w 0x226c20e8a750d7e 0x96419f83dd08a2 0x202412f403b8076 0x11a423684cf057e) (w 0xd1431d403f8532 0x9cc0c988130c32 0x2042024c6db0d82 0x3f401e404b857e)) (q (w 0xca4353804b068a 0x40a7803b0092 0x21742d8403d8026 0x27c3b8404b8c42) (w 0x123c2ac83c70bba 0x12c08287e90cc2 0x16c2025c527057e 0xd141a180578516))) (q (q (w 0x12401f803d0096 0x4272803b0652 0x1c5201ec14f0026 0xf41e9403f80fe) (w 0x4143f48a828093 0x4c23686e7057e 0x4143f48a808097 0x296a032c6e7057e)) (q (w 0x107c1a9841d07d2 0x25a415b8827018e 0x4c00080650686 0x4024804b00b6) (w 0x2a02024c03d007e 0x12419483d300de 0x16c201fc03d007e 0xf4c01f86ad0eba)))))) (q (q (q (q (q (w 0xf601e80490652 0x11a432f846103a9 0x8cc12f403f893e 0xa6423484cf07ea) (w 0xf8c28d80708093 0xc52025c49f10aa 0x12c24f82590092 0x12428b82ec8093)) (q (w 0x40a78013007a 0xec18d403d80b6 0xf40a780130002 0x16e40986248077) (w 0x16a02bc0570d51 0x1b0c3548273068a 0xec19480570636 0xf436f86c30002))) (q (q (w 0xec024831a8077 0x53c00980010dbe 0xee0398001807a 0x11bc0ea8447014d) (w 0x1f7201ecab108ae 0x12c03182c306a2 0xed4017849f11f2 0xf44b4888d0cea)) (q (w 0x9c41f801314ca 0x5ac0a787811562 0x342013c03b0002 0xbe0ab814f0e2e) (w 0xee552851706d9 0x1e6201ec46d1005 0x58c01d803d1546 0x53c03c846d005e)))) (q (q (q (w 0x9e01380130002 0x1f1412d883b0a6d 0x2242ac84cf078a 0x1e0422b81ed0a2e) (w 0xee36f86e5029e 0x51c0578035120d 0x2ec2288135025a 0x1c0ab80dd0236)) (q (w 0xec3728781107e 0x9c378814f0f56 0x37201ac0130002 0xee23781d507da) (w 0x1b9401d888d01b9 0x4c01a80270f56 0x1eb201ac14f0002 0x1eac01a846d005e))) (q (q (w 0x4c0a78001004e 0x9e0f8881e8003 0x299201ac00100f5 0x53c01a8a9d0a3a) (w 0xbc3e5403b8002 0xd40a7840708da 0x4e00080130076 0xbe31983450c21)) (q (w 0x1d7201ac01314d1 0x1d643ca82b70252 0x4c32e80350026 0x204290802e806b) (w 0x29340b1815d0eaa 0x197401a801302d6 0x6fc3f740138026 0x1d3443488651386))))) (q (q (q (w 0x17cc2994035899a 0xe00181b08077 0xf60f386d108a1 0x12645484010839) (w 0x6a02bc65f08a5 0x29d40d7401b8672 0x107444d84050d7e 0x18a02dc3dd115e)) (q (w 0x16c425806589a6 0x29440508a2680b7 0xfdc14783150f72 0x127c00d83e7099a) (w 0x225c284401b8eda 0x1be266825b156e 0x1c63e0851b08a1 0x213400583ff08f9))) (q (q (w 0x31c543841d0926 0x124c54982988017 0xf7403e4073833e 0x7a203cc41d083e) (w 0xb8203dc2cf1386 0x72c1ad838b0006 0x104c245895b045a 0x34c20883d10712)) (q (w 0x1ab438a842704e6 0x1d1c29287090cd6 0x1b2419940038652 0x120400186c70d4e) (w 0x38652 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150643533478849101855),(1,614082944138178944221818650655),(2,8671010151721199214625),(3,1761313),(4,98967590600839),(5,68010121102119054889705495),(6,98967590600843),(7,128649974784033),(8,123314123386407214714716182),(9,136352328269855),(10,1121525515335147634),(11,123709487775768),(12,10604134430),(13,41377110001515992673089556046232666226),(14,442401),(16,1058472920454586482),(17,526974488622374944),(19,94018646540347),(20,9135277370663953366342554496281125236300079833102),(21,36573252854964684002082833),(22,1425454),(23,8892366595144202551320),(24,614084152805446904242982281247),(26,75264524642109967228731536),(27,1121523314097201198),(28,270248416523952154),(29,1121528813870252146),(30,9187564043225844105331),(31,41210936229538910693161489344259833970),(32,4462669911486872341406305186078859),(33,4462669911486872350414054800654482),(34,8892389102153331114141),(35,1121520566727778418),(36,75264524642103917632733299),(37,8671010166568230797426),(38,508957339790311456),(39,74961665939354409704570912),(40,124256760250451),(41,1058472920454709362),(42,284758249259498832056902074400),(43,8855495625552529277082),(44,129207784546474),(45,75264155689210246304727155),(46,1085496717980836020),(48,284760365101201715828233789472),(49,14228750536),(50,1121524415823773900),(51,71032915135853724371771415),(52,53331616178208),(53,136903493353586),(54,8855301933380928413729),(55,75264524642103367541334130),(56,581901642269130707682784133234),(57,123709756547217),(58,123707541659702),(59,86871284777103),(60,1040451924875903126),(61,9187519003929290678386),(64,1085473068547317791),(65,1080993118353195178),(66,9150296665039149727774),(67,1581135),(69,74962256117996403187638304),(70,8671010164365583343730),(72,9150449838553771016222),(75,299616249482075214136364908575),(76,123314123386399517395124249),(77,16617317536657175978114537074037358617),(82,436899196935864346),(84,1058472921126355058),(85,7084387479601428234272),(86,1080984316958097520),(91,1035951072483721249),(92,10603585566),(101,117658348617751),(108,9187564043225441599641),(111,123148456697881),(116,1581086),(117,36574249231378683204657183),(121,132506252378321),(126,9150422813659485626426),(132,1917121),(135,106112536551457),(147,15053047625036465766440),(151,1884319),(153,8855148809891132956722),(154,581898015048859899945064489075),(156,1121531011081502901),(158,1062978719373975691),(160,8670960626972396986483),(169,9664471073),(176,864778000075456545),(178,71032915320488666857955383),(179,711652313672458273),(187,475398294931322450986462871583),(191,131956025860189),(195,1085491219952558233),(201,4243043903368260214809),(209,1013430326641557661),(210,9150593986729075130400),(211,13060817284972170494002),(212,91819019944070),(213,94018043199622),(214,1116972981198831730),(215,124804368777350),(217,14905419600110310195234),(219,95117554827398),(221,16108011567),(223,1121528813869998255),(227,15705333875),(232,4464630012234143359001),(234,9150643533480191475826),(237,136905372541043),(238,1058466323184050376),(240,1013430876665806993),(243,1121528813870358643),(246,121510733349021),(249,436899746691670033),(254,986403230916870298),(256,8043645209524696244251),(261,490925348692049965),(262,1884214),(272,131956496613490),(274,98968060395688),(275,123709286916241),(277,252231818991230998),(279,67707889543593025895661600),(287,15704997946),(290,123616834470152191827386402),(293,2271877482961575959456478019256354),(294,2271877479334687806636249575604240),(297,1425515),(303,1085495068646342832),(306,1080969474289303585),(312,517946396297633818),(314,131956496572573),(315,118207701319704),(317,102816485367922),(319,98967590625448),(320,102266662445202),(323,1824012831176761416),(325,136352327991353),(329,1116976276444995638),(330,9150643533478043730034),(334,71333006696401531641987104),(336,1117024664621293736),(338,4243016880121228697647),(341,2176963526168177491990),(344,123617129618052973334986786),(348,9187564043215508561952),(351,105565599793213),(358,136905372475561),(361,118211594100883),(366,9187523506980235903091),(369,75264524642108865099464819),(371,1117015867252736089),(398,15436283928),(403,1121528812528042168),(404,14362820694),(411,132506251952285),(414,136903225057395),(418,132506251927705),(420,436896997912944662),(421,5755821050194517671962),(426,436896997979709465),(428,1058466873409265803),(434,9187564043225844498547),(440,1040455773166362759),(443,1008923974476439630),(448,864734013167108128),(450,1053963273782313164),(451,527426234951974958342899630214),(452,4243142982560062423071),(457,1035951623783448776),(467,3579082731498452025370),(470,1085496716571451537),(476,594277112176858300195380060191),(479,15033966688),(480,7121249443657142165638),(489,16107651130),(492,8671014676762310541426),(497,120410819158130),(502,120410684416114),(506,127008761258150),(508,1121530463406276722),(509,9187564044875917402320),(515,105563720744993),(529,16107962464),(533,14362001441),(534,544998782669357081),(540,101709188136992),(543,9187564043226314358899),(554,9187564043223227007144),(562,544998783340470301),(569,8670960626971792859293),(590,118211795427475),(591,129208120270962),(593,15436898419),(596,132506252435616),(599,1966273),(600,869298643206905995),(612,6567554350629926445082),(621,1917158),(637,1080969470195408960),(643,1058458625931321514),(648,131957301805228),(650,131956831666206),(653,1058472916428152946),(660,62128581476401),(661,8523409193480435769459),(664,9150643533480057020530),(670,58337017197027276717432967),(675,4243192539750297198647),(676,134705409843314),(682,124258908258418),(687,136905641074802),(717,136347294523470),(718,127008022642823),(725,544971292999606304),(727,1035926881885814886),(744,8670983144970533838963),(745,517949695235383322),(755,9187564043226246914162),(759,8486367044206531452959),(775,79168461332495),(782,72844901912760708811284618),(783,1040451375120064627),(789,123709823656093),(814,15436611648),(815,1080993118353596618),(819,837749804301860922),(822,80273610948686),(823,116004383023126),(827,4206294548001774329887),(829,1058472916629209118),(837,616566985867583820107105140768),(838,792727004046802990),(841,1753174),(842,1302574),(843,15705047104),(844,1044962122310992040),(845,9187564045425672831090),(846,9187537021627811831922),(850,616566985867583820107105132576),(855,1121520016501768337),(872,1121528813870276723),(897,132506251952273),(909,1085496717511073962),(915,837756402579431502),(918,1531950),(919,15705260122),(928,292764215570325529),(931,1581102),(936,124806650757288),(938,1966310),(946,1966239),(954,1058473471284658290),(958,508942495779250208),(961,1121528814205984976),(969,102266997989522),(971,436884901942722591),(980,16107421726),(982,16107700288),(984,123709756276893),(990,15436333086),(991,15704768542),(993,12885426223),(997,1966314),(1000,1121528813870227632),(1002,16108044462),(1005,128657894260832),(1011,544999332425170969),(1012,517946946456313882),(1018,864777997994369054),(1019,8670987639222433071242),(1020,1116979576859156510),(1022,71032730754029767500349595),(1023,1085494517279621265),(1031,136904768725107),(1032,544971293066715168),(1033,32438948716573),(1035,129207784136843),(1043,517946396499173398),(1047,136904768495769),(1054,1121528813870252205),(1055,1008911880251703329),(1058,126458267320520),(1059,10469908508),(1061,136904768651379),(1063,9187564045425672847533),(1065,124259646742642),(1066,1017933926604423282),(1069,8080583716078418067488),(1071,35738087718944),(1072,73752592532275843088703636),(1074,1121528813870252208),(1077,124259109585010),(1079,711654513233231905),(1091,1581110),(1093,15436824666),(1097,136904701657257),(1099,8671014676764995158130),(1100,50031738896413),(1102,409863304178450463),(1103,8670987648570161209459),(1108,136905574195431),(1113,1117016966630621298),(1116,391843957598208031),(1118,8265006138415116664865),(1119,1062978719844090060),(1120,136905372786869),(1123,15089887047995372142626),(1124,1121528813870293106),(1129,136904701190297),(1141,124802355322930),(1143,127008022667399),(1148,1085496717980950733),(1152,66499000698567076326113426),(1156,120960977551507),(1160,1121520564580032626),(1163,990912328974876819),(1166,1008921229120831632),(1168,72846082387277389140992030),(1171,91812912316438),(1172,1040455772025503878),(1176,1121528813870399654),(1182,522480784801194034),(1187,1085496168627437740),(1191,1058473471284396146),(1196,127006881923171),(1200,391858252256043039),(1202,1085496717980590253),(1204,1058466873409249419),(1207,1085494518957547689),(1211,1121528814205984944),(1215,1040455772226838663),(1220,1121523315976298665),(1222,8707921672960638042284),(1233,1040418382992457758),(1236,8117553791805231087658),(1239,98967590600782),(1244,4685796232327918636607165634232434),(1246,292766964819157017),(1249,136905372786872),(1251,1916975),(1258,1058470171944280203),(1260,1884353),(1261,1302582),(1262,1121528813870096557),(1264,15033172015),(1266,1884207),(1268,15704719384),(1269,1085496717980688557),(1273,1966127),(1277,265739868959989786),(1279,864778000343892001),(1283,9187559527530582114419),(1290,8855495625552462184620),(1291,981886983951990811),(1292,136344676868153),(1295,1017931725836279922),(1318,15436873824),(1321,103907808591898),(1322,16107913306),(1323,119853277749326),(1325,1080993112984207494),(1327,9187537018878160076914),(1330,1008911880251097121),(1332,15436562490),(1334,1035948325248606408),(1335,7859263322892843270280),(1339,88515048595504),(1341,680106769611423799),(1345,1966134),(1346,123709823377561),(1348,75264524642109967161622680),(1351,4243142982560129671193),(1354,9187564043226314358960),(1357,75264524642091273853288628),(1362,864777999538044961),(1363,16107372568),(1370,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe203ec19d0951 0xea4014824b05e6 0x1044209802b07ae 0xa4c08285250a2e) (w 0x9c403e80cb0bfe 0x177435e8621020a 0x1cc28b80750c1e 0x1ad433086c10d66)) (q (w 0xca40a783170d5a 0x1f40e886068053 0x14944f987150e0e 0x1f9a014c0290e8e) (w 0x34c20882a70a7e 0x1f407e86010576 0x1a9c36685170dae 0xc01486db0d8e))) (q (q (w 0x25bc1ec40038652 0x23e40318029899e 0x271c015c49f0096 0xe6257830b005a) (w 0xac417a820b0b0d 0x7c44d44075854e 0x11c4084871b06f2 0x31c03c84650c52)) (q (w 0x1fe35682730e2a 0x9cc03a85bd034d 0x1c2425b859b00eb 0x1fc35687150cd6) (w 0x94c01c8003095e 0x1fe04386c70616 0x9da044c52b0c55 0x1c54383807d03a2)))) (q (q (q (w 0xc03f84af0d5a 0x1b1a001c0870072 0xe0018039810e 0xc943c9851b028d) (w 0x21ac0c780c101f6 0x1b1a03ec49f10a6 0x53c2928a170556 0x10c01984b080ff)) (q (w 0xe1c53783ff0cda 0x114031849d0182 0xf3c1a5841d031e 0x31c30f859d083a) (w 0x744194860700fe 0x1c1450b827301d6 0x271c36386ad0e2a 0x53c016852513e6))) (q (q (w 0x1102019c30b0006 0x1fc52b826d00a2 0x1c1450b849f00ce 0x53c29289c70d5a) (w 0xce00180330e8e 0xc2021c55900e9 0xefa022c273012e 0x147402140518066)) (q (w 0x114338872b0e0a 0xc25b80d30062 0x2c03f4031910e 0x9cc01883290e8e) (w 0xe40018051110e 0xc611084228017 0x2c1df80a90211 0x2472001c0030066))))) (q (q (q (q (w 0x1e0c4bb833d04d2 0x8c2a1400b89d6 0x2c42d81030fd2 0x9cc24d870706ee) (w 0x65c25440238d5a 0x204c314882f0046 0x271c16684cd0d32 0x1ab41398003095e)) (q (w 0x8e01685250d8e 0x18c3e8861d0e35 0x113431483dd12d2 0x1ab4139800b1026) (w 0x2e0ed81e70d8e 0x8c00580890e4d 0xb434c8525138e 0x12bc16684cd029e))) (q (q (w 0x181a005c30b0006 0x9cc03f80c9105e 0x1d1c29286c70d5a 0xc25784cd0016) (w 0xc2c34d81088017 0xe00184af0016 0x2e129800f0fb5 0x51c33683050a79)) (q (w 0x25a40038157026a 0x294c19640238182 0x209c1c482ad045a 0x18c01181030067) (w 0x18a43ff81ed0282 0x181c087815f04d2 0x34c0ab80df0e0e 0x149400e80070856)))) (q (q (q (w 0xc257800b005a 0x34c0ab80328047 0xce00e80070856 0x151c1a381c912b1) (w 0x1ca41ea89610712 0x74003842b02a6 0xca021c0230006 0x8c0218269142e)) (q (w 0x12bc0a7802d0a4a 0x1b1a011c30b0006 0x8c01c40338a4a 0x10e0ab84a88047) (w 0x1d1c13989fb0711 0x53c0438043142e 0xc003842b003a 0x8e01c8023095e))) (q (q (w 0xa2007c00f0e79 0x23e40314029893e 0xf0201cc49f0096 0x30403e85050a7a) (w 0xeb403188bf10d6 0x57c08786070c52 0xa401c83bf01be 0xb40058525093e)) (q (w 0x8c0018157029e 0x1f52005c30b095e 0xfc24940438616 0x1ec022c1d507da) (w 0x2a2028c0a90096 0x1cc43740678f62 0x10c054805100ce 0xc0038157029e)))))) (q (q (q (q (q (w 0x2a2001c00b0046 0xc084830b0056 0xe4ec800b0046 0x245a005c3e905a5) (w 0xc074402387d2 0xae29086528007 0xc52021c1f70059 0x8d401640518452)) (q (w 0x1ce118802c80cf 0x1a6203ac2290d35 0x8a43fe407b8452 0x1fe11487f680fb) (w 0xb2043c2291251 0x8a44c6408992ca 0x2564ea802c8127 0xb204bc9890059))) (q (q (w 0x25fc016409d86e2 0x28611489b8813f 0xb2053c1bf0059 0x4f401640af85c6) (w 0x2ce11483d88163 0xb2014c2290051 0x1c215402d80de 0x2d626b806280df)) (q (w 0x4bc00180130f79 0x2f6001865c8177 0x4205fc2b5151d 0x4642f8529048a) (w 0x1ae03580b50b01 0x2d634980c70839 0x3060ed8a6d00c5 0x18c26c8565135d)))) (q (q (q (w 0x30e2be81db0b02 0x18c26c85650b5d 0x14842be81db0b02 0x34c41382ad0186) (w 0x29a43de80c10d26 0x128c47c80890176 0x227444540898eaa 0x29a413980bd0f7a)) (q (w 0x7f2044c6950112 0x1cc16f85390206 0x1c6c281837903e2 0x10e403540738672) (w 0x1d54035c2ef00e6 0xc32e80bb0112 0x19dc445407394d2 0x197453487bd00e6))) (q (q (w 0x22434a8003149a 0x27940018695016e 0xeec21c832680e7 0x2260ed8393108a) (w 0x148431483450c0d 0x204c3de402f805e 0x2de18e802f030e 0x2dc4458899005d)) (q (w 0xbbc0448693017e 0x2ec05e8a6904e6 0xba044c0730eaa 0x44413689bd0992) (w 0xbbc035888b113a 0xc34a865d0032 0x2ec3aa80730112 0x101a00cc9e514d2))))) (q (q (q (q (w 0x640ab8337025e 0x66001875500e6 0xc00c80010f51 0x1ae0028422805f) (w 0x15d2017c695005d 0x24403784270ff2 0x1ce32d87f50c9e 0x2260ab870302cd)) (q (w 0x2241a2892113fd 0x1914039808502ae 0xc00c80010c86 0xc8a017c695005e) (w 0x1ce01782b7054a 0xba042c9f3005d 0x1c52044c0030f86 0x149404486c700e6))) (q (q (w 0xcc0174073805e 0x2460b287288113 0x149453280050e0d 0xc00c8073005e) (w 0x61c2168606816f 0x24f438240bb856e 0x19243e180bb0ab2 0x1c54292827300de)) (q (w 0x1cc05b80890a4a 0xc00c8001010a 0x234050402f805e 0x1ce24f802100a6) (w 0x2162098347010d 0x401787650cf5 0xa52044c0030032 0xfb403d81bd0502)))) (q (q (q (w 0x12c01c81d5099e 0x433d8695093e 0x8bc34940398006 0x433d869500e6) (w 0x13a03dc0390006 0x433d869500e6 0x1ec2d580390006 0x13e00c802f0112)) (q (w 0x1a5402785250e29 0xbc00180010cf6 0xa84247404f8032 0xfd41a881cf0eea) (w 0x1fc0d6837900c6 0x7541f6803f06b2 0x13c054804b0072 0x433d869500e6))) (q (q (w 0xbc00c849f0006 0x1a5400289e0807f 0xfc00180010cf6 0x112000c019005e) (w 0x4054804b0072 0xbc01f8157000e 0x1e5c31240018032 0x2184156881303da)) (q (w 0x1e42be8a5b0146 0xbe0318095013a 0xb242098429154d 0xbc34980d30afa) (w 0x108c1e987a904e6 0xfd41a380630aca 0x25c033827f098a 0x20c28880930d2a))))))) (q (q (q (q (q (q (w 0xbe00c80010006 0xf401188170351 0x12fc21f802503ce 0x401784cd1262) (w 0x2740d540258032 0x197c484881700fa 0xde402c889f00ae 0x9600c802511f2)) (q (w 0xbe00588ef035d 0x15f43a884d30271 0x2a9c15688d30b02 0xbbc0b58193063e) (w 0x108c1e987ad0f52 0x401280030d2a 0xd9201cc9f30032 0x1594454403d89d6))) (q (q (w 0xf2c13380630ea2 0xe43c18977067a 0xf400c8001004a 0x9400c80010072) (w 0x64c0178aa68073 0x1a541e987ad0f52 0x4ca017c0190006 0x9cc01ec813108e)) (q (w 0x11c434a83d30f52 0x94058802f0282 0x174c3d640258072 0xe84229810307a6) (w 0xe41bc8003004a 0xe41bc836513e6 0xee2012c0190002 0x1ea40bf8177009a)))) (q (q (q (w 0xc52a84230f5a 0x152017c69507a6 0xc3d640398e56 0x108c0b587a8807f) (w 0xc017806b007e 0x1164f980250032 0x10240a5808f028d 0x29c45480af10ca)) (q (w 0x1360ed81e700c6 0x1334026833f1095 0x116c34582bf05d6 0x641d381030006) (w 0xc36180450002 0x1b2c366845b0d8e 0x804052404d804a 0x191437286e30dbe))) (q (q (w 0x364425404f8006 0x64c3058055899a 0x116c35240678c9a 0x1ac44e864e80d7) (w 0x114012804f00ce 0x13413980010032 0x15441f404d8d2a 0x114001804d0d2a)) (q (w 0x1152026c0010032 0x13e4e188d30592 0xc3e182b90065 0x13402280010032) (w 0xc02788bc8067 0x14940028a6480ab 0x1bc21f80550122 0x1140268033000e))))) (q (q (q (q (w 0x400c8003004a 0xdfc283805a800b 0x2c47781b7012a 0x1a543d48193154e) (w 0xf4c4f987ad0086 0xc00c8001000a 0x1cdc030873e800f 0x1c243358010804b)) (q (w 0xc7c15780d30a2e 0xa1c0f9401185de 0x217c0d98349049a 0x4433e87490e22) (w 0x34c18f82af0566 0x1a543d4401185de 0x1a4c10380110067 0x1eb42728025000e))) (q (q (w 0x27cc001800507a6 0x1c4f9802e800f 0x213c13082dc800f 0x1c008c4cd107a) (w 0x1e00280190002 0x108c4f9816b0065 0x40088007007e 0x1672002c0050032)) (q (w 0x5c52d82b514f6 0x64423689690046 0x281c24740078f62 0x1ec40ca80070ba2) (w 0xf43d4400788da 0x641e98273000e 0x1e01f80050002 0x9cc01c889d0f51)))) (q (q (q (w 0x1c01f84e507a6 0x1e3b2800300a2 0x4645c80b5054d 0x191454288eb1511) (w 0xc36182730022 0x212c36888a90aae 0x133440789c3055a 0x1400380010032)) (q (w 0x10403b86668023 0x13ac226868d003e 0x77c01b81a109da 0x25dc22a804f012e) (w 0x270c00180a7109e 0x1b4415c86c70a4a 0xf1c42584090926 0xa6c54d880f091e))) (q (q (w 0x1445484cd1386 0x6400380010006 0x61405540178022 0x124c1568011002e) (w 0x1c266880f1386 0x400280190006 0x2a9413a86ae800f 0xc132806d0a2e)) (q (w 0x1c0ab8001000a 0x124a008c9f30d2a 0x55c00884cd101e 0x640008005000e) (w 0x1640138056800b 0x14a4056400786f2 0xfb4038845710be 0x1c031809f14b6)))))) (q (q (q (q (q (w 0x127c025809505de 0x6400283d30f5a 0x19dc52a40078006 0xc3d680070062) (w 0x1427289a307a6 0x27cc34a89f30032 0xfc0b58422800f 0x6400284e51346)) (q (w 0x101a008c695000e 0x4405486950f62 0x1400381570006 0xea003c9f30032) (w 0x1742af806306c6 0x133400a83f90eea 0x4002849f000e 0x163e580018032))) (q (q (w 0x49a003c00109b5 0x3c40244011918e 0x270c12f88c11512 0x124c05384cd152a) (w 0x4c34a87be802b 0x44e380010006 0x10240c6814c802f 0x2bc42589dd00be)) (q (w 0x66266804f1152 0x2c00c86d11201 0x71c0c9843f13d2 0x1efc0028007002e) (w 0x411f80030d2e 0x15243e883848017 0xb401a88a9014e 0x1cbc22b800b0036)))) (q (q (q (w 0x2ad411f806b0d4a 0x1400080030d2e 0x2e34a8017000e 0x3c28e869514c9) (w 0x2e00080030016 0x2a007c3e308a1 0x52005c001138e 0x125200ac1c703ce)) (q (w 0x3cc11c83fb14ee 0x542f388c9128e 0x2c4e38697047e 0x140038017099a) (w 0x1904000c0030002 0x2a0a002c0030026 0xc35440078002 0x410640038002))) (q (q (w 0x4e00086a68017 0x1c00982b90005 0x1e03480988007 0x7400280030015) (w 0x44ed40038002 0xe18480018006 0x2002c27b0001 0x484000400b83f6)) (q (w 0x5639680008027 0x200bc3110001 0x2444000401985ca 0x764f580008037) (w 0x200fca1f0001 0x11a4007400188e6 0x15d41af8010801f 0x4615b88110ae6))))) (q (q (q (q (w 0x32415a822b0e81 0x462ac80108047 0x52012c9e50029 0x87414e402793e6) (w 0xab40058505109e 0x8c3038581009e 0x1f0c00a8525099a 0x1f0a011c0150006)) (q (w 0x42016c0150006 0x1c2418b8381047a 0x149450c87150cd6 0x12dc00a8023005a) (w 0x2e40138527004a 0x271c00a4011802a 0x1ab2008c0110047 0x4400a802f8a4a))) (q (q (w 0x26c463831e8023 0x1e003823b047a 0xb418b85250101 0x4600a80270022) (w 0x5c00880b90029 0x14c00f80e28023 0x127c042402d893e 0xc63498011002a)) (q (w 0xd52016c0210059 0xce372860309f6 0x1d2433e80070645 0x1df439f87110c2a) (w 0x5403a8026800f 0x1c01940358022 0x52003c83f0d26 0x134444b40338f86)))) (q (q (q (w 0x22cc298833b0012 0x1c337849f003a 0xd414582e70062 0x32c349867b002a) (w 0x772003c011005a 0x224c0598a5f09a6 0x2624f8015008e 0x52018c0110152)) (q (w 0x54019808b0a4a 0x11b442a81e0806b 0x55c20381610026 0xde00880a9093e) (w 0x134443580050449 0x23e4014889700c6 0xc401b8035003a 0x127c01680070152))) (q (q (w 0x544f28011002a 0x1600b8015138e 0x9fc19c84d5112d 0x127c00d800b142a) (w 0x160018004800f 0x21aa004c0110011 0x18a005c8550032 0x2c00a88f90052)) (q (w 0xd4005c011093e 0x11c400040098012 0x2600480248003 0x18c52d837d14bd) (w 0x1a74010801f11a6 0x66008849f000a 0x224c02c80650165 0x157c00c8015000e)))))))) (q (q (q (w 0x24008849f07f2 0x1e01a80150376 0x9400880750029 0x249c4a74019800e) (w 0x1554006826d09a2 0x21c0d684170a62 0x14c010801f018e 0x4424f801d002a)) (q (w 0x1a4c29281a4801b 0x1c0048015001a 0x9400a802f0032 0x940058026800f) (w 0x2405480248013 0x52003c0070022 0x1c019816b13c2 0x4433d802a8013))) (q (q (w 0x26004800714ca 0x1dd455285210bdd 0x68c1b48363044e 0x4c000800f00c6) (w 0x1c203800902ae 0x141a282210022 0x1c00884070012 0x433d85148003)) (w 0x1c2038009068a 0x5c01180050022 0x6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h55 h59 h62 h91 h95 h97 h103 h108 h126 h143
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z14 1),Z1065,(R u98 Z2151 98),Z3924⟩,⟨(R Z377 u136 136),(R Z1282 u91 91),Z2435,Z4011⟩,⟨(R Z617 u108 108),Z1534,Z2776,Z4095⟩,⟨Z804,(R (R Z1899 u97 97) u103 103),(R (R (R Z3122 u108 108) u123 123) u128 128),Z804⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1119 82),Z2224,(R Z3944 u91 91)⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),(R Z2537 u97 97),Z4030⟩,⟨Z654,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u63 (R u55 Z2823 55) 63),Z4119⟩,⟨Z824,(R u98 Z1948 98),Z3496,Z824⟩⟩,⟨⟨(R u65 Z221 65),Z1191,(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z3964 u91 91)⟩,⟨Z498,Z1413,(R (R Z2642 u119 119) u123 123),(R Z4048 u91 91)⟩,⟨Z716,(R u98 Z1740 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4138⟩,⟨(R u82 Z910 82),Z2054,Z3799,(R u82 Z910 82)⟩⟩,⟨⟨Z288,Z1224,(R u62 Z2341 62),(R Z3983 u91 91)⟩,⟨Z556,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2697,Z4068⟩,⟨Z782,(R u34 Z1815 34),Z2995,Z4162⟩,⟨(R u82 Z1000 82),Z2094,Z3903,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1077 18),(R u98 Z2163 98),Z3929⟩,⟨Z385,(R u18 Z1297 18),(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z4017 u91 91)⟩,⟨Z628,(R u127 (R u95 Z1583 95) 127),Z2795,(R Z4106 u103 103)⟩,⟨Z812,(R u34 Z1906 34),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z812⟩⟩,⟨⟨Z146,Z1129,Z2230,(R Z3949 u103 103)⟩,⟨(R u65 Z441 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u34 (R u18 Z2557 18) 34),(R Z4035 u91 91)⟩,⟨Z664,(R u95 Z1638 95),(R u55 Z2863 55),Z4124⟩,⟨(R u82 (R u65 Z859 65) 82),(R u55 Z1964 55),Z3613,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1200,Z2309,(R Z3969 u103 103)⟩,⟨Z518,Z1436,Z2652,Z4054⟩,⟨Z721,Z1751,Z2946,Z4145⟩,⟨Z917,(R Z2058 u103 103),Z3823,Z917⟩⟩,⟨⟨Z307,Z1228,Z2356,Z3988⟩,⟨(R Z588 u140 140),(R Z1498 u125 125),(R u55 Z2704 55),Z4073⟩,⟨Z786,(R u98 Z1837 98),(R Z3016 u126 126),Z786⟩,⟨(R u82 Z1010 82),Z2103,Z3908,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1094 18),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3934⟩,⟨Z400,(R u82 Z1319 82),(R (R Z2483 u108 108) u111 111),(R Z4022 u103 103)⟩,⟨Z634,(R u127 (R u95 Z1595 95) 127),(R Z2805 u126 126),(R Z4110 u103 103)⟩,⟨Z816,(R u34 Z1922 34),Z3327,Z816⟩⟩,⟨⟨Z176,(R u95 Z1157 95),Z2236,Z3954⟩,⟨(R u65 Z449 65),Z1398,(R u98 (R u82 Z2583 82) 98),(R Z4040 u91 91)⟩,⟨Z670,(R u34 (R u1 Z1666 1) 34),Z2904,Z4128⟩,⟨(R u18 Z894 18),Z2013,Z3637,(R u18 Z894 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1212,(R (R Z2325 u111 111) u125 125),Z3974⟩,⟨Z530,Z1440,Z2680,Z4058⟩,⟨(R u95 Z756 95),Z1782,(R (R Z2960 u123 123) u125 125),Z4150⟩,⟨Z962,Z2067,Z3868,Z962⟩⟩,⟨⟨Z331,Z1242,Z2364,Z3997⟩,⟨Z597,Z1506,Z2745,Z4077⟩,⟨Z790,Z1852,(R (R (R Z3092 u59 59) u64 64) u188 188),Z790⟩,⟨Z1023,(R Z2114 u97 97),Z3914,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1109 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3938⟩,⟨Z404,(R u82 Z1328 82),(R (R Z2487 u108 108) u128 128),Z4026⟩,⟨Z650,Z1617,(R u63 (R u55 Z2815 55) 63),Z4115⟩,⟨Z820,(R u98 Z1938 98),Z3488,Z820⟩⟩,⟨⟨Z187,Z1182,Z2243,Z3958⟩,⟨(R Z484 u2 2),Z1403,Z2623,(R Z4044 u91 91)⟩,⟨Z703,(R u98 Z1735 98),(R (R Z2909 u119 119) u128 128),Z4134⟩,⟨(R u82 Z903 82),Z2031,Z3756,(R u82 Z903 82)⟩⟩,⟨⟨Z261,Z1217,Z2331,Z3978⟩,⟨Z543,Z1453,Z2691,Z4062⟩,⟨Z778,Z1799,(R u62 Z2966 62),Z4156⟩,⟨(R u18 Z983 18),Z2088,Z3899,(R u18 Z983 18)⟩⟩,⟨⟨(R Z350 u103 103),Z1267,(R Z2378 u126 126),Z4006⟩,⟨(R Z613 u108 108),(R u62 Z1513 62),(R (R Z2750 u119 119) u125 125),Z4085⟩,⟨Z794,Z1886,(R (R (R Z3118 u108 108) u123 123) u128 128),Z794⟩,⟨Z1057,(R u34 Z2131 34),Z3919,Z1057⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1069,(R u98 Z2152 98),Z3925⟩,⟨(R Z378 u136 136),(R Z1285 u91 91),Z2448,Z4012⟩,⟨Z618,Z1538,Z2782,(R Z4103 u103 103)⟩,⟨Z805,(R (R Z1900 u97 97) u103 103),(R u62 Z3196 62),Z805⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1120 82),Z2226,Z3945⟩,⟨(R u65 Z434 65),Z1337,(R Z2538 u97 97),Z4031⟩,⟨Z657,(R (R (R Z1631 u31 31) u64 64) u160 160),(R u63 (R u55 Z2824 55) 63),Z4120⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z3521,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1196,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3965⟩,⟨(R Z509 u66 66),Z1414,(R (R Z2645 u119 119) u123 123),Z4050⟩,⟨Z718,(R u98 Z1742 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4139⟩,⟨(R u82 Z912 82),Z2055,Z3800,(R u82 Z912 82)⟩⟩,⟨⟨Z293,Z1225,(R u62 Z2343 62),(R Z3984 u91 91)⟩,⟨(R Z559 u91 91),(R u95 Z1484 95),Z2699,Z4069⟩,⟨Z783,(R u98 Z1826 98),Z3001,Z4163⟩,⟨(R u82 Z1007 82),Z2096,Z3904,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1083 18),(R Z2166 u108 108),Z3930⟩,⟨Z391,(R u18 Z1302 18),(R (R (R Z2460 u47 47) u64 64) u176 176),Z4018⟩,⟨Z630,(R u127 (R u95 Z1588 95) 127),(R Z2800 u126 126),(R Z4107 u103 103)⟩,⟨Z813,(R u34 Z1916 34),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z813⟩⟩,⟨⟨Z158,(R u55 Z1136 55),Z2231,Z3950⟩,⟨(R u65 Z443 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),(R Z4036 u91 91)⟩,⟨Z665,(R u95 Z1640 95),(R u55 Z2869 55),Z4125⟩,⟨(R u82 (R u65 Z862 65) 82),(R u55 Z1970 55),Z3632,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1204,Z2320,Z3970⟩,⟨Z519,Z1437,Z2670,Z4055⟩,⟨Z722,Z1763,Z2948,Z4146⟩,⟨Z934,(R Z2059 u103 103),Z3848,Z934⟩⟩,⟨⟨Z309,Z1229,Z2357,(R Z3993 u103 103)⟩,⟨(R Z590 u140 140),Z1500,Z2732,Z4074⟩,⟨Z787,(R u98 Z1838 98),(R Z3017 u126 126),Z787⟩,⟨(R u82 Z1011 82),Z2106,Z3909,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1103 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3935⟩,⟨Z401,(R u82 Z1322 82),(R (R (R Z2484 u108 108) u111 111) u128 128),Z4023⟩,⟨Z645,(R u127 (R u95 Z1599 95) 127),(R u63 (R u55 Z2808 55) 63),(R Z4111 u103 103)⟩,⟨Z817,(R u98 Z1932 98),Z3328,Z817⟩⟩,⟨⟨Z184,(R u95 Z1160 95),Z2240,Z3955⟩,⟨(R u65 Z450 65),Z1399,(R u98 (R u82 Z2586 82) 98),(R Z4041 u91 91)⟩,⟨(R Z694 u142 142),(R u34 (R u1 Z1668 1) 34),(R (R Z2906 u119 119) u128 128),Z4129⟩,⟨(R u18 (R Z900 u2 2) 18),Z2016,Z3639,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1214,(R (R Z2326 u111 111) u125 125),Z3975⟩,⟨Z531,(R Z1441 u91 91),Z2681,Z4059⟩,⟨(R u95 Z762 95),Z1792,(R (R Z2961 u123 123) u125 125),Z4153⟩,⟨(R Z964 u91 91),Z2070,Z3895,(R Z964 u91 91)⟩⟩,⟨⟨Z332,Z1248,Z2368,Z3998⟩,⟨Z599,Z1508,(R (R Z2747 u119 119) u125 125),(R Z4079 u103 103)⟩,⟨Z791,Z1854,(R (R (R Z3093 u59 59) u64 64) u188 188),Z791⟩,⟨Z1038,(R Z2115 u97 97),Z3915,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1113 82),(R (R Z2218 u108 108) u111 111),Z3940⟩,⟨Z405,(R u82 Z1329 82),Z2488,Z4027⟩,⟨Z651,(R (R Z1627 u31 31) u160 160),(R u63 (R u55 Z2817 55) 63),Z4116⟩,⟨Z821,(R u98 Z1942 98),Z3489,Z821⟩⟩,⟨⟨(R Z190 u66 66),Z1184,Z2276,Z3959⟩,⟨Z486,Z1404,Z2624,(R Z4045 u91 91)⟩,⟨Z705,(R u98 Z1736 98),(R (R Z2910 u119 119) u128 128),Z4135⟩,⟨(R u82 Z906 82),Z2051,Z3773,(R u82 Z906 82)⟩⟩,⟨⟨Z275,Z1218,(R u62 Z2332 62),Z3979⟩,⟨Z545,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2692,Z4063⟩,⟨Z779,(R u34 Z1800 34),(R u62 Z2977 62),Z4158⟩,⟨(R u18 Z985 18),Z2089,Z3900,(R u18 Z985 18)⟩⟩,⟨⟨(R Z351 u103 103),Z1268,(R Z2379 u126 126),Z4008⟩,⟨(R Z614 u108 108),(R u62 Z1515 62),(R (R Z2752 u119 119) u125 125),Z4087⟩,⟨Z795,Z1887,(R (R Z3119 u123 123) u128 128),Z795⟩,⟨Z1058,(R u34 Z2132 34),Z3921,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1070,(R u98 Z2160 98),Z3926⟩,⟨Z380,(R Z1287 u91 91),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4013⟩,⟨Z621,Z1540,Z2783,(R Z4104 u103 103)⟩,⟨Z807,(R (R Z1901 u97 97) u103 103),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z807⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),Z2228,Z3946⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2539 u97 97),Z4032⟩,⟨Z659,(R u95 Z1633 95),(R u63 (R u55 Z2826 55) 63),Z4121⟩,⟨(R u18 (R u1 Z838 1) 18),Z1955,Z3546,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1197,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3966⟩,⟨(R Z510 u66 66),Z1432,(R (R Z2646 u119 119) u123 123),Z4051⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4142⟩,⟨(R u82 Z914 82),Z2056,Z3813,(R u82 Z914 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1226,(R u62 Z2345 62),Z3985⟩,⟨(R Z564 u91 91),(R u95 Z1485 95),Z2700,Z4070⟩,⟨Z784,(R u98 Z1828 98),Z3007,Z4165⟩,⟨(R u82 Z1008 82),Z2097,(R Z3906 u103 103),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1088 18),Z2170,Z3931⟩,⟨Z392,(R u18 Z1306 18),Z2476,Z4019⟩,⟨Z632,(R u127 (R u95 Z1589 95) 127),(R Z2801 u126 126),(R Z4108 u103 103)⟩,⟨Z814,(R u34 Z1917 34),Z3317,Z814⟩⟩,⟨⟨Z159,(R u55 Z1142 55),Z2233,Z3951⟩,⟨(R u65 Z446 65),Z1394,(R u34 (R u18 Z2561 18) 34),(R (R Z4038 u91 91) u103 103)⟩,⟨Z667,(R Z1658 u128 128),Z2897,Z4126⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1980 u47 47) u167 167),Z3633,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1205,(R (R Z2323 u111 111) u125 125),Z3971⟩,⟨Z522,Z1438,Z2678,Z4056⟩,⟨Z723,Z1780,Z2958,Z4148⟩,⟨Z950,(R Z2060 u103 103),Z3854,Z950⟩⟩,⟨⟨Z328,Z1235,Z2359,(R Z3994 u103 103)⟩,⟨Z593,Z1503,Z2733,Z4075⟩,⟨Z788,(R u98 Z1841 98),Z3071,Z788⟩,⟨(R u82 Z1012 82),Z2109,Z3911,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1107 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3936⟩,⟨Z402,(R u82 Z1323 82),(R (R Z2485 u111 111) u128 128),Z4024⟩,⟨Z646,(R u95 (R Z1600 u91 91) 95),(R u63 (R u55 Z2811 55) 63),(R Z4112 u103 103)⟩,⟨Z818,(R u98 Z1936 98),Z3412,Z818⟩⟩,⟨⟨Z185,(R u95 Z1166 95),Z2241,Z3956⟩,⟨(R u65 Z452 65),Z1400,(R u98 (R u82 Z2587 82) 98),(R Z4042 u91 91)⟩,⟨(R Z695 u142 142),(R u34 (R u1 Z1669 1) 34),(R (R Z2907 u119 119) u128 128),Z4131⟩,⟨(R u82 Z901 82),Z2019,Z3641,(R u82 Z901 82)⟩⟩,⟨⟨Z244,Z1215,(R (R Z2328 u111 111) u125 125),Z3976⟩,⟨Z539,(R Z1442 u91 91),Z2682,Z4060⟩,⟨(R Z772 u111 111),(R (R Z1794 u97 97) u103 103),(R (R Z2964 u123 123) u125 125),Z4154⟩,⟨(R Z969 u91 91),Z2076,Z3896,(R Z969 u91 91)⟩⟩,⟨⟨Z334,Z1259,Z2370,Z4000⟩,⟨Z605,(R u62 Z1509 62),(R (R Z2748 u119 119) u125 125),Z4081⟩,⟨Z792,Z1866,(R (R (R Z3094 u59 59) u64 64) u188 188),Z792⟩,⟨Z1046,Z2117,Z3916,Z1046⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1114 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3942⟩,⟨Z406,(R u82 Z1331 82),Z2511,Z4028⟩,⟨Z652,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u63 (R u55 Z2820 55) 63),Z4117⟩,⟨Z822,(R u98 Z1943 98),Z3491,Z822⟩⟩,⟨⟨(R Z191 u66 66),Z1187,Z2283,Z3962⟩,⟨Z489,Z1406,Z2636,(R Z4046 u91 91)⟩,⟨Z714,(R u98 Z1737 98),Z2912,Z4136⟩,⟨(R u82 Z907 82),Z2052,Z3774,(R u82 Z907 82)⟩⟩,⟨⟨Z281,Z1222,Z2333,Z3981⟩,⟨Z547,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2693,Z4065⟩,⟨Z780,(R u34 Z1810 34),Z2989,Z4159⟩,⟨(R u82 Z997 82),Z2091,(R Z3901 u91 91),(R u82 Z997 82)⟩⟩,⟨⟨(R Z352 u103 103),Z1271,(R Z2380 u126 126),Z4009⟩,⟨(R Z615 u108 108),(R u62 Z1516 62),Z2753,Z4091⟩,⟨Z796,Z1888,(R (R (R Z3120 u108 108) u123 123) u128 128),Z796⟩,⟨Z1059,(R u34 Z2137 34),Z3922,Z1059⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,(R u98 Z2161 98),(R Z3928 u103 103)⟩,⟨Z382,(R u18 Z1290 18),(R (R (R Z2458 u47 47) u64 64) u176 176),Z4014⟩,⟨Z622,(R Z1548 u126 126),Z2789,(R Z4105 u103 103)⟩,⟨Z810,Z1905,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z810⟩⟩,⟨⟨Z139,Z1126,Z2229,Z3947⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u34 (R u18 Z2551 18) 34),(R Z4034 u91 91)⟩,⟨Z663,(R u95 Z1637 95),Z2859,Z4122⟩,⟨(R u18 (R u1 Z840 1) 18),(R u55 Z1961 55),Z3553,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1199,Z2307,Z3967⟩,⟨Z512,Z1433,Z2647,(R Z4053 u103 103)⟩,⟨Z720,Z1746,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4144⟩,⟨(R u82 (R Z916 u66 66) 82),Z2057,Z3816,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1227,(R u62 Z2349 62),Z3986⟩,⟨Z565,Z1490,(R u55 Z2703 55),Z4072⟩,⟨Z785,(R u98 Z1829 98),(R Z3012 u126 126),Z785⟩,⟨(R u82 Z1009 82),Z2102,Z3907,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1089 18),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3933⟩,⟨Z394,(R u82 Z1316 82),(R (R (R Z2482 u108 108) u111 111) u128 128),Z4020⟩,⟨Z633,(R u127 (R u95 Z1594 95) 127),(R Z2804 u126 126),(R Z4109 u103 103)⟩,⟨Z815,(R u34 Z1918 34),Z3318,Z815⟩⟩,⟨⟨Z172,Z1156,Z2235,Z3952⟩,⟨(R u65 Z447 65),Z1395,(R u98 (R u82 Z2577 82) 98),(R Z4039 u91 91)⟩,⟨Z668,(R u34 (R u1 Z1663 1) 34),Z2898,Z4127⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3635,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1211,(R Z2324 u111 111),Z3972⟩,⟨Z525,Z1439,Z2679,Z4057⟩,⟨Z724,Z1781,(R (R Z2959 u123 123) u125 125),Z4149⟩,⟨Z953,Z2064,Z3866,Z953⟩⟩,⟨⟨Z329,Z1239,Z2362,Z3996⟩,⟨Z594,(R u62 Z1504 62),Z2736,Z4076⟩,⟨Z789,(R Z1850 u108 108),Z3087,Z789⟩,⟨Z1021,(R Z2112 u97 97),Z3912,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1108 82),Z2211,Z3937⟩,⟨Z403,(R u82 Z1325 82),(R (R (R Z2486 u108 108) u111 111) u128 128),Z4025⟩,⟨Z648,Z1606,(R u63 (R u55 Z2814 55) 63),Z4114⟩,⟨Z819,(R u98 Z1937 98),Z3417,Z819⟩⟩,⟨⟨Z186,(R Z1178 u119 119),Z2242,Z3957⟩,⟨Z455,Z1401,Z2594,(R Z4043 u91 91)⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),(R Z2908 u119 119),Z4133⟩,⟨(R u82 Z902 82),Z2020,Z3697,(R u82 Z902 82)⟩⟩,⟨⟨Z249,Z1216,Z2329,Z3977⟩,⟨Z542,Z1447,Z2690,Z4061⟩,⟨Z777,(R (R Z1795 u97 97) u103 103),Z2965,Z4155⟩,⟨(R u18 Z981 18),Z2080,Z3897,(R u18 Z981 18)⟩⟩,⟨⟨(R Z348 u103 103),Z1260,(R Z2376 u126 126),Z4004⟩,⟨Z612,(R u62 Z1510 62),(R Z2749 u119 119),Z4083⟩,⟨Z793,Z1867,(R (R (R Z3096 u59 59) u64 64) u188 188),Z793⟩,⟨Z1053,(R u34 Z2128 34),Z3918,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1115 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3943⟩,⟨(R u1 Z414 1),(R u82 Z1332 82),Z2525,Z4029⟩,⟨Z653,(R (R (R Z1629 u31 31) u64 64) u160 160),(R u63 (R u55 Z2821 55) 63),Z4118⟩,⟨Z823,(R u98 Z1944 98),Z3495,Z823⟩⟩,⟨⟨(R u1 Z211 1),Z1190,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3963⟩,⟨Z497,Z1407,(R (R Z2641 u119 119) u123 123),(R Z4047 u91 91)⟩,⟨Z715,(R u98 Z1739 98),Z2922,Z4137⟩,⟨(R u82 Z909 82),Z2053,Z3794,(R u82 Z909 82)⟩⟩,⟨⟨Z287,Z1223,(R u62 Z2339 62),Z3982⟩,⟨Z551,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2696,(R Z4067 u103 103)⟩,⟨Z781,(R u34 Z1813 34),Z2994,Z4160⟩,⟨(R u82 Z998 82),Z2093,Z3902,(R u82 Z998 82)⟩⟩,⟨⟨Z353,Z1280,(R Z2381 u126 126),Z4010⟩,⟨(R Z616 u108 108),Z1532,(R u62 Z2755 62),Z4093⟩,⟨Z797,Z1898,(R (R Z3121 u108 108) u123 123),Z797⟩,⟨Z1064,(R u98 Z2148 98),(R Z3923 u91 91),Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
