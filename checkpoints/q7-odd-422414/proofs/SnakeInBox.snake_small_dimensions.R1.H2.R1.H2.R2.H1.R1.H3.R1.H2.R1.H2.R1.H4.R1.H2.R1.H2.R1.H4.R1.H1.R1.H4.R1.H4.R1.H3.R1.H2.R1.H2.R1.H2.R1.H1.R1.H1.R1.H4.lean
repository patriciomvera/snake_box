import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 155659) (lf 1499191) (lf 67077927485490) (lf 155659)) (node (lf 114908697059465) (lf 1679561) (lf 123154966773776) (lf 114908697059465)) (node (lf 720662262378037388) (lf 123709085573265) (lf 105564793733166) (lf 720662262378037388)) (node (lf 6715398561535624495238) (lf 6510338127) (lf 136354877866086) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 101717107875993) (lf 16712016089) (lf 11208417415)) (node (lf 116558702747794) (lf 14564335817) (lf 126454038577176) (lf 116558702747794)) (node (lf 53328528793625) (lf 120410819158163) (lf 123157516910646) (lf 53328528793625)) (node (lf 12550774955) (lf 15101198496) (lf 12550774955) (lf 12550774955))) (node (node (lf 13624369291) (lf 1532077) (lf 3162371) (lf 13624369291)) (node (lf 819742003734659206) (lf 14698504331) (lf 10940039198) (lf 819742003734659206)) (node (lf 88521357598865) (lf 1777753) (lf 12885606464) (lf 88521357598865)) (node (lf 495421800352890894) (lf 128108608643239) (lf 495421800352890894) (lf 495421800352890894))) (node (node (lf 96216999387271) (lf 1433759) (lf 3244399) (lf 96216999387271)) (node (lf 120407194837147) (lf 114363102478534) (lf 12215148598) (lf 120407194837147)) (node (lf 1400995) (lf 1117012018828214424) (lf 126457662455886) (lf 1400995)) (node (lf 11879702673) (lf 1851594) (lf 11879702673) (lf 11879702673)))) (node (node (node (lf 1335431) (lf 30239925518358) (lf 133605831098546) (lf 1335431)) (node (lf 7674638256168252850316) (lf 1630279) (lf 85772107743256) (lf 7674638256168252850316)) (node (lf 10805829783) (lf 14027432081) (lf 119858445107246) (lf 10805829783)) (node (lf 12416524455) (lf 6376087583) (lf 12416524455) (lf 12416524455))) (node (node (lf 84122371432583) (lf 1116998273120780456) (lf 8255135803) (lf 84122371432583)) (node (lf 47832447000599) (lf 14564270217) (lf 10940022812) (lf 47832447000599)) (node (lf 18143888220177) (lf 133055135768722) (lf 136351656640566) (lf 18143888220177)) (node (lf 3288703019) (lf 13060808269526108487714) (lf 3288703019) (lf 3288703019))) (node (node (lf 774704907479523466) (lf 1581213) (lf 3260709) (lf 774704907479523466)) (node (lf 7969714099905612644488) (lf 114362968260748) (lf 105563719991326) (lf 7969714099905612644488)) (node (lf 88521223381137) (lf 66526426882121) (lf 126456722931776) (lf 88521223381137)) (node (lf 11879702695) (lf 127008761233574) (lf 11879702695) (lf 11879702695))) (node (node (lf 113810124955787) (lf 70373106712624) (lf 3277179) (lf 113810124955787)) (node (lf 120407060603019) (lf 1712209) (lf 12886237248) (lf 120407060603019)) (node (lf 1384611) (lf 4501428942933745877066) (lf 15033172054) (lf 1384611)) (node (lf 12953460881) (lf 7449927759) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 89070240874630) (lf 66524279136309) (lf 2040021) (lf 89070240874630)) (node (lf 10403111059) (lf 127007083520135) (lf 100065759117336) (lf 10403111059)) (node (lf 720663361889681550) (lf 15101206673) (lf 133052584837166) (lf 720663361889681550)) (node (lf 15637815465) (lf 1843297) (lf 15637815465) (lf 15637815465))) (node (node (lf 92919001391241) (lf 67074169126938) (lf 1056863) (lf 92919001391241)) (node (lf 87421443301523) (lf 50033081294923) (lf 105563585773596) (lf 87421443301523)) (node (lf 53328528777233) (lf 1745107) (lf 12482953274) (lf 53328528777233)) (node (lf 11879686285) (lf 860261) (lf 11879686285) (lf 11879686285))) (node (node (lf 43432789811215) (lf 1581239) (lf 3277107) (lf 43432789811215)) (node (lf 7969822190145161560200) (lf 61028197556295) (lf 119857371365406) (lf 7969822190145161560200)) (node (lf 123705863905425) (lf 136904298930389) (lf 704579) (lf 123705863905425)) (node (lf 792729753094504590) (lf 15638257865) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 113811198697607) (lf 1581233) (lf 10939924496) (lf 113811198697607)) (node (lf 120409073901723) (lf 53331750412305) (lf 1335382) (lf 120409073901723)) (node (lf 1368103) (lf 120410684874907) (lf 16643981398) (lf 1368103)) (node (lf 32439284424723) (lf 15638077617) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 13355786375) (lf 66524279136281) (lf 70376865202264) (lf 13355786375)) (node (lf 14161436819) (lf 7047159881) (lf 113259898847256) (lf 14161436819)) (node (lf 35736342749213) (lf 63228026216531) (lf 12214362166) (lf 35736342749213)) (node (lf 1400875) (lf 4722803383716452892704) (lf 1400875) (lf 1400875))) (node (node (lf 10403045515) (lf 1532059) (lf 70376932360286) (lf 10403045515)) (node (lf 100615582834823) (lf 13758980235) (lf 123155772080156) (lf 100615582834823)) (node (lf 53330676293657) (lf 423386749323591750) (lf 126456320278586) (lf 53330676293657)) (node (lf 61026184060967) (lf 495453140528414758) (lf 61026184060967) (lf 61026184060967))) (node (node (lf 43433863667727) (lf 1532079) (lf 3318163) (lf 43433863667727)) (node (lf 50031738724379) (lf 114912858300615) (lf 136350046027806) (lf 50031738724379)) (node (lf 352291) (lf 123709622395033) (lf 16643981379) (lf 352291)) (node (lf 11879702701) (lf 16712016041) (lf 11879702701) (lf 11879702701))) (node (node (lf 7600842271574581174410) (lf 614467) (lf 105562780467216) (lf 7600842271574581174410)) (node (lf 86322065875085) (lf 123709085573321) (lf 16241680498) (lf 86322065875085)) (node (lf 127005875314855) (lf 120410617757850) (lf 136354072559706) (lf 127005875314855)) (node (lf 133603213598867) (lf 15570960560) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 9518817198302440800262) (lf 30790016974886) (lf 549502383035138098) (lf 9518817198302440800262)) (node (lf 97317584773263) (lf 1745097) (lf 126453501706256) (lf 97317584773263)) (node (lf 1302559) (lf 14027448465) (lf 11677491246) (lf 1302559)) (node (lf 3825606697) (lf 6510338079) (lf 136355683172466) (lf 3825606697))) (node (node (lf 13355901063) (lf 136901614297257) (lf 136904768684216) (lf 13355901063)) (node (lf 1237015) (lf 15638077641) (lf 133051108442136) (lf 1237015)) (node (lf 35736342749201) (lf 133604958691475) (lf 12214640694) (lf 35736342749201)) (node (lf 12550791339) (lf 123709555343520) (lf 12550791339) (lf 12550791339))) (node (node (lf 13624500363) (lf 1532061) (lf 3285391) (lf 13624500363)) (node (lf 1253401) (lf 981897982156300426) (lf 95668115193886) (lf 1253401)) (node (lf 123705863954585) (lf 53332287348821) (lf 119859653066816) (lf 123705863954585)) (node (lf 97318524510375) (lf 127558852821190) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 113809185431687) (lf 864793395251757214) (lf 3285391) (lf 113809185431687)) (node (lf 102814874558611) (lf 114363102478478) (lf 12482723875) (lf 102814874558611)) (node (lf 1466531) (lf 1794139) (lf 133054732320846) (lf 1466531)) (node (lf 11879686289) (lf 1851562) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 1204363) (lf 12282388647) (lf 2040051) (lf 1204363)) (node (lf 7674638256168252850312) (lf 56630687948871) (lf 86871619387416) (lf 7674638256168252850312)) (node (lf 10805829775) (lf 15101206729) (lf 123156980039726) (lf 10805829775)) (node (lf 15637749927) (lf 6376054863) (lf 15637749927) (lf 15637749927))) (node (node (lf 92918464454791) (lf 1531963) (lf 1702428286762303546) (lf 92918464454791)) (node (lf 47830836371475) (lf 15638012041) (lf 95667980976156) (lf 47830836371475)) (node (lf 35736342732825) (lf 133055538421906) (lf 105565599039546) (lf 35736342732825)) (node (lf 11879686315) (lf 16309346531) (lf 11879686315) (lf 11879686315))) (node (node (lf 918828891648401546) (lf 1417373) (lf 3326245) (lf 918828891648401546)) (node (lf 7969822190145161576596) (lf 1695823) (lf 10603749406) (lf 7969822190145161576596)) (node (lf 123705863938201) (lf 66526426882073) (lf 133053792796736) (lf 123705863938201)) (node (lf 11879702671) (lf 1908841) (lf 11879702671) (lf 11879702671))) (node (node (lf 113811198697611) (lf 70373106712608) (lf 83572547584016) (lf 113811198697611)) (node (lf 120409073885339) (lf 53331750412365) (lf 1335363) (lf 120409073885339)) (node (lf 1417379) (lf 4501428942933745877018) (lf 827478) (lf 1417379)) (node (lf 7084346957107568115856) (lf 7449927727) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 1105927) (lf 35737953558553) (lf 16644980948) (lf 1105927)) (node (lf 14161207443) (lf 127007486173319) (lf 102264782405656) (lf 14161207443)) (node (lf 1318945) (lf 8265082710607389065360) (lf 136351119769646) (lf 1318945)) (node (lf 15637881001) (lf 4722803383716721393744) (lf 15637881001) (lf 15637881001))) (node (node (lf 110511187435657) (lf 67074169061402) (lf 1007727) (lf 110511187435657)) (node (lf 100615582834835) (lf 50033081278475) (lf 113260167282716) (lf 100615582834835)) (node (lf 53330676293661) (lf 14295916693) (lf 119859250413626) (lf 53330676293661)) (node (lf 1417357) (lf 1892455) (lf 1417357) (lf 1417357))) (node (node (lf 43433863553039) (lf 1581231) (lf 3178821) (lf 43433863553039)) (node (lf 1269787) (lf 4058707078566841499662) (lf 123155906297886) (lf 1269787)) (node (lf 123708011454617) (lf 123709622493337) (lf 14630469699) (lf 123708011454617)) (node (lf 1450033) (lf 15638257833) (lf 1450033) (lf 1450033))) (node (node (lf 6420178585566483398790) (lf 1581217) (lf 95667175669776) (lf 6420178585566483398790)) (node (lf 6862900449933387776138) (lf 123709085573325) (lf 14631067738) (lf 6862900449933387776138)) (node (lf 56628540203047) (lf 14698561738) (lf 123159932829786) (lf 56628540203047)) (node (lf 63225878470707) (lf 1900752) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 10134610055) (lf 66524816023605) (lf 70376865202232) (lf 10134610055)) (node (lf 7748434236364146507923) (lf 14027399367) (lf 10201251864) (lf 7748434236364146507923)) (node (lf 53328528793629) (lf 50033618214931) (lf 113261912113206) (lf 53328528793629)) (node (lf 32438747504683) (lf 15101264080) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 11476787339) (lf 12550824107) (lf 8658034785) (lf 11476787339)) (node (lf 100615985488007) (lf 14698537163) (lf 126454307012636) (lf 100615985488007)) (node (lf 53330676293649) (lf 423386749323591702) (lf 133053390143546) (lf 53330676293649)) (node (lf 495422350444281894) (lf 495453140528185382) (lf 495422350444281894) (lf 495422350444281894))) (node (node (lf 87420906365067) (lf 1532063) (lf 3228003) (lf 87420906365067)) (node (lf 50031738740763) (lf 114912858300559) (lf 11677319203) (lf 50031738740763)) (node (lf 417827) (lf 136904298930329) (lf 13825130574) (lf 417827)) (node (lf 97318524493969) (lf 15638012073) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 7600842271574581174406) (lf 680003) (lf 113259361976336) (lf 7600842271574581174406)) (node (lf 10537361557) (lf 14027448521) (lf 16644333688) (lf 10537361557)) (node (lf 127004935774343) (lf 53332555816989) (lf 126458870415456) (lf 127004935774343)) (node (lf 837769598262853778) (lf 1990771) (lf 837769598262853778) (lf 837769598262853778))))) (node (node (node (node (lf 1138823) (lf 30790016974870) (lf 16309313747) (lf 1138823)) (node (lf 6493974569610265067656) (lf 1745101) (lf 133050571571216) (lf 6493974569610265067656)) (node (lf 88521357615247) (lf 15101206733) (lf 113261375242286) (lf 88521357615247)) (node (lf 7046897705) (lf 6376087639) (lf 7046897705) (lf 7046897705))) (node (node (lf 13356032135) (lf 136901614297241) (lf 8255332443) (lf 13356032135)) (node (lf 30238650343447) (lf 14027399305) (lf 136349643374616) (lf 30238650343447)) (node (lf 53328528793617) (lf 133605361344659) (lf 126456051843126) (lf 53328528793617)) (node (lf 6862972516324592599178) (lf 1859683) (lf 6862972516324592599178) (lf 6862972516324592599178))) (node (node (lf 86321394720907) (lf 12953428125) (lf 3350935) (lf 86321394720907)) (node (lf 84122774184073) (lf 6241787981) (lf 100066161770526) (lf 84122774184073)) (node (lf 123705863954577) (lf 66526963769431) (lf 123158187999296) (lf 123705863954577)) (node (lf 11879702699) (lf 127558852821158) (lf 11879702699) (lf 11879702699))) (node (node (lf 113810124972175) (lf 1581121) (lf 3252619) (lf 113810124972175)) (node (lf 120407060603027) (lf 114363102445710) (lf 12483584058) (lf 120407060603027)) (node (lf 1859747) (lf 67626206978131) (lf 136353267253326) (lf 1859747)) (node (lf 12953460905) (lf 1654954) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 1335435) (lf 828762948696850582) (lf 16712098005) (lf 1335435)) (node (lf 5570224147) (lf 127007486189767) (lf 10939990040) (lf 5570224147)) (node (lf 10671579287) (lf 123709085524113) (lf 11677769774) (lf 10671579287)) (node (lf 12416589993) (lf 6376054815) (lf 12416589993) (lf 12416589993))) (node (node (lf 92919001325703) (lf 67623924949035) (lf 1056891) (lf 92919001325703)) (node (lf 47830836371463) (lf 8560262142083443769480) (lf 100066027552796) (lf 47830836371463)) (node (lf 53328528777241) (lf 1744981) (lf 12482797626) (lf 53328528777241)) (node (lf 1417387) (lf 133056343859362) (lf 1417387) (lf 1417387))) (node (node (lf 1171471) (lf 105565599924380) (lf 3162411) (lf 1171471)) (node (lf 7969822186296669536392) (lf 61028331806795) (lf 113260301500446) (lf 7969822186296669536392)) (node (lf 123705863938193) (lf 66526963769417) (lf 136352327729216) (lf 123705863938193)) (node (lf 11745452199) (lf 13282196222757233557544) (lf 11745452199) (lf 11745452199))) (node (node (lf 96217938911367) (lf 70373106647072) (lf 85771570872336) (lf 96217938911367)) (node (lf 120407194820755) (lf 53331750412361) (lf 13825761358) (lf 120407194820755)) (node (lf 1417385) (lf 4501428942933745811482) (lf 15435874390) (lf 1417385)) (node (lf 1466419) (lf 7449731119) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 66524816023607) (lf 2039929) (lf 9597689991)) (node (lf 12013756563) (lf 113263121064070) (lf 105563317338136) (lf 12013756563)) (node (lf 18144022470681) (lf 1728595) (lf 102266795671606) (lf 18144022470681)) (node (lf 15637749897) (lf 4722803383716721393696) (lf 15637749897) (lf 15637749897))) (node (node (lf 110512261243017) (lf 549471593488007194) (lf 1007711) (lf 110512261243017)) (node (lf 87421443301511) (lf 13893214411) (lf 10469687324) (lf 87421443301511)) (node (lf 35736342700049) (lf 1777877) (lf 123157785346106) (lf 35736342700049)) (node (lf 1433647) (lf 61029942616135) (lf 1433647) (lf 1433647))) (node (node (lf 25840603750411) (lf 1581215) (lf 3293509) (lf 25840603750411)) (node (lf 32437673631771) (lf 4058707078566841466894) (lf 126454441230366) (lf 32437673631771)) (node (lf 7084274890716363292816) (lf 136903762026649) (lf 15033172035) (lf 7084274890716363292816)) (node (lf 26941189365777) (lf 136904835915945) (lf 26941189365777) (lf 26941189365777))) (node (node (lf 7600770206283894702214) (lf 12953460897) (lf 100065222246416) (lf 7600770206283894702214)) (node (lf 8043618172539877081226) (lf 14027448525) (lf 15033720928) (lf 8043618172539877081226)) (node (lf 100617059377319) (lf 14698561690) (lf 126458467762266) (lf 100617059377319)) (node (lf 92487031319405306755432466) (lf 1900720) (lf 92487031319405306755432466) (lf 92487031319405306755432466)))) (node (node (node (lf 11208351879) (lf 66524816023593) (lf 70376865071160) (lf 11208351879)) (node (lf 86321931657363) (lf 14564270279) (lf 119856968712216) (lf 86321931657363)) (node (lf 18144022437905) (lf 102158438020455122562727954) (lf 12214517814) (lf 18144022437905)) (node (lf 10994520700901422022666) (lf 123709555343520) (lf 10994520700901422022666) (lf 10994520700901422022666))) (node (node (lf 13624270987) (lf 12550824107) (lf 8658034753) (lf 13624270987)) (node (lf 711652314142883974) (lf 120410416439435) (lf 133051376877596) (lf 711652314142883974)) (node (lf 88521357631633) (lf 423386749323493398) (lf 136351925076026) (lf 88521357631633)) (node (lf 495422350444281870) (lf 495452590436827174) (lf 495422350444281870) (lf 495422350444281870))) (node (node (lf 113809185431691) (lf 1499311) (lf 3342691) (lf 113809185431691)) (node (lf 87421711769747) (lf 114912858267791) (lf 11678277678) (lf 87421711769747)) (node (lf 811043) (lf 136903761928345) (lf 119860592590926) (lf 811043)) (node (lf 11879702697) (lf 136904835670185) (lf 11879702697) (lf 11879702697))) (node (node (lf 97316511015053) (lf 811075) (lf 9664380944) (lf 97316511015053)) (node (lf 10537361549) (lf 114912858284177) (lf 100067235512366) (lf 10537361549)) (node (lf 127005875364007) (lf 6510338139) (lf 133055940280416) (lf 127005875364007)) (node (lf 1089973376418857106) (lf 67627683438643) (lf 1089973376418857106) (lf 1089973376418857106))))) (node (node (node (node (lf 1204359) (lf 30790016876566) (lf 16309182643) (lf 1204359)) (node (lf 7674566190327676371080) (lf 14228750536) (lf 136349106503696) (lf 7674566190327676371080)) (node (lf 10805829787) (lf 123709085556881) (lf 11677646894) (lf 10805829787)) (node (lf 11879653543) (lf 6376087631) (lf 11879653543) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 136901614182553) (lf 8255332411) (lf 7305658333200028598407)) (node (lf 47830836387863) (lf 15638143177) (lf 86871887822876) (lf 47830836387863)) (node (lf 53330676293663) (lf 119860996235410) (lf 133053121708086) (lf 53330676293663)) (node (lf 1417261) (lf 13060754226330580041762) (lf 1417261) (lf 1417261))) (node (node (lf 95118293082253) (lf 1581229) (lf 3178789) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 14027432139) (lf 102265185058846) (lf 6789122479188201341064)) (node (lf 123708011454623) (lf 53332287348761) (lf 12885729344) (lf 123708011454623)) (node (lf 97318524510351) (lf 127558852591782) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 113811198713999) (lf 35737886392352) (lf 3187075) (lf 113811198713999)) (node (lf 102814874558603) (lf 113813011087502) (lf 12885426211) (lf 102814874558603)) (node (lf 10773348927599370633250) (lf 67626072694859) (lf 14630469718) (lf 10773348927599370633250)) (node (lf 11879653521) (lf 15168258218) (lf 11879653521) (lf 11879653521)))) (node (node (node (lf 1335443) (lf 1515577) (lf 1990869) (lf 1335443)) (node (lf 14161191059) (lf 113812943986823) (lf 95667712540696) (lf 14161191059)) (node (lf 10671546511) (lf 14027399313) (lf 126455514972206) (lf 10671546511)) (node (lf 11879653513) (lf 6375989279) (lf 11879653513) (lf 11879653513))) (node (node (lf 110512261111943) (lf 67074169126954) (lf 1056879) (lf 110512261111943)) (node (lf 47832447049751) (lf 1663051) (lf 102265050841116) (lf 47832447049751)) (node (lf 35736342732817) (lf 14564368595) (lf 113262180548666) (lf 35736342732817)) (node (lf 1450157) (lf 827491) (lf 1450157) (lf 1450157))) (node (node (lf 25840603766799) (lf 1581243) (lf 3162419) (lf 25840603766799)) (node (lf 7969822190145161576584) (lf 61028331806791) (lf 10603905054) (lf 7969822190145161576584)) (node (lf 123708011454621) (lf 66526963769369) (lf 13825065027) (lf 123708011454621)) (node (lf 11745452175) (lf 16712016103) (lf 11745452175) (lf 11745452175))) (node (node (lf 113810124955783) (lf 576496490189815840) (lf 86871082516496) (lf 113810124955783)) (node (lf 120407194820747) (lf 44535523123217) (lf 704547) (lf 120407194820747)) (node (lf 11544101026) (lf 4501428942383386017818) (lf 16241279062) (lf 11544101026)) (node (lf 32439284441139) (lf 1648378493358686254) (lf 32439284441139) (lf 32439284441139)))) (node (node (node (lf 11208302727) (lf 66524279136297) (lf 66527500640313) (lf 11208302727)) (node (lf 14161240211) (lf 126457260597382) (lf 10201096216) (lf 14161240211)) (node (lf 18144022470673) (lf 50033618231379) (lf 105565330604086) (lf 18144022470673)) (node (lf 8560118009301034123400) (lf 4722803383716721328160) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 900812294115631238) (lf 1532075) (lf 909407) (lf 900812294115631238)) (node (lf 100615985504407) (lf 14698520779) (lf 119857237147676) (lf 100615985504407)) (node (lf 53328528744465) (lf 1745045) (lf 12483076154) (lf 53328528744465)) (node (lf 61026184060971) (lf 495453140528414790) (lf 61026184060971) (lf 61026184060971))) (node (node (lf 25840603750407) (lf 1532087) (lf 3162451) (lf 25840603750407)) (node (lf 50029859676187) (lf 4058707078016750108686) (lf 133051511095326) (lf 50029859676187)) (node (lf 8265006124671624773776) (lf 136904298930377) (lf 15435874371) (lf 8265006124671624773776)) (node (lf 35737416622097) (lf 16712016073) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 7600842263877932630150) (lf 581699) (lf 102264245534736) (lf 7600842263877932630150)) (node (lf 10805813403) (lf 114912858316945) (lf 15436374118) (lf 10805813403)) (node (lf 127005338443943) (lf 14698496154) (lf 133055537627226) (lf 127005338443943)) (node (lf 133602945163411) (lf 1704112) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 13355835527) (lf 66524816023577) (lf 576527279736946744) (lf 13355835527)) (node (lf 117108525703317) (lf 15638012103) (lf 123155503644696) (lf 117108525703317)) (node (lf 35736342749209) (lf 133605361361107) (lf 119858981978166) (lf 35736342749209)) (node (lf 11745468587) (lf 15101264032) (lf 11745468587) (lf 11745468587))) (node (node (lf 11476885643) (lf 1581243) (lf 8657838145) (lf 11476885643)) (node (lf 819738705199775878) (lf 13893197963) (lf 136349911810076) (lf 819738705199775878)) (node (lf 123705863954589) (lf 423386199232135190) (lf 113262583201856) (lf 123705863954589)) (node (lf 495422350444249102) (lf 128108608643271) (lf 495422350444249102) (lf 495422350444249102))) (node (node (lf 87420906365063) (lf 1499295) (lf 3309929) (lf 87420906365063)) (node (lf 87421711769739) (lf 113813078204559) (lf 12214255651) (lf 87421711769739)) (node (lf 1368227) (lf 1117015867454554312) (lf 123159127523406) (lf 1368227)) (node (lf 12953460911) (lf 1117020816129196200) (lf 12953460911) (lf 12953460911))) (node (node (lf 114908697059469) (lf 11953940565911115726914) (lf 119856431841296) (lf 114908697059469)) (node (lf 10805813397) (lf 15101206735) (lf 102266258800686) (lf 10805813397)) (node (lf 127005875298439) (lf 6510338135) (lf 136354475212896) (lf 127005875298439)) (node (lf 3825639475) (lf 67077927616594) (lf 3825639475) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ba2c2c2a1050d 0x5cc1de458783ae 0x1ce01d8072877b 0xe622c4c3ab0785) (w 0x10a421c458b8706 0x163e15d83728b1b 0xb942c2c2c70b09 0x164e09d83988b23)) (q (w 0x165617b82fd050d 0xe622cbc2890671 0x10141f0459985d2 0x16761e584188b37) (w 0x167e1be837f0acd 0x167c2b483850ae5 0x16462c882e68b3f 0x168609381230901))) (q (q (w 0x422d1c3450731 0xb920fcc16303f2 0x119c22745a58602 0xe841978584889f) (w 0x169e1bb8375073e 0x16a612482430a55 0x16ae12a82530985 0x31a2d6c4f10021)) (q (w 0x10fc26445af8442 0xe1426845b189a6 0x39407480108b67 0x14ac21f85348b6b) (w 0x15cc21f85428b6f 0x13942da85328b73 0x13ce27980108b6b 0x16d407580e301ce)))) (q (q (q (w 0x39e274801081c7 0x42274c4f50021 0xbcc1d044e589ca 0xe7c1ac8353050e) (w 0xe1c1c5856689eb 0x13a4034855e8b6b 0x156c03480108b77 0x16ee2dd837f09e2)) (q (w 0x16f61c0838b0ad1 0xdfc2a045bb8b76 0xbcc14345bf8a8a 0x156a2e1c53f0b83) (w 0x15022e2c4cd071a 0x133a2e3c4c9071a 0x17162e2838f0716 0x422e4c0910181))) (q (q (w 0x8542b844e189c2 0x14a22e5c5410a3a 0x1736290851d068a 0x14842a282150afd) (w 0x7d422184508b9f 0x13c40b744438892 0x13c6229827e88a3 0x11160b384450895)) (q (w 0x134a225c09306e9 0x39a2e8c38d06fe 0xf8a2e9c53f00d2 0x10f426c45d58756) (w 0xc141cd45d78992 0x108c20883d7050e 0x176e21e85708bb3 0x17762a2843b0a99))))) (q (q (q (q (w 0x177421f843d0afd 0x5dc1e983c68bbb 0x148421d85288bbf 0x178e1e7850e8bc3) (w 0x141a2f2c43d0a01 0x133a2f3c4c3071a 0xe242b345b38b66 0x13322d9c5b3071a)) (q (w 0x14fa2f4c4d507d2 0x17b628085eb87da 0x422f7c4dd0021 0xe0c26744ed89da) (w 0x15ca2e8c5d10ad2 0x16022f8c4b901ae 0xfe22f9c57b0876 0xf7a2fac1870316))) (q (q (w 0x17de1fb83f50546 0x17e615082a707f1 0x144a2fdc04107c9 0xf922fec507068a) (w 0xa4c17245ff835a 0x180e21885868c03 0x8c2302c34b0839 0x5b4114460783e6)) (q (w 0x182e0c681ea8c13 0x183628f81730ae9 0x1102307c2e905c9 0xc223844188ce) (w 0xaa401b461182ce 0x184e14d82968553 0x13a230ac02305c9 0x184c171461781da)))) (q (q (q (w 0x74c137461385ce 0x84c10a84a48c33 0x13f410a85008c37 0x187e07883748c3b) (w 0x702310c2fb050d 0x84c24d462382e6 0x5941d646258b7e 0xfc02083e6875b)) (q (w 0x18a615d82e68c4f 0xfd41fb82a30625 0xec01e83e68c57 0x157c1bf855a8c5b) (w 0x16f42cf82bb0c5f 0x18ce10a826e8c63 0x80a31ac43104d5 0x7cc201463783e6))) (q (q (w 0x16f62de862e8c73 0x812317c173037d 0xcc4194463b83e6 0x18fe17d82e48c7b) (w 0x115a320c3d107e5 0xbfc1cd445788ce 0x191615d83788c87 0x170a323c2190a99)) (q (w 0xb8a2e1c53f05f2 0x192e1bb86498072 0x174e29f806f0ba5 0xfcc1fb819107bd) (w 0x150c1c2854087bf 0x193e1c585408c9b 0xaec32646518a7e 0x6bc12646538ca2)))))) (q (q (q (q (q (w 0x195e1ab82868cab 0xb9c2e183210ba5 0xe2c1b9853f05c2 0x16fc32985410b8e) (w 0x25c1b9464d8c9a 0x7c01c80e70cb3 0x150c326865305c6 0x194c2a183770ca2)) (q (w 0xe8408582e28c9b 0x13241c3853f0ca6 0xe7a1c3c64d0712 0xdcc1978389820e) (w 0x15041c2854306ee 0xe1e1c386530b86 0xe1a2e1c0530379 0xe1e2df85c70c9e))) (q (q (w 0x4261978109073d 0xb8217cc2f90b81 0x123400845bf85fe 0xc2208452891b) (w 0x7c4308400384fe 0x5a400841ef83de 0x7c6185828682d3 0x16d42ae83850ab5)) (q (w 0xe84150839e8883 0x11f41c5847a88a7 0x14141c585068b6b 0x141c1c285088b83) (w 0x126c1c2849c8b8f 0x14141c0850a8c23 0x44402082e68c9b 0xadc1bb464f80d2)))) (q (q (q (w 0x194e18f83748ca3 0x59a32dc2bb05c1 0x10d419d44438886 0xac41598002886b) (w 0xa8c14d83c68cbb 0x198621e826a8cbf 0xa331c1e507e9 0xa1a001c31b062e)) (q (w 0x195a18bc35906a6 0xc140f8431b86a2 0xd66178839883e3 0x195e05383470679) (w 0x10e2324c0410c91 0x194172466587da 0x19a6054833c8ccf 0x144335c2f105a5))) (q (q (w 0x19be057833c8cdb 0x10e2176c2ed0731 0x90c255467187d2 0x13f233ac37b0ce7) (w 0x16ac28046778cde 0x19ee2c684fe8cf3 0xb821dbc3a5076d 0xb8233ec28905d2)) (q (w 0xe4a33fc2e3003e 0xbfc33f468185d2 0x11cc03284c28d07 0xb8433f82968d0b) (w 0x1a26053833c8d0f 0xce2345c28b0671 0xda2346c39b0682 0x17f41ca468f855e))))) (q (q (q (q (w 0xf1401282948d23 0x54c24746938786 0x86627e861d0432 0x1a56092813b0cf1) (w 0x142434bc2b706e5 0x8d606d82348d33 0x11ca34dc13b08e5 0xad4343469d8d2a)) (q (w 0x9fa34fc28705f2 0x4ec342427f88aa 0x10ec33d4455824e 0x142c32683e9046e) (w 0xb1c0f8850507ca 0x102c28983df05ea 0xe4a326c2870a1e 0x193434c467b8876))) (q (q (w 0x9b4280464d850e 0x11cc34a83968d0b 0x81234cc2e90606 0x103c32646a1815e) (w 0xf8402182c28c9b 0x6b40d246a387c6 0x108434946a58476 0x10c35246a78736)) (q (w 0x17541d5840907c2 0xfca26ec4dd0c9a 0x84c137464d879e 0x7f60b181fc8d53) (w 0x6920c0c15f0301 0x58c0fd41a582c2 0x1a960b186a483f7 0xf320acc1590339)))) (q (q (q (w 0x56c0fa419d8762 0x7d613d831c82b7 0xea218ec15d074d 0x16ec2e8415d82ba) (w 0xea61bf833c874f 0xe521e6c2790cb9 0xe041cc45bb887e 0xd661c783588cbb)) (q (w 0xa1c1c3830cad 0xd1c334400384f6 0x19a61a2867a8caf 0x59a223c44702cd) (w 0x11841f741678892 0x10ae234842a87df 0x116a224c4670899 0x118c0b3444d88ca))) (q (q (w 0x9fe22c827e82cf 0x420afc15f0021 0x584008416582ca 0x58e0b1801082c3) (w 0x420b5c16b0021 0x1304008445989d6 0x118627b801088b7 0x42231c4f90021)) (q (w 0x13ec00844658952 0x46238801088cf 0x5ba004c00902dd 0x3c0b7400d801a) (w 0x5be13e831c801f 0x5ba0aec27d02b9 0xebc0ae416f875e 0xc7601f85fa82bb))))))) (q (q (q (q (q (q (w 0x19ba1acc12506b1 0xe2c33443af871a 0x11c6198828688d3 0xb1c34644a989ba) (w 0x12a418a840507c2 0x1a7c282828b09ba 0xa1428785c70a0e 0xadc2cd44c18952)) (q (w 0x12a625484dd0982 0x144c1a0859d0d25 0xad4163839b0d4e 0xeac1f084dd08e2) (w 0x9d42f244c18952 0x130435383f70a26 0x11c416382b50742 0x12a41d583e109ba))) (q (q (w 0x34004816288e3 0x12a610f863482c7 0xcea260c21f04d5 0x2a419d44eb815e) (w 0x13e6198840889ef 0xe8227dc10706e9 0x17ee18385e5829a 0x17ba334c61907ed)) (q (w 0x19be006800f0012 0x7aa33dc2af05a5 0xfcc1fb83d3035e 0x1a9e17f83a08d1b) (w 0xffa355c4250871 0x3641b546ad874a 0x1ac6053833a8d5f 0x29431d46b38696)))) (q (q (q (w 0x123c27e821909fe 0x54c2d58251049e 0x51c35884c28433 0x1aca31dc48f0696) (w 0x123c0a384c30632 0x9fc22f46b182a6 0xa1c19a839e84ff 0x2b405583cc88bf)) (q (w 0x10e41b782d1067e 0x52c26184ab01ae 0xd2c1a4848f0286 0xce2055c4db0a1a) (w 0x35c21c836f05a2 0x50c0a584c30956 0x97c27e40ad8156 0xcec05380a90986))) (q (q (w 0xc6405580ad091e 0x141c3218505084a 0x11c42888287065a 0x2b618c868a8157) (w 0xa1c22f83350155 0xc5419c40ab8a26 0x192433f85ee8693 0xdc066437186e2)) (q (w 0x83c00380b302da 0x55413180f3049a 0x3dc11c833704d6 0xe7c0898287020e) (w 0x864280839b0622 0x14441b983750082 0x18ea10cc39f08e2 0xcc410c43cd82a6))))) (q (q (q (q (w 0x2ac2848513050e 0x86621384388157 0x2ae14383350155 0x140222fc6430b81) (w 0x4a412a84a98952 0x144c1d0830108e6 0x12a2094c5c10bce 0x144c0948113028e)) (q (w 0x123c07084ab0bce 0xd4c2e385e706ea 0xa1c055845f065e 0xdca055c2870822) (w 0x9b2094c315055e 0xfcc0e983090d36 0x6941f1445f87ea 0x12ac20286750496))) (q (q (w 0x101426e44a986f6 0xae4254868e89b7 0xc5426d86a307c2 0xae6288850909ba) (w 0x140433783d308bd 0xdec25582490496 0x12a609985ba88bf 0x19ba26dc1af0cdd)) (q (w 0x6841ef83f307a6 0x1a8c1f083e3058e 0x13fc286c4dd080a 0x144428482b90852) (w 0xfcc0f383128573 0x143c2ddc3d307ea 0x92c337843907d2 0xdec20984ab050a)))) (q (q (q (w 0x142c282842507f6 0xda416683928bcf 0xc642f383698872 0x1094282850b0a0e) (w 0x92c2dd866e8bcf 0x7cc27e45bb850a 0xae231dc25f09fe 0xae6284850b0bce)) (q (w 0x49c25582490a01 0xe9420145e78236 0x1a2e0d783f68c93 0xae628585fd0571) (w 0x19ba34dc3350825 0x1ade0f386b583c6 0xae235cc3d10785 0xe4c17483f307a2))) (q (q (w 0x143c1b182cb0722 0xae62fe86ab07d2 0x143c20982830b75 0xdec25586ab07d2) (w 0xe4416583fb0572 0xa7c14d83f28573 0xfdc15183f48b77 0x19c41d5850e8d77)) (q (w 0xb2c26e82810d46 0xda418a851106c6 0xf821b4c5fd0572 0xeac35146bd8756) (w 0xd8c165850f08be 0x19c41b482b90a22 0xfd435b83128573 0x104c141828507e6)))))) (q (q (q (q (q (w 0xda628984190796 0xce419e808d03e9 0x46c0998678811b 0xf4c2dd858883eb) (w 0x103c15b866f050e 0x117e2ea86bd035a 0x17f41c882cb06d1 0x19c4287850908be)) (q (w 0xadc1f042b98572 0x19e6093826a86d3 0x19a235bc1ad0349 0x187426181270b32) (w 0x93c12b825b0a02 0xdda30ec42709fe 0x17f430e46bf8582 0x187615c85110a26))) (q (q (w 0xf9a0cbc031032d 0x1b061608377007e 0xf1222fc45f0c39 0x1ad2361c3c9053e) (w 0xba41f986bb07b6 0x49c1ac865d08e6 0x97c12884c30a02 0x384131465d89ba)) (q (w 0x1aec13881af049a 0x197632e837509ba 0xfcc35d83db09b5 0x95c33b44db85d2) (w 0xa2c1ba80f10986 0x187422f865d0a1e 0xa2c1a485070bfa 0x17f4283845f0a1e)))) (q (q (q (w 0x19d426d846881e3 0x144c165850d0a12 0x144421484ff0a0e 0xae40788509084a) (w 0xa8415383f281e3 0x26e04e809a8573 0xd261bb80970651 0xa1422fc2b70d2e)) (q (w 0x136e0f883a088d3 0xe6c18583050155 0x187614284128a1b 0x3c4285865d8156) (w 0x19dc14184128cef 0x11c415c850c8cef 0x3c6078850b0cee 0x143a33bc25b09fd))) (q (q (w 0x161421146718ce2 0x19bc070818d06ee 0xfd420881af049a 0x16ac12d83cf07e6) (w 0x1a1235ac0f10986 0xf5c35d866303a6 0xadc0d682870cde 0x1a161f083e30822)) (q (w 0x1ad628486b50ce1 0x6b40fa86730349 0x7d61f083e30582 0x18ea012c0250301) (w 0x941e1463b84b6 0x109c33b4025878a 0x19ce28884c30d6a 0x19de1e1829d0d25))))) (q (q (q (q (w 0xd7435ac355050d 0x6bc0c6866e8d8b 0x1b1e1e783f50846 0x3c21a4c34906e5) (w 0x179c2cc46c98d8e 0x16661a083cf07e6 0x1a122f3c0f10d92 0x179c33841f583ea)) (q (w 0xdd22f3c6730a16 0x195c283468581ca 0x123c27e83c70512 0x108c11382230312) (w 0x3c4120866f07aa 0xeb40fa80f08313 0x109c27f850b0312 0x6262f385090a22))) (q (q (w 0xea20fac59901e1 0xda435a44ff814e 0xa2c27f848f06ba 0x141c0fa850f075a) (w 0x19cc0c4834101e2 0x14340c4c5090a16 0x1436163834886bb 0xd742ccc4690635)) (q (w 0x62607885090312 0x108a1aec2230845 0x179e1ec83f5031a 0xfa428886ab0311) (w 0x2aa32bc6c90a1e 0x178a055c283050a 0xefc1f045e387d2 0x1aae0f883f28ce7)))) (q (q (q (w 0x12aa35ac24b0cdd 0x3c2364c37b0496 0x7d432b46cb879e 0x19dc18c864883eb) (w 0x7d4261863b0a0e 0x14440c484250596 0x19c428586cb0cae 0x7d62888189084a)) (q (w 0x3c421285e30871 0x1aaa0c4c1890a22 0x6260c481f50156 0x3c20fac3250811) (w 0xd22078c1890816 0xce20c4c58f065e 0xa7434345e38632 0xcbc2c7463b85c2))) (q (q (w 0x195e21083f28c93 0x19c61a0850b0d02 0xb9a33bc2b5050d 0x1742f746cb80ba) (w 0x19c436346cd80c6 0xfdc0d5866e8d8f 0x1a641d685e707c6 0x19c407885050d8e)) (q (w 0xcc42c746718a16 0x13de1a384f68d33 0xd241b983210d99 0x104414346c785c6) (w 0x1a3c2cb82e08d9b 0x142c28385fd0632 0x109407885050ce2 0x17f41c945978a22)))))))) (q (q (q (q (q (q (q (w 0x19c4285859705d2 0xec17143938a12 0x1a3e15f83e70b2f 0xd7e15c833506bd) (w 0xe5434a86c708e5 0x17f434080f10a0a 0x19c407885050576 0xf821c9c3930a16)) (q (w 0x25c1b84671856a 0xdc615d858f06ee 0xfca337c2470cdd 0xc8c143468185d2) (w 0xa4c14685ef09ba 0x1b3e15d82e28d8f 0x1882368c2bf05c5 0xcd4143462185ea))) (q (q (w 0x144a36ac2b90da7 0xf2236bc3930816 0xc8c17285ef003a 0x19c434782870d8e) (w 0xc8e1ef84dd0756 0x1a422f7c3d30cc5 0xc0c191468f882a 0x1054347869508e6)) (q (w 0x1aea191c0f10a0a 0xb9422a850103d2 0xa7c1f9441585f6 0x1a3c34a8473082a) (w 0x141436b832305f6 0xc8e1c9850b01e2 0x142a1c9c2890c1d 0x14141b882e90732)))) (q (q (q (w 0xc841ba441581e2 0x115619286848643 0x183e0bf8293078d 0x692342c187078d) (w 0x19d41f083e3057e 0x109435686758d92 0x141c18c850b0646 0x3c428285090a22)) (q (w 0x1a4601c82e68d1f 0x10541a484110bf9 0x3c4282850b0576 0xbec1f946958d1e) (w 0x101435a84dd07b6 0x12ae1bd84ab0cea 0x142c19186950a12 0x17f226ec0f10a0a))) (q (q (w 0x105426e45fd8816 0x137614782e4882b 0x142c34a85fd0829 0x17f618c833a882b) (w 0x1a3a33ac0dd0221 0x3c428285090956 0x1412191c50b0646 0xdc619180f106e2)) (q (w 0xbdc17e8699050d 0xc8c078850506e2 0xbde20a850b0d3a 0xd5c1f983cf0d3d) (w 0x141417b80ab05f2 0x197417b42fd81e2 0xbe41cd82b905fa 0xbdc07885050156))))) (q (q (q (q (w 0x11c415c839a85fb 0x141405582f905fa 0x19ba055c2f701e2 0xbde1f980f187b2) (w 0x10ec289843f0a02 0xc8e331866e85fb 0x3c621f850101e2 0x142c1b8c43b0a26)) (q (w 0xf3c056850e882b 0x11c4283851107e6 0x14241cd834106ae 0x141a056c4150a0a) (w 0x14441d083578d62 0x10f428082a708e2 0xe6c1f980ab0a26 0x2ac20a8509015a))) (q (q (w 0x12ae18286d4815b 0xeb2287c41103e1 0x1a8c191866f07a6 0x143c289843d0a02) (w 0x2b4182830b08e2 0x1b32056c0ab082a 0xbdc185c2f505f6 0x10fc21d85010a26)) (q (w 0x195a17bc0ad0156 0x142c056831b05e6 0xd5c28842f385ee 0xbfc1d0850908e2) (w 0x144c21e8501015a 0xbdc28580ab05e6 0xbdc285839b0572 0xbdc28580ad05fe)))) (q (q (q (w 0xbce1b880aa815b 0xae417bc4710d35 0xc8e179850b0cae 0xbdc18d83510a19) (w 0x142c19182a108e2 0x142a179c0ad05e6 0x2ac17e82f78736 0x3c4055432385e6)) (q (w 0x3c6191850f0a16 0xf3418a867b06e5 0x130c02882e9085e 0xbcc056839f028e) (w 0x11cc282843d0a02 0x10ec28583230622 0x141c05580f10a26 0x3c618582fc815b))) (q (q (w 0x104417c42f785ee 0x3c6078850b05ee 0x144c21d86430a15 0x2ac17980ad01e2) (w 0x2b61d283b88157 0x86010809302bd 0x3c61bd82430959 0x6f2179c0dd09c1)) (q (w 0x87c29442f78332 0xc8e1bd839685fb 0xbca1abc3ab07cd 0xdec25442f381be) (w 0xf3618483f686e3 0x24007800d09c1 0x11c632b869a882b 0x1b4a239c3e90a35)))))) (q (q (q (q (q (w 0x146c15c82e1056a 0x13f2254c52507d2 0x175428d81c307da 0xcd4143867107ee) (w 0x11c425483ab0792 0x98426241c38572 0x10bc1a0835908e3 0xc14290830908ea)) (q (w 0x1b4c1f684fd0386 0x164c28b44a98572 0xae417a86d28a13 0x12a428d81c30a1b) (w 0x12a603582e68387 0xbd41f281c507ed 0xad429283eb09fa 0x19761df83f28a27))) (q (q (w 0x70c289867105ea 0x147434484908a27 0xa2421b8341062e 0x144c36a466f8386) (w 0x19c615d81888a27 0x1aaa32cc65906ed 0x142423a467b86a2 0xfd4174830903be)) (q (w 0x10dc21783410c9a 0x19ec29083ed09fa 0x146c1f48525079e 0x13fc23845098a26) (w 0x142436284910a3a 0xd041e7867b0a42 0xfa429281c30512 0x144c28d83ed09fa)))) (q (q (q (w 0x11d4178859288e3 0x77e0ef81e10a2e 0xfda27fc1770789 0x13f421b842f03be) (w 0x19cc1fa450987da 0x70c28482c703be 0x14941f684fd0daa 0x10dc289851b07d2)) (q (w 0xfd20efc341085e 0xf841f283bf038a 0x7142ea869a886f 0x13f423883e90a4a) (w 0x11c6289851b07da 0x11c41fb82c70cdd 0xfb427e8261098a 0x144c28d81df0a42))) (q (q (w 0x14941f684fd086e 0x70c289851b07d2 0x77e18083a08387 0x12a21bc43f0871) (w 0x129a025c1010366 0x6c402444718262 0x5b40ec85f68093 0x142610986028363)) (q (w 0x9aa289c2c70625 0x180e21885938426 0x1022102c2130409 0x5c410441fb83f6) (w 0x19ce21886a88cdf 0x60233dc2610ba1 0x1a3e1e183c90316 0x180a34ac0df0221))))) (q (q (q (q (w 0x4bc136469d8256 0x1ac618184808d3f 0x3bc30b46b583ae 0x1b1e15d83768c2f) (w 0x1bc30046c98b3e 0x1b5e15d867e8da7 0x185e2e8859f0c2e 0x1ac2218c43104d9)) (q (w 0x185c35a8431025e 0x167c2e880e10972 0x10c6364867b0a16 0x16f2285c03d06ed) (w 0x9542a244318862 0xf1a218c5d10862 0x1bc1d34617854e 0x19621d3c5bd0ba2))) (q (q (w 0x167c1d3867b8576 0xd5405043a78b7a 0x6600c80cf018e 0x1b1406583370141) (w 0x6417282e7058e 0x95410785cb0c4a 0x3bc2d685bd01c2 0xdfc28e859f0222)) (q (w 0x18d42e8825f0862 0x3841c384b50266 0x167c2e8811104aa 0x661d3843106fe) (w 0x9541c381390c05 0xdfc2e880b50936 0x3bc1bb40cf8862 0x33c28e4355857a)))) (q (q (q (w 0x16f41aa85ad0176 0x10c41bf859f0ba2 0x112c08840198032 0x17441d3801901da) (w 0xaec1f340198b3e 0x33e1e583b88177 0xf221aac1730775 0xf921d3c01d003e)) (q (w 0xb7c1f042f785ee 0x10c607083768777 0x112e002800b017d 0x167e2cf863106ed) (w 0x18fa2dec1730af5 0x41c2cf428f851e 0xa1a00cc5d10032 0xc941ba459f8ca6))) (q (q (w 0x180e1e783c48ba3 0xe1c23f85090c21 0x44c0a381450286 0x14261c285b30032) (w 0x1272308c1350ce5 0x110400c861109ea 0x62312c509070a 0x1894318c47f03be)) (q (w 0x189628483850882 0x110431281d70c61 0x150a284c509070a 0xe142d9850904aa) (w 0x18960eb826c8a13 0x16cc284825f0a3d 0x9842d94509870a 0x11ba284c5090b8e))))))) (q (q (q (q (q (q (w 0x11ea2e3c05300b2 0x171e2e384cd009e 0x11e22dec5bd0a41 0x18c62a284c9024a) (w 0x18d6006800908c5 0x3c006800909c9 0x24006845a8c7f 0x3c0734653801e)) (q (w 0xffa339c009001a 0xa4c01346b18632 0x1ad63618294804f 0x1502364c3ab0791) (w 0x146a36cc5490516 0xac400146db8516 0xd6c1cf40038566 0xc1c18682868563))) (q (q (w 0x67e0cf83e28567 0xc1e16080e906ed 0xe6a186c2850625 0xa6c2fa4313866a) (w 0xf161ed83c50786 0x1b760f181e70ca5 0x1b7e26b842509a1 0x1aea370c3cf07e9)) (q (w 0x144c2ff46e3835e 0x1a7a373c6e30dcb 0x1b9c0f884110bae 0x92c253846f03ae) (w 0xdd2373c2470992 0x1d4161800701e6 0x17fc1e081d1007a 0x92c12081ad07c6)))) (q (q (q (w 0xcc418281af07ea 0x130c0f884110362 0x1d637186e50dce 0x1b3426c85a3099d) (w 0x6417a82e90987 0x134c21f82ff09a6 0x11bc097807505fe 0x91c264824b094e)) (q (w 0x10407940758dc6 0x130a2d1c37306ea 0x642698133087e 0x132403a83110612) (w 0x1b8c1258247094e 0x10a4357407585d2 0x1abe21f83988987 0x195a372c1f10735))) (q (q (w 0x194a373c31b060a 0xc6420146e98bce 0x1bb621086e88dd7 0x1714269813b0d5d) (w 0xd0419a862103e2 0x79423784c905d2 0x194c1fa83f30dba 0xa1a357c6ed0dd2)) (q (w 0x10c35246e9861e 0x1622376c5d50d7a 0x1af2153c2a7053a 0x103c14346ef856a) (w 0x1bbe14686ef0de3 0x194c0d281770d69 0x6b402186ef0756 0x6bc32946f3800e))))) (q (q (q (q (w 0xb0c16383d307ee 0x1bcc22d82910d26 0x1bd61d586ef0086 0xa4437a82b70de1) (w 0x8ec02186f308b6 0xa5400383268477 0x1bd614382b70de7 0xa44351832508b5)) (q (w 0x102427c86f50502 0x1bbc1d580430476 0xa5211dc3ab07c6 0x8ec35e4291800a) (w 0x6ac03a83f68477 0xeac1e4818b0ca6 0xeac1f1823b0b12 0xd141a5849e80eb))) (q (q (w 0x12941a3857e8477 0xd3c24d423b8476 0x2640fe434f8ad2 0xd3c2b84099880e) (w 0xdec26141fd8476 0x101e1228652869f 0x134a261c07509ad 0x16862d0846f0276)) (q (w 0x8c2377c2c707c9 0x2d427046f581aa 0x5141d046f78162 0x16862d086308df3) (w 0x58a318c0b70ded 0xe342754163801e 0x17f61c285fc89d7 0xdba359c38d0d65)))) (q (q (q (w 0xe3434446f7870a 0x1bee1c583388d13 0x19a237ec43b0731 0xdf41ca4669887a) (w 0x1e4002807a8dff 0x1ee1bf84f680f3 0xdc21bfc3850bc5 0x1c079437186fa)) (q (w 0xa2c37d40f3800a 0x13de09684b0870b 0xf8c1f080430349 0x10c0d581a48bc7) (w 0x1bda380c5d50d7a 0x3c23346f78632 0xf22233c009001a 0xafc30946b58d6a))) (q (q (w 0x3c0b24703800a 0x57a382c009001a 0x3ac1bb415f801e 0xa8c150842281d7) (w 0x1c2614584cc8e0f 0x582385c2bb0d0d 0x13b2386c00f0012 0x1c3e007800d0012)) (q (w 0x1c462b081730a35 0xf8a389c0d5096d 0x34004871582c2 0x91c38bc705001e) (w 0x13e02781be8e33 0x181a0cec27f0339 0xc24143427f884e 0x1c6e14583828c0f)))))) (q (q (q (q (q (w 0xfd2389c0db0e25 0x1c640f2871d87b2 0x2bc052849a8e33 0x3c00484e8814b) (w 0x36c25344e9801a 0x29c28e471f81b2 0x1202052c0a50922 0x42390c11d0242)) (q (w 0x3c31a4723801a 0x14a40b985808c6b 0x1c9e00c84388e4b 0xb5a394c30307f1) (w 0x16416b472b871e 0xf8a396c3eb0516 0x47c135472f8342 0x1642af47318426))) (q (q (w 0xfb402c81be8e67 0x1cde1f584388e6b 0x2061528081006d 0xa9614583e905a9) (w 0x4ec39cc43f04d9 0xc0c23e82ff0ad2 0xbb61a682ec8e77 0xd3610b82110889)) (q (w 0x592222c0670d9d 0xaec341473d8cb2 0x18ce0e986328d07 0x1cfe2b885cb0cc1) (w 0x16ca3a0c2b507c9 0xe7a3a1c5c50576 0x12d43a2c5fb062e 0x48c08c856908fa)))) (q (q (q (w 0x47c24d8113024e 0x102427c83268e8f 0x12d40a785a68e93 0x36c2b380d301aa) (w 0x1d2e125845081ab 0x15a23a6c3d307e9 0x19842b847398e72 0x172a3a7c5410816)) (q (w 0x1d3e3a787518816 0x74c3a9c7390a81 0x1d5e13685408eab 0x1d5c21e82b10ae1) (w 0x74c2a087550296 0x86610c856e8eaf 0x17143acc14b09e9 0x52c158475b8032))) (q (q (w 0x10fc21e85690ae2 0x172c38e874a8ebb 0x1c76217854104d6 0x1d5c38e875d0431) (w 0x1d3c2a085310eb6 0x86437a84b48433 0x15bc0f98427099e 0x866298851d0e9e)) (q (w 0x14c40f9874f0add 0x29410246f58a3a 0x150424d851d099e 0x133c3a386f50432) (w 0xd441cf42058a82 0x984102421989b6 0xe841a982b286a3 0x109c2b742b3873e))))) (q (q (q (q (w 0x1c7612384508deb 0xf821a8c25306a1 0xc441d0474b8576 0x11f43abc1450e9f) (w 0x18dc2b7475b83ae 0x1d760f487288c6f 0x8c20aec15d0771 0x19e2118c4cf01aa)) (q (w 0xfac21b4679887e 0x1aec328859e8ebf 0x74c09984b501c2 0x167e21f826904d6) (w 0x10a421385670ade 0x172c33c84cf0ebe 0x19e62a085690032 0xfac2b4843f0e4d))) (q (q (w 0x109c205856e8e4f 0x14c433c87270ebf 0x19e62a083510a0e 0xfdc31086ed09f1) (w 0xfb42ad83ab0e02 0x6421c83510a0e 0x14c431b8569087e 0x6e413446378a3a)) (q (w 0xd4428386370872 0x15b42b4843f0032 0x167c09384ce8373 0x109c2b7843f04d6) (w 0x19e40dc84290ace 0x14c42b485410b96 0x5c436186f08373 0x156c185864c82e3)))) (q (q (q (w 0x141c21c856d07da 0x15a421f801906a2 0x14c433c81b90ebe 0x17bc38e41b98a82) (w 0x954267459f8372 0x1cdc2cf856c8c6f 0x10ec00c83510a0e 0x181a2cfc5690ae2)) (q (w 0x11f41fb86bb081e 0x18da0eac1d303aa 0xf2c331405580aa 0x10ec20d46078e3a) (w 0x15c31b46798ae2 0x6ec02a81d503de 0x13bc2b585510382 0x19e40b98571042e))) (q (q (w 0x109c2b78607045a 0x141c2b481b90866 0x15628e853106a2 0x141c28e81730405) (w 0x1562cf805506a2 0x15e1a6845d02b9 0x13bc2b581bb03aa 0x15a0aec1730ade)) (q (w 0x181c02a815d0336 0x1474277856b02e6 0x15c40dc83510a0e 0x14c42cf84270866) (w 0x1643a5855a80ab 0xf8a02bc3ab0a0e 0xeac21981c10332 0x15c28384270ade))))))))) (q (q (q (q (q (q (q (q (w 0x15b40dc8255099e 0x159c213856f00aa 0xd442cf85310852 0x15b41d5836902e2) (w 0x109c2b3856f00aa 0x1c64298859f0852 0xc441fb40558372 0x15e0e981d708fa)) (q (w 0x11f418886f904c5 0x172c21e826903ae 0x141c02a85710a82 0xc442f2415d86a2) (w 0x66e05284ce82e3 0xfdc0dcc40f03e1 0x7540f2871c83ab 0x14740f981d58ade))) (q (q (w 0x7be0ae80550a62 0x15429882550461 0x9fa0f7c1ef02ba 0x14742b784cf01aa) (w 0x80e34d839e81ab 0x352118c2ff07f1 0x50c1cf40d584aa 0xc4423e426986b6)) (q (w 0x99c08981350742 0x141c3ad82690936 0x84c134849a869b 0x14742a08205069a) (w 0x8160f7805506a2 0xe7a0f7c40b03dd 0x7bc06a426982a6 0x35602a8531040a)))) (q (q (q (w 0x109c2b7840b02b9 0x7520aec53101aa 0x1540ae80d5084e 0x35612e80558a62) (w 0x133a0aec25f00a9 0x57426741d584be 0x7be0d583e482bb 0xfdc102c3090dd1)) (q (w 0x15412e8506869b 0x226023808886a3 0x1b320eac12703a9 0x75c3a9445d86d2) (w 0x103c143830908fa 0x15043aa83f70d76 0x10c35b44ef86a2 0xeb42b5c3e307c2))) (q (q (w 0xd440da84ef0adb 0x167e187864089df 0x17543a681ad08a1 0x74c39c45cb8e02) (w 0x10e41f6855a8c0f 0x10fc00c873b0c6f 0xc0c31b46798ad2 0xfdc33c81d708fa)) (q (w 0x172c2b784270c0e 0x10fc00c853109de 0x15041a881b50ad2 0x13be18486cc86a3) (w 0x15a402a81d506a1 0xf6c14341d58a82 0x7d60fb81f486a3 0x126a1edc43d04d9))))) (q (q (q (q (w 0xc441cd83170982 0x74c0eb847d079a 0x10f406a850707b6 0x3560ea85410ae2) (w 0x1b9c2ec820f04cd 0x150412e850700ae 0x15e06a805503aa 0xaca06ac31b073d)) (q (w 0x3842d341d582a2 0x1d1c0ae4267827e 0x9aa02bc54100ae 0x83c30c415d842a) (w 0xf361e987288567 0xf6e13b827b067d 0x13061ca83650869 0x17a22d3c28b0779))) (q (q (w 0x6bc37045cb80ea 0xde15580368bb3 0xfb4155c3eb0ac1 0xf561ea83c68c0f) (w 0xaae21c86650555 0xc0c1ec81e707f1 0x186c17e84908c33 0x186c323849485fb)) (q (w 0x294054848a8c37 0x18de006870c8153 0xf82323c2270199 0x2bc2fe46798cee) (w 0x18be1f5862e8dcf 0x170a1bfc28906fd 0x85423a45c383ae 0x9b413581d7090e)))) (q (q (q (w 0x14fc02984788dd3 0x1be60f3874c8ddb 0xfb41f5870f0ac2 0x15a421f85408ac3) (w 0x8cc0db826c8e03 0xa2c1aa41b78866 0xd5626184d48467 0x108a386c6bb0a25)) (q (w 0x2bc28f471d879e 0x78c04447278ace 0x18c0bf80268113 0x1c8a013c0290172) (w 0x3d2391c009001e 0xfe207ac005000e 0x79c1e6472987a6 0x6de21781b6879b))) (q (q (w 0x1ce6099813b08d9 0x1cee28d82150ac9 0x1d4e20a821508cd 0x34004800f08c9) (w 0x1d6e125863e8eab 0x1baa3afc1330965 0x17f42a146eb83e6 0x1d8e08d84b08ec3)) (q (w 0x18da3b2c4270a55 0x1da60c887678356 0xea614583450751 0x11b23b5c2470e09) (w 0x1d223b6c11b024a 0x11c4237474982c6 0x16426344718eda 0x109c26b476d8a5e)))))) (q (q (q (q (q (w 0x131c21484d08edf 0x1094214853a8ee3 0x49c09084948ee7 0x14cc21385768eeb) (w 0x4e424547778ee6 0x10a42494779824e 0x10a428a477b893a 0xd1c260477d8a3e)) (q (w 0x1d22260c0a70872 0x13ca3a4c00f0e0a 0x1dfe007800d0012 0x1e0609281370915) (w 0x1e04237812108d5 0x34004815e8f03 0x14bc214855c801b 0x1e0e37a853082bf))) (q (q (w 0x2021f3c16107cd 0x8040544081802a 0x1d6e121875a8153 0xd3a152c38b0549) (w 0xe2c396434f86fa 0xbb61c082ec8e5b 0x1d121c0c3e90b4d 0xfb42e145a78292)) (q (w 0x1d1609186248b87 0x8ca3c2c1230b0d 0x1094375423387d2 0xe3e1c786648dd7) (w 0xbb2191c37d0645 0x78c1a642ed8876 0x199608d832286fb 0x1352186c2830619)))) (q (q (q (w 0x109c23b47098e12 0x109c2494787890a 0x10a423f47898946 0xd4c26d478b88ee) (w 0xba4152478d873e 0xf6e1ed85508f1f 0x1e4625d80d90ae9 0x14c629883450a69)) (q (w 0x1e4e2bd83e90abd 0x71e1f281c705c5 0x1e5625181150979 0x1e5e29c84290ae9) (w 0x18d23b7c76f098d 0x15f231fc63f084e 0x14f23ccc535084e 0x1e762c1879b884e))) (q (q (w 0x1e741a286f50a61 0x14c429e46f58f32 0x1e7e1bd85788a63 0x1c4e38f871309a1) (w 0x132238fc2c106e5 0x11e23d0c7750ef2 0x4e42494137826e 0x17436847a38a56)) (q (w 0x1b461a2805680bb 0x13ca09bc1370929 0x31a272c4e50852 0x1322279c09d0292) (w 0xc541b947638ec6 0x14ac21485428f4b 0x1ea6213852e8f4f 0x1d8c0998127094d))))) (q (q (q (q (w 0x14fc09384cc8ec7 0x152409384d48f57 0x32c15480c68f5b 0x39c093845a8553) (w 0x1ec609387a68f5f 0xfca2cbc0430b2d 0x167637e82e90b3a 0x15b23d9c1ad07c5)) (q (w 0xd142ce47b584ae 0x1c560b287148b3b 0x95c128859d00ad 0x14e41f4852e8b3b) (w 0x1ee636c853e8f6f 0x15aa3ddc62105c1 0xe430947bd84ba 0x25c20440418082))) (q (q (w 0xb6c1614095812a 0x4ec09c846a812f 0x184e3d8877085b7 0x1cde12887ad0e6e) (w 0x1cda02ec30300b9 0x2ac12b859d04be 0x119609984648e6f 0x1ec618182bd05c1)) (q (w 0x13323dfc2890f72 0x1ec6144828b0f62 0x1efe02b87bf0671 0x1efc09387b10671) (w 0xdd418a8057068a 0x1ec63d683910b42 0xc940fb80b30135 0x1ed412b87b10f5e)))) (q (q (q (w 0x1cdc12f87630f42 0x1eba04dc2510b3a 0x1d8c04d80e901ca 0x1674128873704be) (w 0x12c409884788137 0xcc14b40b38e72 0x26e12e809a8067 0x16ca072c2af0e55)) (q (w 0x97c2e240e984be 0x7de18f82f88263 0x18a41f082930759 0x1a0c00c42978576) (w 0x12622cec25f0b8a 0x7bc0d24737823e 0x3a239cc3f707ca 0x1cf43a5459d8b3a))) (q (q (w 0xdda39ec2bb0b3a 0x167415d873d0082 0x116a020c0e90262 0xc82074c5ad071a) (w 0x1b54321413181da 0x116e15e864a8643 0xe3433880750081 0x171412b825100ae)) (q (w 0x97c00c839b0b66 0x6417f85c48083 0xc7c2c740418082 0x1021c6c2f900eb) (w 0x1d0c0c4404184be 0xbfc00c839b0b8a 0x6262d980190b8a 0x116c32c867f01d1))))))) (q (q (q (q (q (q (w 0x2a40cd40e98b8a 0x163c0fb80e88153 0x62400c85c50e86 0x5c0c040e98b66) (w 0xf1c15685f50392 0x1520c4c3d107f2 0x3a4020850904b6 0x72607786be8337)) (q (w 0x7de25a838b0965 0x75c28d86110931 0x98402a85c10716 0x51c2da838704b6) (w 0x10400c8143028a 0x42c367414581d2 0x14741c5851a828f 0xe2c24d40418082))) (q (q (w 0x51c0cd42ad8932 0x1020a2c0e9028a 0x5141d040418d3a 0x1040fb41458032) (w 0x3a413380188083 0x28605080c8828f 0x6e600c81b90289 0x9541c380410559)) (q (w 0x106220814701d2 0x50c1018599073d 0x3a422081b90082 0x19241c440418032) (w 0x66c15d837705f2 0x6407481450082 0x124c09584ae8033 0x3a600c84388083)))) (q (q (q (w 0x11b20a2c61b0a2d 0x134a0a3c1230232 0x66e3c0849f0e42 0x150a0dcc7ab0abd) (w 0x4ec23d41f7824e 0x150a156c55f0a7e 0x13421c3c47f0276 0x46425b41f783ee)) (q (w 0x454264438989a2 0x12221c5c4b1092a 0x641ca4439823e 0x127c09a8480872b) (w 0x7dc2b942db85b6 0x79c0f1877e83ef 0x14fc1f485488883 0x11b61ec835c88b7))) (q (q (w 0xdaa21cc1190871 0x10f42b2436b8032 0x10f42a144938a7e 0x46426944d18af2) (w 0x14263b185450972 0x12da2c6c0190b19 0x151225bc5430266 0x14fa09bc2db026e)) (q (w 0x4ac25345998ebe 0xe2e1c584390916 0xf5221cc0190cd9 0x64155417782ee) (w 0x129c097846e8557 0x129e2cc855e87ab 0x166629081270989 0xf522cec3d907e5))))) (q (q (q (q (w 0xb341cb4147828e 0xb3600c836d0032 0xe6219cc0190671 0x641b643978032) (w 0xcf600c833c86db 0xcea19fc019067d 0x641b7433b8032 0xb4e00c82d286df)) (q (w 0xb5a16ac01905a9 0x6404642d78032 0x2ae00c80aa811b 0x10da1ccc0190df9) (w 0x6426043d58032 0x130600c866a886f 0x26a1edc01907b5 0x195c1cd40198032))) (q (q (w 0x16b612a84d68137 0x131204dc50f0135 0xce2052c0a50152 0x7bc1fb40a9862a) (w 0x16ce145833e83df 0x9d613a83f10745 0xe8e1b982af05a5 0x1521f8c3050d45)) (q (w 0x94c05545b584a2 0x171613080aa8b83 0x152a308c2590155 0x974055461b84aa) (w 0x192e089839e8c93 0x262335c0590c91 0xe5a04cc20d04ae 0x8840cb420d85d2)))) (q (q (q (w 0x1aea0bcc17907a6 0x1944080828700fa 0x96c07487770262 0x1942b183ed01ba) (w 0x37408882610a22 0x4ec242843f013a 0x4e42518133097a 0x1f609384d70226)) (q (w 0x65e02f805b08c5 0x3e4110c205010d 0x3f404340f9813e 0x19c618486d48cdb) (w 0xa407c80c90cda 0x65c08880df08c6 0x12f409d848500fa 0x135c09c84a30266))) (q (q (w 0x88203ec113024e 0x8ca062c0c5013e 0x31408040f98796 0x118c02280df018b) (w 0x1f405880b5032e 0x135c25184bd090a 0x49c09c81330276 0x65e30d807d8226)) (q (w 0x46c110c2490979 0x1f42a5819709ae 0x65e1f680e880fb 0x118e12487950b59) (w 0x1f42be81130741 0x7c41a9839e897b 0x1f42be8113097a 0x135a231c463097b)))))) (q (q (q (q (q (w 0x1f42be811f0eae 0x12f42518135090a 0x40203ec4630a96 0x9aa231c04501be) (w 0x90c3bb44bd885a 0x3941b94307860e 0x16b602c872a81cb 0xeb204bc2c7012d)) (q (w 0x90435186350e9a 0x12141fb83090606 0xc263bb81d303ae 0x83230dc50d0c99) (w 0x1c642c1466d8682 0x47424a469d8876 0x1bf6144833e8d7f 0xe62260c4c10a89))) (q (q (w 0xc3c277472185d2 0x13be0f986a0861f 0xc1435583d307bd 0x1aaa39ec281050a) (w 0x1abc26c435186a2 0x1abe15785fe8d57 0x1d0e339843f09d1 0x160a3afc6430bb9)) (q (w 0x15223b1c54b087a 0x1d7a3c0c57b087e 0x1a2c3a147958616 0x148421f85168f57) (w 0xf641cd87aa8f5f 0x1d7e3af879507e6 0x152a3cac0d706dd 0x1d7a3d8c57d087e)))) (q (q (q (w 0x1ac34647b58572 0x1362035c5dd05fe 0xd4c25286890216 0xfda346c43d0682) (w 0xd84164814b0092 0x1a342b84049850e 0x42c26442c9887a 0xb242a084950d12)) (q (w 0xd04035804906a6 0x16fc14486870ebe 0xbfc3da83a105c6 0x186c34340498bba) (w 0x14343af87b50092 0xad436a40498ebe 0xd82024c0490ebe 0x1642035c281050a))) (q (q (w 0x1ac36a410b8106 0xa7408585f880d7 0x5441cd831306c2 0xe6c32b80490742) (w 0x12430c87aa8217 0x122085c10b0bba 0x176c2a040498606 0x126024810a8593)) (q (w 0x12429f843f0abd 0xd8621f84b08217 0x1202286c6570bb9 0x12402986ed087e) (w 0x10bc17b40538216 0x1434150851303a6 0x78c3a142a18092 0xfd2150c2a103ce))))) (q (q (q (q (w 0x177415082f78842 0xa8433880528543 0x7743a140538a1a 0x14c05582f703b2) (w 0x26c3b140538bba 0xbde19a84da8543 0x512210c4ab00a5 0x108432b414585fa)) (q (w 0xf4c3b342fd8d36 0xf7c1f983f70baa 0xbf404d84210572 0x98403b405380a6) (w 0xc6412d805680ef 0x4fe09f839e85fb 0x108604d840b0f61 0x12ae3b1840f0dc9))) (q (q (w 0xbf421080530bba 0x134427d839e85fb 0x26c26dc0530bba 0x1c3227dc31505fa) (w 0x93434581af06fa 0x187c07080490822 0x13ec2dc837306ea 0xbf618a82fd09b6)) (q (w 0x1b3420583ad06d1 0x17741eb83cf09f7 0x14360d783f487af 0x11b43d781f30801) (w 0x10b42db850d0e86 0xbf41eb840b0f62 0xf5e12d85dd00a6 0x1b840c681af0e85)))) (q (q (q (w 0x177402983cf0846 0xb1c2ce87aa8803 0x177402483e10d46 0x10841fd8401075a) (w 0x1b921ebc3d70bba 0x100620883d700a6 0x1a8a210c1f10c99 0xbf4024842d0d5a)) (q (w 0xbf620083fb0c3a 0xd8c26d83310dc9 0xf5c029840105fa 0xf5c02984010956) (w 0x121c21e847885fb 0x100619883a287af 0x17740f8842f05d2 0xe9435882a08847))) (q (q (w 0x108c26886a3081e 0x124216830503e2 0x17741cd82c90bba 0xc441cd42a180a6) (w 0x175c150805107ae 0xa8617e80530bba 0xb26240843f08f1 0x7841fb830f0541)) (q (w 0x16402880ab0592 0xe6a164c2fd0b62 0x14c16483058a1e 0x1b8c3a142c98542) (w 0xf5e02982a108da 0x19641b9840b0c79 0x10bc17482d3055e 0xb5a211c2c90542)))))))) (q (q (q (q (q (q (q (w 0x4a6057833f0252 0x4a43d783d709f5 0x108c32687810516 0x16c416482a1085e) (w 0x14c182870105fa 0x179c15042c98542 0x92c3a143d780a6 0xd842f8442387ae)) (q (w 0x1c021b0c5b901ae 0x16e4216836f0632 0xd84150840b0f62 0xbf42d882c90846) (w 0xb261eb87430d5e 0x108217ec0db06dd 0x26c16443618822 0xc14249409b8542))) (q (q (w 0x14c04d810b0092 0x7642c385048093 0xd84370847b055a 0x12429f870f06fa) (w 0x1c7410785e70822 0x14c310864c80a7 0x12407440538822 0xfcc1ec87168137)) (q (w 0x16342a1410b8d16 0x4c609882868543 0x1a8a085c30b0215 0x1412164c3e1058e) (w 0x3a2182c607033e 0x95c297437d884e 0xeb42b1830506fa 0xdf6236870f0816)))) (q (q (q (w 0x158c212845d0ab9 0x124029837c87af 0x102c1d6437d8216 0xfd2211c0530843) (w 0xc1438783d903ba 0x26c30385050846 0x6ea182c0530216 0x14bc0d185050e22)) (q (w 0x66435d842703a6 0x102c1f183d70ac6 0x42c1be84210866 0x1aa2029c30500a6) (w 0xa6c1e141a3823e 0x1cec29f41bb8d26 0xc1608c84b28537 0x22a1bec30307ed))) (q (q (w 0x133a1ebc0610052 0x9943a3805704b6 0x150412785b487b3 0x65c2ad43d987b2) (w 0x15e2da80568843 0xb601680b90b5d 0x402211c07f0201 0x96402a443f813a)) (q (w 0xc8e1ec83228927 0x126a255c24f00a9 0x133e28e83d90d52 0x1e321b6c37b06d9) (w 0x8c06644d18296 0x1b542678337052a 0xf1c163828705b2 0x6341f981d30cbe))))) (q (q (q (q (w 0xf4c3a68187031e 0x61c1208450830f 0xf9412780490a82 0x1520c3c055075a) (w 0x19820c3c187046e 0x10842834295842a 0x90c25a42d98926 0x15415d85670646)) (q (w 0xb6417f856905d2 0x1cfa16cc18707c2 0x15042e1847d061e 0x141c1ec8055047e) (w 0xf8415d855b0332 0xb64212856707c6 0xb660c384930ade 0xfcc0d0819108a1))) (q (q (w 0x1540c383e307ee 0x93c024418785b2 0x12ac3a88055030e 0x12ac024854104d6) (w 0xfac074405587b2 0x68634484c4830f 0xb662a584250a85 0x3a2191c0d906d9)) (q (w 0xba41d0436d87d2 0x11461c485428843 0x11f629e82150a55 0x134a249c7750a89) (w 0x5b42fb44ab8d42 0x133e36a8052896b 0x57226dc6cf0eed 0x13ee2a5804900fa)))) (q (q (q (w 0x13ee27d810b0b05 0xd1425182690af9 0xd0438c85830696 0x14160cb80aa84d3) (w 0x149c10a807d0cc1 0x141e12a854b04be 0x160a1cac3450729 0x128a286c5070a1e)) (q (w 0x1f41d081430b26 0x152c024825f0a4e 0xfca286c50d04aa 0x12403e83cf041a) (w 0x141c2c1850d0afa 0x15aa106c34104aa 0xeb412d850d84c2 0xfd2106c20d0a1f))) (q (q (w 0x143c1e7871d0566 0x152c024807d041a 0x836283858304aa 0x15da159c3150df9) (w 0x135c06980db0d8e 0x7841be4507841a 0x196c32e83ac8a1f 0x1c7228ec3030e96)) (q (w 0x85425185830d8a 0x13ea109c20f0426 0x128e12e852704ca 0x3a425181b70155) (w 0x994024807d0a0e 0x84c13544a38a76 0xf8c1f282c7075a 0x1f40e581cf07ee)))))) (q (q (q (q (q (w 0x97429382650092 0xb1c109826e8397 0x1f41fa83f303a6 0x160a109c2650092) (w 0xf041e781d10c66 0xf8c1f283ad0426 0x149c132804900fa 0x1174164421384ba)) (q (w 0xfdc35d86e1075a 0xb1c0ae8582858f 0x12403e8213038a 0x72c12e852704ca) (w 0x84e057833e8397 0x99402481cb0a09 0xe7a0e5c4a30ac6 0x117638c869b04e6))) (q (q (w 0x11742be869d071d 0x94c055820d09ae 0xfcc36a827488bb 0x1c6417f861d07ee) (w 0x72c2a5845d0ac6 0x15bc13483ae84eb 0x135c3dd82698512 0x128e1288527041a)) (q (w 0x149c106826909ad 0x1994110426984a2 0x135c34e82e105d2 0x882134c269041a) (w 0x158c13482af0646 0x1a64251422188ba 0x15f411085770576 0x152c22e856304ea)))) (q (q (q (w 0x18820e5c53b0396 0x73c03942218d32 0x147411084db0cfe 0x1ddc10682bb07ca) (w 0x10b413641cf8396 0x9d60e9807d04d3 0x152a191c1cb07ee 0x9c61fb832304e2)) (q (w 0xeb4191c5ef0ed5 0x144222ec2530ad6 0xe8c026805903a2 0x104c31a8331035a) (w 0xb1c1fa874d0782 0x72a251c2e90ac6 0x9d622e854b04ea 0xf8c2b5819f0c6d))) (q (q (w 0x10cc13a874d0946 0x72c3bb820d0ede 0x149a138c271039e 0x160c2b5825d02ba) (w 0x152c216807d058e 0x9c41d681cf08ba 0x7142f1415d8396 0xeb41f1815d0356)) (q (w 0x93c22e415d84e2 0x73e10684d68397 0x8361fb819107e5 0x83c10f80d10f11) (w 0x1e1c01586d50cc2 0x14bc142842d06b2 0x1bd409387770b1e 0x1e62015c79d0722))))) (q (q (q (q (w 0x1dbc198802b0406 0x38c07080fb01ee 0x1b343ad85a90ee6 0xdd2015c2850eee) (w 0x1ddc01580d18662 0xa1a015c15d084e 0xae3bb802b08be 0x10cc3b6868105a5)) (q (w 0x71435d420f8a5e 0x2ac0bb83ad07c6 0xa0c20983dd041e 0xe0c064878882ef) (w 0x5dc1448023053a 0x1e0c1a482af0576 0x1dbc01782830eee 0x3ec07b84530f32))) (q (q (w 0xac3b980e301c2 0x574213875b0eee 0xa0c0038328805f 0x12c0ed86ba81c7) (w 0x2ac0718169011e 0xa0420983dd041e 0xabc1ba875b0506 0x40c01783770576)) (q (w 0x57421387770056 0x5d4111809882ef 0x26621687310a2a 0x1e2401a86c50c8d) (w 0x38c0b480930132 0x104c1ee820f0156 0xa0c140817701fe 0xdd43ad85a90056)))) (q (q (q (w 0xbc1bb82bb055e 0x40c0ae84270eee 0x24c04780cc8133 0xd436282270652) (w 0xa0c20982830502 0x1e6403d8514806b 0x1e2415c813f06ba 0xa0c209878307ba)) (q (w 0x2643b78035062a 0xac3ad802f06ea 0xae3bb815d084e 0xbe31a84250efd) (w 0x144201ac24f0eed 0x52c1d0407b84b2 0xb641848268811f 0x1ec3bb824f00fa))) (q (q (w 0x9643bb407b8eee 0x38e12d87768133 0xbe3bb8241005d 0x1d3204bc03d012d) (w 0xe2413640ff83a6 0x1ddc21681d30486 0x109401a82d901c6 0x5d61fa803580f6)) (q (w 0x10cc10483fd0771 0x5d41e5872702e6 0x26405580e30dbe 0x26603d84250a3e) (w 0x2642ba874d005d 0x95c01a807b084a 0x47c249402f8eee 0xd63d0849f09a6))))))) (q (q (q (q (q (q (w 0x35203dc02f01d1 0x150204cc5fb029a 0x1d1424140d58ec2 0x38e024854909aa) (w 0x145a0a6c4290ae5 0x19c172417584ba 0x7161a2839682ef 0x12520edc7370999)) (q (w 0x124135854d0c0a 0x2a614580a8841f 0x4a6219828b0251 0x10d2111c063051d) (w 0x45c23c4227814e 0x9c60a384b10992 0x5e2029c71900a5 0x4f4231417983ce))) (q (q (w 0xa3e1f685ac84eb 0xbf200cc43b0031 0x54427a42c78852 0xb661f5862282a3) (w 0x10da184c719099d 0x10bc16643298242 0xd6621e80e8859b 0x9b6132804904d9)) (q (w 0x9b21aec2ff07e1 0x50c1d0438983a6 0x89e1a582268773 0x84a107c145041d) (w 0x53c1cf43dd862a 0xfc63d18534829f 0xb241fb876907e5 0x11f428a43fd87c6)))) (q (q (q (w 0x1243d380e8884b 0x10d639984d2885b 0x160221bc3970abd 0x196a21dc56507d2) (w 0x3b4073438d871a 0x97c2d040ef81de 0x149405784d4887b 0x1454213852688bb)) (q (w 0x6b4015824c88bf 0xadc32883e5007e 0xc1c0154463805e 0xc1e35b83e48057) (w 0x118c01f8253056e 0xbc15b83e50ca2 0x14ac213854a807f 0x1b3432a86ba88c7))) (q (q (w 0xfe01f802b0e32 0x12e42a2812f0901 0x50406440b38166 0x5341f8447d8052) (w 0xfc63d3877b0272 0x117201fc40b007d 0xcec19c84eb0db6 0x15e222ec3390e12)) (q (w 0x124e01f853d0852 0x128e245821f09b1 0xe2a267c34500ad 0xd226bc23f0486) (w 0xf2c1db44db84a6 0xdbc168833e876f 0x153439884a485a3 0x103c1a8436f8092))))) (q (q (q (q (w 0x145c091847486a3 0x13ee0ee874c89eb 0x14161478367067d 0x121a0edc1db0a7d) (w 0x1882283c57f0276 0xeac04a440d881a 0x127c0998494812b 0x4ac25c44898912)) (q (w 0x12ae25585208257 0x7aa25cc3eb0779 0xfe228ec3f7041a 0xba431781d301f2) (w 0x3e614583ed05aa 0x174c19280ed0c89 0x1b6416b40ed8a7e 0x39c07785d085ab))) (q (q (w 0x1da293c05f00b6 0x13429382d5074e 0x1de15780ed0596 0x1dc1d3c2610bd9) (w 0x1de1f080ed0596 0x1403b840506e9 0xb2c2f6809a8a4f 0xeac31680768a77)) (q (w 0x1dc22d80e880ef 0x1de07682cb0092 0x149c28585d101cd 0x130436a839e8a4f) (w 0xade23c82af056e 0x17c15b859b06e5 0x10cc29380ef020a 0x1de02680ed00ee)))) (q (q (q (w 0x145c12b87a70a75 0x174c055854101f2 0x1c026807700da 0x7400f86c90a92) (w 0x1124000815880db 0x60c0d484470886 0x82410381bf03fe 0x145c057817305b2)) (q (w 0x1343d3842904ae 0x1324273854707f6 0xfac2a0854300da 0x7400f86c90a92) (w 0x12405583eb01d2 0x7400f86c90a92 0xbbc001833e81db 0x145c05782a505ae))) (q (q (w 0x14fc22d87b904ba 0x3b4030807108f2 0x139c2a3804d0a82 0x7c36485490026) (w 0x150c03684c9003a 0x116c03880aa8007 0x196a009c54907d6 0xc7c05040718cda)) (q (w 0xfc075858f02ae 0xd1c04d854d092a 0x1c42a08397068a 0x18c32d854505d2) (w 0x1c02482bb071a 0x4c03680150036 0xc00e801f0d92 0x286152854080e3)))))) (q (q (q (q (q (w 0x145c2a68257007d 0xc541c28213068a 0x1cb404d82af06e6 0xbc423c80610156) (w 0x1b4264804d0142 0x14fc2a485410026 0x7c36480030f72 0xb52030c071003a)) (q (w 0xc5407240a1855e 0x1ee400984c9009a 0x1b400180710a7e 0x39600e801f0d92) (w 0xa94079814b0841 0xabc0538377092a 0x1524264872b067e 0x84c28b82570a82))) (q (q (w 0x1ee4030854501ca 0x132402680710a7e 0xc2a0801300da 0x18600e801f0d92) (w 0x1a5a038c78f0739 0x29c24a83170152 0x1ee40388341067a 0x1504264838d0a7e)) (q (w 0x1c608986c90a92 0xe1418a80a106e5 0x14fc2a485410682 0xc5407d8374814f) (w 0x1532054c345070a 0x145a054c0a90816 0x2a42a040e587ba 0x14fc28485450a92)))) (q (q (q (w 0x168403180a70192 0xc03880350226 0x5400f86c90026 0x1b4026801b003a) (w 0x116c050400380c2 0xc9432283790a7e 0xc026850b01ce 0xabc32c40138766)) (q (w 0x14fc22d87b90e56 0x39c1d984c9009a 0xe407383250b1e 0x4e03b80030026) (w 0x1ad40f680af0cdd 0x7d432284090a2e 0x18b40738325012a 0xc00985490756))) (q (q (w 0xe2a080770992 0x3a2009c1870a91 0xda00ac04908c6 0x13d4262401d832a) (w 0x11e426886be803f 0x48c268846a806f 0xa1a01bc037023e 0x153201cc335054e)) (q (w 0x1c82030c049038a 0x2d4088406d868a 0x19dc33f407180be 0x18c03bc59509ba) (w 0x29e18085e48143 0xb408081b30ce5 0x3d41288149013e 0xe0c1c9858a805b))))) (q (q (q (q (w 0x12424a87a1068e 0x151401680a98992 0xb61288063014e 0x94402480270025) (w 0xfac30085488027 0x2a42a2858d0602 0x150c3d38013004f 0x150402480a100ea)) (q (w 0x95c295825f00c6 0x28612e80ab04a2 0x4c0318049004d 0x3cc36382510a86) (w 0x2ac295825f0a82 0x95c050846304ba 0xa5c016401384a2 0x28412f80630a82))) (q (q (w 0x1dc009825104ae 0x4e12880e700c6 0xfac12882570029 0xa8200ac25d0156) (w 0x95c29580490576 0x94412e80ab07d6 0x150c03a8620804f 0x54013867f0b1a)) (q (w 0x95c295804907d6 0x56128825d0156 0x182013c3450731 0xbfc1e78545087a) (w 0x183c2a0867f05d2 0x39c00980150a92 0xc64163401384a2 0x4c15782bb0a86)))) (q (q (q (w 0x14ac2a083ab0a96 0xf2412f84c904ae 0x542a4829302fe 0x322009c25101ce) (w 0xd1419c4015865e 0x186128843c805b 0x19fa00ac3330029 0xc1a031c2bb0442)) (q (w 0x1d6002825704ba 0xc0c03086250f15 0x42c02483df05fe 0x97405582510f4e) (w 0x1472030c06304ae 0x175403082fb0446 0xbc0028251034a 0x186031825704ba))) (q (q (w 0x1d415a86f1005d 0x18603086e300c6 0x582031c14d0a69 0x18401782bb0cb2) (w 0xad435d828680eb 0x6ac20784b50d7a 0x95c01f825d034a 0x59405d407580ea)) (q (w 0x1d433d807789ca 0xe6a050c06104ae 0x6403182f90c76 0xeac2498061081e) (w 0x1dea053c0a104ae 0x44c18b8661043e 0xa1c17c84530736 0xad400c8063081e)))))))))) (w 0x124c03083ab014e 0x95c05082510f4e 0xcc07507c6 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1094495118860345408),(4,11544100999),(6,11544101031),(7,11544101011),(8,657604719695413264),(9,932345737978658880),(10,7859263322892843270280),(12,1094488521186558075),(14,128102769434758),(15,7084369466307731963937),(16,116009685147786),(18,8560329705972183711912),(19,544988887064903712),(21,133053390495867),(22,544988887064920134),(23,16242131067),(25,8486398574354611904646),(26,1008911880251703329),(27,8301899610619080089631),(28,133606166700236),(31,16711630971),(32,6862891440529069260833),(36,1572993),(37,61661120465599488792330378),(39,4058499894839288782865),(41,16711876686),(42,1491030),(43,1523798),(46,13892722827),(48,113811735502971),(49,1008926175781675104),(53,16644776088),(54,941318849084186656),(56,5903674260600472608903),(57,6420237140058287759494),(58,932345739656380539),(59,62568774119544690008178811),(60,927837191354318991),(61,133055537741934),(62,16241279009),(64,114910240563337),(68,7674624745370176069774),(70,102158438020457321854566470),(71,123709018054809),(74,133606166192275),(75,119860794843279),(76,136904298438801),(77,12885901422),(82,100066162573335),(85,1425454),(86,1022377595532795942),(89,1008911880117420065),(93,124259512475818),(98,396188268592027870631216398476),(103,1049399193229869094),(104,14698586266),(106,8043645170493644341270),(113,8486367051905931984943),(114,63777921354098959068954655),(115,864771402066083904),(116,8590934126),(120,6899901992032109551670),(121,837756402579759239),(127,15503532081),(132,1013427028307992727),(133,2040015),(148,542254915476370846039088029710),(149,8264843959344669401113),(152,986400482003247251),(155,1008911879848984609),(159,123709554942109),(162,1116998272919207993),(163,711654512695713825),(167,123709555220637),(168,123708950913169),(172,1342104577746755594),(173,11289920815357093109778),(174,16241868914),(175,981897980947685454),(176,94018043199622),(177,12013895848),(178,124804368777350),(179,14794739135668052885538),(180,92918531571846),(181,95117554827398),(183,23757373539),(184,15100780689),(186,105564860842038),(187,936862535235526801),(188,1040432130579177617),(192,819750800968704134),(196,8523368653936024666294),(203,70376932106287),(205,1008893188151312417),(206,297137347420983308888509530152),(207,15168037037),(208,55011954359957520329916441),(209,4722659247085215539225),(210,837765199746654346),(216,136354878316717),(219,4095469950778046939162),(220,8265069192108837552161),(221,1044962122311278798),(225,119309226336310),(227,936862535503978671),(228,14698143883),(229,1982657),(231,16241279006),(234,15100747921),(237,7600923336368410181665),(239,123708950970513),(247,13960298669),(248,15101231313),(250,1094498968963309715),(251,8265123235304366096417),(252,1094477525801844870),(253,8966135548799832473746),(254,136354475475033),(257,136355684032672),(258,14228791441),(262,1704105),(263,9150449851754152124448),(265,391858252256043039),(268,16711950496),(272,14698553551),(275,4538444025521720516633),(280,127558450012336),(281,3837386685927263756335),(282,4501415413990170116127),(285,1117015863091470423),(307,123709756268701),(308,67624327577632),(310,4362469408),(312,864778000343892001),(314,716158662347989131),(319,63225878470682),(327,355825057190502431),(328,113263121064075),(330,66524816007200),(331,1089991520239599751),(333,9150512907648506642489),(338,463918595744325646),(340,455612715245090992391564951686),(341,1035941172583809071),(342,8265069192107898028065),(344,136904298463385),(345,116011832107030),(348,1777865),(355,409872651033993247),(356,124259445383374),(358,302090920856209824533436432410),(360,302090920634826372702982586390),(361,495439944778072078),(363,495439394686681102),(365,1008889889078911009),(374,544988886527975456),(377,6715331001493094449206),(379,15101272224),(380,123709286916303),(382,4501415426636164587551),(386,7600761162795520892959),(387,111063158079626),(388,16711778382),(389,16711819471),(390,1008923428546789520),(391,16711819409),(393,15101239504),(395,123709622419609),(397,136904298930380),(398,1269899),(400,15101190348),(401,15504007361),(404,38689684948263547164680217),(412,48384350765126),(413,48384350765078),(414,48384350666774),(415,47834259308566),(420,133055605539018),(422,14228521105),(423,436899197137412125),(424,133605763940521),(426,86869069840414),(427,133606166577322),(428,67078330368065),(430,124259915219153),(431,16644833497),(432,16711999713),(436,15168397517),(437,549489738181656602),(438,70376932302927),(439,9150449835259329962015),(440,436899197540114461),(446,13892976785),(447,896279553872953431),(448,3800470679781707800623),(450,463919145969926223),(451,8043645186437167136801),(452,11878801440),(453,864778000343957537),(455,576527827814703135),(457,113808983597127),(458,4722911471757045719072),(459,576514084523606048),(460,544988887132012576),(465,8080619720685040295950),(467,927847087025807424),(468,4464575989931483717654),(470,16242229475),(471,396364600662482975),(475,1049463515129897030),(476,123709018071193),(477,124258707103887),(478,4058747620858488348719),(482,127008761258153),(486,127007485927569),(490,67077592064065),(491,62870636662092568835793031),(492,704545),(493,548886),(495,136354878587080),(499,1017924576259162246),(503,1783486482179801134),(504,67707889543628764386123809),(510,15168389326),(512,8080633231483922407438),(515,869287097663725598),(518,136905506824399),(522,100067102228534),(529,63172277740117775260721295),(530,9150449853955188408377),(533,1801507478564454458),(534,981890284366184512),(536,120410080534685),(538,8265069173412978876431),(539,67707446533486738303205408),(540,4058720588815631900689),(541,1117019165250486383),(542,1008911881929359393),(543,5903665253401217884300),(544,119858646884442),(546,986402681496395921),(547,14315123789751604543522),(548,3186987),(549,100065759912075),(550,3252579),(551,3186995),(552,8043645194137707954209),(554,133605360902291),(555,3187027),(556,80273610948675),(557,1035941176878686272),(558,69520835506141545387188306),(559,1089973376619864118),(560,1035908187906162790),(562,47153494035810483368894497),(563,136350985945208),(564,16242139341),(566,136903694672041),(568,711654512695975969),(569,927841586246377526),(574,65287861012938631364616327),(580,8265006121922442043416),(582,684627416971264024),(585,119859250684024),(593,9150296712868308394014),(595,8265069192108703334433),(596,932356186829086859),(597,67706561224883587581935666),(602,136354878324909),(603,8043645193034236903457),(604,463924642386993199),(606,67624327643168),(609,127004197142558),(615,102262702350425),(616,15100780697),(619,102814941642785),(621,1008902534402867233),(624,819735405792378934),(628,123156846411872),(629,396364601467789343),(630,927821796849270862),(631,4243142982560129671199),(632,14315123807345938333762),(633,55616380669045303061651592),(635,7084252339176946802713),(636,133605831123122),(637,15503581353),(639,1044962122311000233),(642,304560755936689072120994717718),(643,9150593946049359388705),(644,1008911880251736097),(646,15168127135),(647,13892968593),(649,8265082710607321956496),(654,936854287287681168),(664,1117015865373171770),(688,927836090970005551),(693,15168127150),(694,133056343523502),(706,119311240405195),(707,4722659247634904252433),(708,133606233923782),(709,4722803380417380745247),(710,70376126898235),(711,14698561743),(715,114363102224523),(716,8264961087019841667105),(719,15503794321),(720,1008911880251637793),(721,8080619762471717273746),(722,1013423728900579470),(723,123705595469969),(725,12952387614),(729,463918595878543382),(733,1646791),(734,8486511180284925698087),(735,123708951314630),(736,1581102),(738,1302574),(739,927828394320977935),(740,819742004003135622),(741,1094487969752801310),(742,1117015865104736310),(743,9150593972441799458873),(745,7084265876919165763648),(746,16309346474),(748,16711999661),(751,127006881996969),(752,1117015865105063990),(753,124257297612972),(755,16711876777),(756,1035941174596984862),(757,927847083804196911),(758,927847088032440384),(759,15503728809),(761,1117019166458519654),(762,13960028327),(763,136354878324904),(765,123708816728209),(766,517963990832963606),(767,1654957),(769,136904701657254),(771,126457662529583),(772,1116998273120780461),(773,7084382987553988771984),(774,8486484158686758821927),(776,1531950),(777,65893541556477994853998625),(778,936862532081139847),(779,1040450824424702118),(782,16644980941),(784,14228791503),(786,576496489585704977),(787,15167873163),(788,120410416398478),(789,1008919579920302224),(792,716156463526002742),(794,133052451061874),(795,11544125608),(796,4501523521823851372599),(797,1035947225267167434),(799,1089973375949144187),(800,15503851721),(801,15101264079),(804,1499182),(805,15101263905),(806,16711999696),(807,7637843847213575487627),(809,94569275572254),(810,105565599965340),(811,16711885008),(812,14698496147),(813,120410483581126),(817,15570837673),(819,936862535235395729),(820,936815247309078560),(821,100610615795727),(825,105564660367424),(826,5903674262249538740366),(827,116562125742280),(828,124259042713800),(829,14698537107),(830,113813010128967),(833,123709756661895),(834,1044962120431968425),(837,1704109),(839,8523413684433464967302),(840,932356186828923019),(842,5903674262249538699403),(843,14698561741),(845,16644980953),(847,576496489652789265),(848,391843957598208031),(849,124259445358796),(850,98417969029258),(851,15101190304),(853,94568604172318),(854,124802757976146),(855,1417291),(856,549502383035211863),(857,544983389170819097),(859,102266259726474),(860,127008761258182),(861,1646768),(862,16309346506),(864,15168397451),(865,127008761258150),(867,14698537114),(868,133606166544550),(869,932356186828841099),(871,120410483581070),(872,864793391157485657),(873,1040445877024710791),(874,1777868),(875,120410483581063),(878,97317383446558),(880,16711999664),(882,15101264084),(883,4243161012903638130719),(884,74960116079538558556561440),(885,4243192539750297198647),(887,14027432106),(889,8043735295270669844679),(891,4501523517975896342554),(892,15503532177),(893,396364601467985990),(895,4722803382617142657056),(897,126457729892491),(898,15235121320),(899,136903225057464),(901,1035948324778795208),(903,113261241761870),(905,981871590654828571),(906,9799024774),(908,2040001),(909,3800466176182080233497),(910,136904701575352),(911,14698561675),(913,94569275457552),(914,9150620988537844391975),(915,981884780364947479),(916,127007553093801),(918,3800421135787424604191),(919,15168135341),(922,355810761995763743),(924,936859785651142794),(926,136354543018153),(928,13893214378),(932,133605293916328),(933,15168397519),(934,15503589545),(935,15100805265),(937,9150404810261393842233),(938,94569275555868),(939,15100797073),(940,123708950945945),(942,127557241938065),(946,864793391291850816),(947,11879669928),(949,15235293352),(950,7600896314764337471503),(951,1089973375009251358),(952,981886983952359454),(956,711652310518341665),(957,981886983549706264),(958,981886985562972214),(959,119858311528538),(962,4722659247634904244241),(965,981886983012835344),(966,15100805273),(968,8486484144393913065499),(969,1035951073422860384),(970,4501415426636164358173),(971,1035947773545898086),(973,1116994970424639603),(975,9150566911255912357917),(978,14698496083),(979,981890284366291008),(980,927843786075037774),(982,8486367051903113371681),(985,1851565),(987,1035941176476033082),(988,1035941176878358592),(990,15168127159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc00c867b005d 0x6612b806100ea 0x18615e831d06ed 0xafc1f040758032) (w 0xf92050c01900ef 0x6415f87030076 0x1d401780a10756 0xafc2cb83e48033)) (q (w 0x14240a882708077 0x142203ac2510716 0x286138838b03aa 0x442053c3ed0135) (w 0x180a054c0df00b6 0x692064c00d0e0a 0xad40f783f7038e 0x2a2075c2f50e82))) (q (q (w 0x9640ae40a9827a 0x3be157843881db 0x18a207ac1cb0135 0x78c31a40238046) (w 0xc0c07cc3f7041a 0x3ee28883ed0ac6 0x8142b180590801 0x144407c82e90606)) (q (w 0x3d607d80f5005e 0x3e61fb81af0a39 0x144407a86250909 0x72c2a5807d0092) (w 0xa6420b819c80fb 0x1f40e740f5830a 0xf3c0dd407d81da 0xb3c1d740ed8c9a)))) (q (q (q (w 0xcf41c9839681f7 0x5260c88684820b 0x536128825d0a01 0x1f206cc0d90961) (w 0x51425e41518816 0xfcc1df83e282af 0x194044825b034a 0x226181866700ba)) (q (w 0xfac1f684a10932 0x1f20aec261091e 0x112c05441838d92 0x1de412d83f0830b) (w 0xf520c3c265093e 0x12241b1818702ba 0xb6c24f877904ca 0x38436341878226))) (q (q (w 0x9942448187093a 0x127a0c8c49f0ef2 0x84364419587aa 0xa2414581110942) (w 0xc5424686fb00be 0xfc1ba823b08aa 0x57412d81950056 0x6140c3849d01c2)) (q (w 0x994244825f0936 0x44c16d849f0ef2 0x146a010c1910932 0x15920aec47500a2) (w 0x15e2028c48700a2 0xbdc1cf41858bfa 0x6460a9878c830f 0xfda0cac40900f9))))) (q (q (q (q (w 0x954262419d83e2 0x6ce38c80488357 0x1c140e2c24f0bc5 0x12412381b50092) (w 0x73e02485ef0397 0x1cf41a8823f0ad9 0x1240d981cb039e 0x8fc2b541cb836a)) (q (w 0x198a0f6c1b50092 0x5cc217876b019e 0x72c0d985e10be6 0x7b41d2804904a2) (w 0x12602485c1039e 0xc1429f40cf81d2 0x65e024819681d3 0x11aa0d9c0210929))) (q (q (w 0x122a0e5c46f023e 0x72e0e581350246 0x19220e7c049071d 0x175403e41ed87da) (w 0x88e02482aa83ff 0x1f211dc3ab00f9 0x101403e41f983f2 0x996024826e847f)) (q (w 0x1f2137c049072d 0x12420e4299881e 0xa9e024841e8543 0x106a155c0490831) (w 0xc7c03e42b78092 0xb561fd832a859f 0xeb2135c04904d5 0x1242c542d987f6)))) (q (q (q (w 0xbbe1fd841285b7 0x1f217bc58900f9 0x1af403e42fb89f2 0xc161fd83488603) (w 0x1a6a18ec3fb08d1 0xfec30e431f87f6 0xcae22a807c864b 0x1a7a197c0490dfd)) (q (w 0x1242c643338092 0x7ee0fd807c866b 0x1f2101c3fb0405 0x172c03e434986ae) (w 0xde6024858686af 0xca21c1c0490f09 0x7d403e43298092 0xe361fd863e83eb))) (q (q (w 0xa5a1c7c3fb0edd 0x1d2403e429787f6 0x68e02481a28727 0xdb21cbc0490dd1) (w 0x1241ca436d8092 0xbe1fd802e872b 0x117a1a8c35100f9 0xfec015439d87f6)) (q (w 0x1241fd807a8057 0xeae206807c80f7 0x1f204ac09500f9 0xc03e40398072) (w 0x1f602481048007 0x15fa024c049086d 0xd142bc41058f3e 0x9bc2a243ad8ae6)))))) (q (q (q (q (q (w 0xf760e180ce87ab 0xba432b839106bd 0x145a1afc34104de 0x4cc1f8c4c504aa) (w 0xd7e256835f0236 0x1ea1fdc1d508e9 0xc7418d44018386 0xd7c2908401063e)) (q (w 0xf74121802a863b 0x17341cc431d863a 0xf761fd852086bf 0xf721fdc133025e) (w 0x145c0d5811b022e 0x11431843dd87f6 0x145a1fdc111010e 0x7542cc84018492))) (q (q (w 0xbcc21f84e0880b 0x1fe03f805b00be 0x31a179c09f0409 0x92c3188415031a) (w 0x1fc04282f304ea 0x18c407e811084eb 0x1fe03f8275008a 0x1fc04380fd07f5)) (q (w 0x6340c983f8810f 0x138412584f3082a 0x21c02d805f0c62 0x92c20a407f80fe) (w 0x44c202807f0062 0xc41ee84ac8063 0x1fe3ab85208063 0x12b408a812d098a)))) (q (q (q (w 0x1fa043c0310922 0x124412a85170272 0x47c200407f8062 0x1244043807f098a) (w 0x92400f40318062 0x1fe12a801f8062 0x10c4043c77d019d 0xd4c12d85850386)) (q (w 0x148424883a1027e 0x1fc28b813b026a 0xc423a8113003e 0x45c09783f0803f) (w 0xc423a801f095a 0xc60a2826a803f 0x169c00f82490a2e 0x55c28b407f8132))) (q (q (w 0xcd428a80cf049e 0x89c2624099803e 0xaec2c78431062a 0x14a4124851706b2) (w 0x26428f80550922 0x4561bc84fc8133 0x26604c81c30c85 0x45e19a82590a29)) (q (w 0x4b612783350a29 0x452097c1a100a9 0x4b408b8517028a 0x11d40e1801f0a3e) (w 0x1a5c01c411580fe 0x1acc14583150a4a 0xc741a08055025e 0x146c2948491098a))))) (q (q (q (q (w 0x45604c811504ce 0x99c0e1825b010d 0xdb428d4117827e 0x7c2088030825b) (w 0x53c018c6e50a2e 0x33a097c4d1063a 0x4bc0a84135807e 0x53c3ac8098829f)) (q (w 0xe8c11f83688133 0xc5c17483350a3e 0xe7c1d081c3022a 0x574097851b0a2a) (w 0x45c262809900fe 0x454018407f829e 0x53c124807f0296 0x12d203fc2430063))) (q (q (w 0x6b40ff8099835e 0x34c13f411582a2 0x6b416c83e2822f 0x264097c1150bb2) (w 0x61c13085088133 0x45c1ba414b8226 0x154066820e822f 0xdd404080f30b92)) (q (w 0x8a40a5826103a2 0x904123816d0402 0xf0418f868b0496 0xcdc1fa81ad07c6) (w 0x1aec19282870662 0x45409781af0132 0x20412082628103 0xf52040c2470402)))) (q (q (q (w 0x61c06581fd04d6 0x2041ba8107021a 0x91c0b682010452 0xcdc18f868b05d2) (w 0x1aec19282870662 0x20608a812f035e 0x26610081170849 0x9fc23e80410a55)) (q (w 0xdd40b280d3021a 0x61c05985090262 0xcc404c80810226 0xc7c1608287066e) (w 0x6b435d83e507c6 0xc94120824b035e 0x10608a8247025e 0x129a040c3cb054d))) (q (q (w 0x2ac059837d032e 0xf0436a81d1073e 0x12d41f186ef012e 0x6b42ff868b07ea) (w 0x104017824b035e 0x153204bc113048e 0x65c05540998a0e 0x18c09d878a8197)) (q (w 0xa640ce41078f4e 0x45e14c8204821b 0x6bc08680b30d16 0x25e04b824b048e) (w 0x14d2086c3eb019d 0x4be29584af0266 0xdf413080cb094d 0x6bc12587190166))))))) (q (q (q (q (q (q (w 0x32e04b8241007e 0x1422098c1130431 0x1c6412581310196 0x16ec35c40cb812e) (w 0x7600e80cc8263 0x14e2066c04100f5 0x67c055414b8e5e 0x3340a5814f87d6)) (q (w 0x1e4413f414b85b2 0xb64020824b029e 0x52e020807b0296 0x14aa06cc0d90a85) (w 0x15920a7c42504d6 0x9fa0abc29b056e 0xfb405582610e26 0x91c120814f019a))) (q (q (w 0x92c0a585d90196 0x2aa066c2010082 0x1c4c06c8261072e 0x3340ab837d04fe) (w 0x6bc1fa83cb029e 0x8040a585d90482 0x91c12580cb0082 0x33610a82b68197)) (q (w 0x33a065c0cb0229 0xa7430b40d98ee2 0x52e12f801e822b 0x1512095c1390255) (w 0x4ae0d9812b09ee 0x15ec2a481330975 0x13c422b808c82af 0xcb43208286811b)))) (q (q (q (w 0x9bc16282e9011a 0x1464291839505da 0xda402a8363003e 0x4c4143408d8476) (w 0x4c611d83690532 0x3b429485cd0119 0x2361c882cb0476 0x74c0f482690a2d)) (q (w 0xba417883f708ea 0x5442e6836d04de 0x7c1c8808d0a4a 0x3b625a824c811b) (w 0xccc0e9813102a2 0x7540a984750a2e 0x12b408180a50f1a 0x236046852100fe))) (q (q (w 0x58c003819f0d1d 0xa1c16782fb03f6 0xbdc0c5836907a2 0xa2c292823b0306) (w 0x23602a808d0512 0x39a0a9c2e904dd 0x764064415d88ca 0x64067418b83ba)) (q (w 0x64e12981c4831b 0x67600c810d09a9 0x24c05e801b0c51 0x5940b080ba817b) (w 0x2e604980bd0172 0xc9a05dc1fd0675 0x2e404980bd8662 0x38a0b0c2bf0173))))) (q (q (q (q (w 0xb9c0398349021a 0x12a405580050d96 0x6412882d502c2 0xdda002c0930172) (w 0x2e400282bd0d22 0x95c1598056800b 0xe4a002c0050146 0x1ce0b5816905aa)) (q (w 0x24c060801b0045 0xa140254005800a 0x24c00280bc8037 0x8e17c8109000b) (w 0x12e04983b9017d 0x14025806f0c29 0x8e002825f0046 0x1a3a025c25f0009))) (q (q (w 0x2ec02a40b984c2 0x12c01183150146 0x24c15d82d502a2 0xaec15f80728047) (w 0x1401180b50126 0xa2419f80548047 0x12e02583150146 0x8c025810f05cd)) (q (w 0xac0674005800a 0x2ac1f583548047 0x1ce12b85188097 0x1544049c0af07b5) (w 0x24e04984ca8147 0x2ee1fa83cb0199 0x9ec13e84270c71 0x9ec13c82fc817b)))) (q (q (q (w 0x9e413b828e817f 0x132a066c54f0183 0x178a071c0a304b6 0x984071823b0196) (w 0x2f605e80a30996 0x9ec13b83410671 0x96c29640e38aa2 0x28e05184cb017a)) (q (w 0xb613d82770059 0x24a05ec429017d 0x132a049c55104c2 0x140a05ec52d017a) (w 0x9f413b80930972 0x60a049c0a30aae 0x8ec3a540a382f6 0x4260168550817f))) (q (q (w 0x43e049825d0a31 0x5fc3618299050d 0x7d434b871f08b2 0x58604985190476) (w 0x5fc3618369050d 0x146411d81f508b2 0x58416786c10126 0x24c03941618476)) (q (w 0x33417f870a80e7 0x97c265810f0a06 0x3360b080930a32 0xa0c087c2b90dc9) (w 0x97428140cd819a 0x24c12f851882c3 0x334084855482d3 0x7bc2368704819b)))))) (q (q (q (q (q (w 0xaec05f863b0e96 0x132c060854f0756 0x146412e850302d2 0x2fe06685590126) (w 0x154c12b825f0179 0x2f60498519017e 0xb5a05fc25f0995 0x1c72060c27904ee)) (q (w 0xd1c2ac8497044a 0x154419c802d0682 0x24c28c827b04ee 0x155c1f58160805b) (w 0x14b2066c0930a32 0x33c05e842700e6 0xb42aa4073819a 0x16405f402d80e6))) (q (q (w 0x1ce04985190182 0x1464039818d0a9d 0x190a039c5030126 0xfb42a7802d01c6) (w 0x146412e850300e6 0x8f40ff402d8126 0x8ec003819503f6 0xc4a039c18302fe)) (q (w 0x1cc193823b06ba 0x7341f14007800e 0x1c11d868f0306 0x8ec1058194800f) (w 0x82c17d40738306 0xc9c00381830476 0x2e005800700e6 0x1c0be82570d6d)))) (q (q (q (w 0x8ec1f1800b0306 0x2e17c82c8800f 0xa6435182810de5 0x19da039c23b000e) (w 0xa9c1b74093851a 0x23c0a283cb0986 0x97427f82610062 0x9cc3528341049a)) (q (w 0xe840ca8163046e 0x1cc0a8839b0f66 0xc04021800b0126 0x7fc003823b0532) (w 0xb4c357838c800f 0x74c3a683f705d2 0x1d943d4876d04da 0x94421384330206))) (q (q (w 0x2e12e80ab0032 0x125423c811d0991 0x4f433a40318396 0x50403281108087) (w 0xb601680f480e7 0xb2047c22b00ad 0x40c03a402d8762 0x24e12886d080eb)) (q (w 0xde2d0803704e1 0x594030867b07cd 0x44205ec65900c2 0xec07540bf8c4e) (w 0x854150403b85ea 0x3360a1878c8183 0x15a071c765019d 0x2f2075c1f30d42))))) (q (q (q (q (w 0x136a07ac6d70576 0x426061839104c2 0x47618181e907ed 0x30c01a819b099a) (w 0x95409ec0ab07da 0x5061c881210212 0x17b409580890a91 0x4e406181130282)) (q (w 0x42409e80ab07d6 0x4da044c3910242 0x42409e808904aa 0x2261c880c30242) (w 0x13542f78255080d 0x94c05583eb04aa 0xfac2f784828187 0x1c8a084c2530156))) (q (q (w 0x30c0928109048a 0x30c12a84708187 0x42613085a08187 0x48612f83bb0171) (w 0xefc0f7860b07f1 0x8a2095c2dd05be 0xaa409583c7079e 0xa340c441378302)) (q (w 0x188414385f5022a 0x5b40d287410036 0x2740888121026e 0x97c00880b101ba) (w 0x1bac11d401184b6 0x4f61f08115874a 0x18415f838707b2 0x97c00f83eb0906)))) (q (q (q (w 0xfb423d825b08ee 0x30c2d081090156 0x18242f141418722 0xf0c00b83cf018e) (w 0xf6408a80178792 0x1884314809f070e 0x1bc3698293016a 0x7c23b81410022)) (q (w 0x11ec241825f04b6 0x42405583ed07d6 0x168404481b30226 0x461c880c30166) (w 0xf64084c6eb0a85 0x1be295806f052e 0x524394801b0c41 0x37404e8111026e))) (q (q (w 0x8ec1d2806f02ca 0x44c3278261003e 0x10f412d80b30b42 0x1ca200dc5a1074e) (w 0x4ac16e80c7031e 0x37404e8111026e 0x44c2d080b304c2 0x174c34a406f8526)) (q (w 0x6c149806f01ce 0x44c1d382cb087a 0x2fa00dc0b30b42 0x484088406980d2) (w 0xa4c03480e701ba 0xe9c2d040698226 0x188404f801680df 0x2e413086d304b6)))))))) (q (q (q (q (q (q (q (w 0x6c037843d00d2 0x5e05985a10226 0x152413083eb0155 0x96c09e852a8037) (w 0xe9c03082bf0a86 0x2c400f80e707b2 0x6c00b80b5016e 0x6cc2d080110276)) (q (w 0x4604483910186 0x2740808047001d 0x79c2118728801f 0x37404e8043001e) (w 0x98405583ed0966 0xfb42e2400f8162 0x2a200dc4ed002f 0x12cc06f8045018a))) (q (q (w 0x44c13080ab07da 0x44c007801b00b6 0x78c004400f8366 0x3f4042400983ce) (w 0x2ac1f684b30012 0x17c014826100e2 0x6cc1d38133001e 0x44c00883910112)) (q (w 0x25421986f68013 0x574058807301a6 0x2240d9805d096e 0xabc36786d30722) (w 0xc0c1ec806505c6 0x10a007c0090022 0x1b4c00787150162 0x24032805d0606)))) (q (q (q (w 0xe4404481b30022 0x14ac09384c68013 0x4610f8264801f 0x81a00dc427019d) (w 0x8ec01240438b7a 0x194c08d84e8804b 0x94c02540458eaa 0x178c2f782d8808f)) (q (w 0x16e083809a8097 0x1524241813b0af5 0x17e3d6857a80bb 0x18a007c00f0a69) (w 0x43405540698c26 0x12bc08c84c680df 0x21628780aa80e7 0xac21380730ec9))) (q (q (w 0x1be129806e8057 0xff2039c493019d 0x3040c240898476 0x23e04780af01aa) (w 0xcf204ac4730a49 0xfa4292409d875a 0x2a60f0834c813f 0x236057808d0a35)) (q (w 0x2c603d82cb0111 0x2ce13680ff08cd 0x92c38240b58496 0x47c268849c816f) (w 0x2e62a1810308a2 0x14f405fc2950a29 0x1d5406584ac8183 0x10cc166837b016e))))) (q (q (q (q (w 0x148408a8056818b 0xb2c1fe84fb018a 0x53c06d83ed0156 0xb42062c0b103da) (w 0x36c12e801f015e 0x3141ec800f0632 0xfb405584330206 0x7b405840c58162)) (q (w 0x13ec0658704818f 0xf040e840d587fa 0x17fc1fa82c3007a 0x1fc20a8655035a) (w 0xff427d832501aa 0x2c41f680ab0596 0xda01ec0c5018e 0xf404440c58e9e))) (q (q (w 0x2bc02b403d8596 0x97414a851e818f 0x2e40fb40d58af2 0xf42a180d50206) (w 0xf605883ed0156 0x146a058c3250641 0x2e629f8565052a 0xc641d2802f07fd)) (q (w 0x36c0db40d580ae 0x15aa06ec0ab01b7 0xb8206fc25d01aa 0x9bc15782e906fe) (w 0x169207ec319058e 0xfdc07c83bf0106 0xbfc12e856b07e6 0xa6c07540838d4e)))) (q (q (q (w 0x3ae01e852f0a36 0xd3c20a824b0959 0x5bc20181f30a42 0x6d427d83ef089a) (w 0x3fe18c802f0766 0x15142a68345011d 0x2c407f80dd0a2e 0x3ac01e8057029e)) (q (w 0x12aa03dc07b01be 0x17341a281f3042a 0x1b9c07e8520811f 0x15aa047c103011e) (w 0x2c603d825d0476 0x8ec27d819f0725 0x1ec08180b104c6 0xfdc22080f880f7))) (q (q (w 0x2c62bc857300da 0x157402b825d0106 0x27206ec03d00f6 0x177c0ee82310512) (w 0x15c393877f07a6 0x157408180cb04c6 0x1ec06e851f007a 0x6e426880e880f7)) (q (w 0x15aa04ec10303b6 0x1d41e680dd816e 0xdc01e809d04ba 0x19ca03ac07b0206) (w 0x3a61e680df8496 0x25c35383cd09d1 0x27408180370226 0x49c03a801f007a)))))) (q (q (q (q (q (w 0x27405080e900f6 0x40c01e807b006e 0x1d60cb8648807b 0x13ba03dc02700ad) (w 0xa1a04bc01f0b9e 0x34619286bb01a2 0x97407c830d05dd 0xba4049839881d3)) (q (w 0xfb42b285610d16 0x97405583ed0abe 0x24e00580cf01d2 0xe2431540c18182) (w 0x65c2b240e9864a 0x2ac27d846681d7 0x159429481970082 0xba41af85208083))) (q (q (w 0x65c05581e107ee 0x34c020827f0a36 0x167c143833106ea 0x3a40608427064a) (w 0xf2020c03d0126 0x10602080938262 0xaec12e82210e71 0x54c07a40c180c2)) (q (w 0x3a611080f481a7 0xf2069c34501a5 0x14fa020c04101d2 0xb6a07ec765032e) (w 0x15c1a280cf01f6 0x153407e814d0a2e 0x1043b2853f0a8a 0x4a07dc03d0262)))) (q (q (q (w 0xf407d80610cf6 0x19f41d740fd8082 0x145c02b834505b6 0x1042a2854d01fa) (w 0x10601e80fb0576 0x65a075c79b01d5 0x974055852f0016 0x134400884988017)) (q (w 0x11ec0eb83330966 0xc7c1cd40118622 0x2c21381970022 0x10412e80ab01d6) (w 0x1824048801c8017 0x9342d180f307ea 0xdd407b865502aa 0xe6c19883370622))) (q (q (w 0x460c3831f05de 0x2c081803d0082 0x6ea005c03d0262 0xe4143839b0546) (w 0x3d200ec23b06d2 0xf4020800b05fe 0x1d940e7853e8017 0x40c00840398016)) (q (w 0x10401e8039029a 0x39a008c0930016 0xaec03086590d06 0xf4020800b0022) (w 0x6e401580748017 0xf6404b800b0206 0x2c0818127001e 0x1401480148023))))) (q (q (q (q (w 0xaec2c780bd060a 0xd4089803d0022 0x24c081800b0b42 0x44c08180c4800b) (w 0x1600580050023 0x168412586f90ce5 0x2c00281030142 0x14d2002c00b0022)) (q (w 0xc2005c53d072a 0x56089875903be 0x1ef2014c25d0a29 0xf6002803985b2) (w 0x109c01e812d0a49 0x1416c856b0052 0xf614a853c8053 0x2ec21d40418052))) (q (q (w 0x109c31b80cf03ba 0xb642b583e30082 0xa601480cb000a 0x1060028039029d) (w 0x14a428f808f00ad 0xe416c83e10576 0xf8c0cc82348073 0xb641f082bb005e)) (q (w 0xa542bc407583e6 0xaec020803900ea 0xa400282d907c2 0xe630386488053) (w 0x10625d84d10941 0xcc416480f706e9 0xbbc1cd8643049a 0xc940cf86d5073e)))) (q (q (q (w 0xa400282d90ad6 0x23e32a80ec8053 0x5d2048c02901c5 0x15ac15d854300ea) (w 0xb64048845b07c2 0xa6014852b000a 0x15aa03ac73d06a1 0x16cc2b24091847e)) (q (w 0x43c1ef4093815e 0xf7a04bc29903e2 0xfca05dc3f3053e 0xa9417483fd076e) (w 0x1e5c00c815f0516 0x640af80570cd6 0x1df414a8492817b 0x2f60678005017a))) (q (q (w 0x7c4289809106e5 0xa6435d83f7069a 0x6413681d30123 0x2f4067802904ba) (w 0x133c3d28384818b 0x2f4094805681cf 0x14a406780050b02 0x2a405540eb818a)) (q (w 0xa64075805900a2 0x23a028c2cb0052 0x14941d4852100fe 0x15c1658295011a) (w 0x2f402880050052 0x2ec32d4051818a 0x1fe00280b90442 0x15c04682210d9d))))))) (q (q (q (q (q (q (w 0x2f4028807e8153 0xabc0734051818a 0x97405f407f85ae 0x14e41f580ab0a7a) (w 0x15a05ec051000a 0xa6431040bf81a6 0x39e23380c5841a 0x39a075c2990dc9)) (q (w 0x10ec1f580ab0362 0x36c2ba40e78b02 0x36e12e80ab07d6 0x27e10a809f0535) (w 0x27c036c06d0cd1 0x1d4a076c79300ae 0xa5429040c5818a 0x36c07680c500da))) (q (q (w 0x6c40148051017a 0x40c1318057000a 0x1402880bd01b6 0x39c0148005012e) (w 0x2f6002802900a2 0x39c01c809f04d5 0x3a4014800500a2 0x1462168039817a)) (q (w 0xd141d783b50555 0x2ac12e851700ae 0x15242a6805107d6 0x1512028c039000a) (w 0x140148051012e 0x1ee403f40518072 0x974055805900ae 0x14fc00285490a9a)))) (q (q (q (w 0x15a03fc03900a2 0x153403f80a90752 0xa400180050a92 0xe429f854500a2) (w 0x15c00980e480ff 0x18a4144867b0b1e 0x1fa001c00300c2 0xe4014800308b6)) (q (w 0x23a001c051000a 0xe4002807501be 0x5da001c0030052 0x19c04583d70066) (w 0x1e4c05581e10606 0xfa4020401387d6 0xa608f8119013a 0xc0818069019d))) (q (q (w 0x17c01a85a10026 0x49c08980050206 0x169c3bd40138006 0x5401440338f16) (w 0x2840098033019e 0x47c09180050206 0x45c10640138006 0x28412584e9002b)) (q (w 0x40c067802b0b42 0xc0088003024e 0xc0c22280aa8053 0x17c2d0879307d6) (w 0x49c00980290022 0x4e00180050206 0xa612580150ce5 0xa2019c3a90a91))))) (q (q (q (q (w 0x168405080cf0056 0xa600180130206 0x4601480110005 0x116c1f58085006d) (w 0xc00985490022 0x4d4001c103000a 0x4e18783f28023 0x62c3704029879e)) (q (w 0x7041168208806f 0x360bd800c8073 0x961e883c50049 0x10612983230ad5) (w 0x61a028c04d00f9 0x8ec012405f8226 0x34c38c8580804b 0xdec12484ba80c3))) (q (q (w 0x15d438c8581072a 0x181c1f5805700c2 0x94c0558041019e 0x19e086852480c3) (w 0x184034c06f0af5 0x47430340618082 0x94c05580cf0186 0x10403480610082)) (q (w 0x15c046872680c3 0x1f6074872680d3 0x10a4213825100d1 0x1a6214825100fa) (w 0x57c30680590071 0x1f621484330efa 0x15ac04881e50ed5 0x104128807d00ff)))) (q (q (q (w 0x94c0558069084e 0x14401c407d80c2 0x3a43be860d075a 0x2ac034807d00ae) (w 0x10cc020825104a6 0x1460308429007e 0x7a401c80790151 0x2ac04885bd086a)) (q (w 0x148403180e904a6 0x10cc020810304a2 0x1e2a01cc061084e 0x49403e80e9023a) (w 0xe6030803900a2 0xe4020806f0a71 0x944063851480a3 0x2b43a540618072))) (q (q (w 0xcec1b2800a80c7 0x18c29980570a62 0x2ac0b9803f0866 0xea4297400b8a72) (w 0x81c20b839880c7 0x13c0e983f905d2 0x2c1e5875d08ee 0x94c055817300c2)) (q (w 0x94428a80410a72 0xfc29e84330a6a 0x15aa005c03900a2 0x56a034c2d904a6) (w 0x113c10481590002 0x84410b84470892 0x1cd410381c10352 0x94c05581730eda)))))) (q (q (q (q (q (w 0x2c297806100d2 0x14e427185370206 0x10cc12885150082 0xe4028803f0a7a) (w 0x11dc08e80628003 0x41ec8125015e 0x94428a80410a72 0x14401f853d0a6a)) (q (w 0x181c2e040018072 0xc82005c041019e 0x2e00580010076 0x3aa01cc04100d1) (w 0x40c8804180d6 0x601c800b007e 0xfc00080bf09b1 0x2e000825509a6))) (q (q (w 0x400582550ee1 0x64c19182d88017 0x33c00080cb008e 0x9440d582550016) (w 0x65c2d5400b8002 0x9541c7800b099a 0x94c03f40398002 0x412a835701b2)) (q (w 0x61a005c00b0072 0x6d40f5403984e6 0x1460da8262808f 0x1a3a030c1b50c15) (w 0x71c0554063836a 0x1be0da856a80d3 0x12a03cc1b501f1 0x6d4183404b836a)))) (q (q (q (w 0x1fe27d80aa80fb 0x2c2045c1b50121 0x6d406e408d836a 0x960da80248123) (w 0x5201bc0370155 0x11c402285c10096 0x134c00580cb0492 0x2a000c2550002)) (q (w 0xe40008251003e 0x2142d082948003 0x17a4067400b8992 0xe3c16c806f0016) (w 0x2e000800309b2 0xa642d086dd0699 0x132426c800b052a 0x38a005c0010006))) (q (q (w 0xb64286401f8002 0x171400540398016 0x12e000809a808b 0x724195807108c1) (w 0x1740ab879701c2 0x10b2038c1130002 0x42a483eb01d2 0xfac3dc83bc810b)) (q (w 0xe0402a40978a92 0x404280968137 0x216022806f074a 0x25e2bd83810abd) (w 0x1ca04ec2950109 0x26c2b2407381d2 0x2742c083eb00e6 0x11403783a50402))))) (q (q (q (q (w 0x26e05d82e480e7 0x16a032c30300ca 0x3a4032805d07d6 0x1cc022800b0002) (w 0xab40f3870e80b7 0x1761ec80cb0702 0x1c402e808107e9 0x409c83450042)) (q (w 0xe941ec82150446 0x2c02d809700de 0x11403783a50072 0x86042807307b2) (w 0x26403283810ac9 0x1cc1ec80210b02 0x4022806f074a 0xa54264400b8016))) (q (q (w 0x2c02f80010006 0x4fc268806a8043 0x2c0008039811e 0xe426c40218042) (w 0x4001800b0042 0xc42fd838a8017 0x86325835b0636 0xbd415a806907ed)) (q (w 0x2c01d83088073 0xe4184403b8596 0x1edc00840398596 0x8ba022c001098e) (w 0x1140f983e30332 0xb6401d800b007e 0x11600581510b8a 0x112016c3430059)))) (q (q (q (w 0x2c01f803b0446 0xee14a84d88017 0x194a01fc0cb0ca5 0x2c00280cb00fe) (w 0x19ca022c5c50002 0x42202dc0cb041a 0x14ac03783a501d2 0x7c2f580550002)) (q (w 0x7e00080450402 0xf600f801b0079 0x1bc07480d50a65 0x1bac2bc405d8a5e) (w 0xa542b280e900aa 0x17400f806f074a 0x804022803d07da 0x4bc0048022803f))) (q (q (w 0x3e000800f0a6a 0x16840dc83cd007d 0x3a408a85728047 0xfb401180090abe) (w 0xf64022806f0036 0x4002801f001e 0x7c08982030016 0x2611d806e800b)) (q (w 0x160058005008a 0x144065807f0191 0x2c00282010002 0x1614148807c801f) (w 0xc2c38e87070292 0x4c03080470822 0xf3c06583f507e6 0x14000800f0b8a))))))))) (q (q (q (q (q (q (w 0x192426240058016 0x2e0008003000a 0x426280390005 0x3e32485c5000a) (w 0x3c002819d0989 0x19a009c0010006 0x1df200dc00f000a 0x97c00d800501d2)) (q (w 0x1ac404640138026 0x15c03780c1074a 0x3c26280190986 0x40018013000a) (w 0x1404184c48033 0x6e00080030026 0x24428440198032 0xd42d081790002))) (q (q (w 0x6400284c5001e 0x6c00080030026 0x1ab4037401984be 0x15c074851f0632) (w 0x24002800f073a 0x42c00c8013001e 0x400884c48013 0x130a007c649000a)) (q (w 0xac40184011871e 0x4e08980010b42 0x2da00cc08b0ee1 0x33c1c7806f002a) (w 0x1426285e90c92 0x6e00080030012 0x2426681970015 0x4001801b0022)))) (q (q (q (w 0x134c178807a8037 0x2423784cd09b2 0xde200fc0010006 0x2c00f84d10946) (w 0xc00d846f0992 0x29c266401b8002 0x7e00480010006 0x6e000801b011d)) (q (w 0x40018011003d 0x12a008c00b0036 0xac00c401b87da 0x13342d086dd0036) (w 0xc00580110012 0x7540a3400b8002 0xc264800b09a2 0xe2a001c0110002))) (q (q (w 0xc01a803102e2 0x252001c0010022 0x3c3248009000a 0x2430381348017) (w 0x122005c0030016 0xfcc02982e90682 0xdc1e7813507da 0x3e001800b0012)) (q (w 0x3c00583610005 0x2c0148002801f 0xe001800f0026 0xe74053400b8b8a) (w 0x2400280010a36 0x6001825f0016 0x1c12007c005010d 0x22c037801503c6))))) (q (q (q (q (w 0x173413782f108ea 0x148400580090a36 0x2e0078001000a 0x2428d80170005) (w 0xc12f800b000a 0xc06680408013 0x140a580090002 0x600081510006)) (q (w 0x93c00040038456 0x260fc8000800b 0x2005c2430001 0x1844000400f84ae) (w 0x4e12d80008023 0x200ac2370001 0xc21540178472 0x6612080008007))) (q (q (w 0x200dc0f10001 0x24c2c0400189ae 0x11742e6834509b2 0x2c284401f80aa) (w 0x42010c0210047 0x541f1402b821a 0xa54355403185b2 0xde00284c90196)) (q (w 0x4400281cf0171 0x32c14a80b28073 0x143a68672807b 0xb4c174805a807f) (w 0x6f40cc83e5055e 0xf429f803f03a6 0x1400880390866 0xe606580370062)))) (q (q (q (w 0x1642e386f90e1d 0xdc01880110072 0x5437740398196 0x1842088707050e) (w 0xe4370864d0052 0xc400280110196 0x1e201cc10b002b 0x151401ec2ff03aa)) (q (w 0x441a58345092a 0x150c18c833b0a9a 0xe400a800501d2 0xfe01b8055015e) (w 0xdac15785bf0209 0x84c06b87950512 0x15e405a8319097e 0xfc074802f052a))) (q (q (w 0xdc00a803900aa 0x3bc1f240158062 0x179c3b384750a42 0xfb4370802906c2) (w 0x131418e80110a36 0xa60858031002a 0xbc0e9801701a1 0x5e00881cf04da)) (q (w 0x9c174820d0829 0x131400b851a804f 0x5401480050a2e 0xcec32185cc802f) (w 0x6c197402f80aa 0x29401e85210b9a 0x3a428f8319005e 0x15401480050022)))))) (q (q (q (q (q (w 0x3c00a831d002e 0x540898202802b 0x5401080150046 0x54400ac013000a) (w 0x125438d8548802f 0x6e26485450a7e 0x8600a81310111 0x154010826b0035)) (q (w 0x6e00b8145006a 0x5400382990039 0x54020801a800f 0x6e009800f002e) (w 0xa34361800d00c5 0x8ec17d87b30cf2 0x3600a800f0022 0x240b182930145))) (q (q (w 0x8ec00680770f66 0xfac1944009802a 0x15142a48543001b 0x14a200ec4c9092a) (w 0xfdc33481d30346 0x8e01d84c48043 0x120c240800d08fd 0x19a2006c0210606)) (q (w 0x34252846b0606 0x15400e80230706 0x42c0358643028a 0x3c008800901d2) (w 0x1400980010036 0xda401282868003 0x5411d82990022 0xcc2a6400d801e)))) (q (q (q (w 0xa542c0401b8a7e 0x81c016833c803b 0x740b9828b0466 0x7c18a83a305d6) (w 0x2bc008860700b2 0xa6c135401d80aa 0x154057801b003a 0x10a00dc00d002e)) (q (w 0x44057801b0b9e 0x6e006801700aa 0x6c00ec0230991 0x69c013401b802e) (w 0x86c067800302ce 0xd8c00a806d043a 0x1484294852309be 0x181c02a801b0a2e))) (q (q (w 0x3a400b800d0022 0xd941ca4003801e 0x24044400d89d6 0x34015401b802a) (w 0x15242a18055068a 0x6c28b85450a9a 0x1412006c0170006 0x1594057810d0516)) (q (w 0x4429485810af2 0x8600d801700aa 0x1543968367003d 0x146c2928521002e) (w 0x147c28d81970022 0x6c0088021052a 0x75c1be8486803f 0xc0c04d402183a6))))) (q (q (w 0x13c0df8487009a 0x160439283eb0042 0xdc400584ac8043 0x5c2e6851f0a42) (w 0x3400f8021052a 0x5c001801b0022 0xe0078017003a 0x17da003c009000d)) (q (w 0x540088075008e 0x64003800103aa 0x282000c0170006 0x1400980010016) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h95 h97 h107 h110 h114 h117 h120 h126 h143
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u118 := (R u126 (R u120 (R u117 Z2781 117) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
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
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u122 := (R (R u126 (R (R (R Z3224 u110 110) u118 118) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3227 u110 110) u118 118) u125 125) 126) u128 128)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u90 := (R u122 (R u94 (R u82 Z1332 82) 94) 122)
  have u30 := (R u94 Z1500 94)
  have u58 := (R u122 Z2965 122)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1341,(R (R (R Z2935 u58 58) u59 59) u185 185),(R u1 Z12 1)⟩,⟨Z386,(R u98 Z1735 98),Z3909,Z386⟩,⟨(R Z719 u110 110),Z2046,Z4019,(R Z719 u110 110)⟩,⟨Z964,(R u63 Z2390 63),Z4156,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1428,(R u122 Z3111 122),(R u65 Z128 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1836 98),Z3934,(R (R Z510 u66 66) u90 90)⟩,⟨Z784,Z2097,Z4041,Z784⟩,⟨(R u117 Z1058 117),(R (R (R Z2485 u110 110) u111 111) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z238 65),(R u126 (R u94 Z1535 94) 126),Z3317,(R u65 Z238 65)⟩,⟨(R Z564 u107 107),(R u117 Z1898 117),Z3962,(R Z564 u107 107)⟩,⟨Z808,Z2223,(R Z4068 u107 107),Z808⟩,⟨(R (R Z1155 u31 31) u151 151),Z2624,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z332,(R u127 (R u95 Z1599 95) 127),Z3821,Z332⟩,⟨Z648,(R (R Z2005 u111 111) u119 119),Z3984,Z648⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2273 u107 107),Z4108,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u120 Z1218 120),(R (R (R (R u117 Z2747 117) u118 118) u119 119) u125 125),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2964 u123 123) u125 125),(R u65 Z26 65)⟩,⟨Z403,Z1746,Z3918,Z403⟩,⟨(R u95 Z756 95),(R u120 Z2053 120),Z4024,(R u95 Z756 95)⟩,⟨(R u82 Z998 82),(R u63 Z2398 63),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨Z172,(R Z1442 u90 90),(R u63 Z3140 63),Z172⟩,⟨Z522,(R u98 Z1840 98),Z3942,Z522⟩,⟨Z788,(R (R Z2114 u97 97) u107 107),Z4048,Z788⟩,⟨(R u18 Z1077 18),(R Z2513 u53 53),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z294 u66 66),(R u126 (R u94 Z1542 94) 126),Z3493,(R Z294 u66 66)⟩,⟨Z613,(R (R Z1955 u110 110) u118 118),Z3966,Z613⟩,⟨Z814,Z2231,Z4073,Z814⟩,⟨(R u95 Z1160 95),(R (R Z2646 u119 119) u123 123),(R u95 Z1160 95),(R u95 Z1160 95)⟩⟩,⟨⟨Z341,(R (R (R Z1628 u30 30) u31 31) u160 160),Z3870,Z341⟩,⟨Z653,Z2011,Z3988,Z653⟩,⟨(R u82 Z901 82),(R Z2297 u173 173),(R Z4115 u107 107),(R u82 Z901 82)⟩,⟨(R u120 Z1228 120),(R u63 Z2823 63),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1398,(R u126 (R u122 Z3003 122) 126),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z443 65),Z1782,Z3923,(R u65 Z443 65)⟩,⟨(R Z772 u111 111),(R u120 Z2057 120),Z4031,(R Z772 u111 111)⟩,⟨(R u82 Z1009 82),Z2435,(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨Z184,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u63 Z3235 63),Z184⟩,⟨Z539,Z1854,Z3946,Z539⟩,⟨Z792,(R u122 (R u98 Z2151 98) 122),(R Z4054 u107 107),Z792⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2557 18) 34),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨Z309,(R u127 (R u95 Z1586 95) 127),Z3559,Z309⟩,⟨Z617,Z1970,Z3971,Z617⟩,⟨Z821,Z2261,(R Z4081 u107 107),Z821⟩,⟨(R Z1178 u119 119),(R u120 Z2679 120),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨Z345,(R u95 (R u94 Z1634 94) 95),Z3899,Z345⟩,⟨Z660,Z2020,(R Z3996 u107 107),Z660⟩,⟨Z917,Z2320,(R Z4122 u107 107),Z917⟩,⟨Z1247,(R u120 Z2904 120),Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1404,(R (R (R Z3092 u58 58) u59 59) u188 188),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),Z3928,(R u65 Z452 65)⟩,⟨Z780,Z2076,Z4036,Z780⟩,⟨Z1023,(R Z2460 u176 176),Z1023,Z1023⟩⟩,⟨⟨(R u65 Z231 65),(R u95 (R u94 Z1476 94) 95),(R (R u63 (R (R Z3247 u31 31) u59 59) 63) u191 191),(R u65 Z231 65)⟩,⟨Z546,(R u117 Z1888 117),Z3952,Z546⟩,⟨Z796,(R (R Z2191 u59 59) u171 171),Z4059,Z796⟩,⟨Z1136,(R (R Z2616 u59 59) u179 179),Z1136,Z1136⟩⟩,⟨⟨Z320,(R u127 (R u95 Z1594 95) 127),Z3756,Z320⟩,⟨Z628,Z1985,Z3979,Z628⟩,⟨(R u18 (R u1 Z836 1) 18),Z2267,Z4099,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u120 Z1212 120),(R u120 Z2691 120),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z350,(R u34 (R u1 Z1666 1) 34),Z3903,Z350⟩,⟨Z702,Z2042,Z4012,Z702⟩,⟨Z952,(R (R Z2328 u111 111) u125 125),Z4131,Z952⟩,⟨Z1280,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2938 u59 59) u185 185),(R (R u1 Z18 1) u2 2)⟩,⟨Z387,(R u98 Z1736 98),Z3912,Z387⟩,⟨Z724,(R u120 Z2047 120),Z4020,Z724⟩,⟨(R u18 Z981 18),(R u63 Z2392 63),Z4165,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1429,(R (R Z3122 u123 123) u128 128),(R u65 Z129 65)⟩,⟨Z512,(R u98 Z1837 98),Z3937,Z512⟩,⟨Z785,Z2100,Z4042,Z785⟩,⟨(R u117 Z1064 117),(R (R Z2486 u111 111) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z239 65),(R u126 (R u94 Z1536 94) 126),Z3324,(R u65 Z239 65)⟩,⟨Z565,(R Z1900 u97 97),Z3963,Z565⟩,⟨Z810,Z2224,Z4069,Z810⟩,⟨Z1156,(R (R Z2641 u119 119) u123 123),Z1156,Z1156⟩⟩,⟨⟨Z333,(R u95 Z1600 95),Z3823,Z333⟩,⟨Z650,(R (R Z2008 u111 111) u119 119),Z3985,Z650⟩,⟨(R u82 (R u65 Z864 65) 82),Z2276,Z4111,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u120 Z1224 120),(R (R (R (R u117 Z2748 117) u118 118) u119 119) u125 125),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1378 95),(R u126 (R u122 Z2992 122) 126),(R u65 Z28 65)⟩,⟨Z404,Z1763,Z3919,Z404⟩,⟨(R u95 Z758 95),(R u120 Z2054 120),Z4025,(R u95 Z758 95)⟩,⟨(R u82 Z1000 82),(R u63 Z2399 63),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨Z173,Z1447,(R (R Z3149 u53 53) u62 62),Z173⟩,⟨Z525,(R u98 Z1841 98),Z3943,Z525⟩,⟨Z789,(R (R Z2116 u97 97) u107 107),Z4050,Z789⟩,⟨(R u82 Z1103 82),(R u117 Z2525 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u126 (R u94 Z1546 94) 126),Z3496,(R Z296 u66 66)⟩,⟨Z614,Z1958,Z3967,Z614⟩,⟨Z816,Z2233,Z4076,Z816⟩,⟨(R u95 Z1163 95),Z2647,(R u95 Z1163 95),(R u95 Z1163 95)⟩⟩,⟨⟨Z342,(R (R (R Z1629 u30 30) u31 31) u160 160),Z3895,Z342⟩,⟨Z654,Z2013,Z3991,Z654⟩,⟨(R u82 Z902 82),(R Z2299 u173 173),(R Z4116 u107 107),(R u82 Z902 82)⟩,⟨Z1229,(R u63 Z2824 63),Z1229,Z1229⟩⟩⟩,⟨⟨⟨Z88,Z1400,(R u122 (R (R Z3015 u90 90) u114 114) 122),Z88⟩,⟨(R u65 Z447 65),Z1791,Z3924,(R u65 Z447 65)⟩,⟨Z777,Z2059,Z4032,Z777⟩,⟨(R u82 Z1011 82),(R Z2456 u176 176),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨Z185,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u63 Z3238 63),Z185⟩,⟨Z541,Z1867,Z3949,Z541⟩,⟨Z793,(R u98 Z2152 98),Z4055,Z793⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2594,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z310,(R u127 (R u95 Z1588 95) 127),Z3632,Z310⟩,⟨Z618,(R Z1982 u167 167),Z3972,Z618⟩,⟨Z822,Z2262,Z4083,Z822⟩,⟨Z1182,(R u120 Z2680 120),Z1182,Z1182⟩⟩,⟨⟨Z347,(R u95 (R u94 Z1635 94) 95),Z3900,Z347⟩,⟨Z665,Z2039,Z3998,Z665⟩,⟨Z935,(R (R (R Z2323 u110 110) u111 111) u125 125),Z4124,Z935⟩,⟨Z1248,(R (R u120 (R (R Z2906 u118 118) u119 119) 120) u128 128),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1407,(R (R (R Z3093 u58 58) u59 59) u188 188),(R u65 Z125 65)⟩,⟨Z455,(R u98 Z1826 98),(R Z3929 u107 107),Z455⟩,⟨Z781,Z2077,Z4038,Z781⟩,⟨Z1025,(R (R (R Z2482 u110 110) u111 111) u128 128),Z1025,Z1025⟩⟩,⟨⟨(R u65 Z232 65),(R u94 Z1478 94),(R u63 Z3270 63),(R u65 Z232 65)⟩,⟨Z555,(R u117 Z1892 117),Z3955,Z555⟩,⟨Z797,(R (R Z2193 u59 59) u171 171),Z4062,Z797⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2619 u59 59) u179 179),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z328,(R u127 (R u95 Z1595 95) 127),Z3769,Z328⟩,⟨Z634,Z1988,Z3981,Z634⟩,⟨(R u18 (R u1 Z838 1) 18),Z2268,(R Z4103 u107 107),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1214,(R u120 Z2692 120),Z1214,Z1214⟩⟩,⟨⟨Z351,(R u34 (R u1 Z1668 1) 34),Z3906,Z351⟩,⟨(R u94 Z703 94),(R u120 Z2043 120),Z4014,(R u94 Z703 94)⟩,⟨Z953,Z2333,Z4135,Z953⟩,⟨(R Z1282 u90 90),Z2912,(R Z1282 u90 90),(R Z1282 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u122 Z2946 122),(R u65 Z24 65)⟩,⟨Z400,(R u98 Z1739 98),Z3915,Z400⟩,⟨Z752,(R u120 Z2051 120),Z4022,Z752⟩,⟨(R u18 Z985 18),(R u63 Z2394 63),(R u18 Z985 18),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1430,(R u63 Z3136 63),(R u65 Z130 65)⟩,⟨Z518,(R u98 Z1838 98),Z3938,Z518⟩,⟨Z786,Z2109,Z4044,Z786⟩,⟨Z1070,Z2488,Z1070,Z1070⟩⟩,⟨⟨Z275,(R u94 Z1540 94),Z3328,Z275⟩,⟨Z593,(R u34 Z1916 34),Z3964,Z593⟩,⟨Z812,Z2229,Z4070,Z812⟩,⟨(R u95 Z1157 95),(R (R Z2642 u119 119) u123 123),(R u95 Z1157 95),(R u95 Z1157 95)⟩⟩,⟨⟨Z335,Z1606,Z3854,Z335⟩,⟨Z651,(R (R Z2009 u111 111) u119 119),Z3986,Z651⟩,⟨(R u82 (R u65 Z866 65) 82),Z2282,Z4112,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u120 Z1226 120),(R (R (R (R u117 Z2750 117) u118 118) u119 119) u125 125),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1391 u123 123),(R u122 Z2994 122),(R u65 Z29 65)⟩,⟨(R u1 Z421 1),Z1778,Z3921,(R u1 Z421 1)⟩,⟨(R u95 Z762 95),Z2055,Z4026,(R u95 Z762 95)⟩,⟨(R u82 Z1007 82),(R u63 Z2401 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨Z175,Z1465,(R u63 Z3232 63),Z175⟩,⟨Z530,Z1850,Z3944,Z530⟩,⟨Z790,Z2117,Z4051,Z790⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2538 u97 97) u114 114),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z300,(R u94 (R Z1547 u90 90) 94),Z3517,Z300⟩,⟨Z615,Z1961,Z3969,Z615⟩,⟨Z818,Z2240,Z4077,Z818⟩,⟨(R u95 Z1166 95),(R Z2673 u56 56),(R u95 Z1166 95),(R u95 Z1166 95)⟩⟩,⟨⟨Z343,(R (R (R Z1630 u30 30) u31 31) u160 160),Z3896,Z343⟩,⟨Z657,Z2016,Z3994,Z657⟩,⟨(R u82 Z906 82),(R Z2300 u173 173),(R Z4118 u107 107),(R u82 Z906 82)⟩,⟨Z1235,(R u63 Z2826 63),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1401,Z3071,(R u65 Z115 65)⟩,⟨(R u65 Z449 65),(R (R Z1794 u97 97) u107 107),Z3925,(R u65 Z449 65)⟩,⟨Z778,Z2064,Z4034,Z778⟩,⟨(R u82 Z1012 82),(R Z2458 u176 176),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨Z187,(R (R Z1473 u31 31) u157 157),(R u63 Z3239 63),Z187⟩,⟨Z543,(R u117 Z1881 117),(R Z3950 u107 107),Z543⟩,⟨Z794,(R u122 (R u98 Z2157 98) 122),Z4056,Z794⟩,⟨Z1129,Z2600,Z1129,Z1129⟩⟩,⟨⟨Z314,(R u127 (R u95 Z1589 95) 127),Z3639,Z314⟩,⟨Z621,(R Z1983 u167 167),Z3975,Z621⟩,⟨Z824,Z2265,Z4085,Z824⟩,⟨Z1185,Z2682,Z1185,Z1185⟩⟩,⟨⟨Z348,(R u95 Z1640 95),Z3901,Z348⟩,⟨Z670,(R u120 Z2040 120),Z4000,Z670⟩,⟨Z948,(R (R (R Z2325 u110 110) u111 111) u125 125),Z4127,Z948⟩,⟨Z1260,(R (R u120 (R (R Z2907 u118 118) u119 119) 120) u128 128),Z1260,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1412,(R (R (R Z3094 u58 58) u59 59) u188 188),(R u65 Z126 65)⟩,⟨Z486,(R u98 Z1827 98),Z3930,Z486⟩,⟨Z782,Z2089,(R Z4039 u107 107),Z782⟩,⟨(R Z1048 u53 53),(R (R Z2483 u110 110) u111 111),(R Z1048 u53 53),(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z233 65),(R u95 Z1484 95),(R u63 Z3271 63),(R u65 Z233 65)⟩,⟨(R Z560 u107 107),Z1893,Z3958,(R Z560 u107 107)⟩,⟨Z805,(R (R Z2195 u59 59) u171 171),Z4063,Z805⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2620 u59 59) u179 179),(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z330,(R u127 (R u95 Z1597 95) 127),Z3774,Z330⟩,⟨Z645,Z1991,Z3982,Z645⟩,⟨(R u18 (R u1 Z840 1) 18),Z2269,Z4104,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u120 Z1215 120),Z2693,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z382,(R u34 (R u1 Z1669 1) 34),(R Z3907 u107 107),Z382⟩,⟨(R u94 Z705 94),Z2044,Z4017,(R u94 Z705 94)⟩,⟨Z961,(R u63 Z2385 63),Z4138,Z961⟩,⟨(R Z1286 u90 90),Z2930,(R Z1286 u90 90),(R Z1286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u122 Z2948 122),(R u65 Z25 65)⟩,⟨Z401,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3916,Z401⟩,⟨(R u95 Z753 95),Z2052,(R Z4023 u107 107),(R u95 Z753 95)⟩,⟨(R u82 Z997 82),(R u63 Z2396 63),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1440,(R u63 Z3137 63),Z139⟩,⟨Z519,(R u98 Z1839 98),Z3940,Z519⟩,⟨Z787,(R (R Z2112 u97 97) u107 107),Z4047,Z787⟩,⟨Z1076,(R Z2511 u53 53),Z1076,Z1076⟩⟩,⟨⟨Z287,(R u126 (R u94 Z1541 94) 126),Z3488,Z287⟩,⟨Z612,(R u98 Z1932 98),Z3965,Z612⟩,⟨Z813,Z2230,Z4071,Z813⟩,⟨Z1158,(R (R Z2645 u119 119) u123 123),Z1158,Z1158⟩⟩,⟨⟨Z336,(R (R (R Z1627 u30 30) u31 31) u160 160),Z3866,Z336⟩,⟨Z652,(R (R Z2010 u111 111) u119 119),Z3987,Z652⟩,⟨(R u18 (R Z900 u2 2) 18),Z2293,(R Z4114 u107 107),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u120 Z1227 120),(R (R (R u117 Z2752 117) u119 119) u125 125),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1394,(R u126 (R u122 Z2997 122) 126),(R u65 Z31 65)⟩,⟨(R u65 Z441 65),Z1779,Z3922,(R u65 Z441 65)⟩,⟨(R u95 Z767 95),(R u120 Z2056 120),Z4028,(R u95 Z767 95)⟩,⟨(R u82 Z1008 82),(R u63 Z2402 63),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨Z177,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u63 Z3234 63),Z177⟩,⟨Z531,Z1852,Z3945,Z531⟩,⟨Z791,(R u98 Z2145 98),Z4053,Z791⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u34 (R u18 Z2551 18) 34),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨Z308,(R u127 (R u95 Z1583 95) 127),Z3553,Z308⟩,⟨Z616,Z1964,(R Z3970 u107 107),Z616⟩,⟨Z819,Z2242,Z4079,Z819⟩,⟨(R u95 Z1169 95),(R u120 Z2678 120),(R u95 Z1169 95),(R u95 Z1169 95)⟩⟩,⟨⟨Z344,(R (R Z1631 u31 31) u160 160),Z3897,Z344⟩,⟨Z659,Z2018,(R Z3995 u107 107),Z659⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114),(R Z2302 u173 173),(R Z4121 u107 107),(R (R (R u82 (R Z916 u66 66) 82) u90 90) u114 114)⟩,⟨Z1236,(R (R Z2829 u53 53) u56 56),Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1403,Z3091,(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R (R Z1796 u97 97) u107 107),Z3926,(R u65 Z450 65)⟩,⟨Z779,Z2065,Z4035,Z779⟩,⟨Z1021,(R Z2459 u176 176),Z1021,Z1021⟩⟩,⟨⟨(R Z190 u66 66),(R u95 (R u94 Z1475 94) 95),(R u63 Z3244 63),(R Z190 u66 66)⟩,⟨Z544,(R u117 Z1886 117),Z3951,Z544⟩,⟨Z795,(R u122 (R u98 Z2163 98) 122),Z4057,Z795⟩,⟨Z1133,(R (R Z2615 u59 59) u179 179),Z1133,Z1133⟩⟩,⟨⟨Z317,(R u127 (R u95 Z1592 95) 127),Z3697,Z317⟩,⟨Z622,(R Z1984 u167 167),Z3978,Z622⟩,⟨Z827,Z2266,Z4091,Z827⟩,⟨Z1190,(R u120 Z2690 120),Z1190,Z1190⟩⟩,⟨⟨Z349,(R u34 (R u1 Z1663 1) 34),Z3902,Z349⟩,⟨(R u94 Z700 94),Z2041,Z4006,(R u94 Z700 94)⟩,⟨Z950,(R (R (R Z2326 u110 110) u111 111) u125 125),Z4130,Z950⟩,⟨Z1277,(R (R u120 (R (R Z2909 u118 118) u119 119) 120) u128 128),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1413,(R (R Z3096 u59 59) u188 188),(R u65 Z127 65)⟩,⟨Z498,(R u98 Z1828 98),Z3931,Z498⟩,⟨Z783,Z2096,Z4040,Z783⟩,⟨(R u117 Z1053 117),(R (R (R Z2484 u110 110) u111 111) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z237 65),(R u126 (R u94 Z1530 94) 126),(R u63 Z3274 63),(R u65 Z237 65)⟩,⟨(R Z562 u107 107),(R u117 Z1894 117),Z3959,(R Z562 u107 107)⟩,⟨Z807,(R (R Z2196 u59 59) u171 171),Z4067,Z807⟩,⟨(R (R Z1154 u31 31) u151 151),Z2623,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z331,(R u127 (R u95 Z1598 95) 127),Z3799,Z331⟩,⟨Z646,Z1997,Z3983,Z646⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2270 u107 107),Z4105,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u120 Z1217 120),(R Z2697 u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z383,(R u34 (R Z1729 u2 2) 34),Z3908,Z383⟩,⟨(R u94 Z709 94),(R u120 Z2045 120),Z4018,(R u94 Z709 94)⟩,⟨Z963,(R u63 Z2388 63),Z4139,Z963⟩,⟨(R u18 Z1290 18),(R (R (R Z2933 u58 58) u59 59) u185 185),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
