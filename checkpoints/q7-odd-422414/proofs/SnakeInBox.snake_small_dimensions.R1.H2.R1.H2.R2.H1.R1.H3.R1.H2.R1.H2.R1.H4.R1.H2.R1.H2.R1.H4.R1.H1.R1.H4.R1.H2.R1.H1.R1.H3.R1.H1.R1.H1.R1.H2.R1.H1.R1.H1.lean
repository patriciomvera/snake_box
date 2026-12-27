import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10469810204) (lf 90119) (lf 90119)) (lf 96218610196615) (lf 15906480331) (lf 139104933028021)) (node (node (lf 113809185431687) (lf 1876142) (lf 113809185431687) (lf 113809185431687)) (lf 8929043885775664726162) (lf 14832836821) (lf 3490077)) (node (node (lf 100615985488019) (lf 786518) (lf 100615985488019) (lf 100615985488019)) (lf 33539064487963) (lf 53332555767837) (lf 3293523)) (node (lf 121508719730837) (lf 1745101) (lf 7047274569) (lf 3219847))) (node (node (node (lf 2617434119) (lf 119857371365406) (lf 2617434119) (lf 2617434119)) (lf 1342104577679573002) (lf 114912858300615) (lf 1693419988130267224)) (node (node (lf 936836693155233932) (lf 128655075131446) (lf 936836693155233932) (lf 936836693155233932)) (lf 12685090997) (lf 12617996333166656798742) (lf 3244331)) (node (node (lf 7969822190145161576584) (lf 827488) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094124085) (lf 6510338139) (lf 3244381)) (node (lf 88521357615247) (lf 113812943986823) (lf 129207784521898) (lf 1335440))) (node (node (node (lf 110511187435657) (lf 1335363) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 114912858284177) (lf 139104597410012)) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (lf 101717107957927) (lf 103972048137830297449857048) (lf 3391803)) (node (node (lf 85231410240267290920763402) (lf 16913309820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 139100905906333) (lf 12986944727638820388896) (lf 3424615)) (node (lf 6509830173) (lf 14564270217) (lf 860241) (lf 16912613500))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 133605361344659) (lf 3416479)) (node (node (lf 47830836387863) (lf 16241279043) (lf 47830836387863) (lf 47830836387863)) (lf 8120639541) (lf 121510733373595) (lf 3293509)) (node (lf 120409073901723) (lf 581699) (lf 1941733) (lf 3359091)) (node (lf 160535408967714) (lf 120410416439435) (lf 1099011914909499570) (lf 128653061865496)))) (node (node (node (node (lf 1335431) (lf 133051376877596) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 14027432077) (lf 9298276040562678857908)) (node (node (lf 96217938911371) (lf 16644423800) (lf 96217938911371) (lf 96217938911371)) (lf 3825639475) (lf 9003002018649834406036) (lf 3490079)) (node (node (lf 819742003734659206) (lf 15704342614) (lf 819742003734659206) (lf 819742003734659206)) (lf 11584834534455804051482) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 8117414157133615939724) (lf 1630279) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 10134610055) (lf 126454441230366) (lf 10134610055) (lf 10134610055)) (lf 129204361732267) (lf 114363102445710) (lf 136905641107641)) (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 66526426882133) (lf 3277107)) (node (node (lf 17044376608779) (lf 16241279072) (lf 17044376608779) (lf 17044376608779)) (lf 68723570860061) (lf 6376087639) (lf 3375457)) (node (lf 87971601793174) (lf 5436416071) (lf 8389501005) (lf 1179715))) (node (node (node (lf 1006739467) (lf 704547) (lf 1006739467) (lf 1006739467)) (lf 1062952877763674252) (lf 63227757764691) (lf 1139544861982818492)) (node (node (lf 7748434236364146507923) (lf 1597526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639143) (lf 119311240331416) (lf 3277117)) (node (node (lf 87421711769739) (lf 138553901154406) (lf 87421711769739) (lf 87421711769739)) (lf 516151) (lf 106994141352965631956762658) (lf 3342697)) (node (lf 88521357598865) (lf 58829174317131) (lf 64329148555315) (lf 11678187544))) (node (node (node (lf 112710479126669) (lf 16644333688) (lf 112710479126669) (lf 112710479126669)) (lf 63225878437907) (lf 1744981) (lf 3547567)) (node (node (lf 47830836371475) (lf 16913031292) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297269) (lf 120960977551514) (lf 3342663)) (node (lf 8043492070650799079562) (lf 1630403) (lf 57731273482279) (lf 3506547)) (node (lf 1417385) (lf 8634004080183119200394) (lf 66528306159669) (lf 86871887822876)))) (node (node (node (node (lf 1597579) (lf 10940039198) (lf 1597579) (lf 1597579)) (lf 12416524455) (lf 44535523139655) (lf 1990887)) (node (node (lf 113810124955783) (lf 13087719478) (lf 113810124955783) (lf 113810124955783)) (lf 3825639445) (lf 52232775720983) (lf 3227941)) (node (node (lf 101715094462613) (lf 14630518874) (lf 101715094462613) (lf 101715094462613)) (lf 103916399583387) (lf 121510733455517) (lf 3178841)) (node (lf 18144022421519) (lf 56630687948871) (lf 1630362445917470794) (lf 3441023))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (lf 129205167055019) (lf 5436465229) (lf 68727329235005)) (node (node (lf 5570256915) (lf 119859250413626) (lf 5570256915) (lf 5570256915)) (lf 31339772796967) (lf 66526426882121) (lf 3359031)) (node (node (lf 50031738724379) (lf 15436914790) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810909) (lf 6376054815) (lf 3514795)) (node (lf 1318945) (lf 7047094345) (lf 139104127393965) (lf 14630912090))) (node (node (node (lf 2885902347) (lf 786467) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 50033618214931) (lf 3187075)) (node (node (lf 99516071190675) (lf 1597536) (lf 99516071190675) (lf 99516071190675)) (lf 828762948696850582) (lf 51133398212635) (lf 3440961)) (node (node (lf 120407060603027) (lf 136355683172466) (lf 120407060603027) (lf 120407060603027)) (lf 4228309023) (lf 8929278099347788546210) (lf 3457387)) (node (lf 319523) (lf 58829174300683) (lf 1666395641519685682) (lf 13087473688))) (node (node (node (lf 43432789794823) (lf 12483674170) (lf 43432789794823) (lf 43432789794823)) (lf 102816619602099) (lf 6241853525) (lf 3244303)) (node (node (lf 47832447049751) (lf 13825253454) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280857) (lf 53332555817045) (lf 3408207)) (node (lf 85837127663781805736280076) (lf 630857) (lf 1612345848116068390) (lf 3309941)) (node (lf 1876141) (lf 5436448843) (lf 68727597867061) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 15637749897) (lf 12322848423588720623686) (lf 2039929)) (node (node (lf 114908697059469) (lf 12214599734) (lf 114908697059469) (lf 114908697059469)) (lf 12416622771) (lf 47834326425623) (lf 3162407)) (node (node (lf 6789122479188201341064) (lf 128657491050586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366643826842) (lf 139103053717661) (lf 3440987)) (node (lf 86441664369572614550798350) (lf 98530627489893313900199942) (lf 130307900137643) (lf 10201727000))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 8633913991695816810658) (lf 6510223437) (lf 1711436585662906428)) (node (node (lf 12013707411) (lf 126456320278586) (lf 12013707411) (lf 12013707411)) (lf 11437260579666835947558) (lf 66526963769417) (lf 3506487)) (node (node (lf 50029859659787) (lf 16242221170) (lf 50029859659787) (lf 50029859659787)) (lf 103916399599773) (lf 12986944728738600517712) (lf 3309923)) (node (lf 53328528793625) (lf 13490512009) (lf 1135037413527748780) (lf 15436218470))) (node (node (node (lf 11476787339) (lf 1876131) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 102158438002440724053245970) (lf 3285391)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 3825655833) (lf 12765570287955624935450) (lf 3178821)) (node (lf 102815008776339) (lf 499745) (lf 893029) (lf 3285391)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 134706483585203) (lf 10201333784))) (node (node (node (lf 96216999387275) (lf 1425494) (lf 96216999387275) (lf 96216999387275)) (lf 133603213631667) (lf 14564368595) (lf 3375385)) (node (node (lf 100615582834835) (lf 133054732320846) (lf 100615582834835) (lf 100615582834835)) (lf 1116994424628740248) (lf 68725718605909) (lf 3539279)) (node (lf 103914386186381) (lf 1745091) (lf 15503777959) (lf 3424633)) (node (lf 56628540137479) (lf 5436448781) (lf 112434676557187076642734132) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369207836) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 13758980237) (lf 139104664330421)) (node (node (lf 96217938927759) (lf 15436464230) (lf 96217938927759) (lf 96217938927759)) (lf 8929061900174174208146) (lf 16443449557) (lf 3359007)) (node (node (lf 100615985488007) (lf 827478) (lf 100615985488007) (lf 100615985488007)) (lf 33539064422427) (lf 68725987057741) (lf 3342675)) (node (lf 6936696433977169445004) (lf 1876173) (lf 66527500755017) (lf 3375485))) (node (node (node (lf 4764917767) (lf 10603986974) (lf 4764917767) (lf 4764917767)) (lf 1342130965958639626) (lf 114912858300559) (lf 1693419988130267192)) (node (node (lf 936836693155233928) (lf 133053121708086) (lf 936836693155233928) (lf 936836693155233928)) (lf 12416622741) (lf 12617996332616565440534) (lf 3309867)) (node (node (lf 7969822190145161560200) (lf 1876064) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094124061) (lf 6510338135) (lf 3277149)) (node (lf 87421577519247) (lf 127007486173319) (lf 1941613) (lf 1425552))) (node (node (node (lf 110512261243017) (lf 1597603) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 114912656949392) (lf 139104597409980)) (node (node (lf 12013756563) (lf 13825065027) (lf 12013756563) (lf 12013756563)) (lf 101717107957911) (lf 136903762026649) (lf 3473723)) (node (node (lf 85232590831888008332066826) (lf 128658296356966) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 851282596235411612) (lf 1859683) (lf 3457383)) (node (lf 6509830169) (lf 8560262142083443769480) (lf 202317388120144) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 16241279011) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 981901281160872082) (lf 3449251)) (node (node (lf 47830433718279) (lf 16241942642) (lf 47830433718279) (lf 47830433718279)) (lf 8120639513) (lf 120410684874907) (lf 3342661)) (node (lf 120409073868947) (lf 614467) (lf 2007269) (lf 3391859)) (node (lf 1384611) (lf 129206509461643) (lf 2007157) (lf 133051108442136)))) (node (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 15906611405) (lf 2040051)) (node (node (lf 113810124955787) (lf 16912859260) (lf 113810124955787) (lf 113810124955787)) (lf 4094074931) (lf 52232775721043) (lf 3522847)) (node (node (lf 1253401) (lf 16241279062) (lf 1253401) (lf 1253401)) (lf 11584834534455803985946) (lf 105181121517887267174711324) (lf 3473751)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 1117020815994978472) (lf 3359103))) (node (node (node (lf 11208351879) (lf 128653464518686) (lf 11208351879) (lf 11208351879)) (lf 102815948431499) (lf 113813011087502) (lf 1121530463204868280)) (node (node (lf 3422740499) (lf 13087752250) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 53332287348809) (lf 3309875)) (node (node (lf 32437673631771) (lf 16643981408) (lf 32437673631771) (lf 32437673631771)) (lf 4094074909) (lf 6376087631) (lf 3408225)) (node (lf 87971601793166) (lf 5973286983) (lf 13429788191944845590604) (lf 1597584))) (node (node (node (lf 1812062219) (lf 1335382) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 63228026200147) (lf 778303)) (node (node (lf 46732801122323) (lf 14630469699) (lf 46732801122323) (lf 46732801122323)) (lf 12416639127) (lf 1794139) (lf 3350935)) (node (node (lf 102815008792731) (lf 133056611369066) (lf 102815008792731) (lf 102815008792731)) (lf 516127) (lf 106994141370980030466244642) (lf 3359083)) (node (lf 88521223381137) (lf 58829979623499) (lf 64329148424243) (lf 100065759117336))) (node (node (node (lf 918828892453707914) (lf 16912449571) (lf 918828892453707914) (lf 918828892453707914)) (lf 92484965266054652776169490) (lf 5973385299) (lf 3383707)) (node (node (lf 47832446984211) (lf 13825130574) (lf 47832446984211) (lf 47832446984211)) (lf 101717107875993) (lf 990912328639266970) (lf 3162443)) (node (lf 8043618171440365453450) (lf 1663171) (lf 57731273252903) (lf 3178869)) (node (lf 1482921) (lf 8634058123378647646346) (lf 68727329415253) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 11678236702) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 44535523139599) (lf 1990839)) (node (node (lf 113811198697607) (lf 113261912113206) (lf 113811198697607) (lf 113811198697607)) (lf 7852204085) (lf 48934106488855) (lf 3260709)) (node (node (lf 101715631349911) (lf 14630559834) (lf 101715631349911) (lf 101715631349911)) (lf 102816351084699) (lf 139103053766861) (lf 3211609)) (node (lf 17044242358287) (lf 47834057990151) (lf 1630362445917470762) (lf 3473791))) (node (node (node (lf 13356032135) (lf 1425443) (lf 13356032135) (lf 13356032135)) (lf 129204361715851) (lf 53331750412361) (lf 68726792364093)) (node (node (lf 5570453523) (lf 12483035194) (lf 5570453523) (lf 5570453523)) (lf 31339772796951) (lf 66526426882073) (lf 3408183)) (node (node (lf 32437673615379) (lf 15704342629) (lf 32437673615379) (lf 32437673615379)) (lf 11658900734477227950108) (lf 6375989279) (lf 3539297)) (node (lf 2214846493) (lf 7047159881) (lf 1135037413930598604) (lf 1179744))) (node (node (node (lf 5033385995) (lf 1335392) (lf 5033385995) (lf 5033385995)) (lf 11745443982) (lf 63227757748243) (lf 3195139)) (node (node (lf 99516339658901) (lf 1876035) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 50033349713947) (lf 3506497)) (node (node (lf 102814874558603) (lf 138554706460786) (lf 102814874558603) (lf 102814874558603)) (lf 4228358201) (lf 1876069) (lf 3506539)) (node (lf 352291) (lf 58829979607051) (lf 1666395090623021106) (lf 113259898847256))) (node (node (node (lf 1215988393071165446) (lf 1425475) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 102816485367955) (lf 7852466261) (lf 3326223)) (node (node (lf 47832446984199) (lf 15369617486) (lf 47832446984199) (lf 47832446984199)) (lf 136901614182553) (lf 53332555817037) (lf 3440975)) (node (lf 86322065875085) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3342709)) (node (lf 1876149) (lf 6241755211) (lf 66528305913909) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 13087522846) (lf 1543626759) (lf 1543626759)) (lf 1044936279962468488) (lf 12322848423588720623630) (lf 66528306077785)) (node (node (lf 720655664502898824) (lf 12214640694) (lf 720655664502898824) (lf 720655664502898824)) (lf 12685058227) (lf 52232641372183) (lf 3211559)) (node (node (lf 7969714099905612644488) (lf 133055537627226) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366643761306) (lf 139103053652125) (lf 3473755)) (node (lf 86441664369572614550765582) (lf 98531217785703672605851654) (lf 129758144512202) (lf 10470162460))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 8633859947400709554314) (lf 6510223433) (lf 1711436585126035516)) (node (node (lf 14161191059) (lf 128655343566906) (lf 14161191059) (lf 14161191059)) (lf 11437260579666835947542) (lf 53332287234073) (lf 3522871)) (node (node (lf 50031738740763) (lf 16643981413) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021037) (lf 12986944728738600517664) (lf 3342691)) (node (lf 6509830175) (lf 14564335817) (lf 7315726417) (lf 15704653930))) (node (node (node (lf 13624270987) (lf 15435874339) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 102158438020455122562727954) (lf 3293443)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 8120639543) (lf 12765570287405265141786) (lf 3195205)) (node (lf 120407194820755) (lf 466977) (lf 958565) (lf 3375473)) (node (lf 1400995) (lf 120410416455883) (lf 16309313747) (lf 10201374744))) (node (node (node (lf 113809185431691) (lf 14631157850) (lf 113809185431691) (lf 113809185431691)) (lf 133602945163411) (lf 14832804051) (lf 3522841)) (node (node (lf 87421443301511) (lf 136353267253326) (lf 87421443301511) (lf 87421443301511)) (lf 1116994424628641944) (lf 68725718605901) (lf 3244369)) (node (lf 121506572230797) (lf 1679561) (lf 1044962122311188646) (lf 3449251)) (node (lf 1324087979878400006) (lf 7315628109) (lf 139104933028083) (lf 10469687324))))) (node (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 14832771277) (lf 9298276040563618513076)) (node (node (lf 113810124972175) (lf 15704899690) (lf 113810124972175) (lf 113810124972175)) (lf 8929061901273685835922) (lf 16443482325) (lf 3408159)) (node (node (lf 711652314142883974) (lf 1876054) (lf 711652314142883974) (lf 711652314142883974)) (lf 32439015923739) (lf 53332555702301) (lf 3359063)) (node (lf 8117288054694580748428) (lf 1876181) (lf 8121032777) (lf 3391869))) (node (node (node (lf 4765048839) (lf 10604027934) (lf 4765048839) (lf 4765048839)) (lf 102816082665643) (lf 114363102478534) (lf 1693419988130136120)) (node (node (lf 936836693155217544) (lf 136351656640566) (lf 936836693155217544) (lf 936836693155217544)) (lf 16443187381) (lf 1777753) (lf 3326251)) (node (node (lf 1269787) (lf 15435874400) (lf 1269787) (lf 1269787)) (lf 8389107771) (lf 6510338127) (lf 3342685)) (node (lf 720663361889681550) (lf 1035937878814244998) (lf 8389501035) (lf 12214992950))) (node (node (node (lf 900812294115631238) (lf 13825064995) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906349229) (lf 1728595) (lf 139104597278908)) (node (node (lf 14161240211) (lf 13826023502) (lf 14161240211) (lf 14161240211)) (lf 12416639155) (lf 136903761928345) (lf 3506491)) (node (node (lf 85232590957988797898440714) (lf 133056342933606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1135011022027194524) (lf 63229100089443) (lf 3506535)) (node (lf 88521357631641) (lf 1663051) (lf 1990771) (lf 86871619387416))) (node (node (node (lf 86321394720907) (lf 16241680498) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 1089987672217763986) (lf 3482023)) (node (node (lf 47832447000599) (lf 16643981379) (lf 47832447000599) (lf 47832447000599)) (lf 11511308765289750364184) (lf 120960977617098) (lf 3162439)) (node (lf 120409073868939) (lf 680003) (lf 1892455) (lf 3424627)) (node (lf 1417379) (lf 129207314768011) (lf 68727597867123) (lf 136349643374616)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 15906480269) (lf 2040039)) (node (node (lf 113811198697611) (lf 102266795671606) (lf 113811198697611) (lf 113811198697611)) (lf 7852171315) (lf 48934106587207) (lf 3178789)) (node (node (lf 84628054252200188107210772) (lf 16643981398) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11584834533905444192282) (lf 105181121531399715324264476) (lf 3490135)) (node (lf 1302559) (lf 56630151028807) (lf 1925227) (lf 3383707))) (node (node (node (lf 13355835527) (lf 133051511095326) (lf 13355835527) (lf 13355835527)) (lf 129205167038635) (lf 1712209) (lf 2072701)) (node (node (lf 5570224147) (lf 113262180548666) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 66526963769431) (lf 3326259)) (node (node (lf 50029859676187) (lf 16912449632) (lf 50029859676187) (lf 50029859676187)) (lf 8389107765) (lf 6376087583) (lf 3440993)) (node (lf 87971601760398) (lf 7047028807) (lf 139104127639757) (lf 13825605710))) (node (node (node (lf 2885804043) (lf 14630469667) (lf 2885804043) (lf 2885804043)) (lf 96218677297294) (lf 63227623530515) (lf 25636356158)) (node (node (lf 29139004497941) (lf 14631329882) (lf 29139004497941) (lf 29139004497941)) (lf 100617327796375) (lf 51133398278219) (lf 3375425)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 4228341815) (lf 8634112179769926238370) (lf 3391851)) (node (lf 88521156264080) (lf 58829979639883) (lf 1666395641519816786) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (lf 92487031301390908245950482) (lf 6241820755) (lf 3162383)) (node (node (lf 30238650327047) (lf 119860592590926) (lf 30238650327047) (lf 30238650327047)) (lf 136901614297257) (lf 120410617757850) (lf 3342667)) (node (lf 1286173) (lf 1728707) (lf 1612345848116297798) (lf 3228021)) (node (lf 1876137) (lf 8634058124478159274122) (lf 68727329415221) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 100066161770526) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 44535523106831) (lf 1892535)) (node (node (lf 113811198828687) (lf 12214517814) (lf 113811198828687) (lf 113811198828687)) (lf 7852236853) (lf 52232641470535) (lf 3309861)) (node (node (lf 119307817394327) (lf 15369715802) (lf 119307817394327) (lf 119307817394327)) (lf 846779546229620890) (lf 121510733389981) (lf 3359067)) (node (lf 52228882915351) (lf 56630151012359) (lf 1630362445917274154) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 1425571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167022219) (lf 5436465225) (lf 1711436585663037532)) (node (node (lf 10134659219) (lf 12483076154) (lf 10134659219) (lf 10134659219)) (lf 31339772698647) (lf 66526963769429) (lf 3424567)) (node (node (lf 50029859659795) (lf 15705350250) (lf 50029859659795) (lf 50029859659795)) (lf 103916399665309) (lf 53332555800657) (lf 3162467)) (node (lf 53328528793629) (lf 14027399367) (lf 1135037413930598572) (lf 1179749))) (node (node (node (lf 5033517067) (lf 1876003) (lf 5033517067) (lf 5033517067)) (lf 11745411214) (lf 63228026183699) (lf 3227907)) (node (node (lf 117108525703317) (lf 1597541) (lf 117108525703317) (lf 117108525703317)) (lf 3825655861) (lf 12765570287955625001034) (lf 3522881)) (node (node (lf 120407060603019) (lf 138555109113976) (lf 120407060603019) (lf 120407060603019)) (lf 499769) (lf 827491) (lf 3244397)) (node (lf 417827) (lf 99739700883462732043010058) (lf 16443662547) (lf 10201251864))) (node (node (node (lf 1216014781350232070) (lf 1597614) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 133603213615283) (lf 5973385237) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 126457662455886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 833265998702641304) (lf 68725987057755) (lf 3457359)) (node (lf 103914386186389) (lf 1646787) (lf 15504007367) (lf 3252619)) (node (lf 1026919682631073954) (lf 6241787981) (lf 112434528969722038816768052) (lf 10469531676)))) (node (node (node (node (lf 2617368583) (lf 113260301500446) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 12322848423588720590862) (lf 66528305946681)) (node (node (lf 7674566190327676371080) (lf 15369420854) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170901) (lf 12617996333166656897094) (lf 3309863)) (node (node (lf 7969822190145161576596) (lf 136354072559706) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 102816283967642) (lf 995415378645057692) (lf 3490139)) (node (lf 86441664369572064459407374) (lf 98531217821732469624815622) (lf 129758144512170) (lf 10604380190))) (node (node (node (lf 110511187370119) (lf 12483584058) (lf 110511187370119) (lf 110511187370119)) (lf 8633913990596238000266) (lf 12396644407632502292552) (lf 139104664395965)) (node (node (lf 10403111059) (lf 133053390143546) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 66526963769369) (lf 3211577)) (node (node (lf 50031738707987) (lf 16644874360) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3359079)) (node (lf 2214830105) (lf 15638077641) (lf 893033) (lf 16241524850))) (node (node (node (lf 11476885643) (lf 15436374118) (lf 11476885643) (lf 11476885643)) (lf 63225610018867) (lf 133605361361107) (lf 3326211)) (node (node (lf 47830433718291) (lf 15704342595) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136281) (lf 121510733439179) (lf 3227973)) (node (lf 102815008776331) (lf 1441185969646010400) (lf 1876195) (lf 3457393)) (node (lf 1466531) (lf 129206509478091) (lf 16309313715) (lf 15369175064))) (node (node (node (lf 87420906365063) (lf 1425504) (lf 87420906365063) (lf 87420906365063)) (lf 133603213598867) (lf 16443416787) (lf 3244315)) (node (node (lf 100615985504407) (lf 138552290541646) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424494424216) (lf 68725718605853) (lf 3162451)) (node (lf 121508719730843) (lf 1745097) (lf 1908841) (lf 3506553)) (node (lf 1324114368157466630) (lf 14027432139) (lf 139104664576213) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 128653330300956) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15906513101) (lf 9150688575524852891828)) (node (node (lf 113811198713999) (lf 16241770610) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 14832803989) (lf 3440927)) (node (node (lf 819738705199775878) (lf 15435874390) (lf 819738705199775878) (lf 819738705199775878)) (lf 11584834534455804051498) (lf 68725987057693) (lf 3408215)) (node (lf 8117414157133615939732) (lf 1026937276964864194) (lf 13282196222757368004680) (lf 3416479))) (node (node (node (lf 11208302727) (lf 15369224222) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 114363102478478) (lf 1693419987324829752)) (node (node (lf 1204243) (lf 138550679928886) (lf 1204243) (lf 1204243)) (lf 12685058197) (lf 53332287348821) (lf 3162419)) (node (node (lf 17044376608787) (lf 15704342624) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860085) (lf 6510338079) (lf 3318163)) (node (lf 720663361889681550) (lf 1646665) (lf 7315742797) (lf 12483428410))) (node (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (lf 15906218125) (lf 50033618231379) (lf 139104060407996)) (node (node (lf 14161436819) (lf 704579) (lf 14161436819) (lf 14161436819)) (lf 101717107859607) (lf 136354006204616) (lf 3522875)) (node (node (lf 87421711769747) (lf 136354877866086) (lf 87421711769747) (lf 87421711769747)) (lf 516155) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 88521357631633) (lf 50033081294923) (lf 64329148555347) (lf 10939990040))) (node (node (node (lf 95118293082253) (lf 16643981347) (lf 95118293082253) (lf 95118293082253)) (lf 63225610002451) (lf 1089990970752647314) (lf 3514795)) (node (node (lf 30238650327059) (lf 16644595832) (lf 30238650327059) (lf 30238650327059)) (lf 101717107974297) (lf 120960977617050) (lf 3211591)) (node (lf 6862900449933387776138) (lf 811075) (lf 57731273482311) (lf 3473779)) (node (lf 1482915) (lf 8043708269824413548682) (lf 66528306159701) (lf 138548666662936)))) (node (node (node (node (lf 1335435) (lf 10603487262) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 1695823) (lf 2039991)) (node (node (lf 96217938911367) (lf 12214362166) (lf 96217938911367) (lf 96217938911367)) (lf 4094107701) (lf 48934106587159) (lf 3195173)) (node (node (lf 84628054252200188107210760) (lf 16912449622) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399648939) (lf 139103053766869) (lf 3539287)) (node (lf 18144022454295) (lf 56630687899719) (lf 59930565173323) (lf 3408255))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (lf 102816082649227) (lf 53331750412365) (lf 68727329366109)) (node (node (lf 3422773267) (lf 12482953274) (lf 3422773267) (lf 3422773267)) (lf 34638441930803) (lf 53332287348761) (lf 3391797)) (node (node (lf 50029725442067) (lf 15435874405) (lf 50029725442067) (lf 50029725442067)) (lf 8389107741) (lf 6376054863) (lf 3490145)) (node (lf 87421510402190) (lf 5973352521) (lf 139104127639725) (lf 1179734))) (node (node (node (lf 5033287691) (lf 14631067738) (lf 5033287691) (lf 5033287691)) (lf 11745444006) (lf 63228026216531) (lf 3162371)) (node (node (lf 86321931657363) (lf 786499) (lf 86321931657363) (lf 86321931657363)) (lf 12282388631) (lf 51133398278171) (lf 3408193)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 8929260084949279064226) (lf 3441003)) (node (lf 1335331) (lf 50033081278475) (lf 1666395641519816754) (lf 10201096216))) (node (node (node (lf 43432789794827) (lf 12215238710) (lf 43432789794827) (lf 43432789794827)) (lf 92487031319405306755432466) (lf 7852433491) (lf 3211535)) (node (node (lf 47830836371463) (lf 13825212494) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297241) (lf 1810525) (lf 3359055)) (node (lf 85837127663781805736280084) (lf 1859779) (lf 1612345848116297766) (lf 3277173)) (node (lf 1482925) (lf 1679437) (lf 68727597867093) (lf 11678220316)))) (node (node (node (node (lf 873787397950750854) (lf 102265185058846) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637881001) (lf 43435743043599) (lf 136355684073654)) (node (node (lf 7600770206283894702214) (lf 119858981978166) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 93091568025198314593337364) (lf 52232641470487) (lf 3326245)) (node (node (lf 119309428007063) (lf 126458467762266) (lf 119309428007063) (lf 119309428007063)) (lf 103366643826858) (lf 139103053766813) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 56630687883271) (lf 1630361895557480490) (lf 3539327))) (node (node (node (lf 1122313) (lf 12214255651) (lf 1122313) (lf 1122313)) (lf 6862972516324592599178) (lf 6510223439) (lf 1711436585663037500)) (node (node (lf 10403094675) (lf 15369453626) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 53332287332377) (lf 3473719)) (node (node (lf 32437673615371) (lf 16241279077) (lf 32437673615371) (lf 32437673615371)) (lf 139100906021045) (lf 53332555800609) (lf 3260771)) (node (lf 2214846489) (lf 14564270279) (lf 1067481769849749676) (lf 1876112))) (node (node (node (lf 10403045515) (lf 1335397) (lf 10403045515) (lf 10403045515)) (lf 96218677297294) (lf 102157552558725185994768402) (lf 3260675)) (node (node (lf 954862087519248530) (lf 1876163) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 12765570287955625000986) (lf 3547567)) (node (lf 120409073885339) (lf 4094107681) (lf 860261) (lf 3342701)) (node (lf 811043) (lf 99740291179273090748661770) (lf 16443662515) (lf 119856968712216))) (node (node (node (lf 87420906365067) (lf 13825851470) (lf 87420906365067) (lf 87420906365067)) (lf 102816619585683) (lf 7852499029) (lf 3211543)) (node (node (lf 87421443301523) (lf 128656685744206) (lf 87421443301523) (lf 87421443301523)) (lf 1116994424628740264) (lf 53332555816989) (lf 3490127)) (node (lf 121506572230805) (lf 1679555) (lf 15504007335) (lf 3375481)) (node (lf 1368103) (lf 7315529805) (lf 112434676543674628493180980) (lf 13087506460)))) (node (node (node (node (lf 4764852231) (lf 10603905054) (lf 4764852231) (lf 4764852231)) (lf 58827831861259) (lf 12322848423038629232654) (lf 66527500640313)) (node (node (lf 936828446616682632) (lf 126456051843126) (lf 936828446616682632) (lf 936828446616682632)) (lf 16443154611) (lf 12617996333166656897046) (lf 3162411)) (node (node (lf 7969822186296669536392) (lf 138553095848026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1548349) (lf 1135028616360984732) (lf 3178845)) (node (lf 88521357615255) (lf 127007486189767) (lf 129758144315562) (lf 1179683))) (node (node (node (lf 92919001391241) (lf 1597475) (lf 92919001391241) (lf 92919001391241)) (lf 8633913991695749628042) (lf 114912858316945) (lf 139104127525053)) (node (node (lf 12013723795) (lf 136351925076026) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 103972048106303450790821912) (lf 3359035)) (node (node (lf 50031738707979) (lf 16912449637) (lf 50031738707979) (lf 50031738707979)) (lf 139100905971869) (lf 12986944728738332016672) (lf 3408231)) (node (lf 53328528777241) (lf 14027399305) (lf 893009) (lf 16644178040))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 32439150206995) (lf 120410819158163) (lf 3350935)) (node (node (lf 30238650343447) (lf 15705071722) (lf 30238650343447) (lf 30238650343447)) (lf 3825639449) (lf 121510733439131) (lf 3260741)) (node (lf 120407194820747) (lf 1597507) (lf 1908965) (lf 3482023)) (node (lf 1859747) (lf 129207314800843) (lf 16309182643) (lf 126454038577176))) (node (node (node (lf 96216999387271) (lf 1425509) (lf 96216999387271) (lf 96216999387271)) (lf 6863008549520194945170) (lf 14295916693) (lf 3277083)) (node (node (lf 100615582834823) (lf 14630469718) (lf 100615582834823) (lf 100615582834823)) (lf 1531963) (lf 68725987057749) (lf 3277139)) (node (lf 121508719763613) (lf 1876169) (lf 8121032807) (lf 3187075)) (node (lf 100617059377319) (lf 14832738507) (lf 139104933028053) (lf 10469769244))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10624abc5590b55 0x15b24acc4370a4a 0x15ba4adc36106ce 0xe1a4aec1d103ae) (w 0x10b4213495f8776 0x10ac1da842692c3 0x25963c6873c92c7 0x24aa341c78d0d05)) (q (w 0x1f7a4b3c9250afe 0x4ec0cb4969897a 0x14840dd896b8696 0x25b648e882f117e) (w 0x1b524b7c43f084d 0x25a449246d58cd2 0x49418c4969928e 0x25ce3bd877892e3))) (q (q (w 0x4ec45949758da2 0x25e61a4886e92ef 0x25ee04980810f45 0x1de44bec77b0e59) (w 0x18944c0c53f12ff 0x6ec293853e9307 0x261e2bf8620930b 0x19324c4c6830e51)) (q (w 0x1a24333898b8f2a 0x19ac3c5864c931b 0x1dda4c8c777131f 0x1de431249938f1a) (w 0x1e3439449958cc6 0x26663c6878a932f 0x14fc4cdc64d0e52 0x267e4b28776933b)))) (q (q (q (w 0x1d0a4d0c78d0d7d 0x26962b989a38cca 0x261a4ccc9990eed 0x264c35849a79322) (w 0x26a61ef84e49327 0x1d6a4d5c9910c45 0xe1a4d6c78b0f1a 0xd221fc43f0882)) (q (w 0x1a2a1dfc423077e 0x1dd43aa44238cd2 0x16ae1b985ab0dba 0x1e5a345c23104ad) (w 0x10aa3aac64d0cd2 0x8c440b49af8712 0x25412949b19026 0x26d607d81ac9367))) (q (q (w 0x22324dbc09504a9 0x23fa4dcc3470692 0x24424ddc5210a46 0x26ee4dd89010a52) (w 0x6ec4dec13b0331 0x27060dd87b2937f 0x5a4e1c34710e1 0x1a9a4e2c1dd04fa)) (q (w 0x9b434686a78efe 0xb6c15c49c783c2 0x17c419386369393 0x25c618f89709397) (w 0xd440dc80df0335 0x9041218642939b 0x27464d086cc939f 0x1ff43fc83df100d))))) (q (q (q (q (w 0x27563ba86dc93a7 0x275e28483730e42 0x27663c287870e55 0x22524edc33d0631) (w 0x6aa4eec1a901fa 0x212c00b49df812a 0x278e04489e19192 0x279643780951125)) (q (w 0x20e44f3c089002d 0x222a4f4c86f1122 0x279e43688e913ce 0x1b4c4f5c7310e5d) (w 0x1bd63af86f493db 0x1ad237bc7310ded 0x262429e49ef8cc6 0x1e143c386ce93e3))) (q (q (w 0x27d6294882093e7 0x27de0a88155002d 0x1ca44fcc78d0e29 0x27f633386c493f7) (w 0x1a144ffc7870d81 0x27f64fe871c9403 0x22ac41e89f71161 0x2334427801693ef)) (q (w 0x55c0a78153109f 0x27e43c149f793ee 0x281628b892c9407 0x23a643688e9002d) (w 0x281e42988d1002d 0x20f6455883d002d 0x1b8a504c1470292 0x282e34b83730cbe)))) (q (q (q (w 0x1aea506c7910c99 0xf6c27447558eaa 0x22c4774a0f8a26 0x22c00b4a11940e) (w 0x148c464884b11d6 0x14bc4804a119422 0x28465088a138a4a 0x2856477809510f9)) (q (w 0x148c475809510f1 0xf840314a17942a 0x23aa031c8ef140e 0x59a50cc81d0a62) (w 0x207a50dc011002a 0x286650c85330a5e 0xe1c42cc859002d 0x287e0af8016943b))) (q (q (w 0x28861b5836d09c9 0xaf2511c78d0d61 0x24ac44c86251326 0x25d64ba8624944b) (w 0x1ae2513ca230d99 0x158c32046b98cce 0x1dec3844a298ac2 0x1c12516c6871457)) (q (w 0x28c63bb8a2f8f1a 0xafa519c9ef0d0d 0x5a35cc6890d72 0x1bca41cc8911072) (w 0xb6c48646f39456 0xe1a51bc895146b 0x12b44524a398a26 0x1ca251dc899112a)))))) (q (q (q (q (q (w 0x1e1c3c24a3d945e 0x199e3338688947f 0x2264344c2db1255 0x1af43c0868e9483) (w 0x2540d746bd83c2 0x291604581aa9487 0x1a4c13786590d51 0x241442581f48cb3)) (q (w 0x292636c8372948f 0x21b64a0886d03e9 0x197e0f0865f0d2d 0xa461b982910dc6) (w 0x139a34bc3491029 0x2240d54a4b8182 0x293e07b81a8949b 0x148c4114a5182b2))) (q (q (w 0x5840d74a538a62 0x22cc29188ae94ab 0x22c044887694af 0x5740ac884e94b3) (w 0x8c41274a5b82c2 0x297e04481ae94bb 0xd2444c4a6182ba 0x2996103825494c7)) (q (w 0x1bba533c5230a79 0x29ae3948a698f1a 0x1c1c38bc7870e2d 0x35a537c4d714db) (w 0x35e15384870302 0x207a0c0c3690749 0x14b447f42a793ea 0x1392153c2a70a62)))) (q (q (q (w 0x81c12b448787c2 0x2514227891693eb 0xc94191880c94e3 0x22e4191880494e7) (w 0x202419188bc94eb 0x1fbc197888a94ef 0x201c197894e94f3 0x29f61a5881294f7)) (q (w 0xb9253fc57f0ae1 0x5a172c93b0d7a 0x5a35ec83510ea 0x207a423c8c5108e) (w 0x2a0652989010a4e 0x20b4541c5451055 0x2a1e2a28926950b 0x2a263ff812d1221))) (q (q (w 0x234545c22f04a5 0x8360ec820c951b 0x66a3cac7310f29 0xe142634a8f931a) (w 0x19943ae4a9186fe 0x21e425688888ebb 0x24b427e89109527 0x9142cf4a958ffe)) (q (w 0x101c2dc4a978482 0xe042214a998ac2 0x259c2e14a9b86fa 0x19ac494875b0c22) (w 0xaf451286b10bca 0x7dc164889901ca 0xb4c32584b304aa 0x23bc04a85a51256))))) (q (q (q (q (w 0x2a76529852f0a46 0x1ddc3a5c78d0e95 0x3ec07b8a1e953f 0x1eca50fc1ad0356) (w 0x10a2550ca1f0392 0x2a844dd4aa38746 0x2a9642988d11543 0x83a553c57904a9)) (q (w 0x95410882c90066 0x10b42148aa710a6 0x25455287d9153a 0x294c297852311de) (w 0x294e2918927125a 0xbe617d81eb05f1 0xbee2918a5310f9 0x188a3b2c77b0ec9))) (q (q (w 0x1e343b04a5392ce 0x2a9617d8900953b 0x1e72554c1c50351 0x44c17c4aab810e) (w 0xb2e0d781ab0596 0x95217cc2770631 0x169431d4aad8592 0x1b3c3308785155f)) (q (w 0x29cc0e0850706ba 0x5840a68a570ff6 0x192c4dd890f1212 0xbee55282fb05a6) (w 0x2a94558c525142d 0xd72165c2fb0596 0xcbc17dc63913e6 0x15fc2e149f38a0e)))) (q (q (q (w 0x192c0e089f2954b 0xb2e1658a8093e7 0x1aca559c74b0f05 0x147a55ac7630f0e) (w 0xde451084ed029a 0x2ade1b5836d06ee 0x1e2255cc7770c4d 0x1de63bc86390cc6)) (q (w 0x1e2648386111215 0x2aee14c82a10631 0x21f255ec22504a5 0x2b060fb8abf84aa) (w 0x16442b983c5135d 0x1984332874d0e86 0x2b0415e86b30d6e 0xd72561c64b0b4a))) (q (q (w 0x22cc33583250d9a 0x15cc0b081b10e7a 0x36424d81af035a 0x23bc2a28ac11586) (w 0x249c44c89251252 0xb4c3258523125a 0x284c305860d0c1e 0x2b0e1658a811376)) (q (w 0xd74562c9d10611 0x295c1928265158f 0x6b409281610362 0x2a044dd864b035e) (w 0x70c50f87d49593 0xa0250fc84b0362 0x58455d8319017e 0x212c18f8325115e))))))) (q (q (q (q (q (q (w 0x2b3612a88789597 0x1ac415e8acf83ee 0x2b2c1ae86cd0cd6 0x225456480d9143e) (w 0x2b0c4858901121e 0x182c30782d30c96 0xb2c54089bb156e 0x174c24a85728597)) (q (w 0x198433287630e86 0x8ea35bc6b30d6e 0x1d0e18c831d0482 0x284c5408a170595) (w 0x2b0e3bf864e8597 0x2b260f080030d1a 0x1892565c5e70c49 0x17944174ad1897a))) (q (q (w 0x2b563c3876295a7 0x2a045588a131429 0x189424882ba942b 0x19ac33087770d66) (w 0x124632587610ec6 0x122c15d89930c49 0x192c24885d1092e 0x12465588a808917)) (q (w 0x241c2f2860d1219 0x15ca4c9c789121e 0x96424a82d103ee 0x1cf43b085cf0b9a) (w 0x173c55a82be892b 0x1e1c39f4ab18c96 0x126c2e985730ec6 0x1adc15f4497892e)))) (q (q (q (w 0x1d8e1e080448d6f 0x243456bc60d120d 0x2b6e16d894c95b3 0x242a569cad31061) (w 0x2b7e4868add8c16 0x2b8644a86131215 0x193e328864f0005 0x1854328c3b50301)) (q (w 0xf84083842b084e 0x5a571c005001a 0x2b7a572c1030202 0xaf415f82dd04ca) (w 0x19ac35882ba95cf 0x2b8e57181ae95d3 0x292e0ad8a4b035d 0x1742571c15f15c5))) (q (q (w 0x71c3d94aeb8bca 0x1b341ae832f0ffe 0xb6415e86b10cd6 0x6c40d780d90c96) (w 0x2a044dd81610356 0x10ac328842695db 0x3ec50383e10ca3 0x2bb43ec8aef81ee)) (q (w 0x2a044dd8161035e 0x2a02576ca1311de 0x1ffa550c8531542 0x6c40de81ab029a) (w 0x1ac433586cd06ba 0x1f6416c80e5057a 0x2bb445983251542 0x2a044dd864b1582))))) (q (q (q (q (w 0x28542b288991202 0x24b454089bb156e 0x2bb62d286369543 0xd7436786610f0a) (w 0xc640d5831f0362 0x96413288b302c2 0x24ac52085e50916 0x2494308860d1252)) (q (w 0x285432588991542 0x249c4968a811376 0x2b8c5724aa19202 0xc945764ae581fa) (w 0x58433588b30f06 0x151457281af092a 0x24ac49489250bca 0x2a8430786130c2a))) (q (q (w 0x24b4493890111de 0x284c50a82cb10a6 0xb2e54089bb156e 0x1f5424ac1c90f5d) (w 0x6b42f289f305c6 0x183c5728ae1121a 0x27ce291884b055a 0x2a8610e825310f1)) (q (w 0x2bc632586bf0616 0x2bc43358783155d 0x295c3fd8507064a 0x24240928161029a) (w 0x28541658523121e 0x147a578c9bb1502 0x13a42028af388f6 0x27841f0842709da)))) (q (q (q (w 0x6bc0e280fb01ee 0x2b3c5734af58356 0x1b3433586b1159f 0xb64325832506ba) (w 0x1b3418f835c95cf 0x1ac405f866b0632 0x7dc01782bd020e 0x2bde12a80d90c96)) (q (w 0xb6457388af10f2 0x2b9444a8af50faa 0x287c57881af01b2 0x148c425890f11d6) (w 0x26ec5408ab70596 0x95a165ca151426 0x1f9250fc1d903b6 0xc2a573c2d905b6))) (q (q (w 0x192c192835d13a2 0x2bc616d886e93a3 0x18d257ac16109cd 0x16942c84af98b4a) (w 0x2bf620585b895f7 0x18ea334c6690d8d 0x141c194859b0b46 0x241448787fb0a9e)) (q (w 0x1b1e291842b0746 0x23aa57fc5e50c71 0x56c0a680170d8e 0x148c29282cb156e) (w 0x1b1e4dd85c51502 0x2c0628383290c71 0x1b1c4dd83df11d5 0x148c29282cb00ba)))))) (q (q (q (q (q (w 0x1afc335878303b6 0x24142a7859a8d8f 0x2b642b288eb07be 0x2c0431d85e50b46) (w 0x148c29285070652 0xb643ea4b038b8a 0x2c1e0d581c5160b 0x2c1c3fd8b03121d)) (q (w 0x2a0429182cb156e 0x6bc06c82bb1376 0x76c540864b0d8e 0x1afc335878304ca) (w 0x1ace36086610d66 0x166a363c2db11f5 0x12443594b038a86 0x1ace16e8ad08923))) (q (q (w 0x12441838325121d 0x874291864b04ca 0x10942ba854e8923 0x147c20584050b36) (w 0x31c0d4831902fe 0x13a423d84650182 0x22bc1ef816109da 0x26ec48288c911d6)) (q (w 0x2a0429185250596 0x76c2e2849115a3 0x1fec04a89f28923 0x243c02e814d046e) (w 0x166c1218ad105fe 0x76c44a86150a9e 0x2adc47583df120a 0x148c2928a810b8a)))) (q (q (q (w 0x27ce16584911376 0x340808a43046d 0x13b4274847b08ca 0x153c2cd824313e6) (w 0x22541ef82ff0c2a 0x2adc48288eb15a2 0xb2c2e284911376 0x76c54085230a4a)) (q (w 0x166c1218afc8923 0xf7c27684e90bb6 0x2c0c2b649f38596 0x2c0431d861b0b46) (w 0x1ca43c1873f0a82 0x6b433586610362 0xc421686bf0d82 0x10ac213830b0712))) (q (q (w 0x1fec04885070652 0x56c0a68a5713c2 0x27cc092816100ba 0x243c475890b07be) (w 0x1494165864b120a 0x2b7c3c4821d1502 0x12464dd85230922 0x21941ef854f0b41)) (q (w 0x21e2330c8f91272 0x244215803304ae 0x13b40ad815f13c2 0x23ac1ef85a10bb6) (w 0x15944dd8ab70cc2 0x148c29282cb0f12 0x18d2330c4911502 0x19ac274878309de))))) (q (q (q (q (w 0x173c508876102b6 0x225421582650122 0x159430a85751326 0x167c2a1854f0b46) (w 0x23ac56883df0b42 0xb2c482884b121e 0x171424885230a4a 0x12465408ab70cc2)) (q (w 0x19860ef855d0a9d 0x26ea35fc0910359 0x17c2d044918922 0x284c477476180ba) (w 0x90c54c499387be 0x109c54cc5a10b36 0x284c47783df0122 0xb2c30986150cc2))) (q (q (w 0x2ade4dd849111a2 0x23bc568c3df0855 0xb2c0d180311426 0x26ec0ad815f140e) (w 0x274449641a38922 0x21f24e8c4910362 0x1a244e8821d04ae 0xe8c54c854f0c16)) (q (w 0xf7c21584270066 0x23441658a1311de 0x22cc4dd892310a6 0x6b42488ab71132) (w 0x68c50988ef0122 0x5840ad815f140e 0x2a0409289bb0922 0x16402d85a08347)))) (q (q (q (w 0x9942f2848a93a3 0x183444c892b0d12 0xc742a788b30c2a 0x248c42988d10b42) (w 0x24a40638901125a 0xb2c1ef84ed08c2 0x23bc0488a110346 0x12444dd8a811426)) (q (w 0x166c2ba84249533 0x5fc28f840b080a 0x122c13288b30632 0x226449586890bca) (w 0x240449686150c1a 0x24a422f80c709d2 0x13b406081a908c2 0x28444dd82cb07be))) (q (q (w 0x124450988ef0122 0xc6255bca810346 0x102c11b851f02fe 0x2adc330859b0486) (w 0x31c22f81a91532 0x13b427484610182 0x2441ef808b1422 0x284c54088ef012a)) (q (w 0x124442988d10596 0x23ba22fc1a31376 0x304509846513e6 0x124449188d1035e) (w 0x13b4274847b08be 0x119228fc9bb0346 0x147c06085a10bb6 0xb2c27684e908f6)))))))) (q (q (q (q (q (q (q (w 0x6bc4dd849111a2 0x264c0d1845f1502 0x68e16584911376 0xb2e477852311d5) (w 0x117e50989bb07be 0x189a248c0830f59 0x178c320451f8afe 0x27ce10e82569327)) (q (w 0x2b1a54cc03304a9 0x147255bc64b0646 0x94a28ec647090a 0x14743214ac78462) (w 0x178c18f86448a3b 0x2ade1328ab695fb 0x2c0644c860f1255 0x239a581c60f1129))) (q (q (w 0x9942e94b0785b6 0x1834305854e9613 0x184c30a854e9617 0x285e2078a168a9f) (w 0x58400b8a99046d 0x7242748a4b15c6 0x16b41c384430a1e 0x166c0ed85610b5e)) (q (w 0x109c1da83690b42 0x143c51c4ae38856 0x176c586c4e51473 0x2c2c2a785750c2e) (w 0xda457181df0aba 0x285c2158427076a 0x15d64dd845f0346 0x15d4165ca130595)))) (q (q (q (w 0x148c50345759502 0xb2a2edc03113c2 0x57c0ad85db0856 0x117c54081ab035a) (w 0x6a250bc5751376 0x56c2768ae38182 0x117c16580911422 0x2a0450b85751376)) (q (w 0x15d62db864288bf 0x264e2e685a31325 0x1acc27785e30c89 0x12f439487770a82) (w 0x1ace0b184e68a83 0x94a3afc75f0ea1 0x9041294a118486 0x2c3e5088647142f))) (q (q (w 0x20d2588c02f04a9 0x2afa41ac017143e 0x9941844a1f8066 0x190412285b69627) (w 0x1e1c3a64b158c8a 0x27840198acc8e9b 0x28e452584e902be 0x26ec54081a3120a)) (q (w 0x10ac21383b506d2 0x287c00b4b178596 0x28e452584e902be 0x2c5c29188531246) (w 0x10ac2138369076a 0xb2c4dd8a810346 0x178414d827e943f 0x148c55f4b178c8a))))) (q (q (q (q (w 0x2c5e3098b16957f 0x1cf415e849b0ae1 0x188c3bb866b0d62 0x1a2458b85e312ce) (w 0x7dc01781af09c6 0x5c0d1864b157e 0x26ec1f08a811496 0x24ac30988990596)) (q (w 0x117c491854d0c16 0x249450f836b10a6 0x16da24dc5230c22 0x17543a18641161e) (w 0x126c0b084e70bbe 0xf6c540845f0346 0x214c4dd8a1f07c2 0x126e16585231246))) (q (q (w 0x1914320833b0b6d 0x584273846508fa 0x68a39eca4b1246 0x26ec50f83db162a) (w 0x2afe165845f1246 0x122a58ac47d08c9 0x2c3c43e448b84ca 0x21f258bc3430346)) (q (w 0x191c508c5b71422 0x5344918603162e 0x1cf455f8b1509ce 0x68c22f82cb07b6) (w 0xdac525849b0a46 0x180e54089bb143e 0x26ec50f83db1421 0x284622f89230596)))) (q (q (q (w 0x2b042a284971561 0x1834580892504ca 0x191c15486070c32 0x2afc2f186031422) (w 0x126c494873d14ae 0xf6c1b58a810346 0x248c4dd82cb143e 0x125e22f8523124e)) (q (w 0x1f642598ac11449 0x178c06c864b15de 0x2b9444c86891256 0xb2c1b58853035e) (w 0x26ec50f849709c2 0x24a224dc5231502 0x1a2424d86110916 0x6bc57288991256))) (q (q (w 0xdac429849709c2 0xb2c4dd8a81143e 0x122e2f18a570a46 0x9942a28ac11561) (w 0x183430589251252 0x117c49385e30916 0x6bc572889901b2 0xdac429849709c2)) (q (w 0xb2c4dd8a81143e 0x1ada245ca570a46 0x24a413285451582 0x192c306860b124a) (w 0x226406c845f124e 0x125c27081af15ca 0x2a0450f836b10a6 0x295c29182cb1376)))))) (q (q (q (q (q (w 0x7bc14d85748937 0xf6c22f80bf04fe 0x6bc57281a31246 0x148c429849709c2) (w 0x26ec5408a1f06d6 0x178213fc48b0596 0x7322bac6110a9a 0x15ec0178a0701ee)) (q (w 0x6ac1f08551077a 0x185c1cf84290882 0x1374245827f0aea 0x6bc572849b08be) (w 0xb2c540885309c2 0xdac29189231472 0x68c24b8517143e 0x90c2db427f9376))) (q (q (w 0xf6c22f863f0636 0x68c29189230596 0x26ec50f849709c2 0x11040e6448b84fe) (w 0x18c2ed80fb0852 0x28e4509830f017e 0x6ac1b585231246 0x1ac54084e1035e)) (q (w 0xf841ed827f0676 0x125c28b82cb143e 0x15ea031c9bb0346 0x11040e68aef0406) (w 0x73224dc421077a 0x176c1dc80f7013e 0x15d42a8849b0852 0x1ac0fa80630e86)))) (q (q (q (w 0x117c321833b066e 0x214c16583e107b6 0x248c51c851709ba 0x6ac0d1836b0a46) (w 0x287c24b84e1035e 0x122c13f8a811376 0x2fc14f828080c7 0x18c31e83190bae)) (q (w 0x13840d78ae504fe 0x68c2918853092e 0xdac16589bb1502 0x95411d4063943e) (w 0x2ba42a0406b83de 0x17143058adf146a 0x1f54216806b0502 0x176c07d802f0852))) (q (q (w 0xc6c12c80bf002e 0x117c0d1864b0632 0x6ac0d8890107c2 0x6bc572889501b2) (w 0x287c1b5884b02c2 0x18c16589bb1502 0x7342208a3880d7 0x3ec21484e7013f)) (q (w 0xa0400b85db0bbe 0x6ac48283e1017e 0x212c0b081af15ca 0x2a0450f836b00c6) (w 0xcf419b82cb1376 0x5a035c1a300d6 0x2bda13fc0fb01ee 0x1ac3a1827f160a))))) (q (q (q (q (w 0x6bc0d88ae5112a 0x2a0422f81610356 0xb2c50f83e106d6 0x1ae031884b1376) (w 0x139c32285d51629 0xc8c3fd85171496 0x19ac366835d063e 0x192c5828acf0d62)) (q (w 0x3640358a570346 0x9fc3ea8ae5112a 0x26ec16583e11096 0x6c40318a1f06d6) (w 0x165a13fca810356 0x151456f448b8a8a 0xbc566449795b2 0x2a0413f815b002e))) (q (q (w 0xb2c50f83e106d6 0x9fe031884b1376 0x9545878201148d 0x168c32082a910f2) (w 0x1b0c33287510b2a 0x2a84325831f0616 0xf84425815b002e 0x26ec27082cb06d6)) (q (w 0x2a0413f81af024a 0x18c484806b14ae 0x68c50f83c508be 0x126e191830a8597) (w 0x16543a886650d86 0x2a8416586470b46 0x4940a684e10ff6 0x1ac52b827f035e)))) (q (q (q (w 0x287c1e280631212 0x117c0d1864b1376 0x19a418340639502 0x198c35a82b880d7) (w 0x18e50a80628347 0x191a13fc0850399 0xdb427642cb890a 0x1dfc37e445f86d6)) (q (w 0x1e8a2a0c6d909bb 0x18922bac095010a 0x1dfc37545db8bc6 0xdcc1ea86d90bbf) (w 0x198e2f288fc8c07 0x199604880950d79 0xd12344c0911369 0x1dec3a046b183d2))) (q (q (w 0x1ade24083868d6b 0xbf2361c095084d 0x12cc31242fd83d2 0x1bf62be821a8dd7) (w 0x95a39ec9930b21 0x1d7c2ca47438466 0x212e04a842a8ea3 0x1f1e3e887c7002d)) (q (w 0x19ae33587830c75 0xdcc0018ac30db1 0x96c1318ac88db3 0x18f4154860890a7) (w 0x78e0f180168c13 0x6aa4c9c3bd070d 0x9e418e49b580ee 0x282e50581e09377))))))) (q (q (q (q (q (q (w 0x1fea508c4830c81 0xd12509c8ff0262 0x1532154c63d0552 0x304083454d8aba) (w 0x28561ef84248c7b 0x139a32cc65903c1 0x65a50fc4ed07fe 0x1892512c53101c2)) (q (w 0x17944ccc64d1332 0x295e4cd853a946b 0x1354540c7170f1d 0x148427a8aa18c9a) (w 0xf1c1e786d89563 0x139402f83e8957f 0x28cc0cd4ac189ce 0xcbc1ae4ac38576))) (q (q (w 0xa7c2ec8606959b 0x25d64ba835c959f 0x174a572c1610631 0x1c52574c597060a) (w 0x14fa335c4d50cd6 0x1bea38ac4a1147a 0x10f621e837313aa 0x1bee22884470db1)) (q (w 0x27561e6812d09b1 0x65a577c9890a7d 0x189a57bc34f0256 0x26062bf84bd1302) (w 0x2c06224825d1415 0x109a582c4f509b1 0x14ea58bc05f00ae 0x1bb258cc4d713f6)))) (q (q (q (w 0xc1eb865d0d96 0x2c7617186269637 0x16b61ee85ad0b35 0x78258fc1c90359) (w 0xd6431d46958d2a 0x10ec2e14b218a7a 0xa4c1ae45818b02 0x2c960a681aa9647)) (q (w 0x6923aac7550575 0x1062593c0770392 0x21c2594c53f14d6 0x26340cb4b2b8632) (w 0x2cbe59387a2965b 0x1e3428fc7770a3d 0xaea598c4a10e0a 0x15fc2b64b339466))) (q (q (w 0x2cde1a482ba966b 0x1c26384897d0a75 0x170a4becaef032d 0x7043f74aef886e) (w 0x2cee219853e9673 0x14fa59ec4bd0a75 0x1e2c3c68729086e 0x1c9c34e4b3f8c9a)) (q (w 0x15cc00181fb0cb6 0x1dec3a08b349683 0x1c323a0c64d0f22 0x12843bdc64d0f2a) (w 0x1e563c7864c8f23 0x1fba5a1c50714ad 0x13dc4458b45867a 0x13d452b4b4789ea))))) (q (q (q (q (w 0x2d2e0dd88129693 0x19343c287870f1d 0x14f23c7c6350f0b 0x1b8c1b94b4d886e) (w 0x2d3e1a8886e8dc7 0x6a25a8c07b0f45 0x265c29c4b538362 0x1cc438649978f16)) (q (w 0x3c41a887908e1b 0xc3433487968f23 0x2a4c43e4b558c9a 0x1ddc578862696af) (w 0x2d6e0d4881296b3 0x1d5235dc6d70d75 0x295a16ec0e505ba 0xb42124b5d8386))) (q (q (w 0x1e4c326402d884e 0x2d663c68b588f27 0xe925afc0851025 0x2d2a1d2c425005a) (w 0x1e2a5b0c7a3010a 0x65a5acc64d16b2 0x26b43264b6381e2 0x1cb4515849e935b)) (q (w 0x1b7636e837296cb 0x1e525b3c57d0b85 0xc2c360c6c10f0e 0x1ca40dd853c96d3) (w 0x1e2e326878b0f1a 0x270a5b5c01d0ae5 0x13625b6ca7d02c2 0x28f429c4b6f8276)))) (q (q (q (w 0x1b841b94b718942 0x2dce4bf86208dc3 0x19325bac1b50a75 0x2d144384997932e) (w 0x2afa5a2c13b025a 0x160c0108451088e 0x15b42b98419093a 0x1e343a286ef0e0a)) (q (w 0x2dc439787290e62 0xdca377c3910a72 0x1cc438e45418a82 0x1c760b284ec8e0b) (w 0x220a397c0f10575 0x269c44147418e82 0x122606a84888f1b 0x204a360c6c10611))) (q (q (w 0x2d842134b4f969e 0x193454084d696ef 0x2de61c884189503 0x18825bdc39112b1) (w 0x10b429f4b7d8afa 0x2e06171897496ff 0x1532330c36f0cc1 0x774141454d83be)) (q (w 0x82e0ec820a8507 0x181a231c36d08c5 0x77c2a846078ac6 0xa060ee82808aa3) (w 0x8e211bc1db046d 0x76c11e423983b6 0x8ee0ed823a847b 0x11921f3c36b07cd)))))) (q (q (q (q (q (w 0xdb4233446586da 0x83e0ec820e88cf 0x1812142c1dd0509 0x76c11f46058ac6) (w 0xfae1b583ea847f 0xfa22dbc5610b6d 0xdac1f643e986d6 0x162e2af858a87db)) (q (w 0x16ca2dcc5610b71 0x15842da45b38ac2 0x199604586648b6b 0x2c2a58ac36d1629) (w 0x77c2a74b0b83be 0x2b3e2b18ace8a9f 0x88a242c4850c11 0x156c2fb422383a6))) (q (q (w 0xe761b0839c8bef 0xf5a1ecc36307b1 0xd8c1ea43d786c6 0x161e2ab858687ab) (w 0x17d22fcc55b0bf1 0x75413745f58ab6 0x9b60ea826c84df 0x7ea135c1d504d5)) (q (w 0xd9422d41fb83a2 0x115e1b2845688b7 0x88222cc36508b1 0x7440fe422183a6) (w 0xe6e1b0839a83fb 0x15221ccc3610731 0x75c2a3454983ae 0x152e0eb854a8a8f)))) (q (q (q (w 0x25aa304c5271399 0x2243a1496b8a5a 0x27362908b048e87 0x27221dfc3a1077d) (w 0xd445b149c98692 0x26fe29389be960b 0xb924e3c1d5138d 0xd8c58d42e590ce)) (q (w 0x2b0e1a88ac29637 0x2afa38ac5230e29 0x14945944abf86c6 0x2d262908b489653) (w 0x2dc237dc3650df5 0x149c4be4b638a46 0x2c662908b1892fb 0x1bba580c3651601))) (q (q (w 0x196c00146ef895a 0x197632e80028cb7 0xa329c6530005 0x195c00146558caa) (w 0x195e34681e08007 0x782346c68f03c1 0x1a4c0f0468f8d22 0xa5e357829683c3)) (q (w 0xdca348c6db06e5 0x1e5c32643738dbe 0xa5e3c382968c9b 0x19ea340c7310d01) (w 0x1dfc39a467b8dae 0x1abe3bf86e48d27 0x19d2336c77f0cd9 0x1dfc34c46758efe))))) (q (q (q (q (w 0x1a7e3bf869e8d33 0x1a32329c7810ca5 0x1e04348468d8f02 0x1b5e3ba876c8d23) (w 0x1a3a32ac7750ca9 0x1dd436e468f8eea 0x1b763ac87368db7 0x782001c7590005)) (q (w 0x1d641b941e18eb2 0x1b7e393870086e7 0x1b8232dc7270cb5 0x1b2c33946e18e4e) (w 0x1a9636586a48ce7 0x1972356c6cb0d59 0x76400b465d8d96 0x79e0f3801683b3))) (q (q (w 0x5a0efc1df002d 0x76c00b41cf839e 0x7760ee801683b7 0x5a0f2c1e5002d) (w 0x215c00b46cb9082 0x1c0640880168dcb 0x5a393c85d002d 0x1fb400b473190ca)) (q (w 0x1cde43480168e6b 0x5a3acc861002d 0x240fa40178f42 0x3e00781f48013) (w 0x7d2009c01303e9 0xd9c2a441f59086 0x151e1b385468a93 0x15222a5c3670a95)))) (q (q (q (w 0x15542a345498aaa 0x152e2aa854a8a8f 0x15323b6c8d710b1 0x15742a8477586de) (w 0x1dfe1b78b0a8aa3 0x2b3a2a7c36f0a9d 0x158c242478188fa 0x77e1b781de890b)) (q (w 0x1b2a0e7c83f039d 0x235437246cb86be 0x7d646b81f48dcb 0x1c9a380c81b0e01) (w 0x238c398472791b6 0x1cd63fb87348e63 0x1d6239bc8e70e6d 0x1eac00b475991be))) (q (q (w 0x1e1e2988b04802f 0x1e423cbc34f137d 0x75458047918a62 0x1bbe29786ee8f43) (w 0x1b823f6c62f0b85 0x107a408c4b10952 0x1bd426d84a30326 0x28343c987171456)) (q (w 0xf345bc48418f2a 0x18dc1aa86229087 0x1e544c78a3f0eee 0x3c00481dc90af) (w 0x21764c7851e90b3 0x282a430c32306b9 0x9041a24865875e 0x26fe4c786cc90d3))))))))) (q (q (q (q (q (q (q (q (w 0x107a567c65b0d55 0x4b43c34b018de6 0x2c2e53684da960b 0x2dc63c9875f15f5) (w 0x16da5bcc1991025 0x22125c1c645048a 0x3a432e4b7196e2 0x2e1e0cd8b8581de)) (q (w 0x2e261c9838b0db1 0x2e2e081810103bd 0x1c0a4d6c9ad0b85 0x2435e4b8d8cba) (w 0x69a5c7c00f0026 0x1c0b54b9181b2 0x2e5622284e69727 0x2e6624f8b97824a))) (q (q (w 0x135a5cdc4771415 0xf343354a039406 0x26fc1ae466b8b4a 0x17342c78634937f) (w 0x1af22c7ca3f09aa 0x166a5cec1030202 0x11f43224b9f8b46 0x2e8619e864488fb)) (q (w 0x16845d1c2430b71 0x39424f4ba58b36 0x2ea601581d8974f 0x2eae20d804b09b5) (w 0x18925d6c61510dd 0x13f419787798ef2 0x1b843a34baf8bca 0x2ece0748abe9763)))) (q (q (q (w 0x6b25dac75f0e15 0x2a7c57d4bb780fa 0x2a7e2f28545130e 0x138c58b802d0d79) (w 0x2c5e06c81ac89c7 0x17944454bb980da 0x2ef62d48a0a9777 0x2ee620e8bb90941)) (q (w 0x2efe0af815b0d79 0x19025e0c5a50b85 0x2f0e2ff8b839706 0x2f1632e86e90735) (w 0x13925e3c5ff0c81 0x128c20c8445078a 0x28344c58a2b0dee 0x2e961ef8ba49793))) (q (q (w 0x15b25e5c1250f0d 0x96418c4bcd8722 0x1b420f4bcf824a 0x2e3e4408b8e97a3) (w 0x6b222cc54108b1 0x3cc2198abf17a2 0x2ee4228844701b2 0x1bdc409849d0942)) (q (w 0x28344c587911456 0x21e41c8883310fe 0x184c308886f1106 0x2ee643d8877110e) (w 0x2eae55f8bab0cb9 0x14e2550c3cd1541 0x27ac24e84d50822 0x1e544c58a2b0e2e))))) (q (q (q (q (w 0x7c1ce4bd1941a 0x2f562f4869497a7 0x2eaa4cbc437132d 0x1b8c30a886f01d6) (w 0xe441c583931106 0x21e4227849d093e 0x20cc439887f086e 0x283451584f109e6)) (q (w 0x262c37b87950e2e 0x2f425d5c87710fa 0x2eac4cb4bd1889e 0x21ec43b887d1772) (w 0x146428d83869757 0x21f45498baa8a33 0x6ec0d688128a37 0x28462408a109757))) (q (q (w 0x146a5dcc1c306b9 0x1e8a28dc4cb081e 0x12f43f787c90396 0x6c429e853f09ee) (w 0x2f66549899697af 0x262c4f58bd70a35 0x106228dc889086e 0x17da5e9c41b17a6)) (q (w 0x2f5e31086270526 0x2f6e1fa83f30831 0x1064027801b0cb9 0x2b422d4bdd883a) (w 0x2f725efc49d0942 0xe2c24e84a108a6 0x142c39087250db6 0x204c0a681a697c3)))) (q (q (q (w 0x2f743814be38322 0x127425080ad08b6 0x2f9e20083e897cb 0x3640d8806d17c5) (w 0x2fa6159826a97c7 0x1f45f5c0c10d79 0x139c27481a900b6 0xa2434a4bed8356)) (q (w 0x1b8439c85470b9e 0x179451a86210b0a 0x2fbe50689730eca 0x2fc62e1862f0c41) (w 0x2fbc5f9c611110d 0x20cc439887f0b1a 0xd6c51a4bef9106 0x1a544e5822097eb))) (q (q (w 0x15245b8859307a2 0x2fbc44285a517ea 0x28fc3a6883310fe 0x1a842bf87390f2a) (w 0x2fc42c286db0dc2 0x21cc43f850309fe 0x1e4c3ae8a0d12e6 0x10dc4c589eb0a7e)) (q (w 0x21fc0e08be09397 0x2eb25f0c83310e6 0x2f8c24f85cb0576 0x14141f987ef0836) (w 0x21ec1ad899917c2 0x2834515864d0d76 0x262c4f5853f0dee 0x2a4c4e58bf3086e)))))) (q (q (q (q (q (w 0x272e28d888910f2 0x2f8636d87210a15 0x2f924e5c9cb1105 0x261c3a0849d0b8e) (w 0x21cc4e585650722 0x21e428d88891066 0x25cc51584371526 0x146e4c586f7141a)) (q (w 0x2fcc2e882b31759 0x11dc24f878d1332 0x28ac3b2851b08da 0x222443c8a93141a) (w 0x173405984568a37 0x13c1ec49cb8b9e 0x2721ecc41d0832 0xfec2d544038806))) (q (q (w 0x15fc5d6c5c30b57 0xfec1f9859097c7 0x1d2632f874897cb 0x18e44ecc9d90a75) (w 0xd744f6853a97df 0x15062a089ca93db 0x2be228dc51b17b1 0xa435e4af98bca)) (q (w 0x2fc607b86bc97b3 0xc625f9c1c90f45 0x14ea5fac6450bb2 0x10dc5944b6596ca) (w 0x2fe60ab831897ef 0x1fbc409850716e9 0xa025bac15702c2 0xc7418d8bfb8536)))) (q (q (q (w 0x27c64f8819697fb 0x8d45ffc1530635 0x300e06780c89803 0x301627480c508c9) (w 0x18e42f885ef1779 0x3bc55f4c078c76 0x302e1c8849c9813 0x21f2606c61d0c71)) (q (w 0x8b42dc451b8a36 0x304603e86bc981f 0x303e2d08c0f0b35 0x10c4609c5a90b85) (w 0x2f563708bd4982b 0x2e3a60bc3e909d1 0x2bf41ae4c198676 0x197c3b94c1b9332))) (q (q (w 0x299a60fc5f7183b 0x5343f74a6793d6 0x14f40368507034e 0x1bd44f580d9083a) (w 0xe443c9898b1792 0x18bc2c385c29843 0x139c2a384450b9a 0x53434987471842)) (q (w 0x1fbc52486e1038a 0x12ac28385030f92 0x14fc29e84af094e 0x262c3b2875d13d6) (w 0x21fc21b8a0d0f26 0x21f428d861910e6 0x221c445858d1026 0x69c07d8bea8e8f))))) (q (q (q (q (w 0xf141f2841b00da 0x1f240a684e709d2 0x6c40e081c30fde 0x2fae21b87930dea) (w 0x1d1e409887d0e8e 0x299e21b8a671315 0x144628a8511070d 0x6a4014807717e1)) (q (w 0x1fbc3d1814d0356 0x14560d888130382 0x166c2d0840b1745 0x12bc28a87c89747) (w 0x1d1c2778a67132e 0x1a84111451590fa 0x266c29e47478d1e 0x21e2533c4371337))) (q (q (w 0x183428d45158a2a 0xf642ef8a4897e3 0x12ac1c883f31843 0x308e238843716f6) (w 0x10dc29e853f10f2 0x1e4c4c586f513d6 0x21cc43f8bf11106 0x2fac4094c258b1a)) (q (w 0x299a5f5c87b184a 0x13bc28b87ef0382 0x21f428a8beb14cf 0x2ec42c3451590f6) (w 0xecc27f85031763 0x27ac2e1853d0a7e 0x2fae3c9898b0eba 0x6a4612c1c70f45)))) (q (q (q (w 0x16945f54c27829a 0x21fc2b284371853 0x221428d861910e6 0x18bc2c84c2b9116) (w 0x5340e38bec985b 0xf1461685cc97db 0x53427384e9088a 0x2d34616c5070fde)) (q (w 0x262c3b2874d13d6 0x220c2a28a0d0f2a 0x2214409887b1856 0x145443e88871116) (w 0x30402d8bd89857 0x309c27384e90356 0x6c44098b39029a 0x2ce643e887b1856))) (q (q (w 0x13a422283c50e79 0x183c437473d89ce 0x173a613c26517b3 0x21c4613830915fa) (w 0x1d3439e812502c2 0x28343ca876513fe 0x221c5f888830a8a 0x2ce443d851b110a)) (q (w 0x2c8257ec5151026 0x262c51f89eb0b4a 0x13bc21b88850f2a 0x13bc5a64b219116) (w 0x2c8259cc98b13d6 0x21f428a8afd14ce 0x3a4251451590f6 0x308c29e4a6788a6))))))) (q (q (q (q (q (q (w 0x2f2420e81910a7e 0x1e4c37a858d0722 0x2bf621b898b13d6 0x2c8626284c3070d) (w 0x21ec439887f15f9 0x220c28a887d10f2 0x10144af4afd97e2 0x13bc3c544818902)) (q (w 0x145457e887d086e 0x2bf660284e48f17 0x2a5e2d78a970c8d 0x21cc43f81bb17d5) (w 0xd725e4c5650c32 0x5442734beb864a 0x10dc2d28bc8980b 0x308e442851b1116))) (q (q (w 0x8842f682610b9d 0x20cc43f86a50cbe 0x13fc2f586348d4b 0x16042c986a50dc6) (w 0x2dc42d283d10792 0x1d6c2a2887310fe 0x28343b2898f0f06 0x220c44287950e9a)) (q (w 0x1a96443888b1846 0x308e3c5851510fa 0x1cf44378bcb10f1 0x262c333851b0c1e) (w 0x1e543a68a0d0eca 0x2fc444181bb0a8a 0x221428a887d110e 0x2f2e43d8c230f16)))) (q (q (q (w 0x145c3f781b51671 0x21ec3c58bcb0d4a 0x191228ac51510fa 0xa02352c601066e) (w 0x1e2e18b831b0186 0x1bc038865d0dd9 0xe44533841d07b2 0x195c34f822087b3)) (q (w 0x28343b285cc9673 0x16bc1a086469797 0x2f740758bd89847 0x128c29a84ab0dc6) (w 0x21fc2278391093a 0x13c4279883310e6 0xbcc01f8120984f 0x21f461388789857))) (q (q (w 0x262c38686f70a36 0x2fc444188870a2a 0x1b8c21b8bdc984f 0x12ac25380a9078e) (w 0x2f4426b84d50946 0x21cc43f844f0722 0x1c1438686f71066 0x145644385151316)) (q (w 0x21e25e8c601171d 0x2fc44418c270a2a 0xd045c7451590fa 0x13dc3f78645067e) (w 0x308c3f74bf189de 0x1362611c4ef09ee 0x302a613c53b13f6 0x30be3bd8c0b889e))))) (q (q (q (q (w 0x30c6205840109c9 0xe1a619c9eb0ea5 0x10dc5e04405880a 0x30d60b0831a9783) (w 0x26a61bc32d0cbd 0xa8460c4c3980ce 0x146c30585149833 0x2140e381aa8a2b)) (q (w 0x2e8c1c08afc8a37 0x4945ad4c3b974a 0x127c26b80d9031e 0x2d6e0d8870d0e0a) (w 0x295a301c0550c05 0x2de25adc98b16b6 0x2bf25bcc06d0cca 0x113c5ad4c3d87b6))) (q (q (w 0x30fe121823696b7 0x1af2620c5c10a79 0xf5a621c08100f6 0x17e21ebca490bbe) (w 0x177e2e685d3051a 0x6ec5b081ab1025 0x2e9a622c1250362 0x2f0c1c34ba7895e)) (q (w 0x30f61c08c3c9787 0x2f1e51c8bc7070d 0x31064c787291881 0xf5a623c0bf0631) (w 0x2ddc029853d0872 0x14f25bbc3c509ae 0x1c5c39484d7188a 0x145443b8795131e)))) (q (q (q (w 0x30ee1ef8c3a988b 0x1352624c4410f45 0x12ac253872916ee 0x1e545ad898f0e2e) (w 0x145443b887310fe 0x2dde2c68879089e 0x2ddc216844f1889 0x3cc2514b7790f2)) (q (w 0xf4c524864f072e 0x174c26a82670796 0x1d9438b84ab094e 0x28343ca8b5b1456) (w 0x113c5bb88850a8a 0x220c419887310fe 0x21e4307886f0c1a 0xc6431f8ba4872f))) (q (q (w 0x8dc0b184ed018e 0xdf402c86bd15fa 0xe94213802d06f6 0x16842cd824310ea) (w 0x1a240c04b5b87be 0x6ec220842b1026 0x6c43e487a316c2 0x1ca429c853d095e)) (q (w 0x21e428a8877131e 0xf7c5bbc60d085a 0x13a2622c51510ee 0x31145ad4c4b8a22) (w 0x1dfc306851510ee 0x221c1cb887b1102 0x1dbc2ef4b5b90fa 0x129c2b68373091a)))))) (q (q (q (q (q (w 0x311629e853b0b76 0xe245b08c410ad9 0x145443b8425084e 0x310650686b51106) (w 0x1fbc409851717d9 0x31140e081bb0f46 0x168c2d38bc7074e 0xf6c5b885911116)) (q (w 0x220443a8c41078a 0x145443b887310fe 0x1ad42a288790c32 0x1e543a68a0d0eca) (w 0x2214441898f0e52 0x31245e34c41910e 0x2dc42c8888b0b46 0x21d45bb83c507b6))) (q (q (w 0x151428a88771102 0x183444187950e9a 0x21ec5ad8c41110a 0x221c43e860d072e) (w 0x1274011839a872f 0x1e043244023893e 0x138e06284e28f03 0x2d6e1ef89a909d2)) (q (w 0x31424e8b79135d 0x26a42748445024a 0x25fc29d49af87be 0x10e42f38bd492ff) (w 0x21cc43f878d0876 0x1a44373478d9066 0x204c092819896ef 0x2f562e582ba978f)))) (q (q (q (w 0x189a620c0f10335 0x18545788c458b82 0x1ca43bb85390f1a 0x2a4c4448887131e) (w 0x271a1cbc87d072e 0xf14213478d8512 0x16ec1c4856c95e3 0x1dc42fa4c4d8852)) (q (w 0x7c1cd4c4f8dc2 0x10e421d8a0a98a3 0x6c406c8baa98a7 0x315660e85f49757) (w 0x315e230816309d9 0x193a4b7c3dd12dd 0x25aa62cc657015e 0x9f418e4c5b81e2))) (q (q (w 0x2d662bf8b5898bb 0x2a4c30886131106 0x317e305888910fa 0x26443134397872e) (w 0x1aa6354826a9323 0x1dc2630c2590ba5 0x4ec5954c638dc2 0x180a595c125168a)) (q (w 0x1d343ae85930b02 0x15143ca879316e2 0x169428a887310fe 0x31445474603910a) (w 0x2dc65068a2b0942 0x4dc2ca804f0331 0x2e145b84c51843e 0x10ec3718a490d5e))))) (q (q (q (q (w 0x2dc628184ff0a6a 0x10aa5c2c3b10ad9 0x1af46218c658746 0x198406281551536) (w 0xf7c61d84e915fa 0x2e5254dcb5b1352 0xe6c438849d16ea 0x29240008c510d5e)) (q (w 0x21fc29f843b16e2 0x13fc277883310e6 0xe5c27a887b0a06 0x1ca42d2851510fa) (w 0x262c3868667131e 0x2a4a000c7950e9a 0x220c00085351792 0x2a6c44286030b4a))) (q (q (w 0x13bc28a887710f2 0x13d443d850309fe 0x21f41cb85070fde 0x26ba000c88b110e) (w 0x1ccc3948423145e 0x2d6c216887d0a7e 0x145443b839709de 0x26be10f85968c07)) (q (w 0x2140e38b91093d 0x21dc4c587a30e1a 0x21e443d814d0a2a 0x13bc0a684e7088a) (w 0x1fbc000881310f6 0x222c1cb84f50a0e 0x2b546164a9b90fa 0x22142a287950e9a)))) (q (q (q (w 0x1fbc0a684e907be 0x13d443d84ef0a0e 0x145443b887d072e 0x14d42568c2896b7) (w 0x221443c8b5b1536 0x204c0a684e907be 0x21cc43f88870002 0x21ec28387ef09de)) (q (w 0x21f41cb888b09ea 0x3012000c51510ee 0xe242144a9b88c2 0x292462184dd17be) (w 0x21cc43f843b0f46 0x2a6c2e2850309fe 0x141c3f7851510ee 0x10b44c5870d09de))) (q (q (w 0x44c787290a7e 0x222c1cb84f510f6 0xf0a5adc87d10f2 0x16943ad8b671892) (w 0xe1c1d0803d131e 0xf6c22e88850d7a 0x13a427383df07c2 0x21dc445888110ea)) (q (w 0xc9c1364b678a2a 0x1974026830d0616 0x27fc07880e90332 0x262c3ca8b2d0cce) (w 0x1af440980190d5a 0x55c0aa814d10e2 0x1b8c3e48b67024a 0x129429a84ab095e)))))))) (q (q (q (q (q (q (q (w 0x171443c8a9b16b6 0x140c43d87ef0002 0x222c27a850709fe 0x21f4419887310fe) (w 0x2caa000c39709de 0x1824438886f04ee 0x61a304c199137a 0x1f245a280cf0396)) (q (w 0x21440986090332 0x1ddc310460980da 0x2cae5b9853e8d5b 0x310c0428bc70c11) (w 0x1dec24e460980da 0x1c343b4477b8712 0xe243048428968b 0x14fc24e842d0f46))) (q (q (w 0x262c39486670e1a 0x13bc28a8877131e 0xe5c27b87ef0002 0x221c43c844f10fa) (w 0x2f445f8460990f6 0x33c35e4b5b9846 0x714023811d0d12 0x36407988130cba)) (q (w 0x21bc25180eb01e2 0x2eb42ef860f0ace 0x1e543ad870d15aa 0x2d6c179898f1316) (w 0x145443b88330b1a 0x113c27b87ef0c5a 0x1b843b886e30002 0x13cc278887310fe)))) (q (q (q (w 0x2d6e441839710fa 0x15143ca8ad50bbd 0x18344418b5b110a 0x12bc37087c90ee2) (w 0x14d42568a930956 0x21e42278609094a 0x21fc43d84f309e2 0x18b41cb887d10e6)) (q (w 0x2a4a304c8870002 0x21f43018b5b8c1a 0x126a5b3c8790c12 0x56c409449b843e) (w 0x1b40928b790332 0x2dce216899c96e3 0x3bc438849b00e9 0x1af440981630332))) (q (q (w 0xe8c33984a1177e 0x10a43718be10712 0x2dc421683f50876 0x199c38689ff0a7e) (w 0x263c4c587950e52 0x112424384e7024a 0x21f4439887f088a 0x132c316839709de)) (q (w 0x145443b80010c12 0x221c5b3888510f2 0x1e8c0788b5e890f 0x21dc4c5870d093e) (w 0x10a430a886f0a2a 0x121c43c851510ee 0x2dcc24388790ef6 0x121e43e8b5b10fa))))) (q (q (q (q (w 0x2dc42c8842d1899 0x199c3a686b50a7e 0x262c3ca8a0d0e52 0xf144428545131e) (w 0x21f427284e71352 0x145443b839709de 0x221c24388830c12 0x1cf421684e28937)) (q (w 0x1ca43a68ad50a7e 0x22142a2898f0f2a 0x1824301887889c7 0x13bc43e849b09c6) (w 0x21dc3048001072e 0x221c24388830a2a 0xc4458a86448937 0x16843b080c5046e))) (q (q (w 0x26a41ef8a9709d2 0x182428a887709de 0xe5c24386610002 0x180e203838689c7) (w 0x22244e587a117b1 0x1d0426e85cd0b9e 0xecc3208a490bc6 0xe242c8856d0b46)) (q (w 0x21fc2138429078a 0x151428a887710e6 0x1ad43ca8ad50e9a 0x2f0a339c883141a) (w 0xf6c0fb80fb077e 0x204c2728573177e 0x177c3c38445091a 0x1f24307877110de)))) (q (q (q (w 0x12ac2578a930dc2 0x2dc43398879095a 0x1ad45f2873d024a 0x2834333874d15aa) (w 0x22142a2898b0f2a 0x21fc440887509c6 0x18b4277887d10e6 0x182428a88770996)) (q (w 0x221c24388830002 0x61cb849b08e2 0x22221dfc5bd0ad9 0x1844305888316b2) (w 0x197a243c0010c26 0x182c549449b85c2 0x6000887d090e 0x14fa243c3810b6d))) (q (q (w 0x28344f58973188a 0x113c24f44e39316 0x19ce43c8bab0c13 0x12720d3c147034d) (w 0x14dc339473d889e 0x21f44c5870d0002 0x2d8443d8887072e 0x145443b887d0002)) (q (w 0x2fb45a5451598be 0x41cb84ef0a2a 0x40e087ef10fa 0x25d2000c7a310fa) (w 0x271418c43978bca 0x19ce3c18c068a2b 0x128a3a0c1010351 0xc2a3bdc4d514da)))))) (q (q (q (q (q (w 0x1bdc3a947a193fa 0x21fe06384649027 0x6b2440c50717dd 0xabc135497581fa) (w 0x151c2e685cf089a 0x197c32b873b0d4e 0x17943bc42af977a 0xca42c282ae889b)) (q (w 0x189431089870662 0x179431c8af90c6a 0x1cac51f8729153a 0x135a157c72d12e6) (w 0x12bc43c43318262 0xbc06081d89353 0x2c56041886e952f 0x13dc453833d0fe1))) (q (q (w 0x71c3d24b4b89ea 0x2d6e27b8b598fe2 0x224a5afc06104a5 0x11d41484b61886e) (w 0x5be0b8816f07f2 0x1e92148c1471071 0x11d643783f98106 0xc725b3c2e31149)) (q (w 0x8741294b718462 0x16fc283863a96e7 0x2de62c28bbc96eb 0xc72148c1490521) (w 0x12bc44a4b91846a 0x2eb607b87cb1757 0x27b25dfc1c90f49 0x19724f6c4bd05c6)))) (q (q (q (w 0xd725e3c133026e 0x18e25e4c2e1065a 0x2f46196835d0526 0xb7e19082df06b9) (w 0xc725ecc16109d9 0x20e25f6c31b0536 0x2fc644e8013001e 0x1e92602c1570635)) (q (w 0x2c62611c86f010e 0x245f84c2989ee 0x30b619e864697e3 0xc6a621c07f04a9) (w 0x3dc0d74c458462 0x2342154c4982b6 0x314614d8644989b 0x29ba28dc51b0f49))) (q (q (w 0x2c6a537c73d089e 0x3142724b1b809e 0x25421440c589d2 0x319e1fc81ae98bf) (w 0xfe60d883f90355 0x185a633c16118cd 0x2ae22a6c54d0bc2 0xff41f54ab9945e)) (q (w 0x31ae62f842b18d3 0x27ee29d89fb09a9 0x2c061c88b011815 0x2c2e2278b0b1815) (w 0x29b626d8a6d0939 0x20e2636c095158d 0xf9a637c15d02b2 0x31c62d0859d0802))))) (q (q (q (q (w 0x139a631cc6317ad 0x145c0ab833d17ea 0x2fc644e8bf097eb 0x61a639c27d0631) (w 0x28ea63ac33d029e 0xd2c4c54c778c1a 0x31ee043825498f3 0x15c263ec579041d)) (q (w 0xb8c2bf8627133e 0x31fe0188106933f 0xc5a640c203049d 0x662641c31b0186) (w 0xe1a642c12d0a5a 0x7dc1284c87873e 0x322e51c84e69913 0x772646c29f0501))) (q (q (w 0x24b2647c0bf0052 0x7dc12a4c9195f6 0x3256166831c9927 0x101264bc0bf03b9) (w 0x101627684e908f6 0x31a42144c99876a 0x326e1178bfc98d3 0x94a64ec22f0499)) (q (w 0x81412a4c9f8466 0x76c0ec82569943 0xda41b5884a9947 0x168461f859a994b) (w 0x10ac64c8426987f 0x329e0af81aa9933 0x167e1e285a30b3d 0x2dde1b08b770731)))) (q (q (q (w 0x1742654c57d0add 0x99415c4cab95aa 0xd9c2aa8ac8995b 0x32be12285b89593) (w 0x6ba658c5e50c45 0x13a2659c15b0182 0x278265ac14d0a2e 0x13a265bc1030202)) (q (w 0x1c7638e846508f6 0x32e6002800d020d 0x32ee1c3845d1915 0xdf4287847d1915) (w 0xc9c183447d88be 0x173a1a6c34d04b6 0x10042d04c8b8a8a 0x10dc3d64cbd8b3a))) (q (q (w 0x330619787fe997f 0x1fe2661c9790001 0x3316456881d0256 0x952663c5070a75) (w 0x10dc20d4cc98412 0x1674657831a9997 0x1ac3264caf997a 0x184c443406b864a)) (q (w 0x88432d86a2999b 0x3c0048730999f 0x90411e4cd19272 0x3c004883c99a7) (w 0x58418e4cd5916e 0x336604781ac99af 0x56c5274cdb81f6 0x76c0ec824e99bb))))))) (q (q (q (q (q (q (w 0x337e0fa800f0012 0x2ea2670c4ad1631 0x2ea6129824f00ae 0x3352671c44f1631) (w 0x57418d4ce58026 0x33a66418ba899cf 0xc6a66fc01319bd 0x337c1128ce999d2)) (q (w 0x1a5a675c81b104e 0x3c38046978696 0x209c00988270012 0x894164824e99db) (w 0x29f41a3881719da 0xd2c34b82eb05ce 0x3dc0ac81ae99df 0x25fe4bf862499e3))) (q (q (w 0x31c2679c0c709d9 0xa8418b4cf58a9e 0x33e6108824e99ef 0x338267dc1c9176d) (w 0x269438d4ce1889e 0x33fe19d878a99fb 0x16da165c2cb0c0d 0x340632286430816)) (q (w 0x1e9a681c2430b6d 0x33bc0d48d058392 0x20c3d34d07868e 0x341e13b8d069a13) (w 0xc7411287b70025 0x90418e4d0b8f4e 0x342c4e18b8f05f2 0x33bc68381a90392)))) (q (q (q (w 0x341e17582e7068e 0x342e11485af0b39 0x5a686c08f035d 0x343e04780890106) (w 0x34466838cef035e 0x33bc3d18b271821 0x692608cd111a0e 0x33bc6888c1117e6)) (q (w 0x33bc5df81a89823 0x6aa608c3491822 0x3ec07b811313d2 0xd246778c1101fa) (w 0x304614c8cf68227 0x31bc07d8cfb0f49 0xd241a38cef111a 0xb2c3024cf78226))) (q (q (w 0x13d427b880c8597 0x341e0ac87a68c0b 0x22cc0ae8159140d 0x94c0418d069a23) (w 0x5c67783470226 0x94c04780890106 0x33ec3d14d0799de 0x21e42278ccc9a27)) (q (w 0x44c67b8b6d10f6 0x56468986bc9a2b 0x44c68389c302ba 0x341e6778cf701fa) (w 0x344e0ac88b70025 0x24e427b81c119c1 0x24f44018923122a 0x5840a580090c26))))) (q (q (q (q (w 0x344c52381db19aa 0x174092834703ea 0x7045498b1899ab 0x49468a887d09ee) (w 0x52c3f7816110f6 0xbac6838cd5044a 0x44c67b82e705de 0x23c12a4a9399de)) (q (w 0x2a4c4e18ce1840a 0x270a549ccef19ee 0x270c6848cf7155a 0x1af2556ccef068e) (w 0x2a4c5568159044a 0xbbc1738cef19aa 0x341c02e8cf705d6 0x13dc3f941138226))) (q (q (w 0xf3420c42ef9166 0x2ab6125831c9527 0xfa2619cc330b2d 0x1e9266ac4ed143e) (w 0xd244f44cef8692 0x141c48f49e9811e 0x23e267bc6050ffa 0x17943de4d078cc6)) (q (w 0x192c4bf4d138f82 0x6ac02c831a92ff 0x323c18c4d1582ba 0x1c243044c8f8356) (w 0x345e2a2889e8e13 0x323a68cc64b16c9 0xf1c37d4c8f9a2a 0x27a40d54d15879e)))) (q (q (q (w 0x8c46384d1b92f2 0x347e1a48bf09a3b 0x25e46378b110359 0x346c4bc89e90692) (w 0x346e11885a093d3 0x225a690c6110a99 0xd244534d238692 0x27a40ac81aa9a4b)) (q (w 0x345718cd493d3 0x27a40418cee95c7 0x33dc54a49e992f2 0x349e2d2882a952b) (w 0x33b4694c2011885 0x206c112822f03b6 0x1fc03c81d89a57 0x206c6958253049e))) (q (q (w 0x1fc03c87009a57 0x27a64f486969a5b 0x804697c07f0499 0x2c460148b109a63) (w 0x9140f481ef19d5 0x34ce413854e99d7 0x170c14783f510c9 0x13a2432c6370c6a)) (q (w 0x106269ac3e502aa 0x3012379c49d0de6 0x2ac5f44c05867a 0x1abc32b4be98512) (w 0x262c37b841a9a6f 0x190a69cc52b079a 0x208269dc601066e 0xf3426c4d3d879a)))))) (q (q (q (q (w 0x35060ab84e69a7f 0x20824d6c5a51359 0x80c12a4d4389ea 0x351e1ef84269a8b) (w 0x26962a289a50f25 0x1f323bdc44f0ef5 0x21e26a4c8bf0966 0x1f2430788890966)) (q (w 0x12cc3e54d4b90de 0xef42c54d4d914a 0x1f1c25987369a9f 0x12b425987d89aa3) (w 0x1f94257892a9aa7 0x12f43ea4d559aa6 0x57c0ec4d579202 0x355c4864d5982b6))) (q (q (w 0xf344a74d5b9aaa 0x1f4c25788ea9abb 0x35863ad85c29abf 0x358e49384af0fc1) (w 0x35963f184af1251 0x33b26b3c059049d 0x12b440f4d6983fe 0x9526b5c60f105e)) (q (w 0x2d142e94d679ace 0x9525a2c44f0c12 0xfac4b14215842a 0x2ab40d74d6d86f6) (w 0x2a2a556c10104ee 0x9cc18c4d6f8112 0x35ce1c887149ae3 0xf342a28cfd09b5)))) (q (q (q (w 0x347446f4cfd8c96 0x1c9c227839119fa 0x31bc309820711c6 0x27841a48ca5118a) (w 0x296c0ac81d903be 0x7dc092816102ba 0x32944234d75835e 0x8bc64b4d7783b2)) (q (w 0x22526bcc3190636 0xe2c5d84d7b8692 0x1e725d8c55706c2 0x34c09149c19382) (w 0x3dc07d88389afb 0x15461b785509aff 0x153a3bfc55d0efd 0xdb454b454f8aba))) (q (q (w 0x31f60198c7c952f 0x355a63bc61518ed 0x3f46bf4d539aa6 0x2dbe2968b6e9aaf) (w 0x21625d6c1011759 0x14a430448598026 0x33ee07d8cfa8c13 0x210a4eac52b13a9)) (q (w 0x14b44de48438a56 0x302e2958c0a937b 0xb7a533c53114cd 0x14c462042df868e) (w 0x31e62938c789883 0x2b02564c1d71591 0xd9422c4ac19442 0x8b3)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712446),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(17,6937391252185562137352696987500616),(22,114363102478471),(49,95),(53,4612109390881181024298),(79,42041460303323290825872915304279146648),(98,120960977551507),(107,121508719665298),(137,12416393279),(183,25942769225122153660684405521167855158816384720922),(192,126457260597382),(209,15532437764030356406310),(211,5903674262249538740366),(231,80273610948643),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(240,220458792681506),(241,873791246241448070),(242,873793445264703622),(243,873797843311214726),(250,107214464712872),(253,161631833481222),(254,161635054706694),(261,819750800968704134),(262,1035923583082487942),(263,1035927981128999046),(266,128104850071694),(272,163831125205002),(273,163834346430474),(283,837765199746654346),(284,1053944579064430763),(285,1053937981860438154),(286,1053944578930204810),(287,1053944579064422538),(309,11289668611578937106450),(310,11289920813158069854226),(311,11289920815357093109778),(319,7637677213477405655183),(320,1089971177462849682),(321,1089973376486105234),(322,1089973376620322962),(328,6715331001493094449206),(331,126034796609696959604080660),(339,14631026783),(340,1103503417425625244),(343,480499473734255568198226914068165044748317),(357,9150688575525389566132),(366,36573474423075646063656985),(367,1441184319908610073),(370,9150125523854927757336),(375,837755298839748666),(380,846779546565034131),(381,37783211921947516931080224),(382,1116994424494465176),(408,104575551798932480008347677),(422,11585118260682304167978),(441,14794739153262386675778),(459,309521584070535899066608844832),(460,12027664488512367419398),(461,12027736546106405347334),(462,12027736550504451858438),(466,8486439136441897910466),(479,1612348596895367238),(490,12175256455500821782538),(491,2150183031385254387290908018622474),(492,255945292832306852942358054504686526229012144997023775),(499,981897982156300426),(500,1053955576194228362),(501,1053962173263995018),(502,1053962173398212746),(508,6715403060186576240673),(513,62871706699349633019265160),(514,68916852333301533960061082),(529,3547423),(542,247617025176164644919093821506),(543,8412670175645416308881),(550,37783396492987540009615416),(555,12470404365078758055954),(556,282280555275775397087943393298),(557,12470512453668838203410),(559,14698438810),(561,119860996235410),(562,133055135768722),(563,133055538421906),(570,100066229608502),(574,9335079442422892560538),(576,1026942225639678146),(578,136355885326525),(579,130307833110700),(580,73752592536779443454320793),(581,13355960682153647882282),(584,927837741177233486),(586,88521357598806),(587,65977879126102),(589,1842038774759366690),(622,3187027),(625,36573585135079579833532448),(648,8412710713539151020189),(650,73449401725068866288173190),(652,9335079443521531822237),(653,7637771789069647560758),(654,9335115470669551730844),(655,1855549573843058744),(672,503637179181652529255754080857739783372866),(675,194620672491619),(676,194621209362531),(677,194621209395299),(678,614092012594657278601729589426),(679,1859767),(680,16242262243),(698,13892837519),(704,1657384043413250121),(707,1621361843598311496),(709,136355079848104),(711,567652471836953652352421959925243681923154),(719,129204025663563),(725,307042076882518961542083969090),(726,1139539913509298381),(729,138554371817676),(730,138554371817644),(731,130307833036972),(732,138554371571884),(749,1693488158186602552),(751,921139219441970303187357958226),(762,13724918087124272185396),(763,13724936101522781667380),(764,13724936103172250435636),(769,8744783628215627874498),(770,1134992874514653275),(771,1117027414004367540),(772,12618090910408166268950),(798,950359587135086726),(806,28991799358),(807,14351864145614343323654),(808,1035941727305842822),(809,14499438098204019736582),(810,14647012050793696149510),(811,213311967100962),(812,34458075469069042502090770),(813,14942159955973048975366),(814,15089733908562725388294),(815,224856839192610),(816,16242229475),(817,9298086821201158496334),(818,113810124980367),(819,3514655),(820,3547451),(821,309517352055422027111600873532),(822,3186959),(825,8356662278288005366263019322441762),(826,3186967),(829,3547417),(832,3514653),(833,3383583),(836,932333094467477639),(837,1058448728514674830),(838,216060746170402),(839,218259769425954),(840,14499591248083033849922),(841,3187043),(842,222108060123170),(843,12215107647),(844,3186983),(847,3186987),(850,1139547609687875765),(851,3186995),(852,14757656497436332810258),(854,1855549574715605080),(855,3187015),(856,1135011022027169948),(857,990912328639144083),(858,3449191),(859,8412710712439907877058),(860,10588710351726105116694),(861,3547447),(862,95667310641286),(863,932333094467453063),(864,3468267142023601340442),(865,936862535503962271),(867,1117005962520502327),(869,80273610948675),(874,3547457),(875,3252597),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285347),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,80273610948709),(885,13872496542762007986201),(887,1349335297463611990350640413746811213680492578),(889,232759326963785821503552569414),(890,3481935),(891,3514703),(893,2028466291749516060052333485178886),(894,828755251309903977),(896,711649014735487006),(898,3514715),(900,2332717293200714834256562932154390),(902,3514711),(906,29319698144468883111936022),(907,3416411),(910,73148092670419289255329931),(915,1035908187906162790),(919,93694961032856553415655455),(920,1089951383434608754),(922,702641815480746012),(923,1116972981198831736),(926,103367400751576146292432966),(928,824246703410593939),(929,1058442130840871051),(931,3911160132179350274058),(932,198468560125986),(933,3383659),(934,3416427),(936,1914089222441615402),(938,3468267139824309649430),(940,1053922586415644778),(942,3481969),(943,3481963),(944,129207784136843),(945,977373487780929670),(946,3449203),(950,125903880405126),(954,15705358563),(956,37783396497491139636985912),(957,284754622187009191974774816790),(959,2040035),(960,76473708738656327737770163),(962,25569247294),(963,10551929453568162258970),(964,7651246166),(965,8929070911221921120426),(966,4206308040108220506130),(967,4612208495364099768382),(968,396364600662482975),(969,28454928446),(970,27918057534),(971,10551974509357457203214),(976,12802319643320634392602),(995,684627416971264024),(1014,13577366652532061610064),(1032,122408203798455938494070850),(1033,2974031),(1050,873778601589293190),(1052,819735405792378934),(1054,837749804301860922),(1056,1906771834127569157532403368443935),(1057,100949254004974105169363023),(1059,927821796849270862),(1061,932356186829086879),(1063,981864992377716826),(1065,247607957310063223078268256262),(1067,37783396497499936804028478),(1068,8412589094907325808808),(1070,4464575988282283245624),(1072,11806195462790361382941),(1074,4237642504136466479389822913818292476390613026),(1076,1135011022027186332),(1078,1135006073687965820),(1087,133055135768755),(1088,309520072249205630018011791389),(1140,1134987379708313724),(1195,1639378441399517260),(1196,1504255607157899334),(1197,196819561537603),(1198,196819561537571),(1199,8412692695292954902722),(1200,113813010628689),(1201,113813011112078),(1202,3383655),(1203,136354877743200),(1204,1117019161626460249),(1205,10551947470165694996502),(1206,708176663915671796788658708502),(1207,1058459725644046478),(1208,102816283074587),(1209,3449209),(1210,824246703410585742),(1211,837722313356206107),(1212,12215238719),(1213,13892706439),(1214,240186966941153587736965496854),(1215,299616551934913580619765579808),(1216,299612622926008835875686055961),(1217,299616551934922587820161171488),(1218,1585320401054597151),(1219,1693419988130259032),(1220,2892063),(1221,28723363902),(1222,19261014078),(1223,27716730942),(1224,4464580491881910616120),(1225,8597209675625951494338),(1226,1896081971361808440),(1227,3579091739248066945086),(1228,4464634535077439062072),(1229,3579091739247529934880),(1230,3579091737048506679328),(1231,4464575984982540206105),(1232,3383611),(1233,3481959),(1234,34760565381074805980643366),(1235,4464634540025644253246),(1236,95664021905433),(1237,4464634540575399854136),(1238,4612167960768430080062),(1239,13355924648406880313355),(1240,1058439931279917086),(1241,113811198918815),(1242,720663361889640587),(1243,113811198886047),(1244,12483739711),(1245,1094477526070542490),(1246,86441553689123015767613454),(1247,423372453860278304),(1248,10604380193),(1249,12483674175),(1250,8965991420966902775942),(1251,4206308038458818846738),(1252,1396182408629731366),(1253,916177787583101432530488442964),(1254,12765709902292852490266),(1255,139104596893867),(1256,129207784038539),(1257,7490080713748104462364),(1258,104576031414278396255133725),(1259,2028478672963555933725056765018140),(1260,14056855885013754511392),(1261,1139513522008596634),(1262,5903674260600472125494),(1263,932341340871843994),(1264,80273610948694),(1265,6457076578413041467478),(1266,819742552953045046),(1267,9297875165764312416380),(1268,102816552321087),(1269,3514721),(1270,299610809426589932395075731481),(1271,3449143),(1272,1967626492089843292043600120201238),(1273,96218408665131),(1274,1040432130981970062),(1275,707150362641645626),(1276,3383643),(1277,240188780772735502628699062304),(1278,2842939),(1279,3416379),(1280,2580767),(1281,14056842373115293614106),(1282,995415924709228640),(1283,80273610948704),(1284,6862904954082770862138),(1285,30226244885683271100694562),(1286,28186492990),(1287,1139531116141191322),(1288,139104060383445),(1289,981870486445580315),(1290,1058466322915647686),(1291,103915594293390),(1292,13825720415),(1293,878304192523108507),(1294,64080595611984007657504902),(1295,120410617782426),(1296,14765744323),(1297,3383607),(1298,86441406115155582617075737),(1299,2629943),(1300,16980418780),(1301,3449175),(1302,2810143),(1303,3383639),(1304,3088727),(1305,2547999),(1306,37783396492988639521259576),(1307,136351656362041),(1308,9335079443522806939842),(1309,136351656386614),(1310,2892119),(1311,3416445),(1312,136351656443961),(1313,932341340804694166),(1314,932333094467485835),(1315,98967590600790),(1316,14315123807345938333762),(1317,990912325216264334),(1318,788217906391629963),(1319,720663361889706131),(1320,842261101920067731),(1321,113648177664730144894091320),(1322,986391133402873998),(1323,3579091739248066805792),(1324,87420772114510),(1325,842260551895662682),(1326,129205167055014),(1327,788217356300238987),(1328,842269348257251467),(1329,12214599743),(1330,127005875363982),(1331,12618090908207934595091),(1332,3383631),(1333,2892111),(1334,232760233695066539720165605402),(1335,284754622187009192525403045914),(1336,8929260079443331440723),(1337,138548934582331),(1338,1035930179346415677),(1339,1089973374874959933),(1340,138550143320125),(1341,1135035759427665981),(1342,11678236735),(1343,1612355193964904486),(1344,3468402267056396288026),(1345,8633787858466026315806),(1346,8929278060856559296542),(1347,1053905541636317280),(1348,981870487116439579),(1349,102816082411659),(1350,113812004266123),(1351,3468267126628559273998),(1352,16644874457),(1353,100949253964441708053258310),(1354,138553096110173),(1355,116009685147786),(1356,109413152178311),(1357,1094495670428213395),(1358,3383667),(1359,37783396492995787353686090),(1360,32342234076958386819817534),(1361,1040445877024571527),(1362,1657391190574424144),(1363,127006949105806),(1364,716158662750707862),(1365,932341340737495070),(1366,56524034363536646295732371),(1367,1711436585058926652),(1368,4612122917624525439038),(1369,3121515),(1370,3039543),(1371,284754923200821343185275166746),(1372,1544801199621603384),(1373,102816753819802),(1374,102816082665614),(1375,2028466290842674116885172300431366),(1376,8634067138824709456076),(1377,232749654376493142173167042574),(1378,11843088951487737774106),(1379,129205167054990),(1380,445884951620042758),(1381,13872496542212319518776),(1382,11806479191216153165853),(1383,11326598117525976858630),(1384,1058466322848465038),(1385,9298275992726473170974),(1386,3416435),(1387,16710942806),(1388,8053899350),(1389,1117021357562339383),(1390,16711041110),(1391,8053997654),(1392,7651115062),(1393,70730241049189586344034451),(1394,986391685037965471),(1395,136349642858551),(1396,7505387856700126030729720984199195),(1397,13651153631026661179442),(1398,1711436585663029308),(1399,1657384043480358991),(1400,114363101986891),(1401,1135028616293875868),(1402,990912328639144095),(1403,86441664356061815668711446),(1404,14020088512500852416604),(1405,1630371791766306890),(1406,1089992070801293514),(1407,14020088512500852293692),(1408,2332732148481149351820365128089614),(1409,16710811702),(1410,86441553801710807428620317),(1411,136352528539703),(1412,13651108582383788974135),(1413,2332732148481149351820365128089626),(1414,76472970792326687528386754),(1415,1139531663749259406),(1416,11745288327),(1417,94904919870141509616984090),(1418,819742553087795254),(1419,87971601694743),(1420,29319845736440270149648410),(1421,262466865186225991416331493382),(1422,1693419987324829721),(1423,716156463458951310),(1424,9187505488733100589209),(1425,11806443162419402809376),(1426,986376289995956366),(1427,5866758253904959512715),(1428,29319698112943136233275424),(1429,299616552193190518950048956448),(1430,3468267126628559306774),(1431,6420183094664340095115),(1432,299612622815301353684894941206),(1433,10588710352276196573206),(1434,1612355193965133894),(1435,1396146674501828630),(1436,3689610052110486093834),(1437,106389051217824415813804064),(1438,106389936675054052161355801),(1439,3579091737048439570464),(1440,59485042142221567771490253207658119174),(1441,37782510954694209008042013),(1442,284755831186615783449415794710),(1443,6973711528656550731867),(1444,4612122917624927993888),(1445,57128644878783260614418486),(1446,12986944728738600443936),(1447,100067236364351),(1448,113811131588747),(1449,87421510402081),(1450,3468267141473241481242),(1451,16644423769),(1452,819743653538218012),(1453,55012065360183035232477238),(1454,3579091739248066805785),(1455,111612175433867),(1456,927841585306673206),(1457,29319845722928921377816598),(1458,240188780772721991280060792854),(1459,1116992766971658265),(1460,3468267142023601274906),(1461,13208332681418425622535),(1462,120408201453631),(1463,12765561280205473407007),(1464,1058448728716075162),(1465,11745214507),(1466,14020088499304430796829),(1467,247614002861602096447494873094),(1468,2535600814893068716180202670424098),(1469,12322888965331752706122),(1470,1693481561117065304),(1471,12987449133546267672608),(1472,36574286084318489246695449),(1473,1139544861848600780),(1474,13208332681419164295238),(1475,556749474090266561228193417926154848944138),(1476,16617114724944771795730637837180223498),(1477,1022417731398590602),(1478,12507189738243388162054),(1479,98967724851368),(1480,1058448728715903115),(1481,8043618171440365387911),(1482,120960977158227),(1483,120960976576539),(1484,846817485871376203669716557846),(1485,289708195769706060924267692066),(1486,824254399991963786),(1487,129207784521837),(1488,1139544860908806301),(1489,1135036313882042570),(1490,9298217483321558556876),(1491,103366736668787293322403865),(1492,873794546387083410),(1493,819708464468508697),(1494,5866744739803985289270),(1495,37783396492986990253768733),(1496,297137347494783800380746203207),(1497,136128068501605072126751667825461470355462),(1498,2974039),(1499,720663361621205127),(1500,11806353090426855424025),(1501,1135002771730112627),(1502,309517956739656724067249455138),(1503,819743653539029046),(1504,13577366647034503503951),(1505,626472924144776597936163848386),(1506,2068998919981883390543564107759622),(1507,123615100291544634567647238),(1508,11806479223652149010464),(1509,4280162592940142247998),(1510,13208337187768711700559),(1511,103366642786331),(1512,114859759342597480827494432),(1513,6775131975356348764950071230414920),(1514,767558189680284468151704805398),(1515,931043344219167655751412547668),(1516,986403780672577695),(1517,12322848430735546228806),(1518,67963555842068352477073370509482319890),(1519,6937420966373282454330931436748870),(1520,2515266406971510306941989988876316),(1521,500916249595990120877827675837286534676546),(1522,1630361895557636173),(1523,1067481768373346442),(1524,1378133375638200343),(1525,11806479191216354689056),(1526,102816485294234),(1527,309520072249205632218914324512),(1528,819754099772031030),(1529,95668317446297),(1530,1139544311085883549),(1531,3579064710502537543712),(1532,986391685037965469),(1533,1089975025887764626),(1534,8929066404872709161106),(1535,846779545692643467),(1536,1058449279075721355),(1537,63475173277808086433841299),(1538,1139531114798727325),(1539,7707625170971151912696707281289250),(1540,136128068501605072126751667825461470355474),(1541,103367400792108542938767439),(1542,114852565094394337404878905),(1543,9298217483320551882939),(1544,102816753819818),(1545,1657393389329055821),(1546,1657393389329047629),(1547,70730278001249820706291850),(1548,9334903784443359903912),(1549,6490997537323797552339409334370336),(1550,205065629892642),(1551,37481017459632091190165538),(1552,3724368744495445259213762556098501381221564482),(1553,113811668459574),(1554,95668317446301),(1555,240188780772735502628161847322),(1556,29319808829438021958082586),(1557,75263602025646816876478609),(1558,1139540462862295197),(1559,284757342343890301735884415038),(1560,130306826453197),(1561,1589829498911146026),(1562,986391685037899935),(1563,1842040973782655010),(1564,6383294111765278867592),(1565,9298249013467222335695),(1566,1089992070801252557),(1567,8670987639222433071242),(1568,86441406115168227067944974),(1569,96218408689799),(1570,1058449279075868826),(1571,846779544618852499),(1572,986375739837407374),(1573,68916852301775236653883546),(1574,932356186829086859),(1575,2434178864865468816033824912195636),(1576,1139544860908757171),(1577,30226724537062932370325538),(1578,36272091640017462015459362),(1579,1094495119531794579),(1580,247607957051790782301506453510),(1581,86441553801713007995387935),(1582,1094477525197996179),(1583,936862535235526815),(1584,1666430276136091730),(1585,511805285337479959051515661745160391819330),(1586,1040445326933213319),(1587,66195588525935864807866422),(1588,70730204160228680669446282),(1589,579421832480570821402724253834),(1590,1058459724436332703),(1591,6899902026121131114550),(1592,8670987648019868237962),(1593,1094478076094660755),(1594,76472675500278829288685715),(1595,15502876726),(1596,28723388447),(1597,113811198886033),(1598,109413622153383),(1599,896316391606640786),(1600,127005338452137),(1601,103366643761299),(1602,86441553689108172293513230),(1603,69823878752919380542677186),(1604,96218677100583),(1605,13651113095330943262770),(1606,1103514961828012178),(1607,58639839069342331684733079),(1608,13356577675302262276170),(1609,11745214503),(1610,6899906535768877908119),(1611,873796744135131270),(1612,68916852324294334302339214),(1613,73146911988719982226849931),(1614,842269348726947979),(1615,129204361478283),(1616,100617059156103),(1617,7158124910807975280774),(1618,113812541137055),(1619,986376289995833483),(1620,1612416766616289318),(1621,1878064824006098994),(1622,93695994050526330485137446),(1623,9298217483319410770074),(1624,13872514559911175979064),(1625,986404327542382734),(1626,1139531115805270173),(1627,824246153117778006),(1628,100065759912075),(1629,626471110534645705914879328410),(1630,129207784546474),(1631,113259362132049),(1632,85770296361021),(1633,12215238750),(1634,7600896314770914394139),(1635,106390084249006641569333277),(1636,127005338222727),(1637,12322861942084184129550),(1638,12282347634),(1639,19949416039627408573284358),(1640,8929034874177625145458),(1641,1053946229137170570),(1642,8634062630277010899082),(1643,986391134678106271),(1644,788217906391597191),(1645,788217906391621767),(1646,986376289995923603),(1647,1026919682832433320),(1648,100617059295367),(1649,284755528881373903497283764250),(1650,8412553066109837049914),(1651,846779545692659851),(1652,873801694353678506),(1653,8744598960287524306974),(1654,810742502202261534),(1655,12214992959),(1656,842260551761551502),(1657,986399381082292371),(1658,71032804599555056316268682),(1659,1135026963334570077),(1660,101716571013289),(1661,87421443252359),(1662,19109822912278910582534009236425588762),(1663,76473487157030168680571050),(1664,1139544861848338604),(1665,130307833036971),(1666,837758052048511034),(1667,9298248997517256466510),(1668,837765748629823546),(1669,1139539913509036205),(1670,788217356300238983),(1671,96217938935951),(1672,716157561896435770),(1673,1135040156668993653),(1674,2028466291749516073564784185065478),(1675,8486321992267675230262),(1676,240188176162233725026115518486),(1677,1058470170803527855),(1678,71032730812578761746538634),(1679,819754099772031039),(1680,614092012926716686327011000498),(1681,119858981978175),(1682,138550679928895),(1683,1053929182612791326),(1684,96218610016391),(1685,56523923683067255363608606),(1686,6457072074813548388382),(1687,788223404419457159),(1688,788223404620783751),(1689,124806851969054),(1690,1058466873409249419),(1691,179776862453794),(1692,3948013103325701980174),(1693,1139547610761617589),(1694,8043492043707663343646),(1695,104576031423286146071388186),(1696,990912328639144093),(1697,8043492053604476100638),(1698,127005338443918),(1699,1058466322915647630),(1700,9150422813659485626426),(1701,95667712892982),(1702,9150404799260976144438),(1703,136355079921832),(1704,74959009283906837427200087),(1705,10201538649),(1706,136349643120727),(1707,716156463526002742),(1708,8080547694432385982598),(1709,16644243545),(1710,9298212923638247186507),(1711,927825092632322126),(1712,226506643931216),(1713,1053925882802675799),(1714,1089954680358510679),(1715,11745411211),(1716,55314997863460324179689502),(1717,824245599737683998),(1718,8634058125027780444298),(1719,102816082550923),(1720,846779546430816403),(1721,255044967790932805512935505942),(1722,463042471359269038271310643263),(1723,52896666536813259746492494),(1724,58639839069350577686372486),(1725,12214517823),(1726,65288783476248604570755208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a627c55b189d 0x14ac61743d786c6 0x101622f8404985f 0x11f2667c1d3199d) (w 0x56c571447d870a 0x2ec61c88bb095c7 0x2c2a5dec5591779 0x14a45364b0b8a56)) (q (w 0x2de62ab8b7894db 0x1bca035c34700d5 0x14c45c346f38a5e 0x210629988408a63) (w 0xf9a1ecc53307b1 0xf9e2cd859d00c2 0x2e9a299c1f510b1 0xd3c4de48598a46))) (q (q (w 0x1cf6294873c869f 0x332a4dec3511881 0x14945a64b878a4a 0x2e9e0068c9a969b) (w 0x2a824cbc525132d 0x70c4f64aa18a56 0x29be2948a6e93db 0x31aa580c52f1601)) (q (w 0x14a43bd4c41812a 0x195433880748ef7 0x326e45b8ce498d7 0x59e002800702cd) (w 0x30a2665c02f0359 0x13bc2734c29889e 0x35fe2a2856e99cb 0x32625c9c0051725)))) (q (q (q (w 0x940fd4d8187be 0x361639d854a9b07 0x361e0f586150419 0x1d02440c64b1101) (w 0x35b40c04d89828e 0x1843284d8b9882 0x192c1c88b309b1b 0x35ce21b8d729663)) (q (w 0x363e4a4857f12a9 0x8da6c8c0fd0351 0x8de2ce859b00c2 0x161a6c9c69b03f5) (w 0x13dc61345878e92 0x4040818ca28e93 0x24c0468700984f 0x167465e85b89b2b))) (q (q (w 0x25142bf8950997b 0x250c2bf894c9b2f 0x366e0098ca29b33 0x3676102810305a1) (w 0x2400780130e6d 0xf8c3284d9f927a 0x18244804da1800a 0x243a6d1c9291222)) (q (w 0x165a6d2c90b0bca 0x192c3a44da7879a 0x36a60ff82d08e93 0x25026d5c44f0b99) (w 0x250649e89390bca 0x1cdc47485e519a1 0x2504004800f0026 0x36b613885329283))))) (q (q (q (q (w 0x1b226d7c01303b1 0x179445246c983c2 0x2b4c4164db19146 0x35366a688949b67) (w 0x207c4148a851799 0x36d62bf8622979b 0x33ce0b18cf30631 0x33a2632c09318c9)) (q (w 0xddc6074db78462 0x1972607c36f06d6 0x13a2093c129024e 0xcbc557412982ae) (w 0x1c041028a7c9b73 0x184c3078db29b77 0x36f6157853a9b67 0x8c46758d330b39))) (q (q (w 0x1c02675c347102e 0x15c3804d3380fe 0x370601480bd1b7f 0x188c2e6846b10c9) (w 0x1d943ad87830c42 0x164c3a7874b12e6 0x203c40c8a850afe 0x20b441585a5104a)) (q (w 0x20c43078db3105e 0x370e2bf856e8e9f 0x2f3440e8c7b0f39 0x205c52e89650afe) (w 0x29f428f8829068e 0x185441482c905a6 0x1f1440f84b30c26 0x1a5c307882f0226)))) (q (q (q (w 0xb2e16586428593 0x182228fc64b1679 0xcec6764b3d8966 0xb2c2438606979b) (w 0x121e15282cb9a02 0x371600580110e01 0x1a5a6e3c2071acd 0x280c57f4dc98c1e)) (q (w 0x2f32325c64b09fa 0x113c3258831066e 0x184c40f81ff105a 0x58c16887e91042) (w 0xc7c09280bd029e 0x20bc1648c83063a 0x205c34b82771b92 0x113c3254a03868e))) (q (q (w 0x280e5018a7c8c97 0xd1c40b81531b75 0x5946dd4bcd8d2e 0x20bc418864b1042) (w 0x20b4092831f1b92 0x1fa434b881f0c26 0xd1c40b831d179a 0xcec6b44bcd9406)) (q (w 0x205c5e68a7d066e 0x36fa5e6c697068e 0x95c53e4d698052 0xb245e682d11ad2) (w 0x205c18e8a030d2e 0x27443454bcd868e 0x36b40ff824e9ad3 0x2f3434b88270676)))))) (q (q (q (q (q (w 0x370a6ddc347102e 0x2a142e787671346 0x81c6d6882919d6 0x2b4c12781f703fe) (w 0x372441788271b76 0x2f3413c882d04b2 0x29f41a388170d2e 0x2f363468d928ecf)) (q (w 0x280c6e28ba914f9 0xd1c40b87670636 0xf1427688208ecf 0x874165874e9407) (w 0xd1c40b8231044a 0x1854414860f0ece 0x205c34b82710d2e 0x37041684ceb868e))) (q (q (w 0x1d9c34b82c90496 0x2b546d588209b27 0x15bc380873f02c6 0x8bc34b81f7040a) (w 0x9541a388170ece 0x1d3c2bf8d010bc6 0x87467583191b26 0x183c417882d044a)) (q (w 0x18544148a85103e 0x205c53e82310d2e 0xb4239fc767068e 0x1a5c16482051622) (w 0x1d9c39f830f14fa 0x2082675c347102e 0x1ddc3598a2f167a 0x36cc3bc862509de)))) (q (q (q (w 0xcdc3a747799062 0x89410e81ff19da 0x1d9c1a388170462 0x1de440b474f8d2e) (w 0x183c41784b3068e 0xf1427647798d2e 0x2cf450185969b27 0x1d9c10e8a2f0e96)) (q (w 0x189c01b86fc8e97 0x1d2c33c8777021e 0xcdc3f48ced037a 0xb8c2598779067a) (w 0x36406080f90f8a 0x183c417874f05a2 0x20ac11286970592 0xc44187831f105a))) (q (q (w 0x8bc67587010e7e 0x205c53e8231150a 0x20a201bc767068e 0x1a5c40f80370c2a) (w 0x339201bc6970c26 0x1e1457f410f888a 0x19e65428dc28593 0x207237ec1631751)) (q (w 0x12c4310473f8722 0xaea3a5cbbd16f2 0xcdc18c474f84ca 0x262c37b841e8ecf) (w 0x3c00487588ef3 0x320a3c2c9350026 0x240ed4a03844a 0x270c0004ceb8026))))) (q (q (q (q (w 0x36ee09587fc9b67 0x24426dfc545122d 0x36ea6e0c8ef079a 0x37c3ea4dbb8276) (w 0x13dc42740df81e2 0x281a6e1c735140e 0x371600780130012 0x3c0098009002d)) (q (w 0x372e0df87989b93 0x94a656c3471959 0x3736002802b047a 0x373e098813b0fd1) (w 0x37c3e580e11129 0x37164918dc481bf 0x3c00980090e4d 0x4c66849319262))) (q (q (w 0x37461a3879299a3 0x1ae26e9c0f10579 0xd1c36046b981e2 0xc2402882228d83) (w 0x16e26eac347060e 0xa4c34a45b9881a 0x1c346d14dd78ab6 0x37661a580369b47)) (q (w 0x1aec31185691959 0xd1c4c7864d0eee 0xe441e689429bb7 0x10726eec41d0836) (w 0x7bc17e4ddf8722 0x1e863d084d885fb 0x952050c2470141 0x1aec4e44de18402)))) (q (q (q (w 0x379627f86e09bc7 0x379e0d5814913c1 0x2862647cc8f0351 0x14f250cc2a71876) (w 0x12e4371843917c6 0x10e46094de9896a 0x12d425c86e09827 0x12d414a8c1e9bd7)) (q (w 0x307e1ae86270c46 0x170c4ce85a71bd5 0x1b8a3aec7930eba 0x31526f5c50309fe) (w 0xf942d04c558526 0x2cee25c8b3a9bdb 0x1b8a6f2c5031bc9 0xec43104def8b0a))) (q (q (w 0x37ce0a78d709be3 0x263a6fac02103f9 0xb5c32f4df780c6 0x37ee0a789e09bf3) (w 0x293a0c1c0650305 0x21c6a34dfd828e 0x10dc47587af1bff 0x11843594e01885a)) (q (w 0x381604181aa9c07 0x15fc59a8d830add 0x381e1fa85c29b07 0x382632b869903f9) (w 0x13dc4cd4e0b8042 0x307e3bb8c1e9c1b 0x164a707c0791515 0x2341294e118ebe))))))) (q (q (q (q (q (q (w 0x38561ef80c49c27 0x385e25a84b91779 0x95270cc5070ff5 0x5244da4e1b8126) (w 0xb61ef802c9c3b 0x35d2440c1bf1101 0x23c4f04e1f8496 0x388e10289e09c43)) (q (w 0x3742712c1370c9d 0x18da713c5a51c22 0x26fa559c5931566 0x1b8a714c5270376) (w 0x38a44804e2b87e2 0xd1c192881f1c5b 0x38c63058e2f946e 0x291a719c06300d5))) (q (q (w 0x380447f4e3580ce 0x182c51b8e2c9c03 0x6541844e37868e 0x288c4d0898f0e9e) (w 0x242c1328325068e 0x1b040c78754832b 0xc941a38e2c9343 0x1a3c3508dd49c5b)) (q (w 0x240c031864d0cd2 0x38e619283471092 0x1b3450c89a106b9 0xc943168347032a) (w 0x22544858265103e 0xb5471c41958cc2 0x242c1328909032a 0x18347174195912a)))) (q (q (q (w 0x65671881951343 0x115a50cc60b146d 0x174c0f085eb0dfe 0x2b54099813b0b9e) (w 0xc941a387950d82 0x151471682d500c6 0x207c4248903120e 0x78644a890b04ca)) (q (w 0x1d54366818f06b9 0x17ae1a3898f0d82 0x78237fc60d146d 0x22bc0ca8e311342) (w 0x7860dd8900832b 0x23fc153813b0d81 0x49452149a1903e 0x38be09281ae9c5b))) (q (q (w 0x38c61ae8df70d99 0x22bc71cc325068e 0x38f604187ae9c77 0x94c017805d13c1) (w 0x6b40d580bd04aa 0x6c4720ce3d1c7f 0x38ee50c81951c76 0x69a721c9eb1699)) (q (w 0x18c3604e4581ee 0x18c5b9806a9c8f 0x22bc48582651c7a 0x20c129406b912a) (w 0x392e10e87af1c93 0x1ae0ca8e3b00d5 0x664185806d16e5 0x1b412a4195868e))))) (q (q (q (q (w 0x108c33481949c77 0xafc0368c88832b 0x393e076864e9c9b 0x291a728ca1906b9) (w 0x22ba729c33f0682 0x38de40f831f1c6e 0x26aa72ac0cf0211 0x17143c449ab8afe)) (q (w 0x18c1a389ab1caf 0x22bc2f185fb121a 0x28dc035890f0c8a 0x1ac48786450bf6) (w 0x26ae3668c1e8bf7 0x28dc72b898f0afe 0xa9c480860b121a 0x240c71b85fb0a2e))) (q (q (w 0x243c45783471092 0x1932153c5c500d6 0xc8c0cac347032a 0x207c3fd80630256) (w 0xcc2153c2a7115e 0x11bc2fc433189ee 0x1a6634c86568bf7 0xd1c4e48e0b0e9d)) (q (w 0xafa60fc32104ca 0x241c32781f901da 0xc1c10e8c810cae 0x1aec16a8133026e) (w 0x19342f586c113fe 0x212448188c70f2a 0x17ae4858265068e 0x17ae2f58e530c89)))) (q (q (q (w 0x2b540928b950ba1 0xd1c4d087950d82 0x178c44a890b04ca 0x243c031881f0bd6) (w 0x17ae457889500d6 0xd3c4d0c06d04a5 0x262c5aa8667043a 0x307a705c13b068e)) (q (w 0x240c4868a371bb6 0x173c32686bb1092 0x9941a3879515aa 0x2ea260fc8951216) (w 0x1394273859902a2 0x125c4848e0b11fe 0x111460f86191192 0x1e5456a85cf0ba2))) (q (q (w 0x19142f18647068e 0xc7c44a890b04ca 0x17ac457806b121e 0x17ae153881f00c6) (w 0x27fc60fc0630f29 0xd1c40f812b0612 0xc8c44a890b04ca 0x22bc15385eb0ff6)) (q (w 0x994153890a8bd7 0x942153c895115e 0xfc436c4ddb8412 0x39c076804f08d6) (w 0x2dbc26b853b0a7a 0x1c144f5896b069e 0x4ec18486c50cce 0x146447f83a71202)))))) (q (q (q (q (q (w 0x240c46380630a2e 0xd1c4648849120a 0x2b12705c4ef103e 0x193a562c12b068e) (w 0x66407380ed0092 0x195c095834715ee 0x1b14340866702e2 0x231c1ae82d50612)) (q (w 0x22541a388491206 0x1fec562812b09de 0x18c40f88951c16 0xc344fe8b6e8093) (w 0x3b4327804d009e 0xd1c0cb819901ce 0x240c46386570276 0xfc450541719092))) (q (q (w 0x135c29d853d08d6 0x1a0c38b872916de 0x240409d81710d0a 0x145c28c88ff074e) (w 0x12419183210ff6 0x21244828903118e 0x13bc40f88951192 0x22bc15385eb00c6)) (q (w 0x207c0f0806b121e 0x336c02d89e08093 0x71465a8cdd164a 0x22bc1a3864c82e3) (w 0x1b5472842a780c6 0x9944858347054e 0x37da186c8af112a 0xd7436685eb868e)))) (q (q (q (w 0x27f63ea82d90d8b 0x6a40d580f713c5 0x195c327801913c7 0x4fc09e835d05aa) (w 0x193436086d5024a 0x7140b888ff00c6 0xd1c4248903118e 0x1ac4878895115e)) (q (w 0x1932035c30d0092 0x1b54153413f80c6 0x1ac3ea82d906ba 0x1ae44a88af068e) (w 0x20c7228cdb1bcd 0x1ac0d881718f5e 0x70c48042a78092 0x1ae03582a70faa))) (q (q (w 0x1eba0b8c1c502e1 0x390402482a7838e 0x51c710430d8092 0x61a562c1a9035a) (w 0x27845628147016a 0xa9c71f808f0112 0x1ae035831f0092 0x2c4a05ac4830c89)) (q (w 0xa431e42a7868e 0x284c0d481ab09ce 0x1254024463d824a 0xc8c1a3889513fa) (w 0x1256457806b0ff6 0xd1c3058a370d89 0x22bc03587fb0646 0x278c0928e468d8b))))) (q (q (q (q (w 0x2adc36049e399b6 0x278c3ea863d05b2 0x1254362890b04ca 0x1fec1918049112a) (w 0x240224ac8af00d6 0x1ac3fd84950382 0x2540e48e3e80d7 0x27ac5a688eb0f5e)) (q (w 0x27b41ae87d50da6 0xc1a24ac90d146e 0x99432686691c96 0x70424a834715ba) (w 0x22541a380631202 0xc8c03584ef0092 0x126457830d0ff6 0x3892035c3471c19))) (q (q (w 0x39c727430d8266 0x18f62a5856e892b 0x21e2362c6df08ad 0x17ec2e940498092) (w 0x1dcc2a385fb8b9e 0x278e32b865f0d26 0x1a542a385e90b9d 0x37c40f49fd8e72)) (q (w 0x2ade30980489427 0x1f540d88e3d12e9 0x2c4e7118254958b 0xbea65ac08304a9) (w 0x18c1a389ed158a 0x12445783251202 0x356c0e1839685f7 0xe5e48689010faa)))) (q (q (q (w 0x240417d81711c31 0x24041928e29103e 0xe5c43c88af068e 0xd1c55b890b1b4a) (w 0x2434457890f064a 0x274402e8c9885f7 0x7144ee43978b42 0x141c47f87fb029a)) (q (w 0x37c44ce49dd89ea 0x1ddc32f8deb0972 0xc941a382c9131e 0x212448188c70376) (w 0x2434457890100c6 0x27741644ac59216 0xd1c02482ad1202 0x207c03188af064a))) (q (q (w 0x2adc4858da5158a 0xbec17182e10faa 0x12fa17dc90f121a 0x1e3225fc6910e26) (w 0xd1c1858307015e 0x27765888c968e27 0xbee024860f05f5 0x37a255bc5450ba5)) (q (w 0x2b1631383210cbe 0x360a6f3c0f913c1 0xd742a283210d32 0x283436689ab0d6a) (w 0x240c483857f131e 0x12415683471092 0x38a24d5c8af121a 0x1d6c394857f158a)))))))) (q (q (q (q (q (q (q (w 0x2b161a3898f0eee 0x37a409d8e011339 0xb841aa865f032a 0x212448188c7158a) (w 0x263c3ad87290b1a 0x356c58e4195868e 0x20c71f81c90faa 0x263c40f87770f5e)) (q (w 0x1854483857f032a 0x240403188af068e 0x243402488790c5a 0x21c5b98712832b) (w 0x10dc6c188eb0a8a 0x1a343d7875d0d36 0x240c46383550d2a 0x12443c82ad1092))) (q (q (w 0x193433482e10afe 0xd1c0318a0d0d6a 0x241c4d58901115e 0x2434316890100c6) (w 0x1240ca89090c2a 0x656024860f05f6 0x17da17dc1c50359 0x17de311862708e6)) (q (w 0x2c4a389c7730bf5 0x20c72281a50292 0x1d342cb475d81fa 0x21e24d5c5450f2a) (w 0x1fec3ea87af0eba 0x6ec0e081c3103e 0x240402481950362 0x15b41d58620832b)))) (q (q (q (w 0x207c72088788ebb 0x2032562c1b103c2 0xd72589c8090bca 0xb6c3f84b7385b6) (w 0x2b3e567826e9b07 0x37a64aa84f51239 0xc725ffc22f17fd 0x512434c31910d2)) (q (w 0x128a0a2c6550cfa 0x26f8c36106ca 0x380603681f704aa 0x2b3e0ea80af159d) (w 0x1ec2664c0931991 0xfdc31a4e0b89ea 0x3c459987869c1b 0x386607887a49667))) (q (q (w 0xa2c199c6c90665 0x18e627a86388d93 0x512710c2d50cad 0x34ba711c06f00e2) (w 0x24c12b4d2f8462 0x14ec25687be9c4b 0x1e6c28387c09c6f 0x1f2a71bce371c7f)) (q (w 0x1f125b3cae716ce 0x952720c0df01ca 0x3c6754e4583fe 0x123c26b4ceb83ea) (w 0x295c4c58b2d0e0a 0x1c34267849e9c97 0x133e4c58a57165a 0x3342727c4390db1))))) (q (q (q (q (w 0xb6c3d24cd19272 0x16645f34e518f7e 0x302c4414be780c2 0x394e43d8877110e) (w 0x20c2705ce0b0f81 0x14043714d439a86 0xcac32f4e578a0a 0x396e09d8e4a9cb3)) (q (w 0x188272ec13b1659 0xd7272fc55b0aae 0x26fa24dce570936 0x3986417881505b6) (w 0x398e47f80f1112d 0x393a732c6671909 0x12ac725899b026a 0xfc426c4e4f894e))) (q (q (w 0x13cc3ca899b0e2e 0x37ee0a98dfa9ccf 0x1d9a734c0670311 0x37aa6d6c00f1b5a) (w 0x2d244534e6b986e 0x39be09d888c9cdb 0x462734c3411cd1 0xcfc0c34e7181a6)) (q (w 0x1a4c31e4e7381a6 0x1a4e33b80f48c7b 0xb9273ac0d30239 0x53c5034e778512) (w 0xa4c31b4e7982a6 0x39f6032809c9cf7 0x19ba73fc2650d81 0x19f40a0466f8ca6)))) (q (q (q (w 0x7043cd41418caa 0x19f607c87008cab 0x3a0616d84ad0c4d 0x15ca558c44f1561) (w 0x1f40d24e838722 0x13432d4e8581f6 0xce419a8cec9d0f 0x3a2e2d288f69d13)) (q (w 0x291a746c4810309 0x360c4054e8f866a 0x1b1e36388929b07 0x3a465f882db1b3d) (w 0x326a749c2d50cbd 0x2c9a64dc341067e 0x35408e4b278292 0x10cc4ce44c38986))) (q (q (w 0x113c2e94e958956 0x13d448c4e9784ca 0x13bc2754e99929e 0x295a74ec3c51d37) (w 0x11142754e4f9c9e 0x3a7e22486d889d7 0x136a750c4f713a9 0x1fca751c13907a6)) (q (w 0x22fa750c8bb1d42 0x2bda752c8b91b6a 0x158411b41b5836a 0x6ec0e187c4846f) (w 0x12bc07084ce8f8b 0x3a9e25e88be899f 0x1e6a6e4c7b71b91 0x12f44aa4dcb9b96)))))) (q (q (q (q (q (w 0x3a9c3e64ea98fce 0x3aae25787de9d4f 0x1fe2756ce8b11f9 0x246a0dfc7d3037e) (w 0x1ff448f884d055e 0x2e62157c8cb123a 0x3845068b2d1456 0x12bc0dc8a5709de)) (q (w 0x2e6623b8c628373 0x21fa631c9d11b41 0x145c6a0831908fa 0x261c402447d82ae) (w 0x12dc371487f9626 0x61a589c4390876 0x183c4864eaf863e 0x1ee468989869d63))) (q (q (w 0x246d74eb38f7e 0x22c26d7c00f03ea 0x18bc6b042ef85de 0x15fc4d38997131e) (w 0x10ec5cc462f886e 0x295c4d387770872 0x2e662bf898f133a 0x22c26b0c70d0c11)) (q (w 0x17945764eb5825a 0x2bb64a489451286 0x2be275bc5a50f1d 0x76c2d04eb98a0e) (w 0x358e6b189089d77 0x22ba522c1491489 0x329a75ec7cd095e 0x101c0504ca780ee)))) (q (q (q (w 0x2eda050c5b50b66 0x17944d345b58206 0x295c4cb81be976f 0x15fc1a38990837f) (w 0x265e3938737107a 0x20f447483471469 0x6ba75fc7310e6e 0x91c2dc408b8116)) (q (w 0x16e604a8d94848f 0x37ca6cac1d11bad 0xab47204dd7866a 0x326e19e8c9a9be7) (w 0xc2a184c3470611 0xd1c183430b868e 0x14be2978dde860f 0xcc2549c52b1525))) (q (q (w 0x149c0da43318a42 0x14b62968ea2836b 0x2cea6efc1c71c39 0x155c2c345258a4a) (w 0x2ce60e98b388b0f 0x1e82556c1591559 0x15642d547a1868e 0x2cce1a88b328b57)) (q (w 0x2d5259dc45f1895 0x149c4f84b55868e 0x27c62948ddc8a4f 0x2da2429c1d510a5) (w 0x14843844b69868e 0x11f619e847c8a43 0x38da384c52b0ef1 0xdc73045238a46))))) (q (q (q (q (w 0xabe48982ae8ef3 0x1d3a625c3511ba5 0xd44397474f868e 0x14ae2958d3e8e5f) (w 0x38a2294c5291689 0x16c38e4b458696 0x40c08081da9a7f 0x23d468389869ba7)) (q (w 0x11ec1c08c169a0f 0x1e6a23dccd508ca 0x33aa60bc7b109ee 0x338c39842438486) (w 0x49452d8dc313c2 0x16944934ce382ba 0x24446e08b009bbb 0x3469f4e1d91de))) (q (q (w 0x1c5c56a858e9a7f 0x18842b385cc8b1f 0x29bc38c89730eca 0x20a22b3c44f09ae) (w 0x38457b473f8e7e 0x35266a488ae95ef 0x38a645884fd0fe5 0xb4271bcd51132d)) (q (w 0x262a6c3c29b1b0e 0x28d46c74d619ac2 0xe4448b4e419322 0x3a8e25086091cc3) (w 0x32f26f8cdf1118d 0x12cc3f04245848a 0x15145594ec19212 0x242c48489070b4a)))) (q (q (q (w 0x1482559cda5121e 0x9dc0ee4ec389ea 0x382c689897e9d8b 0x263c3bb8eb292ff) (w 0x22bc25688b29d67 0x8c46078ce8915f 0x1aa600186a8981f 0x39064c88e411b2d)) (q (w 0x1f243f785e51101 0x221c000888b10fa 0x3b1e06287309103 0x20ba764c08d1b41) (w 0x1f9445f880b15ee 0x12b44874af7921a 0x945bb4ecb925a 0x19e44144ecd8ade))) (q (q (w 0x8a611482528cf3 0xc22432cbbd10c9 0x3b461948ecf8256 0x20bc4148037134d) (w 0x367c2568dc49da7 0x263457b4ed5948e 0x2bde45788be931b 0x36f276bc4f71239)) (q (w 0x12b47694dbd8a0e 0x3b4e417882d15a6 0x230445c8bb71179 0x1f8c2bf8cb09db3) (w 0x12f44b48ea90eee 0x32f24b4ce41131e 0x10dc2974ea983b6 0x3b7617187c69db7))))))) (q (q (q (q (q (q (w 0x1e8c6ef8a791101 0x4440c6bd14fa 0x71c1a24edf9ab6 0x1e8c18c81eb03d2) (w 0x5643a082d1041a 0x3b8613b8a7d0202 0x83418c81eb0d61 0x5643a082d1038e)) (q (w 0x2106c2770202 0x1d02358cedf1dc2 0x2edc3f14edf82b2 0x3b8617187e70fbe) (w 0xd12771c9c31c82 0xbe43a082a1184a 0xbf453e888102b2 0x356c77186b10002))) (q (q (w 0xbf6166824c8543 0x22060d786b1863a 0x3096117808902ba 0xa846ad897f1dba) (w 0x8bc044888092ff 0x25fc150801702c2 0x1f9c57f87e29103 0x365a1a9c2e306a6)) (q (w 0x18943138da50c12 0x28bc51f897306a6 0x1ca4395872d055e 0x3640e38a950a76) (w 0xabe6ad81af0356 0xabc1a9c14b19c5 0x8bc35842af9ab6 0x338e04181af12ff)))) (q (q (q (w 0x58422f81af184e 0xa844408083055e 0x2ab416842af9bb2 0x260a440c2770202) (w 0x290c0418cbf1a26 0x4040ac82d3035e 0xdc15789839102 0xabe1508d5b0696)) (q (w 0x6ac0ae81c30f8d 0x3b7c3e281b11a1e 0x3aca556c1b10f8a 0xa8455682af1ab6) (w 0x3b7e54a8a569a27 0x35e40f281e70689 0x71c76f845f19c6 0x356c0d581af1a26))) (q (q (w 0xa845568d0f055e 0x338c0b0835299c7 0x260c1508aad1ab6 0x260e1508aad1ab6) (w 0x1f5a671c231195d 0x25a417187e71692 0x2a7c3f14b499ab6 0x1e0c3f08aed0fce)) (q (w 0xf141f2831f05c6 0x1c7418d8969131e 0x39021f2cd5b045e 0x2d241f28a9f9dba) (w 0x59454f43e59ab6 0xf966ad83e51692 0x1f7c3f185e5130d 0x263c0dc87770fce))))) (q (q (q (q (w 0x8741188ab31da6 0x2d2418c831d063e 0x58c5a44a9f9ab6 0x260c1f28277153e) (w 0xa861508aad055e 0x377c0e38d891d7d 0xdc6de82e30fe6 0x20ec45e87cd0f4e)) (q (w 0xd2c46088b51152 0xabe1508d5b068e 0xf966ad8ee112d1 0x70c3e642af855e) (w 0x25a41a383e492d3 0xa8630982a1055e 0x2172157cedd1c6d 0xf9648b87d705c6))) (q (q (w 0x260e53e815d165d 0x260c35e820d0f45 0x83653e80fd0226 0x36f439a8d0f05f5) (w 0x1b940e786cb11d2 0x3f44408a610e62 0xa841068dd90226 0x3f468781ac85f7)) (q (w 0x376444089838362 0xa84089820d05f6 0x220453089e0841b 0x2d5c1a5803701fa) (w 0xa84089820d095a 0x1c9c5db88e8841b 0x2edc41842fb8e62 0x294254fc829105a)))) (q (q (q (w 0x8340004ab38392 0x1ddc5468d0695db 0x47a597c98f167e 0xedc1dc893101a2) (w 0x10a41c4818114fe 0x21c0fb81ff157a 0xb4c2168d0705a2 0x3acc59f87770d6a)) (q (w 0x263c5068e41133a 0x2cbc17d80f904ee 0x346150820d15da 0x2a7c17dca511305) (w 0xa8406881b10376 0x215a068caed041a 0x36945e4857f177a 0x3b2c42488c7120e))) (q (q (w 0x12d4256898f0d9a 0x6c417d4b2f8972 0xbec0f08d6a85f7 0x34457684ad165e) (w 0x34630982a1041a 0x20c58f41e19b66 0x2bb607e87a7041b 0x2c7e1a3834b006e)) (q (w 0xc942f285bf0c6d 0x269a597c949128a 0x15fc4ad895d1736 0x10e421d8e5f165e) (w 0x1ddc3c186b505c2 0x2834720899d14ae 0x36244c14b2f931e 0x7040dd887f153e)))))) (q (q (q (q (q (w 0x263c59787770362 0x3440f08b1f1db2 0x276431c41e18542 0x12b40ca42a189ea) (w 0x34606881e10c73 0x3420f0c07b1b41 0x55459d40d18c26 0x5745ca887a90ff)) (q (w 0x3645ce8b3d093e 0x2db40ac835293b3 0x13bc43c89d9035e 0x27ac43b851f010a) (w 0x1ddc3be8437145e 0xb8c3d186271302 0x221c53e87c90386 0x3642042c8830afe))) (q (q (w 0x2acc0e486bd02ba 0x2141a9c7a314fa 0x12f41a987c8810b 0x36b2042c613010a) (w 0x14821a9c31b0676 0x3294651451f89ee 0x343c21b884713b3 0x1f1c76e87271302)) (q (w 0xcf404181cc94fb 0x56418c81af0352 0x309453e82770202 0x2984106801694fb) (w 0x29f408980fd1102 0x2ab253ec34b006e 0xdc53e8a9f85f6 0x21606880850696)))) (q (q (q (w 0x317c1c48c93133d 0x20c2168437115a 0x1f3417187a71302 0xd2c01b83471172) (w 0xd2c01b89c315da 0x3a9a4cfc347010a 0xd2c01b834715da 0x260c0a387f294fb)) (q (w 0x6c44b481c11b22 0xd2c01b8a7d133e 0x2161a380851386 0x36b206bc0d7023d) (w 0x23d21a9c3530456 0x214000499f87c2 0x2ace0a58c8e94fb 0x35844104aed867a))) (q (q (w 0x76a58fc82d103e 0x2cbe18d831904ee 0x1cd233ec0fd0cf9 0x245a59dc1590296) (w 0x2d2645c88291cba 0x13a422284ef16c9 0x72c08c4b6589da 0xf7c61f4b6d819e)) (q (w 0x309619f8012976f 0x341e28c8e69030e 0x344e067803f0082 0x1f1c380867d0351) (w 0x2e6462f88f49ac3 0x37c425086090712 0x1ddc386842d1cbe 0x263c4c5899d167e))))) (q (q (q (q (w 0xf945ca849e9ad7 0x295c6b5870d09de 0x25fc0ca862d1316 0x6bc06c80fd1ab6) (w 0x29f404280d10112 0x25fe27b8b4c87cb 0x10ec6b5c65f1cad 0x397c42288c30ff2)) (q (w 0x1ddc59f899d14ae 0x35ac5a64da1931e 0x1fec42488c71206 0x368425684b911d6) (w 0x1ca4546835d05c2 0xc7c19e898f0d9a 0x29226b5c22f0636 0x1d421d84f10cda))) (q (q (w 0x19b659f899d14ae 0x21744d382e11735 0x1ad42bf895b12ba 0x263c3bb8e5f141a) (w 0x19b400d8b489737 0x22e44148917069e 0x10e421d8b9b11b2 0x1ddc4ce8a571cbe)) (q (w 0x19b64c58667131e 0x19b22fbcc1d0bed 0x13a2336c0470c72 0x10ec2778b9b133e) (w 0x2cfc4ce8a570872 0x197a336c66d0c72 0x35ac33642df85be 0x267e1198dec8cdb)))) (q (q (q (w 0x21406883e50cd9 0x10ec5cd43e594fa 0x19b64ce8a570872 0x445d44b498c72) (w 0xf945cdc05d001a 0xb4c6d443e594fa 0xc7c19d835d0026 0x9dc5978de70ece)) (q (w 0x278446487d5120a 0x1b3433684ad097a 0x10ec24d4c1d931e 0x263c4ce8a570d9a) (w 0x126c25689068937 0x2cbc18f833d100a 0x23644978727002a 0x29d260ecc1d10b6))) (q (q (w 0x2d5418582591806 0xc3432e8199009a 0x20a407080ef0fbe 0x11b45218a490dc6) (w 0x128424e80d9088a 0x23d404384290712 0x10b421c843b0f72 0x2cfc333870d0cd2)) (q (w 0x262c326899d14ae 0x24bc46c885b032a 0x1c9c31c80a71172 0x2140688c1d1692) (w 0xc72326c3e514fa 0x2dfa601c23104ee 0xe244fc84290e52 0x29c2536ca6d09b6))))))))) (q (q (q (q (q (q (q (q (w 0xf145364a718c26 0x12b44f04a6d8ca2 0x3d25bfc7270cda 0x2cb4524801b0cea) (w 0x1fec40f8e67190a 0x262c33388ff1206 0x12b425e84b50972 0x283435a895b0cda)) (q (w 0x2c6225ec2ad0afe 0x245c48384ad14e2 0x12f448b880509ee 0x4940b1814f02b2) (w 0x2141f28b7f014e 0x29c453644bd8c9a 0x2cfc3dc88f5010e 0x193431c8125122e))) (q (q (w 0x29f425e8b49120e 0x29d424d466d810a 0x18e43368151100a 0x236442d864d16fe) (w 0x2141f28b49125e 0x6ec3f443e5897a 0x6ec6b0449b8382 0x42c24d833d17fe)) (q (w 0xbee0d88aad05f6 0x6c44da81830935 0x60e141829b053a 0xa6e25681bb163d) (w 0x207214ec1bb0cf1 0xa7463184bd8376 0xb440fb85710722 0x145c273464d8cc2)))) (q (q (q (w 0x127c14d84450cdb 0x27040c1864d01b2 0x184c0ca84ad0936 0x262c38681b1149a) (w 0xb4c2bf8a0d0d6a 0xbec0ca84ad10ba 0xa6e0dd88288307 0x60e0d88a4d0306)) (q (w 0x60c0dd81c31ac1 0xcf459741838362 0x1045488d0685f7 0xb4c5b6811d007e) (w 0x540ca84ad10ba 0x3e424d89c1019e 0xa6c0d887410f8a 0x343a0849b05f6))) (q (q (w 0x2140688183002a 0x60e1f281b114fa 0x29f454f8983055d 0x4743b18118855f) (w 0x6b40ff80831b96 0x2f405b8d8905a2 0x217416982af0186 0x60c5cd81b1095a)) (q (w 0xabe0428a7d07ca 0x1c9c0e08d891009 0x6c454f8195055e 0x29f41f281831736) (w 0x19360dd8700855f 0x309233ac49b029e 0x2844322829d0b5e 0x7dc54884c70a32))))) (q (q (q (q (w 0x47401f80410c26 0xb4c2f18b6d05a2 0x283435a885d134e 0x126c4e087c50362) (w 0x2dc31c829b002a 0x19d432680c3017a 0x3440c18b9b055e 0x2161f28a7d010a)) (q (w 0x2de34a801b1d0d 0x94a061c0851111 0x34611787bf00f2 0x1efa0c1c0c3010a) (w 0x4040d7829d8106 0x18ea157c34b105e 0x2554235832f177a 0xf14143876709aa))) (q (q (w 0x2af472284271b3e 0x10ec47d87bf010e 0x295c4cd8b4d085a 0x1ca4472886709ee) (w 0x262c382898f0f06 0x1354227890c87cb 0x109c30983c512a2 0x1efc21688fb010e)) (q (w 0x255427a899b169a 0x239c1f2880b05f6 0x263c394873704ee 0x4a17dc98b0e0a) (w 0x3e414382d103fe 0x24340dc87e505ca 0xd741698881105e 0x2cbc18e831f044a)))) (q (q (q (w 0x263c36682fb123a 0x9dc473893d055a 0x60c39b82af0e6e 0x282a0c1c0c3010a) (w 0x1b0421d846b0512 0xcc41ae8a571cce 0xc8c27b813100d6 0x262c382898f0d9a)) (q (w 0xa1c6cf41b9868e 0x94c33882270d1e 0x219c20780751c8a 0x1efc03c80471276) (w 0x3a545d98b7a80eb 0x2d34278898b0dee 0x23ec758898f0e52 0x25b41a7801b00ea))) (q (q (w 0x202c3df8ddf105e 0x2394433891d0372 0x262c33380c31276 0x251c0c188bf068e) (w 0xf8464c4075810a 0x30c473893d011a 0x3ac2143c075010a 0x13bc27483c516f6)) (q (w 0xb9673d835c855f 0x308419285a50cbe 0xe445ed8be10dc6 0x1bdc3c186cd1d2a) (w 0x2d3423884371316 0xd1c59f898f0e52 0x23ec1578b4c85f7 0x1ca437b8075050e)))))) (q (q (q (q (q (w 0xd1c4a3898f1316 0x1d60428183117e 0x202a143c0ad08b1 0x40452142af8a2e) (w 0x32413d89508663 0xf1426d8445089e 0x1f9403680cf0ca2 0x133c09d834f01b2)) (q (w 0x30c198882f12da 0x199c48680750e6e 0x202c1a3898b0e0a 0x60c45f891d0372) (w 0x21443388e51276 0x2afc00d84a28193 0x2dec5a684a7099a 0x2cfc74a83910a5e))) (q (q (w 0x247406488fb086e 0x1cdc053893b10ce 0x263c394890d00ea 0xd1c4c5870d0dee) (w 0x2144a38183117e 0x269430989508193 0x253412a838903ee 0x1efc0438d470852)) (q (w 0xd1c4a3899b085a 0x2e5424e427b917e 0x1efc04384290712 0xf96277842d0a6a) (w 0x2d1436082890cbd 0x1166191812b1cae 0x94c0c383df19a5 0x1efc04381cb0ca2)))) (q (q (q (w 0x12ac22c880b019e 0x13bc1f2899d1ab6 0x219c198882f04f6 0x1cdc061893b11ca) (w 0x262c386890d00ea 0x2140c188bf068e 0x312441740c38192 0x2d346ad806d08b2)) (q (w 0x2cfc74a852f05f6 0x132c06188fb086e 0x262c39486f70192 0x2394433890d131e) (w 0x22fc1a389471276 0x21403a87370306 0x2cb40778e4e80eb 0x24ec4728867121a))) (q (q (w 0x202c48e834b09ee 0x5740a98165105e 0x1d40238125010a 0x10ec255899c8187) (w 0x3a427886d88193 0x20bc4b68e5b01de 0x6e4733880b0292 0x24ec4728867123a)) (q (w 0x262c3338047024a 0x60e45f83470192 0xc8c3608e771689 0x554417880b144a) (w 0x262c333818302be 0x22fc1a38125121a 0x21415680750186 0x60e725890c8187))))) (q (q (q (q (w 0x202c48e834b09ee 0x5640a78163105e 0x2140618737024a 0xc84136427b80ea) (w 0x136c5b48b55089e 0x1aac32e804f009a 0x3bc27886e10dc6 0x20bc4b68183069e)) (q (w 0x199c382880b028e 0x262c0dc8e670192 0x24ec4728867121a 0x22fc1a380a7024a) (w 0x30c39b82ad123a 0x326042827b00ea 0x2d14360810b1ced 0xc8c4178347131a))) (q (q (w 0x56c0a888bf1016 0x30c39b827b0192 0x1d40928085055a 0x5640ae873680eb) (w 0x36246ef87368187 0x6ec40587bf105e 0x21403a81b10382 0x2160e28d9080eb)) (q (w 0x1b8a064c39111f1 0x75c2e9418389e6 0x2aec6c3426d83aa 0xbee2278ab684f7) (w 0xc742d0836b03b9 0x2512198cc030462 0x32630484a10192 0xf964c786cd1835)))) (q (q (q (w 0x2cbc030800d0e39 0x2fba22cc45f186a 0xa7c62844cf8bca 0x297c52183e88b5f) (w 0x19e65108eba8ce3 0x17e02f80570ca1 0x2cea347c1c30f31 0x19d2360c15d0382)) (q (w 0x1cd233ac49b02a6 0x6ec41347638382 0x260e2298e9e92b7 0x8da4c6c2051c35) (w 0x276211bc55d03e2 0x8bc18e498f812a 0x27660468b50936b 0x18da508c089193d))) (q (q (w 0x59438e4a6d86aa 0xdac212471d801a 0x5400b4a7186d2 0xb8c5d74a7d8022) (w 0x2ab6167831c953f 0x1d3a55bcca510e9 0xf8438e4b1f85b2 0x284e6f98a128e3b)) (q (w 0x21825a4c1e51d51 0x2eec4434b518daa 0x2d260ef8b4896ff 0x31f25cac5a50b29) (w 0x2ebe12a823d03d2 0x1fec4848db9121d 0x157c17a862a9767 0xbd60f981ed0ac6))))))) (q (q (q (q (q (q (w 0x1e8a5ddcca5187d 0x166a5deccfb19b6 0x14ac48f4bef880e 0x1e6a60dc94f11fa) (w 0x2a844154c1d8366 0x135a612c821103a 0x23ba628c0630276 0x6ec49344bd897a)) (q (w 0x31f60db87d898c7 0x2faa642c0ab138d 0x6ec4104beb868e 0x318e631882a993f) (w 0x334e3eb81bd0ff9 0x18c09883290f41 0x341e0e187e08653 0x1eca6b0c1c70f4d))) (q (q (w 0x70c503468f8d1e 0x2d1451f8c0c9ad7 0x1e56031879514ae 0x19aa606cc9f1221) (w 0x10dc476466b80c6 0x361e1e68afa993f 0x208a683cd07124d 0x126e24d87ff0366)) (q (w 0x266c6d0c4371039 0x2d9c4df4da580c6 0x89429949bf80c6 0x2ffc28a427584ea) (w 0xc6c13a83188a2b 0x310e1048c4284eb 0x162a661c0631985 0x53c0ef4da9842a)))) (q (q (q (w 0x23dc74585929b5b 0x8941244dbd91fa 0x53c0ed83169bcf 0x14565ff8515138a) (w 0x36b26d9c0631b65 0x3774496415382a6 0x603180009b5b 0x76a6f6c717183d)) (q (w 0x38de18e8df3845e 0x33a2720c543187d 0x20ba725c35d063e 0x2052727c92b0376) (w 0x208a73bc8990376 0x2a0263ec7c518fa 0x34f44154a8180c6 0x307660e879c9a7b))) (q (q (w 0x66a0cbc063032d 0x18c24e419b80c6 0x14fe031853e893b 0x66229dc0630a75) (w 0x18c0ce419980c6 0x136603184d8833b 0x135226bc06309ad 0x18c29e44d580c6)) (q (w 0x14e603185388a7b 0x128a250c0630941 0x18c24f44a380c6 0x136e03184da893f) (w 0x107220dc0630835 0x18c20c441d80c6 0x107e031841e8833 0x2b0a547c063151d))))) (q (q (q (q (w 0x18c52b4ac380c6 0x28d60318a3494af 0x1d524c0c0631301 0x18c16e475580c6) (w 0x2666031899885bb 0x283242bc06310ad 0x18c4c54a0d80c6 0x1e4e03187929317)) (q (w 0x2f725e9c06317a5 0x18c5aa4bdd80c6 0x2f7e0318bde96ab 0x2f6a596c0631659) (w 0x18c6104bdb80c6 0x27b603189ec9843 0x2672011c0630045 0x18c4d6499d80c6))) (q (q (w 0x269603189a4935b 0x2caa5e5c0631795 0x18c5ae4b2b80c6 0x266e031899a96bb) (w 0x1e3a4d3c063134d 0x18c164478f80c6 0x1e8603187a08593 0x389a6e8c0631ba1)) (q (w 0x18c0354e2780c6 0x26ae03189aa80d7 0x396a3bcc0630ef1 0x18c7004e5b80c6) (w 0x399e0318e669c03 0x39fa5b4c06316d1 0x18c5cc4e7b80c6 0x2176031885c9733)))) (q (q (q (w 0x3ada2b3c0630acd 0x18c3174e7f80c6 0x3a1e0318ea28c5f 0x331a4cbc063132d) (w 0x18c4c84cc780c6 0x2d0e0318b429323 0x37c20dfc063037d 0x18c2c74df180c6)) (q (w 0x133e03184ce8b1f 0xa8203ac06300e9 0x18c06442a180c6 0x2cfe0318b3e8193) (w 0x3972271c06309c5 0x18c5b24e5d80c6 0x6e603181b896cb 0x27ea1f2c06307c9))) (q (q (w 0x39944c5406380c6 0x399638684a093f7 0x37e06f8a131029 0x1e82194c4fd0651) (w 0x28b42514a138262 0x286e50d845e945b 0x2422015c02b041d 0x291a4f8c3cd13e2)) (q (w 0x9440004e8b844a 0x3a7e4c4853c9d2b 0x12de25b84bb0dc5 0x14f2751c6151145) (w 0x3402753c42f09e6 0x13bc5574ea98c02 0x36e06d865c9d67 0x62a75bc0830f79)))))) (q (q (q (q (q (w 0xe1c08a840d0816 0x2c436c41158992 0x30dc172440b88da 0x14f2172cdeb0cbe) (w 0x71c0d4440d94d6 0x51c3984ebb8296 0x2c9c67d8ebf8352 0x1f8c0e088090f7a)) (q (w 0x6c40dd882d0386 0x3ec6ef8730964f 0x20243de8b2701ee 0x70c0e0882d0fc6) (w 0x27ac29c4b278376 0x1cc2769c4ad1316 0x48a76cc0fb01ee 0x3b7e0c28edd8902))) (q (q (w 0x674770c423027d 0x2e460ae8b909dc7 0xd1c1928df70ce5 0x1ee03d8e7c8ce7) (w 0x2da273eca3f183d 0x2c443984ee5864a 0x2c9e59389289dcf 0x66a774c1c70f79)) (q (w 0x1072775c70f0846 0x29ae21b853f14d6 0x14fa776cc3706b9 0x9fc0d44eef886e) (w 0xb3c5c8427f835e 0x2e462a78d1d14c2 0x3bc6712808d03b9 0x3352634cc690855)))) (q (q (q (w 0x3aca779c1630182 0x28c43754eb3863e 0xb16162831c9463 0x174277aca3d0941) (w 0x2b2c2f386ab17d2 0xf3c1a38abf0cb6 0x2fa61048d748d57 0x9dc597827b10d1)) (q (w 0x2cbe1028d7484f7 0x2a0277bc5e50dd5 0x4ac5994ef9889e 0x3bee386873c9667) (w 0x253277ec44f09b5 0x108c0cc4eff8a8a 0x246cd46f98df2 0x2346c64d9b801e))) (q (q (w 0x23611c823d000a 0x8e617982f119d5 0x153e2f0854f1a41 0x2c04585806d1c5d) (w 0x3636025864e9603 0x135a37cc6f90835 0x28e43224e2f889e 0x3c0e22784a29e03)) (q (w 0x3c1645988610ffd 0x14f2783c7651419 0xb8c3e94f0989de 0x3c361c7856c9e17) (w 0xaae069833f0555 0x289219fc2650ea9 0x1c344c541b7836e 0x3c3e73e8636944b))))) (q (q (q (q (w 0x106a788cdd9183d 0x32ac60f49f193e2 0x165a789c44f1957 0x128a78ac1d303ae) (w 0x3c5e26d819d082e 0x1bfa50cc6131431 0x37ec6b846ff8c2a 0x1d443c94d7193c2)) (q (w 0x5c60b888788ea3 0x3c6608c8cf910f1 0xa404d824d0f45 0x291c01d8f19005e) (w 0xcd40ba831102f2 0x14ea0bacdfb0672 0x26c3d7417989ea 0x5cc04d4f198076))) (q (q (w 0xa46f080009e37 0x3c760ca89e91bf6 0x24026f0cde110f1 0x1ca456284a502f2) (w 0x38ae61b8e2a9e3f 0x243425a84b90a7a 0x5e427a89cd06ba 0x48448082d305e6)) (q (w 0x1c5c36687291e3e 0x212448186850d06 0x23fc0928ac5118e 0x37ec01d89e902ae) (w 0x37824e6cf1d032a 0x49440f819900da 0x27a40b889cd158a 0x131a4e6c1951bf6)))) (q (q (q (w 0x2d61db8519016a 0x26c05a81730235 0x66403680350f5e 0x207c56289051192) (w 0xec0b88175024a 0xbcc10881951bf6 0xede03f8878816b 0x5cc78c84c78f5e)) (q (w 0xa5431284a50236 0x25cc366835d0666 0x243405a86870d06 0x212448182d305e6) (w 0x27a417f816d158a 0x243c78e8dfb0076 0x37ea05ac195139a 0x180a263c195098e))) (q (q (w 0x131c3d7809d0776 0x3540b981770c8e 0x243c05a81190242 0x232401d8f1d139a) (w 0x6540ba8dfb120a 0x18a415282f68077 0x16c44af80a4816b 0x23240698173148e)) (q (w 0x28dc4ca4177920a 0x65c2628687121a 0x5dc08c80d9022a 0x23242f18483016a) (w 0x12940928ac5120a 0x12040bd80a4822b 0x241446481150c8a 0x4566fd803913d2)))))))) (q (q (q (q (q (q (q (w 0x13c5e884950cad 0x65c26c86d5147e 0x27e4399872b0332 0x13d478f81790d06) (w 0x129408a8177921e 0x2b1446388491206 0x55c47f8125103e 0x27a444a817102ea)) (q (w 0x45648081950076 0x1b406c8f1b0235 0x4945628199032e 0x11ac1d78e2a8907) (w 0x135c31d81790a7a 0x46a263c4f509b2 0x29405181730052 0xedc78d45b18072))) (q (q (w 0xa9471a46038072 0x191430181230316 0x16c4216853d09de 0x131c4878039158a) (w 0x1a0c38b8a3f0e52 0x168c08a84830d0a 0x2b1446388491206 0x55c47f8125103e)) (q (w 0xec4f4817102ea 0x24040ca8dfb0072 0x243c0bd8646822b 0x1a0c2168f1f013a) (w 0x364014819712fa 0x23fc092881f158a 0x27a40b8817502ae 0x24040ca8dfb0072)))) (q (q (q (w 0x21e204ec4a5022a 0x34c0b98a471bce 0x2d43218176854b 0x240c252809d0232) (w 0x207c56288c71092 0x22540ab88ff024a 0x24046fd803913d2 0x5d401d8115054a)) (q (w 0x243a04ec19502e2 0x149c0bd84f50c8e 0x364014842d0136 0xa9404e811b0b62) (w 0x49440f8ac5022a 0x5c40ba815711fe 0x37ec01c803b13d2 0x3a3a01dc901032a))) (q (q (w 0x72c01d409d8672 0x26604c8e8c816b 0x12d42f28e0d0dc5 0x14ec29e826f0972) (w 0x195c32f84ef0d4e 0xc7c14581870666 0x28fc366872906ba 0x4243428683014e)) (q (w 0xa4486819b1586 0x46c16982f301b2 0x231c42489030246 0x5b417f8895158a) (w 0x1b440f804913d2 0x78c03c8878822b 0x45406788c902eb 0x72c480803f016a))))) (q (q (q (q (w 0x2b142714115876e 0xc7c277818682ef 0x243451b817682f7 0x241446480691642) (w 0x12448081cb13d2 0x5d20bbc115094a 0x5dc0528099019e 0xfc0e589051192)) (q (w 0x26608a83b7016a 0x80401a81110435 0xe1c0f183bd076a 0x243208ac0d5019e) (w 0x48c16982f309c6 0x24144648001022a 0x45602489e9158a 0x28dc06a8eaf06b9))) (q (q (w 0x12041dd8b21070e 0x261439986d5022a 0x26c216806500d2 0x2b1448288c90146) (w 0xfc48081cb13d2 0x26440f80b50092 0x12c1458c58822b 0x66c15d82bd003a)) (q (w 0x149c39984230d76 0xc7c0c384ef0a7a 0x19740c1417586ba 0x7402580af028a) (w 0x65c15d82bd0a7a 0x1a0c51189eb0336 0x10b40ba86cd0da6 0x243405184b9096a)))) (q (q (q (w 0x46c16982f301b2 0x231c42489030246 0x5b417f8895158a 0xfc48081cb13d2) (w 0x26440f80b50092 0xd205ac115094a 0x1a40f18387076a 0x444108809b00ca)) (q (w 0x33c06a803f0396 0x86c03489928223 0x484084802f0136 0x72c48288c90222) (w 0x4542528099007e 0x28c05a80cf01aa 0x5c401f81cb0132 0x2662528a5680d3))) (q (q (w 0x2aec0c38d7d09de 0x12404e89e9158a 0xc6413a828101a6 0x2740e58901120a) (w 0xe4003804900d2 0x3a2a05ac1cb0076 0x2d45ff831b1ae2 0x1a404e81cb0076)) (q (w 0x1e4a01dc8790092 0x169478740698ebe 0x94c015824e813b 0x15bc4d187928057) (w 0x356589853c816b 0x109c21483db190d 0x31c1404111887e 0xa2c0558658822b)))))) (q (q (q (q (q (w 0x1aec1ae82b9057a 0x19620a2c13f0daa 0x8c472541718516 0x2124481814482eb) (w 0x24020bbc2ff158a 0x60e56284a51dde 0x22544858a1902ed 0x1220bbcd7b0092)) (q (w 0x35ec6fb41e3958e 0x9be3bf8cbc8437 0x9bc0f486ff0055 0x28dc02488790462) (w 0x2b6424b8ca884df 0x178c53642a58c56 0x169450686b5054a 0xb4c6bd826f1212))) (q (q (w 0x1e0c44a82db146e 0x4a2137c90f0436 0x23fc3fd84ef07b6 0x23ac0bc8cc70a76) (w 0x129459081831202 0x2324024890f04de 0x1f5451b8905158a 0x86c394889505b2)) (q (w 0x2f0c04981e28307 0x2bf4062837d13c2 0x1c7443c89051192 0x1502049c049187a) (w 0x28341d385e30eca 0x24245e18b83092e 0x240c61e809307be 0x35ec48288c71192)))) (q (q (q (w 0x2b5a049c8ff0b8a 0x197c3ab8957134a 0x12fc1d983ab15de 0x24c47584370a7e) (w 0x13bc28084f70a0a 0x2b1446388491206 0x1d6c16a82db1af6 0x86c39481830c5a)) (q (w 0x28dc44a82d902ee 0x60e24b8bca8127 0x11ac0c18ac71211 0x1ebc25f808708e6) (w 0x14ec475843b0872 0x24040498b4d0a7a 0x21e456288c71206 0x225416d82d91af6))) (q (q (w 0x1240bb821b0e52 0xec3d740938ff6 0x225416c87d50126 0x283414581a28127) (w 0x37dc366835d0666 0x2b14424890302da 0x13620c1c62d05fe 0x112c37041a389ee)) (q (w 0x399c29e84d70876 0x78e60f871709ee 0x13c4d58c43120d 0x278440f8199092a) (w 0x231c424816302c2 0x240210dc125158a 0x87410d88ff03c6 0xc6418b812500ba))))) (q (q (q (q (w 0x199c15c82bd04b2 0x1ebc506898b13de 0xcac48486950cae 0x1ca41ae8175063e) (w 0x232442489030d9a 0x60c3fd8ac5118e 0x21e46bd81770126 0x35ec6fb8049112a)) (q (w 0x60e1048e2482ef 0xec06c8ebb01bd 0x1aec3fd87af057a 0x37dc366813f159a) (w 0x35ec0498177121e 0x24e0248895158a 0x1fec48785071765 0x241c2a285fa82ef))) (q (q (w 0x18b4305860d1216 0x1dcc01d890102ee 0xac432f87d50f5e 0x28dc16c82db05aa) (w 0x2124481831f06ba 0x16340498895158a 0x28343b287830d9a 0x186424b41e39af6)) (q (w 0x13bc2df853c8437 0x8742c985a30c8e 0x1e4c3af8ac50f16 0x3aa2137c0491af6) (w 0x86c13742a583de 0x86e305858d054a 0x1b8472b84391335 0x12e419586950cbe)))) (q (q (q (w 0x28dc271835d096a 0x231c4248903121a 0x2d72137cd7b158a 0x12ec29f40d581aa) (w 0x86c13742b18876 0x78e0f187290d9a 0x52c0e380830349 0xa2c3aa80d901be)) (q (w 0x1f5416c835d0666 0x240c0f187fb0076 0xbfc44a8ac51092 0x1b346bd804910f2) (w 0xb920f1c7af0c5a 0xb6477680d50562 0x16943d7803b0faa 0x240c0f1890f02ee))) (q (q (w 0x225456288c71092 0x1ca4366858d1af6 0x35ec6fb89010f06 0xec52e89088077) (w 0x12443c809303ee 0x12637b898a8077 0x49a049c3cd0ea1 0x3560cc819b01da)) (q (w 0x226451d8507099d 0x1fc445188a7114a 0xce419a8cde82ef 0x86e1e684da83c7) (w 0x224c450826f889e 0x9bc41642b1912e 0x9be40e88211056 0x2232172ce7d0c75))))))) (q (q (q (q (q (w 0x6621dbc34713d2 0xe8c5a7842b00da 0x138441c881518ca 0xc6c6418c35024a) (w 0x66405b830a8777 0x27fc4c58667165a 0x1b8a05bc347183e 0x210a185c4a70956)) (q (w 0x10c437143bd8092 0x171c6194473886a 0x120e2578d190a76 0x125e44f860d1149) (w 0x120c45189ab13da 0x13bc18c831f0076 0x13841e281b11132 0x36c2241c21d1146))) (q (q (w 0x273c10788a70c1a 0x8f412a8b1103d2 0x277424144bb8bc6 0x3646ab87cb0976) (w 0x13844488671012a 0xffc03083e91142 0x2df42bd448390de 0x35e41dd802f0906)) (q (w 0x154445284e11122 0x108c1ff83e90c22 0x14ec39689730e66 0x18346ab8d4d1132) (w 0x5da1ddc1b109de 0xeec18f817f013e 0x1834448889d0852 0xffc1f481b10c22)))) (q (q (q (w 0xc7c0bb409f9aae 0xe7c6bc8a390a22 0x22344bc809f0746 0x1834448889d068e) (w 0xffc1f481b10c22 0x226204fc4e1035e 0x355c0d88d4d14ae 0x13bc0d781ab013e)) (q (w 0x103c4f2860d09c2 0x25e204fc3ff07d2 0x31dc52b89b9174e 0x16c0d581b11132) (w 0x184427084ef013e 0x2dc40178c96813f 0x121457a41778d16 0x1844305854f1b16))) (q (q (w 0x2eb429d439f812a 0x13bc3a989eb1132 0x151457a83c50b2e 0x6c444f8d8b0ca2) (w 0x228c18e821d0356 0x325c41c80c1073e 0x2a2c0bb88a11af2 0x22446378a43012a)) (q (w 0x227404f8c988777 0x147c44c409f9122 0x5fc3f8809f112e 0x3102241c1ab0362) (w 0x35342418af5154e 0xe7c45183bb0c1a 0x355c41c8c970182 0x2a2c6bc803b02ee))))) (q (q (q (w 0x22446378a4301b2 0x15442bd439f812a 0x28f430443bb8c22 0x290a241c4af0a7e) (w 0x2eac4ce44bb9622 0x26e40e288990f96 0x2b442168c6d02d6 0x144db803318be)) (q (w 0x6b40d884bb000e 0x266a0b5c0951622 0x2c3c6e644c78a0e 0x131c44c44cf84aa) (w 0x5343f884cf114e 0x317c63484e1085a 0x9541a380330856 0x6c425d8005111a))) (w 0x5ac04a8b11035a 0x99f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425470),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(17,846849518089030855946956030024),(21,1035927981598785704),(22,1058466322915647623),(27,10603716638),(29,1491030),(36,2744382),(47,1035941724151701638),(49,29319845736440270149992480),(52,2973758),(53,3579078221850168524829),(58,1117019163707097185),(61,62871780292669494613074056),(66,824246153520562329),(69,932332544376094859),(70,8634112168222302503083),(73,3984978655114472964138),(76,977334451627868192),(78,563013732276879420),(79,38884604660562926508838059850421354550),(80,9298226494914899878030),(90,468430992672538662),(91,16616688734915927710245041187701604370),(97,9150427321111833264248),(98,120960977551507),(100,846824135369716858559388114966),(104,1116995523670270072),(106,67962582217077293945117595999240691726),(107,547234786332095277797200773256),(109,1012654900665982928595003195398),(111,100066162573335),(135,120406858768467),(136,571997215002192502084613578894),(137,12416393279),(138,1089987120515678387),(147,123615100178952994481725446),(148,990912328102273181),(159,3539006),(160,1338782645162543749576811622776838),(162,2312442301564637782956087240310816),(169,1022419930287661190),(179,837756402579759239),(181,71032029674157329888632886),(183,25942769225122153660684405521167855158816384720922),(184,34458075482583139919085586),(186,792352656692724705340506439712),(187,581890458266250536892253716618),(188,12987070831177367224352),(189,5903665253400881897533),(192,126457260597382),(193,1040445325121503367),(202,1523798),(203,10551816850933027127318),(204,10551816850933027127310),(205,10551816850933027094542),(206,10551816850382935736334),(209,12765583798203610013722),(211,5903674262249538740366),(218,10551974491763392094230),(219,10551929457416385806361),(220,247617327665806401165731299357),(223,62265435778904875726471230),(231,80273610948643),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(240,1058472370161983627),(241,8412566580757211185309),(242,873793445264703622),(243,873797843311214726),(250,107214464712872),(253,161631833481222),(254,161635054706694),(261,819750800968704134),(262,788217356233130129),(263,1035927981128999046),(266,128104850071694),(269,12765628834200420999194),(272,163831125205002),(273,163834346430474),(276,129204361732238),(283,129207985717422),(284,9187505471138766872729),(285,1053937981860438154),(286,1053944578930204810),(287,1053944579064422538),(289,1067478468093370536),(290,9298226495469085237418),(291,16913375373),(309,11289668611578937106450),(310,203417369329699),(311,7018312956572696246439134701535258),(314,73450656103665879947215002),(317,343036863428467489912269571095365558550662),(319,7637668204628749254806),(320,1089971177462849682),(321,1089973376486105234),(322,1089973376620322962),(323,282280555275775397087943393303),(328,6715331001493094449206),(331,126034796609696959604080660),(333,1035914782559707169),(334,1116988925526794360),(336,37783211944481459865616416),(338,1139547610627408053),(339,11585073225236054728730),(340,1103503417425625244),(341,76473560930495114746503321),(343,9335169515515353694236),(344,7018293144695921571928420030791706),(354,842274847426166938),(356,4612231017210392854588),(357,76473708765685620539818156),(366,4464503913093844582425),(367,123624471422195407838773273),(370,563009333223735356),(375,981886983817895994),(378,1121522215793639576),(380,846779546565034131),(381,111829881547431942942285874),(382,6752314571529672384654),(387,1414163272303001642),(388,1414163272303001626),(389,123314123386405015691821122),(390,117570471193471488694116358),(404,4612095886679368613917),(408,581900129672843494267743715462),(409,37480390031619712922959900),(415,4243030392569445408790),(422,11585118260682304167978),(423,10551947470165694996494),(425,76472970648196653763477643),(441,14794739153262386675778),(459,581900735574761486513669161099),(460,12027664488512367419398),(461,12027736546106405347334),(462,12027736550504451858438),(463,62568811067091977283616822),(466,8486439136441897910466),(475,100066296062006),(477,1053969871657287846),(478,32342566113845914806902846),(479,1612348596895367238),(490,12175256455500821782538),(491,262473514573395310948597170186),(492,31243321878943707634555287773012210295862385197087),(498,76472675203001665087537184),(499,8707921672962785788108),(500,1053955576194228362),(501,1053962173263995018),(502,1053962173398212746),(508,6715403060186576240673),(513,62871706699349633019265160),(514,8412701700842472407194),(517,16617236416925606785221221818539524102),(518,1508759207657734176),(524,1504246261309063238),(525,1504246261309063182),(526,1504246261309030414),(527,1504245711217672206),(529,3547423),(542,247617025176164644919093821506),(543,8412670175645416308881),(550,37783396492987540009615416),(555,12470404365078758055954),(556,599229174639565999459586490502),(557,12470512453668838203410),(559,14698438810),(561,119860996235410),(562,133055135768722),(563,133055538421906),(569,15052993570294656000066),(570,100066229608502),(573,73148646149313139567640714),(574,1139543761330069661),(576,1026942225639678146),(577,284755528844462396549617623062),(578,136355885326525),(579,626472622319213121990771024044),(580,73752592536779443454320793),(581,13355960682153647882282),(584,927837741177233486),(586,117570471175457090184601610),(587,100063612026934),(589,10604478497),(590,1540279456911474758),(591,1540279456911474710),(592,1540279456911376406),(593,1540278906820018198),(603,123314123386405014953541657),(605,932341340804694151),(606,113260301500449),(607,2434136767347830231678982132613144),(609,75263491412736369298186390),(611,4612122911575868964893),(615,62568774173603829864521782),(618,1558296054712647754),(619,1558296054712647706),(620,1558296054712582170),(621,1558295504352788506),(622,3187027),(625,4464548963384239259680),(629,990912328102002771),(648,8412710713539151020189),(650,73449401725068867697614982),(652,9335079443521531822237),(653,7637771789069647560758),(654,9335115470669551730844),(655,284755528844466903997535723542),(656,284755528881373903497283764246),(657,871585959133831136440144814112),(658,12987052816778052313120),(660,34760233285634986286137366),(661,12765628834750780792858),(662,12765628834200420605963),(663,12322888959833724805134),(664,67962582269071984779177599206112215050),(665,1026919683100868776),(668,1585320401323098192),(669,1585320401323098144),(670,1585320401323032608),(671,1585320401054597152),(675,194620672491619),(676,194621209362531),(677,194621209395299),(678,614092012594657278601729589426),(679,74962403921718345498902706),(680,16242262243),(691,2454458798891384087102366346305562),(698,13892837519),(704,1657384043413250121),(707,4427691511731091570722),(709,136355079848104),(711,1032479775976032704315389599826),(719,129204025663563),(725,37480722275694266527842370),(726,1139539913509298381),(727,139102986346675),(729,138554371817676),(730,824246703410520199),(731,130307833036972),(732,932341339932188702),(749,1693488158186602552),(751,921139219441970303187357958226),(757,3383355),(762,13724918087124272185396),(763,7626493056676983223133020365422626),(764,13724936103172250435636),(765,921139219441970303187357696050),(770,1134992874514653275),(771,1117027414004367540),(772,12618090910408166268950),(791,37783396438947093260394558),(796,102262702350425),(798,117581244339748101895807014),(805,2535600816705940878209742134288410),(806,5829828728713110102049),(807,14351864145614343323654),(808,1035941727305842822),(809,14499438098204019736582),(810,85771571437601),(811,213311967100962),(813,14942159955973048975366),(814,15089733908562725388294),(815,224856839192610),(816,16242229475),(817,9298086821201158496334),(818,113810124980367),(819,3514655),(820,3547451),(821,37782879880570134554337340),(822,1139531116342124698),(823,9998432544218889142278),(825,309521583517151596751792594978),(826,6899793937529641377825),(828,581900130890490747562029564038),(829,3547417),(830,6752197464743073595422),(832,3514653),(833,3383583),(836,932333094467477639),(837,1058448728514674830),(838,216060746170402),(839,10201727009),(840,14499591248083033849922),(841,118477903405421912725274630),(842,222108060123170),(843,12215107647),(844,162184676409378),(847,3186987),(850,1139547609687875765),(851,3186995),(852,1338782651207984607975840436797446),(853,154696009351144016668524345124043164013844877895416968382597185542),(854,1855549574715605080),(855,3187015),(856,56524034363538295227605134),(857,990912328639144083),(858,3449191),(859,8412710712439907877058),(860,86743637570071885569638431),(861,3547447),(862,95667310641286),(863,932333094467453063),(864,6899798441129268748321),(865,936862535503962271),(866,14942268070955837972498),(867,1117005969499996217),(868,37480390031619712855851036),(869,80273610948675),(874,3547457),(875,3252597),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285347),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,80273610948709),(885,13872496542762007986201),(887,1349335297463611990350640413746811213680492578),(889,26599578134329822517215302),(890,3481935),(891,3514703),(892,198094285300995596590237564942),(893,2028466291749516060052333485178886),(894,8080547705428576125083),(896,711649014735487006),(898,3514715),(900,3357663246472329019406),(902,3514711),(905,1010270902270517682980094640178),(906,29319698144468883111936022),(907,3416411),(910,1089991520239968395),(915,1035908187906162790),(919,11437373169657520209951),(920,1089951383434608754),(922,702641815480746012),(923,1116972981198831736),(926,12618090910408166268998),(927,8486430102296889712670),(928,824246703410593939),(929,1058442130840871051),(931,3911160132179350274058),(932,240187873930720264126225162266),(933,62476251402708054862894843431422951458),(934,3416427),(935,11437499272096421175318),(938,279253966913945622),(940,1053922586415644778),(942,931039112868096016611281748041),(943,3481963),(944,129207784136843),(945,5756041752418271895585),(946,3449203),(947,1139513522210095258),(950,125903880405126),(954,15705358563),(956,9150404802557564420126),(957,34760011924705551143452694),(959,2040035),(960,76473708738656327737770163),(962,1053941280395296874),(963,10551929453568162258970),(964,7651246166),(965,8929070911221921120426),(966,4206308040108220506130),(967,563013732344234046),(968,396364600662482975),(969,3473470),(970,309521583406471126811574272031),(971,10551974509357457203214),(976,27808651491857247890653210),(994,86871619936289),(995,684627416971264024),(1014,13577366652532061610064),(1032,122408203798455938494070850),(1033,2974031),(1050,873778601589293190),(1052,819735405792378934),(1054,837749804301860922),(1056,225331384312137681361747558431),(1059,927821796849270862),(1061,932356186829086879),(1063,981864992377716826),(1065,30225580726326077035724806),(1067,4612231017761222754366),(1068,12618009843415447429145),(1070,544992185666748472),(1072,11806195462790361382941),(1074,34714767393885933318021884050347961804440849514530),(1076,9298001285247925452954),(1078,1135006073687965820),(1087,8412701696994047139979),(1088,6899911046515867771027),(1111,102262702284858),(1140,1134987379708313724),(1176,1035926881885814886),(1184,76171477310752275358351477),(1196,1504255607157899334),(1197,125904685375521),(1198,196819561537571),(1200,113813010628689),(1201,113813011112078),(1202,3383655),(1203,136354877743200),(1204,837753100084658209),(1205,10551947470165694996502),(1206,708176663915671796788658708502),(1207,1058459725644046478),(1208,102816283074587),(1209,3449209),(1210,824246703410585742),(1211,837722313356206107),(1212,12215238719),(1213,13892706439),(1214,240186966941153587736965496854),(1215,12986944727088460202013),(1216,36573806509514864780902425),(1217,19109680895795185690677187267669344262),(1218,1585320401054597151),(1219,1693419988130259032),(1220,2892063),(1221,3506238),(1222,113811735830663),(1223,7637740263871517638790),(1224,544992735422562360),(1227,614087779583022854368356139064),(1228,544999332492329016),(1229,436899746759032864),(1230,436897547735777312),(1231,1058470171944280203),(1232,11745443855),(1233,3481959),(1234,4243233078742872473638),(1235,544999333499174974),(1236,95664021905433),(1237,4243233078743140909098),(1238,563008784273375294),(1239,13355924648406880313355),(1240,1058439931279917086),(1241,113811198918815),(1242,842270998598467723),(1244,12483739711),(1245,1094477526070542490),(1246,10551929453568162258958),(1247,9150404799259163983904),(1248,10604380193),(1249,12483674175),(1250,8965991420966902775942),(1251,4206308038458818846738),(1252,1396182408629731366),(1253,916177787583101432530488442964),(1255,139104596893867),(1256,129207784038539),(1257,7490080713748104462364),(1258,104576031414278396255133725),(1259,2028478672963555933725056765018140),(1260,13892706443),(1261,1139513522008596634),(1263,932341340871843994),(1264,80273610948694),(1265,61479310120983581885907998329176211490),(1267,9297875165764312416380),(1268,102816552321087),(1269,3514721),(1271,3449143),(1272,100953940049925979601756174),(1273,96218408665131),(1274,1040432130981970062),(1275,707150362641645626),(1276,3383643),(1277,3357586662186302021646),(1278,8195009592078595304595242908794914),(1279,3416379),(1280,2580767),(1281,846779546028318867),(1282,995415924709228640),(1283,80273610948704),(1284,6862904954082770862138),(1285,30226244885683271100694562),(1286,3440702),(1287,1139531116141191322),(1288,129204361617547),(1289,27808651491857247890653213),(1290,1058466322915647686),(1291,103915594293390),(1293,986395533261389980),(1294,64080595611984007657504902),(1295,120410617782426),(1296,14765744323),(1297,3383607),(1298,2809918),(1299,2629943),(1300,16980418780),(1301,3449175),(1302,1292580927314640918),(1303,3383639),(1304,12655011433897177579545),(1305,2547999),(1306,4612231017210124419128),(1308,9335079443522806939842),(1309,136351656386614),(1310,2892119),(1311,3416445),(1312,136351656443961),(1313,932341340804694166),(1314,932333094467510411),(1315,98967590600790),(1316,14315123807345938333762),(1317,990912325216264334),(1318,788217906391629963),(1319,720663361889706131),(1320,842261101920067731),(1321,113648177664730144894091320),(1322,986391133402873998),(1323,436899747295903776),(1324,87420772114510),(1325,842260551895662682),(1326,129205167055014),(1327,788217356300238987),(1328,842269348257251467),(1329,12214599743),(1330,127005875363982),(1331,12618090908207934595091),(1332,3383631),(1333,3579064710502268796942),(1335,34760011924706101771681818),(1336,13960339651),(1337,138548934582331),(1338,1035930179346415677),(1339,1089973374874959933),(1340,138550143320125),(1341,1135035759427665981),(1342,13087408262),(1343,1612355193964904486),(1344,414381199000584218),(1345,8633787858466026315806),(1346,8929278060856559296542),(1347,1053905541636317280),(1348,981870487116439579),(1350,113812004266123),(1351,279240771163570190),(1352,16644874457),(1353,12322906976431257542726),(1354,138553096110173),(1355,116009685147786),(1356,109413152178311),(1357,1094495670428213395),(1358,3383667),(1359,37783396492986990253547545),(1360,3948017612972844769342),(1361,1040445877024571527),(1362,1657391190574424144),(1364,716158662750707862),(1365,932341340737495070),(1366,842273747041992855),(1367,1711436585058926652),(1368,37783175050993312379519038),(1369,7158183480144327598237),(1370,3039543),(1371,13893132447),(1372,1544801199621603384),(1373,102816753819802),(1374,102816082665614),(1375,2028466290842674116885172300431366),(1376,8634067138824709456076),(1378,704545),(1379,129205167054990),(1380,445884951620042758),(1381,13872496542212319518776),(1383,282270278373146871828672757766),(1385,9298275992726473170974),(1386,3416435),(1388,8053899350),(1389,1117021357562339383),(1390,16711041110),(1391,8053997654),(1392,7651115062),(1393,8634062628074900676755),(1394,986391685037965471),(1395,136349642858551),(1396,7505387856700126030729720984199195),(1397,13651153631026661179442),(1398,9334926302439818911901),(1399,1657384043480358991),(1400,114363101986891),(1401,1135028616293875868),(1403,136351924822074),(1404,14020088512500852416604),(1405,1630371791766306890),(1406,1089992070801293514),(1407,14020088512500852293692),(1408,3225274543752818964565806073634890),(1409,16710811702),(1410,86441553801710807428620317),(1411,136352528539703),(1412,13651108582383788974135),(1413,284757342233196325944452268058),(1414,76472970792326687528386754),(1416,11745288327),(1418,819742553087795254),(1419,87971601694743),(1420,29319845736440270149648410),(1421,262466865186225991416331493382),(1422,1693419987324829721),(1423,11437499272096353820694),(1424,9187505488733100589209),(1425,11806443162419402809376),(1426,986376289995956366),(1427,16241279009),(1428,29319698112943136233275424),(1429,36574286156395326617550880),(1430,279240771163602966),(1431,463044889506092206454371106879),(1432,299612622593935916802236678166),(1433,215419400557778545337688121373),(1434,1612355193965133894),(1435,1396146674501828630),(1436,450391852064268298),(1437,6899798441129537486876),(1438,103367622207080622914215958),(1439,436897547668668448),(1440,59485042142221567771490253207658119174),(1441,4612122915973915475997),(1442,53330340937759),(1443,6973711528656550731867),(1444,9298217465724473000070),(1445,57128644878783260614418486),(1446,1585320401323024416),(1448,15975159623448720048157),(1449,87421510402081),(1450,32438948806682),(1451,16644423769),(1452,819743653538218012),(1453,55012065360183035232477238),(1455,111612175433867),(1456,927841585306673206),(1457,29319845722928921377816598),(1458,542278793642921171429886263318),(1459,136351656902713),(1460,32989308600346),(1461,13208332681418425622535),(1462,55616380669045303061651592),(1463,12765561280205473407007),(1464,1058448728716075162),(1465,11806461176817912307744),(1466,14020088499304430796829),(1467,247614002861602096447494873094),(1468,309521583849251543470790049826),(1469,12322888965331752706122),(1471,1135040158682259573),(1472,36574286084318489246695449),(1473,1139544861848600780),(1474,13208332681419164295238),(1475,1504255607157899278),(1476,16617114724944771795730637837180223498),(1477,1022417731398590602),(1478,12507189738243388162054),(1479,98967724851368),(1480,71032435610619941236367519),(1481,981886983818403975),(1482,1630371791766110250),(1483,120960976576539),(1484,20605488388509700368837798718706532384),(1485,11745321099),(1486,824254399991963786),(1487,129207784521837),(1488,1139544860908806301),(1489,1135036313882042570),(1490,9298217483321558556876),(1491,8929066404873044705419),(1492,873794546387083410),(1493,819708464468508697),(1494,5866744739803985289270),(1495,579416089308092343225110610058),(1496,36271648796553706618847303),(1498,2974039),(1499,71032730817082911062605962),(1500,11806353090426855424025),(1501,581900130410798836606309752970),(1502,87971601784967),(1503,819743653539029046),(1504,13577366647034503503951),(1505,626472924144776597936163848386),(1506,2068998919981883390543564107759622),(1507,123615100291544634567647238),(1508,11806479223652149010464),(1509,522480785270915134),(1510,3689592037711708176390),(1511,103366642786331),(1512,114859759342597480827494432),(1513,827042477460455760500823244872),(1514,767558189680284468151704805398),(1515,931043344219167655751412547668),(1516,986403780672577695),(1517,1504253408134668358),(1518,8296332496021207130562548075782162),(1519,846853145309220565352855535686),(1520,2515266406971510306941989988876316),(1521,500916249595990120877827675837286534676546),(1522,1630361895557636173),(1523,130305953980587),(1524,571984821889025285274668744767),(1525,1441220604195176480),(1526,102816485294234),(1527,1058470171273437386),(1528,819754099772031030),(1529,95668317446297),(1530,1139544311085883549),(1531,3579064710502537543712),(1532,986391685037965469),(1533,1089975025887764626),(1534,8929066404872709161106),(1535,846779546028187787),(1536,1058449279075721355),(1537,8670811988390866796691),(1538,1139531114798727325),(1539,7707625170971151912696707281289250),(1540,136128068501605072126751667825461470355474),(1541,103367400792108542938767439),(1542,119857371365409),(1543,1135036311331627183),(1544,102816753819818),(1545,1657393389329195085),(1546,1657393389329047629),(1547,981870490338205789),(1548,9334903784443359903912),(1549,856730678146176996341057290266),(1550,86871888756769),(1551,3407934),(1552,454634856505781752285016908601761049657410),(1553,113811668459574),(1554,579421832443497143635309740062),(1555,58639654547857848767987850),(1556,284755528844466903997535723546),(1557,75263602025646816876478609),(1558,1139540462862295197),(1559,34760417753075723381891134),(1560,130306826453197),(1562,986391685037899935),(1563,1842040973782655010),(1564,6383294111765278867592),(1565,9298249013467222335695),(1566,1089992070801252557),(1567,8670987639222433071242),(1568,70730204160225930347012234),(1569,127005338247303),(1570,1058449279075868826),(1571,846779544618852499),(1572,986375739837407374),(1573,11437373169657520111647),(1574,932356186829086859),(1575,297140974714950986839901093940),(1576,12765561280206010277919),(1577,30226724537062932370325538),(1578,36272091640017462015500322),(1579,1094495119531794579),(1581,86441553801713007995387935),(1582,1094477525197996179),(1583,936862535235526815),(1584,1666430276136091730),(1585,128653464518689),(1586,1040445326933483655),(1587,66195588525935864807866422),(1588,8634058125027579117706),(1589,23576488605835282509545478),(1592,8670987648019868237962),(1593,1094478076094660755),(1594,76472675500278829288685715),(1595,15502876726),(1596,28723388447),(1597,113811198886033),(1598,10604445729),(1599,896316391606640786),(1600,127005338452137),(1601,103366643761299),(1602,4206308038458818846743),(1604,96218677100583),(1605,13651113095330943262770),(1606,1103514961828012178),(1607,7158183480144327598234),(1608,13356577675302262276170),(1609,11745214503),(1610,6899906535768877908119),(1611,873796744135131270),(1612,68916852324294334302339214),(1613,1139514620849135674),(1614,842269348726947979),(1615,981897974974726225),(1616,100617059156103),(1617,7158124910807975280774),(1618,113812541137055),(1619,986376289995858059),(1621,522480784197009458),(1622,11437499272096421175334),(1623,9298217483319410770074),(1624,13872514559911175979064),(1625,986404327542382734),(1626,96218408804497),(1627,824246153117778006),(1628,100065759912075),(1629,626471110534645705914879328410),(1630,1135036313881641130),(1631,113259362132049),(1632,85770296361021),(1633,1491118),(1634,7600896314770914394139),(1636,127007485976711),(1637,752189109372567687),(1638,12282347634),(1639,2435231450148756340742),(1640,1089970077414260850),(1641,981870490875019297),(1642,8634062630277010899082),(1643,986391134678106271),(1644,788217906391597191),(1645,788217906391621767),(1646,986376289995923603),(1648,100617059295367),(1649,9298217483319410811034),(1650,120410617364573),(1651,846779545692659851),(1652,873801694353678506),(1653,1026919682631098536),(1654,810742502202261534),(1655,12214992959),(1656,842260551761551502),(1657,986399381686542483),(1658,71032804599555056316268682),(1659,1135026963334570077),(1660,101716571013289),(1661,87421443252359),(1662,19109822912278910582534009236425588762),(1663,76473487157030168680571050),(1664,1139544861848338604),(1665,130307833036971),(1666,837758052048511034),(1667,128653061865505),(1668,837765748629823546),(1669,1139539913509036205),(1670,788217356300238983),(1671,96217938935951),(1672,716157561896435770),(1673,42041460236456695129922967692427534473),(1674,2028466291749516073564784185065478),(1675,8486321992267675230262),(1677,1058470170803527855),(1678,71032730812578761746538634),(1679,819754099772031039),(1680,614092012926716686327011000498),(1681,119858981978175),(1682,138550679928895),(1683,1053929182612791326),(1684,96218610016391),(1685,56523923683067255363608606),(1686,6457072074813548388382),(1687,8670811983992216232071),(1688,788223404620783751),(1689,52896334436872588398510110),(1690,1058466873409249419),(1691,179776862453794),(1692,3948013103325701980174),(1693,1139547610761617589),(1694,8634058098081557733406),(1695,8929210522808490254475),(1696,990912328639144093),(1697,9298140884736309698590),(1698,127005338443918),(1699,1058466322915647630),(1700,1116994972370542650),(1701,95667712892982),(1702,1116992773347287094),(1703,136355079921832),(1704,74959009283906837427200087),(1705,10201538649),(1706,136349643120727),(1707,716156463526002742),(1708,8080547694432385982598),(1709,16644243545),(1710,9298212923638247186507),(1711,927825092632322126),(1712,837758052048543802),(1713,128653061865561),(1714,1089954680358510679),(1715,11745411211),(1716,8670987630975357599883),(1717,657601420891267097),(1718,8634058125027780444298),(1719,102816082550923),(1721,31133418919791602167971862),(1722,463042471359269038271310643263),(1723,52896666536813259746492494),(1724,58639839069350577686372486),(1727,13208386729564038815782),(1728,71032804604059206437519502),(1729,1116992773615460380),(1730,224308023345251),(1731,13356005718149586182223),(1732,824246703410618515),(1734,117570471080877648846643206),(1735,1135043460975263849),(1736,824246703410593945),(1737,120410617364555),(1738,222109201014823),(1739,1117025763930816617),(1740,1117021365884239977),(1741,68915929865478614002499726),(1742,6789226075725204021383),(1743,1116991675178483832),(1744,927828391167139870),(1745,15828396406205829546006),(1746,62265509318180440266506270),(1747,13355924648408021327914),(1748,1117020814115725454),(1749,13651113095330339184727),(1750,138554169466976),(1751,1026919682631073959),(1753,1523886),(1754,1693419988130259000),(1755,1058452577677959343),(1756,1711436585058926621),(1757,981870484633411611),(1758,109417084888092659004588074),(1759,8486484121854260568154),(1760,981897975645864011),(1761,8043483057952845250653),(1762,98967590600800),(1763,127005875363979),(1764,98967590600848),(1765,702645114417979425),(1767,711654509138894875),(1768,3473467),(1769,7158160953350030549130),(1770,11585897409256698110002),(1771,102816485187731),(1772,1294399),(1773,1040427732599685255),(1774,128651249950816),(1775,87421711687819),(1777,1950125162796302374),(1778,122408351372412926619615298),(1780,9298276025712023183453),(1781,123315045737123898500644930),(1782,2842686),(1783,123314898185690955624579138),(1784,22951780374),(1785,7158178969948368552070),(1786,161635054706711),(1787,3383358),(1788,15089981642828732096546),(1790,720663362091032723),(1791,8670956117324985655441),(1792,4161069071),(1793,1094495670428459155),(1794,788217906391629969),(1795,1657384043480326221),(1796,3763586179589405425670),(1797,1135026962529263709),(1799,102816082436235),(1800,1914089222441812010),(1801,113811198918795),(1802,1058466873409659027),(1803,309521583849215517422550155298),(1804,819734302857355287),(1805,113811198886023),(1806,4422075359652815110169665919967246),(1807,463042471506879024606345216063),(1808,1747451634826797090),(1809,14955417426364607916704153666395979791),(1810,932341341542989959),(1811,563008783870550058),(1812,8043618171438351753274),(1814,932341340804661275),(1815,12765664863547799822362),(1816,34088887451680),(1817,68723436568618),(1819,58639802135330033620893830),(1820,68723436617760),(1821,11745411087),(1822,96217938911318),(1823,1134992877668802653),(1824,8670879544034477555811),(1825,1932097572630552608),(1826,100617059377294),(1827,32989308665882),(1828,96218677239953),(1829,792340264944765192415224463392),(1830,767575721133716148941920321551),(1831,136350046027809),(1832,136351656837177),(1833,846824135369770964982606528599),(1834,55011954670742183938793606),(1835,123314123386407213708361757),(1836,1842027227269840925),(1837,240188176272914178472988114975),(1838,3357586677029776121878),(1839,206716307021912),(1840,8486484108109022879815),(1841,981884780364947479),(1842,1932092624492609558),(1843,3579078220201102409754),(1844,76472675437228434505547921),(1845,309515236545922659105995464738),(1846,623976789503702350425024282656),(1847,6863008500583537827867),(1848,55617266144289887205113992),(1849,76472675473257231524511897),(1850,65288783476248604570755222),(1851,100066161770529),(1852,842259452384034912),(1853,517946946456313882),(1854,3121214),(1855,563013732277125182),(1856,13872496536165609562167),(1857,13208332681419566997542),(1858,5903674260600472608903),(1859,846820508149126327687409426454),(1860,6973711525362110013470),(1864,9150404814659709632569),(1865,1842027227001577506),(1866,93469629595710),(1867,111829881506892948957519927),(1868,9298212975316300472413),(1869,986403780672307293),(1870,986403777450582091),(1871,1292586425543950368),(1872,7018293135022669957784852675117087),(1873,133056410042422),(1874,113648177664765879021682744),(1875,12986944727088460570656),(1877,8486186877131357364311),(1878,1135035762783133774),(1880,12281905238),(1881,1711489367120257131),(1882,8043618117555973234715),(1883,1089967327762571378),(1884,114852565094406982996860957),(1886,837753100084912186),(1887,599211341913680401271933157490),(1888,1053925883809448025),(1889,309519770017737215563647942678),(1890,7158178974346951868550),(1891,73148129640476875603099762),(1892,1058472370162229387),(1893,138546787590233),(1894,487301631484064890391735115939970007236679),(1895,11584825526706189361181),(1896,11585118260681968443421),(1897,4464548965584940433470),(1898,1116991675178483801),(1899,9150566911255912357917),(1900,8928940288138948984946),(1901,12322888965331752706062),(1902,4624936622303477235056755025805448),(1903,310372248648528833011484091986929035346056),(1904,2351166),(1905,279240221072211982),(1906,68723436503066),(1907,8929012344633139740786),(1908,1089959631181291634),(1909,12654745675335915978766),(1911,1585320401054588960),(1912,512565815771121345115649622159),(1913,70730241049204429214081162),(1914,1589819052812451862),(1915,113643639274792352479641625),(1916,4243165518152533000218),(1917,15827824379233628250182),(1918,12765664862997775466522),(1919,9150638968851158327395),(1920,76473561128674390548431036),(1921,12618090910408099020822),(1922,96720928460580076518834208),(1923,3039294),(1924,1585388571379499040),(1925,927825094242844729),(1926,13208337187768711700553),(1928,3408030),(1929,4280162589091381624882),(1930,199018785882147),(1931,471007626116393116615566973361070117437462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133c0b08a991881 0x25400284bb02d6 0x26cc0308bae82d7 0x12ee04a8429084e) (w 0x226463b84f716c5 0x225c01d81c50fe2 0x101406c8c7f011a 0x1740458227149a)) (q (w 0x26cc2108baf001a 0x25444e8389076a 0x5ac1cf84bb085a 0x292c04f820e880b) (w 0x9541f581e91ab2 0x2244030823d1072 0x254202842b07fa 0x94c0b5839f0976))) (q (q (w 0x1ac446409f812a 0x1fc41cf815b112e 0x2f40d681b10522 0x27c4d982331072) (w 0x10b444c809502d6 0x22341a3899c880b 0x6ac44c8bad0362 0x25421684051486)) (q (w 0x26cc1198839073e 0x68a202c16b013e 0x146c3f841318262 0x128438387170262) (w 0x3640cf8bad0076 0x225c1c48839111a 0x229c18f851c8263 0x1fc427b83291426)))) (q (q (q (w 0x6aa0cfc899112e 0x67c0a38a430262 0x8741cf888d1132 0x10a40b582331072) (w 0x16641ee83c51a8e 0x26cc04a8405084e 0xc8c5b4409f813e 0x12842f18a308263)) (q (w 0x22946a68b670a9a 0x5ae01d87cb1122 0x262a0cfcbb51b4d 0xca61c881a39cca) (w 0x128c59e8391092d 0xedc4c5439f889e 0x224c3e5839f0e1a 0x147c5ac439f813e))) (q (q (w 0x1aac4c543dd8362 0x2d2c4dc8bb8880b 0x13542778645063e 0x1bac4538abf0bc6) (w 0x2d9c06e8ef71596 0x113c41b889b0f96 0x4bc2024421914a 0x1fc427b8b1900c6)) (q (w 0x18344528421038a 0x1cf444f838b0726 0x27e454e89731816 0x1cb44f586d5145e) (w 0x223c44d87330e52 0xf7422781b1106e 0x4bc5ad853a825f 0x2efc3e5412f8362))))) (q (q (q (q (w 0x224c097838b9756 0x2262097c899013e 0x3bcc23d438b8716 0x58452a8ba702ee) (w 0x5dc4dc8b3e82ef 0x225c1c587a50106 0x224c44881b1025e 0x4be2e28899013e)) (q (w 0x6b405e8b111071 0x1e940418e05194e 0x13dc77c4177825e 0xe2e09282910fe2) (w 0xe2c5268d570351 0x225c1db889919b6 0xe2a1eec12f02ee 0x3640d681a9011e))) (q (q (w 0x5dc44b83dd073e 0xec09783b71132 0x364060816a825f 0x8c423a8cf1035e) (w 0x182c0ac8c5d04fa 0x228c308889f0722 0x4bc570809f1126 0x226404f8b6082d7)) (q (w 0x1bbc2a18d1c82ef 0x1fc41e684f71142 0x6bc0d8814b1652 0x20dc447889b035a) (w 0x182c51d88a51132 0x228c308889f0722 0x4bc570809f1126 0x20e4047889702ee)))) (q (q (q (w 0x2acc3f8416b82d6 0x1c5427b8b4b0362 0x5aa1c5c89116c6 0x225c1c580d914c2) (w 0xe443058a3b1132 0x224c4518611113e 0x5dc0978ae1013e 0x1c521c5cc6702d7)) (q (w 0x5841c580d907f2 0x28ec44c817702d6 0x184444f83910c16 0x2b8404f88931146) (w 0xd1c194416b825e 0x182c51d816b111a 0x224c4518611113e 0x27e0978ae1013e))) (q (q (w 0x2d9c3f88b510e65 0x6b40d881c70a7e 0x28ec44c8083041a 0xd1c09788a30c16) (w 0x27c06c816b111a 0xb9204fc7a502ee 0x17943c7412f864a 0x37640d9886082d7)) (q (w 0xf345804177831a 0x1a6034859685cb 0x1cf42508e631041 0xe7e16d88be8717) (w 0x26f21eec1b31015 0xfe6451882d164e 0x2722202cbf508f9 0x107c18e82591c02)))))) (q (q (q (q (q (w 0x23bc1f6839100c2 0x94c43e43ed878a 0x10f202dc06100b6 0x21742e184a90962) (w 0xfac1f78ddd12ce 0x233c1f6840f00b6 0x240444c892b1242 0x1aec4c586f71482)) (q (w 0x298c6fb875b027e 0x1844492860b0c26 0x19042f18a5287db 0x16c1f583ff0802) (w 0x290449583ed125a 0x298c6fb87770c16 0x348202dc6110c26 0x123c2f1875504b2))) (q (q (w 0x11144b3885d0c46 0x1ddc02d812509b6 0x29044c58df70e0a 0xf14468891114c6) (w 0x184c44c860b1256 0x16e30889251202 0x175418c848509cd 0x2d521f6c60b0bae)) (q (w 0x2dc42a743ef84ca 0x540b1846107da 0x1d3c5138bea87ff 0xd9c2c888dc8803) (w 0x11dc2fa442186c6 0x1e0c192812f0c6e 0xc8432b44759bee 0x11f60c984950612)))) (q (q (q (w 0x2cb43aa830d1c41 0x4fc334885308fa 0xf8c11985a088fb 0x125e1a88036890b) (w 0x100a1cbc3df072d 0x2f462343fd87fa 0x12ee28b81288807 0x119406080bb023d)) (q (w 0xdec0218b2105e6 0x10dc456404386fa 0x133e1ef896288cb 0x18aa28dc06d158d) (w 0x296c702451d894a 0xf0435b451f99f6 0x339a1e0c119023a 0xe2438a4527846a))) (q (q (w 0x28b44de4541885a 0x2bcc276454381e2 0xbec475454d89d2 0x23b447c88f711ea) (w 0x15be54389248a9f 0x24a448085291221 0x295c087849e8a53 0x3c0a087ca0d1456)) (q (w 0x26a443e45978722 0x15bc29445998f92 0xe045e145299252 0x70c5a385208b63) (w 0x1f2443c887d0b32 0x175e6a188228bab 0x1eca2fac95b1245 0x8c42ce4603997e))))) (q (q (q (q (w 0x196677a853a8c53 0x195a1a7cee1069d 0x2aec675467197a2 0x125c77146858422) (w 0x3942504687831a 0x6b235bc4af0d57 0x1b4e04a89df017a 0x1fba377cbe90d15)) (q (w 0x21c4092814b1852 0x2fcc2cc46ff868e 0x1afc0e088790dfe 0x21ec5ce86bd0fde) (w 0x5840ae81590296 0x1afe43b834710e2 0x18443d89610905 0x2e7443c84590f92))) (q (q (w 0x6bc06c810301fa 0xc640d882770cca 0x21d435f8c8f0636 0x21dc443834710e2) (w 0x175406c827e88b3 0x185430780748907 0x3f40d780910bab 0xcf444384830dff)) (q (w 0x9fa241c34710e2 0xd1c438871d173a 0xcf4241887b0dfe 0x116435f834710e2) (w 0x184c43e888710ee 0x22245bf856684ff 0x220c3078b5710f2 0x184c443888b09fa)))) (q (q (q (w 0x58443d814b0fde 0xd1c438886f024a 0x11664378615006e 0x21ec43e85991d85) (w 0xd1c43885c50e3a 0x2e7443c80d91116 0x40433281ab0362 0x120e4378ccd10de)) (q (w 0x6bc04885d510f9 0x1992241c86f0906 0x22c0d7809104f6 0x1164241808501fa) (w 0x21bc43b887504fe 0xd2401b834710e2 0xd2401b809f0117 0x9ee597868a8123))) (q (q (w 0x309c764823313e9 0x1942119c095194a 0x309c0818dc716be 0x309a13fc095194a) (w 0x25465280911ade 0x309a22cc08b006e 0x120e04a8ca516be 0x120c42585410d85)) (q (w 0x116445981951d7a 0xd1c06c80fd0d1e 0x116604580370122 0x1e9a241c00500bd) (w 0xc4c6ce4541868e 0x7341028e250226 0x29840ac814b1946 0x116452181ad0a82))))))) (q (q (q (q (q (q (w 0xdc04a8ca50122 0x27d402f41cd8116 0x3af43a4405f80ba 0x356468887f31162) (w 0x4941a382051aea 0x11641e2865088b3 0x71c12a8207040a 0x290c10681ad0362)) (q (w 0x329404a81cd04fe 0x736048808b006e 0x23140ac8ca11945 0x22c0488347115a) (w 0xdc0d781cd006e 0x22c248803684ff 0xdc530827f039a 0xd1c0e688ad0116))) (q (q (w 0xd1c64e88ac84ff 0x40c080884714b2 0xdc045809104fe 0x5741178c95039a) (w 0x9fc0818101108e 0x22c04881cd115a 0x3762045c347006e 0x10aa045c08b031a)) (q (w 0x10a2048c36906d6 0x22c00041cd810e 0x11662898c3c84ff 0x33fa248c3110df9) (w 0x340c2db851383de 0x17564c680008acf 0x19961be85ff1e01 0x14ea35fc4ef1699)))) (q (q (q (w 0x12b429f46ff895a 0x1cae04187ba8e2b 0x23c399c103035d 0x100c0d7475182c2) (w 0x1d5e256894c8ea7 0x126a121c5610485 0x1ca4777478f8cda 0x1f5619e8bf88f5f)) (q (w 0x2cea33ec0ff0cf9 0x30646d9484382ba 0x6de1a581b69093 0x3bca332c3850cc9) (w 0x72428f4853801a 0x21861a388608a3f 0x22a1d2ca710749 0x35cc04548719662))) (q (q (w 0x21de1a38e5c90eb 0x1d1a44ac1f51b35 0xd1c097474783a6 0x10e0f68042825f) (w 0x16ca02fc05700bd 0x33f404545678ace 0x243e1a38e5a8b67 0x102a4abc0371849)) (q (w 0xd4406a440b86ca 0xd461b2898281ab 0x19920dcc1c10371 0x186403a466586f2) (w 0x9f613e83fe92b7 0x10a1cbc011072d 0x1402f404386ea 0xffe0b28d3e80bf))))) (q (q (q (q (w 0x17821a5c34b0f29 0x3ec68643ed87da 0x1e560a68aa88bc3 0x26d24afc9b30001) (w 0x29046da496182ca 0xb6c40a4983924a 0x12c00e8ace9327 0x1e1c625872f0656)) (q (w 0x108c35d835d137a 0x289c4e449958daa 0x107473088fe9353 0x113c57549b593e2) (w 0x27366dd8eb4936f 0x10dc3948a691369 0x267445949dd969a 0x24a42b780b493cb))) (q (q (w 0x38fc52b40b5924a 0x25a64b488b293db 0x14ca4e8c9d1158d 0x274468e49f18b5e) (w 0x1f3417188be93a3 0x145619e851493f3 0x2074476813b1159 0x286609d821a9427)) (q (w 0x25e003800d012d 0x1a5e34b85d71335 0x24a513cd5d123d 0x244447789271b5a) (w 0x28c61448ace945b 0x6260d881890935 0x20ba4c1c9831255 0xe7c4464a379326)))) (q (q (q (w 0x26061718980873f 0x294e47d8b3f1255 0x369252cc2db17d5 0x1a5c41145d78bae) (w 0x369c409841e8d2f 0x298e27a88fc9027 0x29cc3f9832f1181 0x175e6ec85d694d3)) (q (w 0x1272531ca6311d9 0x3bc412b4a6d8722 0x2a1e0e385b494e7 0x90e2cd82430b41) (w 0x20a243fc3e110fd 0x3a52545c89f01e2 0x19543d94a9983ee 0xfcc1b18c208cab))) (q (q (w 0x29b2553c419153b 0x1d1a51eceef147a 0x2aa6184830700a2 0x4620b7c3af02dd) (w 0x2fc05c830f19f2 0x113c04389569567 0x120441080a3103e 0x46c41684ef0a2e)) (q (w 0x33c201851518ea 0xcf46db8827000e 0xfc24d8d2b1036 0x2642201c1b118fa) (w 0x140c29b865f1bde 0x17c42f78a3f155e 0xdc415809d1e22 0x1206412880f1032)))))) (q (q (q (q (q (w 0x20bc24089b1049d 0xbfc16982f30422 0x2acc5b842f39062 0x2b1c03f8d2b0cea) (w 0x120229bc1b1007e 0x20a4306882f146e 0x19f440f84a50652 0xbcc5b6812301b2)) (q (w 0x208c01f8831006e 0x6c424d80cf001a 0x217233ec087103a 0x2c84414882f146e) (w 0x95425284090406 0x48c72280a30136 0xdc69580cf0cfa 0x126c01f881b104e))) (q (q (w 0x208c18f82f30a6e 0x19f2179c4030362 0x1fc03c870106b2 0x61a204c81b1b6e) (w 0x53c06782111dba 0x206c4138d2b04aa 0xbcc204803f0146 0x61e0d884030936)) (q (w 0x61a179ce7d155d 0x36da0c3cc7d03d6 0xd6c15d44039036 0xe44f7811901b2) (w 0xa6440a8701141a 0x6c412c827104e6 0x20a2138c0d3006e 0x165454283c518ca)))) (q (q (q (w 0x24c3a6881d0b26 0xa664158037183e 0x208c4c983590901 0x20c4305882f0c26) (w 0x126c0c38e890806 0x53c41087010532 0xc5c18c821d02ae 0x100c4188d2704e2)) (q (w 0x126c0c38e8917fe 0x34cc050427198fa 0x89403382491406 0x6c45ff827119da) (w 0x126c0c38e890806 0xb4c25289908143 0x20a408c811b0afe 0x1c0401c8c431622))) (q (q (w 0xdc152882f1bae 0x206c6db80d317fe 0xe461c42499d12 0x280c380827180fe) (w 0x2845ff824919da 0x31f40c3849b1d12 0x2fc14240a18362 0xdc5558000830f)) (q (w 0xa1631480008493 0x14aa14cc1750001 0xf3420d42a59bda 0xe442a28b348807) (w 0x484151811a8813 0x4b46e787f28547 0x1fe2240cdbb1162 0x6cc3fb45378646))))) (q (q (q (q (w 0x1bc03886fa8cfb 0x255e73788968fef 0x9fa4d8c0f11149 0x102448b427f881e) (w 0x2a1648e891911fe 0x395a555cecd0ad9 0x2ace29e89850956 0x692561c1c11255)) (q (w 0x1efa565c1b1053a 0x2b464058acd838e 0x8c41b7836b0b41 0x1b8a0bac17515af) (w 0x19bc0394aeb8756 0x288c5ea849e80e7 0xfdc2c8466f945e 0x2b9c5dc4a2387e2))) (q (q (w 0x7043ec47e58fca 0x6f43ff4af38f86 0x22e257acaf30386 0x2282580c8bb0a8a) (w 0x12b44ce4b0f9a2e 0x2cc637b841e9627 0x1b6259dc9c516e1 0x112c6d38051072a)) (q (w 0x107c51183a908aa 0x100c55085450a56 0x1e4c3af86f5079a 0x136a59ec98b0e0a) (w 0x2d3e2278b478276 0x1756207808b0ba9 0x324223cc4790235 0x1f8a5a8c9270ade)))) (q (q (q (w 0x6de416890b036e 0x240a5acc5071b71 0x155448989371b56 0x2ac35449038ab6) (w 0x1f025aec28d16b7 0x26de3d887bf136e 0x20a441082fb1055 0x262c4ce8da296bf)) (q (w 0x2db670d800096c7 0xa0a173c2e71ce1 0x11fc23c42838c26 0xa0e14182d088f3) (w 0xf61d0803d0785 0x21e1cd531701 0x202fc4e900be 0x1214000447f989a))) (q (q (w 0x9fa242c40f0116 0x6cc39a4b7d810e 0x266c2df812e96ff 0x2eae1d985869703) (w 0x3c45d6ca250945 0x2ece5468000975f 0x150e1c4806d0a85 0x9c109895b041d)) (q (w 0x84e3a68d86804f 0x36d25dac4ad10b9 0x187c4324bb99bf2 0x40c39a486585c2) (w 0x16ec0b54bbf8202 0x2f466fb87290a72 0xa3e31b828f0cbd 0x16945bc828913f9)))))))) (q (q (q (q (q (q (q (w 0x16146f58de5051e 0x1fac40089a70c42 0x1ddc27f85e50fea 0x28343b28df70f06) (w 0xa3c25c8864851f 0x20046fb875b0f06 0x13fc2f287f50fd6 0x2f5651a880a851f)) (q (w 0x272c2a38c370139 0x1ddc6da8a0d0eca 0x292439c84dd1bee 0x12b425c8deb1bca) (w 0x13fc281828f17aa 0x1fd43f588010c0a 0x1ffc40585e50c5a 0x2de414589fc851f))) (q (q (w 0x21942f286231b6a 0x1e0c3b285a90dc2 0x2834164816b0eb6 0x1fd43f588011bee) (w 0x37dc3bb85e51cfe 0x1ffc40584b50972 0x2f44356416b851e 0x1ffc147816b1bee)) (q (w 0x16720b5c80b0bca 0x51c39b4245848a 0x3aac492428f8292 0x1f2454f88888b53) (w 0x2bfc44446058fde 0x19ae27e866a8d5b 0x37644bcc09f12f1 0x33ba54fc6150692)))) (q (q (q (w 0x7724f4c9e9038e 0x300c3a1868b011e 0xf3c0a04b7996e2 0x18c58c80dd01c6) (w 0x1664031c44f0a42 0x6a444381b110fa 0x63404583470c26 0x1f24419887302da)) (q (w 0x21e44e1814b010a 0x2934047883c81c7 0x2a1c3d341418356 0x51c1a38149107a) (w 0x1ccc41e45219bb2 0x4046b081a48b33 0x14841a38dd90b32 0x26e41a38dd91a12))) (q (q (w 0x25a475e86588b33 0x35840d280d901fa 0x6541c888b309ea 0x26e429085990112) (w 0x376404583471172 0x1d42944521953e 0xb343078b791ab6 0x297c18e80d904b2)) (q (w 0x4411789bb010a 0x18a166c14b000a 0x13d44ee4063895e 0x6a40d881af00da) (w 0x52c30986611a3a 0x376454f8521059a 0x14a6045840f0996 0x24a470e860f1ab5))))) (q (q (q (q (w 0x347429489271202 0x184c0d7866100da 0x2a7c166808b081e 0x14840a580850996) (w 0x13d450345299bb2 0x1d6439883cd0ef6 0x32dc68e86130722 0x36408081031716)) (q (w 0xb34045840f0a52 0x132c6ec8a9f0a42 0x14a670f831c859b 0x16666ec89e90a41) (w 0x70c03186131289 0x22c1a3892509ea 0x23644838dd9031a 0x2143ef8a9f10b6))) (q (q (w 0x14840a58599059a 0x18e54f8dd902da 0x216045832f0cd5 0x1b420f82130de1) (w 0xf341c88545035e 0x1dea109cdd90116 0x113c04242cd8722 0x347430987590e62)) (q (w 0x103c2658b8b196e 0x376408181010116 0x8bc0ae86b0810b 0x2efa290cdd90112) (w 0x18c6ec8521010a 0x1da438284d4810b 0x1d6417d844f079a 0x9dc39389e10e62)))) (q (q (q (w 0x92c0d7452184b2 0xc744348abb05a2 0x184c3308d1d0a42 0x3764045840f0996) (w 0x192c30787368a43 0x5644f086130e62 0x18c54f8521024a 0x13f4042862d1bb2)) (q (w 0x33846ec4521865e 0x201a290c5210b33 0x19844048d1d0426 0x298420784cb0c26) (w 0x22c4028dd90ff6 0x1342f68b5a8427 0x369c25185cd0ba6 0x1d7c5158765083e))) (q (q (w 0x136c38d87190dea 0x201c22783cd0a8a 0x23c309827b1012 0x84c09288430032) (w 0x1fac3fa87fb0722 0x2145308521100a 0xd246ec808b068e 0x27a042c063153e)) (q (w 0x2146ec82138692 0x148630788be810b 0x15040e487cd1302 0x376404588b3086e) (w 0x6c44dc8a9f1172 0x22f22a0c347010a 0x35244fc844d0c26 0x29a42658e29117e)))))) (q (q (q (q (q (w 0x2141a389b900c6 0x1d040a0444d8c5a 0x26e4307844c8283 0x184c4dc444d810a) (w 0x65432585208cb3 0x692290c347117a 0x196429081251a12 0x29a42a0844d01fa)) (q (w 0x18c04289b90fe6 0x18e3168dd9068e 0x192c042c60f1111 0x1fbc6c88879024a) (w 0x3764309888714f2 0x2fcc0318cc30c5a 0x18120d2c0631bb2 0x330c1a4860f1a96))) (q (q (w 0x330a0d2c063034a 0x18c0d2844d999a 0x18c27a887c834b 0xc7c30786ac8a43) (w 0xf3451f88851802 0x2e7425182cd0e0e 0x220c1c88cc301b2 0x113443c844f0116)) (q (w 0x2a7c03189c3034a 0x148407185211bb2 0x37640318cc3034a 0x75c6d3885e80c7) (w 0xa9447740e383a6 0x1dcc23a41a5924e 0x38cc32f85c9059b 0x1d7c2d2834d0b26)))) (q (q (q (w 0x27409f86691ba2 0xb321a6c347064a 0xaea166c3470cbe 0x96c5f58e47031e) (w 0x4fc35d86d505aa 0x1422226c325068e 0xa9c21d8ed10276 0xb3439286e304ca)) (q (w 0xd1c09f86690cbe 0x113409783f5064a 0x171c24e819488eb 0x6c25045098e1a) (w 0xf5422b865b083a 0x174c57d84cd0162 0x1b8c1d683b30a12 0x1bdc49d88e510ce))) (q (q (w 0x37443af898b0e1a 0x27423b8c1f15aa 0x16940978347064a 0x1c0c37688bf043e) (w 0x2f942a2858687ab 0x1d7c2e083d506e2 0xb3432f812f1ba2 0x219c34a88bf0b4a)) (q (w 0x26cc47d43d59276 0x26b423a8473105e 0x87413282a707aa 0xd3432f82cd0002) (w 0x19a449d88e510ce 0xc9404e8477027e 0x25342d2812f068e 0x49456542cd917e))))) (q (q (q (q (w 0xaec723882f01b2 0x96c226888917d6 0x1aec36a82cd05aa 0x22fc1928347027e) (w 0x20bc10e8e48859b 0x1efa1a6c8890f7e 0x75c2c943d580fe 0x385c595444d83a6)) (q (w 0x37aa22bc5bd0b7e 0x11ce52b899d0876 0x11d61188245181d 0x142617184b310e1) (w 0x228c6e98eb7035d 0x238c443834912c2 0x246c1a388bd063a 0x14866ec895300c6))) (q (q (w 0x228c0ff8eb704a9 0x33ac6ec8349110e 0xc7412085210ece 0xd1c45e89390632) (w 0x23c04487308a43 0x254428487e28a83 0x6bc30780d901fa 0x242c30a89450a82)) (q (w 0xd2444388a304ee 0x14841a388bd1bb2 0x1cc42a08ca08a13 0x5740ac88871146) (w 0xd1c45e8dd90692 0xe5c5db45098a12 0x1e242568950872f 0xf7c0168ec68a43)))) (q (q (q (w 0x13c421986e28a83 0x3a9c25b8a57133a 0x136a2c3c98b13d6 0x1c1409a8b2d015a) (w 0x12b425045c99316 0x103420d46058722 0x13b427383c509de 0x1ca478484e4881b)) (q (w 0x66437c8683078a 0x3afa206c40d024a 0x1a040b7464b9db2 0x262c5a184c71c62) (w 0x149c53b45078a0e 0x2f4773831f1bbe 0x221c0418e05035a 0x94c44346598f7a))) (q (q (w 0x1ab67748a768cd7 0x8c462281a10cd5 0x196418f88870d5a 0x1966256890a8343) (w 0x2d8c09283df16c9 0x24a4593850912fa 0x10a41c487908cd7 0x19ac21687bd010e)) (q (w 0x18344a889290cb2 0x2cfa32cc0f1110e 0x23e44948509095a 0x18344a88b270cb2) (w 0x1e240d0882d1d46 0xb6c2fb46598aca 0x1ddc49b88630afe 0x2bf2335c5091bee))))))) (q (q (q (q (q (q (w 0x316c48d85170cca 0x2c9c335895115be 0x142409f84230c5a 0x1ab61aa85f68cd7) (w 0x228c30789511b2e 0x22f453b83210cd6 0x221c49b88631a36 0x684416862d063e)) (q (w 0x1ddc32c8661128a 0x1ab2335c5091bee 0xc84356c93710c6 0x1ac46db88bc8d63) (w 0xc7c44388e30afe 0x1bb65f386468d63 0xafc28b83df1532 0x29dc62d83011236))) (q (q (w 0x4940368c45117a 0x228c078878707f2 0x2544335860f15be 0x1ddc21186bb0d62) (w 0x221c2848df7027e 0x20b4316831f164e 0x68632c89450342 0x35940188c410191)) (q (w 0x36476c891b0e62 0x6b459281471216 0x20c6ef81c71c0a 0x52452640c9910e) (w 0x71466d864b0cd7 0xa4345464b910e 0xb6471846b1805e 0x1be635d813e8de3)))) (q (q (q (w 0x1c0e71882db1d45 0x1aaa398c437098d 0x146c0cc46ab8966 0x6da399c13f0846) (w 0x283451587bd0192 0x684284898b0cce 0x3264a9810b14ee 0x183c451878715b9)) (q (w 0x25446cb86ac836f 0x1f8c325882d036e 0x29dc4b986670192 0x2da4506898b0642) (w 0x32677282ff0a12 0x3c5a0dbc4cd0831 0x1072356c45101d2 0x107659f84370926))) (q (q (w 0x192e3258d651215 0x1bc03885c90cb9 0x1e4c37a83cd0806 0x1e4c37a8a9315d6) (w 0x10ac0308c688e83 0x19440308d6c8ed3 0x254430681818302 0x1da4019890b095a)) (q (w 0x1d0447c84cb04aa 0x2024325882d1296 0x266c23884f309ee 0x24dc2848b27133a) (w 0x94c443886311c2 0x252c3a088f9010e 0x221c49b88e110c6 0x192c41684f308e2))))) (q (q (q (q (w 0x26744cd84f71012 0x3223a0cb270a12 0x22f409d8b690cb2 0x21c1298ac7043a) (w 0x2da2064c887164e 0x8c445e813b0342 0x2e1a3bdc887043a 0x94c036819909a2)) (q (w 0x1d0406488f90ef6 0x1bd4443864b105a 0x26744c586670f26 0x13dc40484f512a6) (w 0x1ef459385091336 0x36e06d84b68193 0x190437185e31771 0x170c57085a30b4e))) (q (q (w 0x25446cb84ad0972 0x25cc49b88e110c6 0x13bc6fb875b141a 0x14244ce899b08e2) (w 0xaa25bc945164e 0xae2db8d0303d2 0x94c4d9806d07f1 0x10c27343f9910e)) (q (w 0x9040468cd10922 0x1804015864707f2 0x359461e8b831786 0x24e425b8add0c1e) (w 0x262c333888711c6 0x14244cd84ef133a 0x32448d894b164e 0x159430685208057)))) (q (q (q (w 0x2bf41be85b087f3 0x2b7447c8b7b078a 0xfe44a284b70056 0x1e4c37a88e31272) (w 0x14244cd84ef133a 0x252c064891b164e 0x2741498e308057 0x37ac1fcc65f186e)) (q (w 0xac4a989ad0766 0x24dc47088631296 0x2c9c284899b133a 0x1a5419388bc8057) (w 0x16f431b831f1b6e 0x221c471893710c6 0x18c45918c4e864f 0x1e0c36683270c36))) (q (q (w 0xac4ce84711bee 0x266c4708de50a06 0x254c49b8b270a12 0x8c437e8cae864f) (w 0x375430a88bd0cc2 0x38c416a82891146 0x307c4ff8b2711c6 0x197c443858d0a12)) (q (w 0x1a8c19385c30c66 0x23844318de51bd6 0x266c6fb875b126e 0x32448d8b270a12) (w 0x242a144c9530056 0x14244ce82890956 0x12ac56f4289964e 0x196438143278972)))))) (q (q (q (q (q (w 0x2b744a88be3128a 0x1d6c593893711c2 0x18b42c685091bee 0x23e421f85408767) (w 0xfcc3158b7b0bfe 0x197c2e1830b0afa 0xb4c16a85ab0f7a 0x24dc47088631c62)) (q (w 0x37dc3ad88e31272 0x13bc25287930dea 0x267c4a2862d0b1a 0x183c451860d0cc2) (w 0xecc2568951110e 0x26744cd8471064e 0xa240d08b270a12 0xae064891b0056))) (q (q (w 0x27c2064c2db1c61 0xa0c16881eb03de 0x68600380ff040a 0x2512141c4ad09c5) (w 0x7dc1c4857914fe 0x1ef40438c7b0852 0x10b4443843711f2 0x142450686b512a2)) (q (w 0x7343de42898056 0x10b4443843711f2 0x15c43068944864f 0xe24043825503ee) (w 0x10dc19388f90f7a 0x142450686b5110e 0xac14485c10056 0x814103895a8057)))) (q (q (q (w 0xc9e1048d2e8513 0x1d52024c0491525 0xc065968e310602 0x2ba2015c02b1251) (w 0x145c22284e9078a 0x3acc18d43b38cda 0x164c1e2821d09d2 0x27225bc5a515f6)) (q (w 0xd6c31145098bca 0x15062a28d868a43 0x6b405e8b110f8d 0x1f243358e050106) (w 0x15e637c82bc8ae3 0x76a2d8c6110055 0x29222dbc149028e 0x14e22ffc4f109e6))) (q (q (w 0x15c457941b7836e 0x6c434787d90f8a 0x15c6305802a8a73 0x9941f78b971955) (w 0x121e2438d008c03 0xde01b899d1045 0x113c3eb84b31239 0x2932305c4a10946)) (q (w 0x21c3df415f82be 0x2472318c2530c23 0x2a3a319c94d1a72 0x192e09f86bb1c9a) (w 0x2b7a1eac3d50499 0x1714325865981e2 0x9644528497105e 0x367a24bc9bb063a))))) (q (q (q (q (w 0xce4325c7bf1a62 0xc6c5f6849707ba 0x23c50b4497905e 0x3444e284970c96) (w 0x239c18e8bed0636 0x2fec10283d481a3 0xf5618d800701a2 0x125e1ea8c830e6d)) (q (w 0x15063c9875f0a81 0x20bc0368cf116cd 0x2b0c4ea8b3d1c62 0xcf4320880b09de) (w 0x16442d1854112aa 0x219c49d88e5079a 0xf5439b827711f6 0x262c3828497063e))) (q (q (w 0x173c2f187930ebe 0x34401589470a8a 0x9643188a0d0eca 0x125c66a891c892f) (w 0xf5439b80c7129a 0xe4448644978c62 0xf14563806d083e 0x262c37b84971a36)) (q (w 0x1984318894711f6 0x9dc452834901a2 0x298213bc3d50e6e 0x2e9c6ec808905fa) (w 0x253217ec0d104ee 0x23ec4aa854108ea 0x24321eac91d0c62 0x7fc6b4894d05f6)))) (q (q (q (w 0x28343b283d506a6 0x2e9c330893d123a 0x251c015825905fa 0x359a1eac27701a2) (w 0x7fe49e835303fe 0x25545578e9d15f5 0x1d7c2e9844503fe 0x37dc3c987650f06)) (q (w 0x267c4a68545141a 0xc6c5d3831f07aa 0x251c12c827705fa 0x34606886610056) (w 0xe5436d8b850091 0x1a41108ccf0d42 0x7fe50686b5079a 0x1cca068c0d10639))) (q (q (w 0x20bc1ee8dd9024a 0x20c64b86ee84ef 0xbf61938dd91ade 0x26f2193c083035d) (w 0x20bc1ee890d0d72 0x81c17e8083114a 0xce412787bf03ee 0xc6c06888e71b3e)) (q (w 0x8c418e825917da 0x3446408ac700da 0x23c06142fd8462 0x1cdc0a7827686a7) (w 0xd4c02b87bf00fe 0xa746ec427785fa 0xb4c16888a486a7 0x199c727835d137a))))))))) (q (q (q (q (q (q (q (q (w 0x262c18f824b0d9a 0x243418c831d1bee 0x58c66a8853018e 0x20bc1a9806d001a) (w 0x1cda006c277053a 0x11ea03cc07f00f2 0x1e43df429d87fe 0x3174015400d801a)) (q (w 0x18cc21b892a80f3 0x3447d835300da 0x9de308800d84ee 0xf563dd85090f81) (w 0xf762c2835b1321 0x14e21ffca250939 0x2844e0449781ca 0x1616309803a8a83))) (q (q (w 0x184622785e51795 0x22e2319c1350d59 0xb54554464b966a 0x3643aa46a184ca) (w 0x184e309802a8d5b 0xaa303c5c50c0d 0x17142a846b9938a 0x17762ee802a8aa3)) (q (w 0xaa140c5c50501 0x117401545fd8bfa 0x119e2e2846688bb 0xaa230c4610055) (w 0x171430b45d98bb2 0x9e613c802a8c2f 0x2bf2330c5c50cc1 0x315c01546ef8b8a)))) (q (q (q (w 0x1c0e2e28c3a8dfb 0xaa399ca9b0055 0x17145d347419976 0x1e26639802a8ef7) (w 0xb2a3dec5c51281 0x380c01542cb8b8a 0x1f8e2e28e528f8b 0x1c723c5c5c50f15)) (q (w 0x9d4015471d8b8a 0x11ee2e2847a84eb 0xaa3f5c5c51919 0x16c015427d84fa) (w 0x9be2e2826e80b7 0x159a021c5c50085 0x17142a745678b8a 0x11662e284588a9f))) (q (q (w 0x2d2404c5c517f9 0xfb401540b58b8a 0x144e2e2851287db 0x61a28ac5150055) (w 0x171448141878b8a 0x20ce59d802a905b 0x121a08ac5c50229 0x171414e44878b8a)) (q (w 0xae2c2802a853b 0x34922c2c1470ca9 0x24b22e2cd2300c6 0x24aa431c91100c6) (w 0x15146d348879dae 0x1e246f9831a9147 0x22f66e08b508f13 0xa9603184fd0549))))) (q (q (q (q (w 0x3842064c3490191 0x23dc27ec7930a8a 0x164a470c08b11ea 0x1e4c3af80931b7e) (w 0x2444256891c8b27 0x4031887a91c7 0x15fc6bf40639116 0x1c4e32f87129117)) (q (w 0x23e64598b3f1159 0x1a2481c09f10dd 0x2894304490b843a 0x246e0278efc8c13) (w 0x17fc32781390332 0x3bc4ce8a570752 0x1c14333860901d2 0x26444c49299316))) (q (q (w 0x22640dd84ef076e 0x80c65a4099902a 0x1f2c0e18898876f 0x1fc40e088988f97) (w 0x24e6106886e926f 0x33c41c8e851ced 0x24dc03281b102e6 0x4646ab8e769283)) (q (w 0x1940d88941128b 0x6c404d8941926e 0x1dc03e88389297 0x252c06789519cee) (w 0xa441c4953926e 0x3b7c08c8057017a 0x224444e894112a6 0xa64a589370362)))) (q (q (q (w 0x6124a0c1b11289 0x1dc03280570132 0x24dc0d881231282 0x19405240579296) (w 0xa60d889370052 0xa441c807f10dd 0x24dc4a58057019e 0x45c49c8e768053)) (q (w 0x3a1441c40298052 0x355c08d80cf02e6 0x24dc03280290362 0x1dc04d40579cee) (w 0x15c0d88e771aae 0x6c402b809a80cb 0x19408d80cf12a2 0xa649b80290362))) (q (q (w 0x6aa02bcb151ced 0x24dc0d88e770522 0x1e9402b80290072 0xc9471840298f96) (w 0x15e4468029114e 0x266a032c28d0d51 0xd34183407789ea 0x26e561880a8133)) (q (w 0x2963f981c11165 0x45e6258cad102d 0x266c58988871015 0x6161138e1282e7) (w 0xae2113ca411e09 0x2052148c2bb1bea 0xd364468897069e 0x2c008864d11a1)))))) (q (q (q (q (q (w 0x1f740de88028f97 0x545bf881a90df 0x2f2a443c00b0022 0x3c32224c44908ee) (w 0x113c01143b18762 0x391c14a85f88047 0x4f6134813d0ba2 0xd5c10e8c890571)) (q (w 0x28344f782a707de 0x17e61328c1f13fe 0x2262431c8631459 0x24de0148893167e) (w 0x226445980e50e9d 0x25062558abe9273 0x20e24a2c15d0ef5 0x376a0f3c1e7160e))) (q (q (w 0x37a4495494b811e 0x254e30a8cc292a3 0xf3415c8bcf1df9 0x307c42789ef0e2e) (w 0x7d45ec8337141a 0x1d641b6836b160e 0x7dc1a481d91aee 0x320c12587528573)) (q (w 0x21bc718496182b2 0x2722437c24b19e2 0x21bc18e82590df2 0x326c7488daf1b3e) (w 0x5644b0831f066e 0xd244a282ff0572 0x2fb46d742b983ee 0x18a40ec856102b2)))) (q (q (q (w 0x15dc15c823115ae 0x18344a282030412 0x297415cc615013e 0x1d641e688468df3) (w 0x4940ac8a5b1dfa 0x34e24becded10df 0x20c3d849818c06 0x1cac4c087ac9373)) (q (w 0x254041806d1372 0x1b545b9472b8692 0x6c418f80c89303 0xa740638ae30632) (w 0x344be872b19aa 0xec4a2808f012a 0x3102064c3490c2a 0x30e0b080c30746))) (q (q (w 0xae437c80c904a9 0x185401d860d013e 0x260438740c992a6 0x22c62083890c16) (w 0x19bc37542b9881e 0x25cc57f87e70966 0x1b3436786d1147e 0xae452584ef06ba)) (q (w 0x2d9c18f81b101b2 0x33c43a986d3035e 0x103c045809502b2 0x263a15cc945013e) (w 0x251430682b91992 0x15dc23a42b98c2a 0x26fa305c0950d16 0x328c6bc8cf1063e))))) (q (q (q (q (w 0x6bc207808b194a 0x183406181ab0362 0x332404a8615128a 0x185401d860b0572) (w 0x2fa44be81ae8187 0x28343b289b68573 0x20c0f5811519aa 0x224047834912fa)) (q (w 0x182e12c86150076 0xa7442785e51e25 0x3722337c97d13ce 0x96433782730c16) (w 0x341a4897d0632 0x185401d860d013e 0x324061824f0462 0x182e0418089011e))) (q (q (w 0x27c006834907a9 0x93c11886150c1a 0x324061860b063e 0x142443643d58106) (w 0x11d44be8bed0f0a 0x34744be460b863e 0xd243058c350636 0x183404f8577001a)) (q (w 0x81c1018089011e 0xf54103803b0496 0x79a006c0c90186 0x38c204fcb6719e2) (w 0x6c404f85c5063e 0xc4454b81ab19aa 0x2b1c12982090572 0x25f20f3c2551ade)))) (q (q (q (w 0xc444a58ca315ae 0xea125c15902ba 0x1f720f3c0c303ce 0x1ef46cf88950786) (w 0x79c1a281c51a8a 0xc7c12581ab0362 0x79e109803b0186 0x149c4b0894b03b1)) (q (w 0x92e1188ad70d16 0x25840fb85791071 0xec15c809f01b2 0x27e104824b0426) (w 0x1ca415f85231131 0x9645068df713de 0x3640d881c50392 0x5745268cb9062a))) (q (q (w 0x7dc04f822f14c2 0x247204fc2130076 0x27c12a424b879a 0xb6c76a8a34813f) (w 0x35145f8886d1b3e 0x3406181e7013e 0x183404fc0c90426 0x24d2061c9530c2a)) (q (w 0x277c41340c9850a 0x8743d0813b046e 0x90c2ce83e7078a 0xe0c0f6855d03e6) (w 0x15842b18643063e 0x245445b8a2909de 0x2b41e98c6a83cf 0x31445b787970036))))))) (q (q (q (q (q (q (w 0x277c2fa8ced12d6 0x248c4698855081e 0x1c5c09f842303da 0x24540f38935183e) (w 0x13bc45b817d02fe 0x7c40f983430a2e 0x28a42b085630c86 0x209c70287b68427)) (q (w 0x84c47983cd16de 0x79c49a8c1f0e2e 0x22dc0be817f122a 0x7cc1a1851709de) (w 0x15842b1864303e2 0x14720bec0011452 0x157c7188a5705a6 0x70451484ef063e))) (q (q (w 0x158c321833d1006 0x79e0be89230ac2 0x13bc0f38ed514ad 0xcf440181c11452) (w 0x248c2b085630c86 0x7c40f981ed02fa 0x267427f8c5282fb 0xb5431584a50a76)) (q (w 0x37dc718872905a6 0x21542af85530ac6 0x5f4436892311a6 0x22740f881ed03e6) (w 0x169427e41e78c1e 0x1e2c10e80c90427 0x79c18f8325116e 0x15c443685610aba)))) (q (q (q (w 0x7c4306893102fa 0x32630781f303da 0x23cc5d28ab11229 0x157412183c516f6) (w 0x1bd443689230706 0x7b40f9817d0f26 0xe9447941e783e2 0x151457d83c5086e)) (q (w 0x248c1bf81e7126a 0x1d34523893110da 0x7b40f9817d183e 0x11ca0f3c42d03e2) (w 0x291c76a8bb51bf2 0x234c42a85531262 0x7c40f6817d10da 0x248c064893d03e6))) (q (q (w 0x248c5898904846f 0x2272121c0c9127a 0x18547484237846e 0x5f443681e7146a) (w 0x7c40f98ed5127a 0x184c11b41e783da 0x32412181e70b62 0x3b5474889988193)) (q (w 0x5f42d886150f7a 0x24f40f981f103da 0x33c07b811c82fb 0x33ec4ad876d05ee) (w 0x200c3ee8dc91bbe 0x2a442fa81c10386 0x248c0f881ed03e6 0x5f449e80c90362))))) (q (q (q (q (w 0x377c6fe8a1c823b 0x7044018dc919f6 0x7b41bf81f30bea 0x235c1c2838303e2) (w 0x32606481b11246 0x183c06484c905e9 0x3261c2837f023a 0x1d4448a8ed505c9)) (q (w 0x291c49a895b0206 0x183c3148931127a 0x2e3c6ec86130c2a 0xd1c04588b71a3e) (w 0x15740f989230192 0x3262b081f103da 0x266a08ec2db0505 0x263403a417d98a6))) (q (q (w 0x7b63268a0683cf 0x7c6309871d08cd 0x208c4ad860f105d 0x175408241f381fe) (w 0x7ce06081f3020b 0x2992082c0c10209 0x7ce0f980c10b72 0x211bcab9093d)) (q (w 0x7ce207808b03e6 0x22c651806d151d 0x41407f8001081e 0xdb406c840f0116) (w 0x184a082c1f30182 0x3fc503424388ce 0x30408281bb18fa 0x184709410583e6)))) (q (q (q (w 0x103c0458001020a 0x414207808b08fe 0x128c0368eea820b 0xdb4207808b1932) (w 0x6541f08389088a 0x2702141c0c909be 0x21fc1da83b900f6 0x32414181b10936)) (q (w 0xf84207808b00be 0x3040f980d903e2 0x17e0608243020a 0xc402f8bad13c1) (w 0x103c04581050712 0x17e060844501b2 0x1ee207808b16d9 0x304084802f805e))) (q (q (w 0x3b2c4aa405f80be 0x350c73f8830820b 0x90e3b4825083e7 0x946207808b1765) (w 0x2141c087002d 0x103c0458285931e 0x9fe62f827e8573 0x9540c282070119)) (q (w 0x8cc0f880951366 0x3041b680951946 0x22c000805f0206 0x22c4af408d881e) (w 0x1860308185881e 0x103c04582530001 0x304017810683e3 0xf6c231402f811a)))))) (q (q (q (q (q (w 0xf8c14241078702 0x3ec060840f0116 0xfaa17ac05f005e 0x30402f810700c2) (w 0xf84142406185ea 0x22c01780fb00c2 0xbe02f80c1081e 0x103c045884b0001)) (q (w 0xbe02f802f00c3 0xbc1c48bad0075 0x111406c840f0116 0x714335402f811a) (w 0x189c2f2810480bf 0x3241c3408d8c46 0x41e0648a388183 0x3a009c0c90025))) (q (q (w 0x324004400f8192 0xa160648bc28013 0x2c8217ac0c90a21 0x32428c42f78192) (w 0xd0e0648c98862b 0x1d021a2c0c90a65 0x324586437f8192 0xe160648cf48707)) (q (w 0x9d21c3c0c919d5 0x32411c42758192 0xe9606488948473 0xf020f1c0c903c5) (w 0x32421f43b58192 0xf060648dae8773 0x4421e1c0c90d09 0x3246c041118192)))) (q (q (q (w 0xe5e064839687ab 0x344a0d0c0c90341 0x2e3422d40c98192 0xca45d6846b0162) (w 0x2cb402580710722 0x290439740b1951e 0x38c423b8c5487c7 0x37c204ec09d05e6)) (q (w 0x107a1f3c8c701e2 0x1a437b821d1342 0xd9c1b183611316 0xd941b38b0887d7) (w 0xd941b18b46887f 0x136c716881888b7 0x116e1b2836308b6 0xe0a21fcf07087d))) (q (q (w 0x38944194463899e 0x15cc26d81f7024a 0x28344c586b50e0a 0xd9c1af836306c2) (w 0x8c4207808b06ca 0x1c1406c845a86bf 0xd941b0898b175a 0x26ca22dc40f0116)) (q (w 0xd8c1af88dd1216 0x2a34207808b06ce 0x231c465845b1152 0x2eb21afc87311b2) (w 0xd941b08a4301b2 0x21cc463840f0116 0xad40d8886088b7 0x1b5406c8573035a))))) (q (q (q (q (w 0x283409f8bad0d6a 0x5340b087f51152 0xd8404a835f08b6 0x21cc46c836506ce) (w 0xd7e463840f0116 0x231c1af8baf1031 0x103c045836506c2 0x174c15b8df086bf)) (q (w 0x28ac35a87650ae6 0xd941b38361141a 0x23641af840f0116 0x10fe1a3843e86bf) (w 0x1ad459a857111c9 0xd1c1b38361141a 0x116e45488d9087e 0x1b42dd868b0841))) (q (q (w 0x15cc20f841903ee 0x1ad437a875f0ada 0xd8c1b08a0d0f26 0x230c46c887306ce) (w 0xd7e1a4845b06be 0x262a210ce130d95 0x594465445b8692 0x60c09286cb09b6)) (q (w 0xd941b1823116e2 0x8740c1842088cf 0xd8c23388dd00d2 0x1c141af834906ce) (w 0x174a0c1c87308b6 0xd9c0c182591e0e 0x22a20c1c34906ca 0x232a0c1c183087e)))) (q (q (q (w 0x290c092815b09b6 0xf9c6f8881901b2 0x1c34439836506c6 0x60e0c1845b0e0a) (w 0x21cc1a483eb11b9 0x22a456381831186 0x230c20f843f00da 0x21cc1b183610306)) (q (w 0xd7c2d8845b0dee 0xd7e2e0856c8307 0xd9e256860f11c9 0x1b2a1f3c50f0509) (w 0x17546c487a91bbe 0x12721f5c183111e 0x262c3e7870d095e 0x103c1f5808b038a))) (q (q (w 0xfae463836506c2 0xffe1b2836107fd 0x60c4478367118e 0xd9c4474421918e) (w 0x10dc379443f8306 0x231c1f588c3087e 0x233c1b2836306c2 0x231c21f8bf686cb)) (q (w 0xffc1b183610116 0x60c44783670382 0x233c1b287f5118e 0xd861918ece8307) (w 0x60c6ec8421119d 0x108c71d819a8307 0xcc40b181d886c7 0xd96102899f15ae)))))))) (q (q (q (q (q (q (w 0xd9e03781390331 0x2e941ef8bef0059 0xffe217853c87d7 0xa0203ec07d035d) (w 0x12c51844218b5e 0x1e1c4de82bf1896 0x10fe0c184230d76 0x226222dc0150f95)) (q (w 0xd640be44679cda 0x1b40d5417d8306 0xccc27b817c88d7 0x69e0e381a688e7) (w 0x12c09a801f1789 0x2a3c5968bad0956 0x11fe0c1844f0c12 0x2232264c5830eb9))) (q (q (w 0x137e1a483470c1e 0x1744fa88711171 0x3640808103107a 0x25d40d689f91a92) (w 0x22340a088bf032a 0x37641a389c30692 0x18544ad88b28283 0x22344e18141011e)) (q (w 0xd1c45f8dd90692 0x13c039414189be 0x21d45fb84530036 0xe444598a3d14d6) (w 0x20ec6ec818d0116 0xd1c45c81410362 0xd1c57b40738306 0x22340ca80730c1e)))) (q (q (q (w 0x223430983470692 0x223430a8349068e 0x21f2039c349068e 0x1854002814192b6) (w 0x1e8a26fc60f1112 0x1af46ec8b9d00fa 0x176c322407d89be 0xc4451784ef0eee)) (q (w 0x21ec1c287e314de 0x1f4092816100c6 0x103c3e48d4b05c6 0xe4403983491bb2) (w 0x22c30a888310f2 0x137c309860f1112 0x1f467d87a280fb 0x1f626f86bd1bb2))) (q (q (w 0x103c0b0829d14a9 0xe160398dd90116 0xe1443d8b5705c9 0x137c5ce807d110a) (w 0x376404586130c1e 0x1f630a888310f2 0x1c30781411111 0x281a03ec61500fa)) (q (w 0x183c1a9814192b6 0x1cc4408a610c2a 0xb9603e8dd9011e 0x1cc12b831305a1) (w 0x376417281af00fa 0x1cc6ec82e5165e 0x15140cf425780fa 0x11ec3ac88cd1d0e))))) (q (q (q (q (w 0x37cc65b87271aa2 0x2dc4556821d045e 0x220430a808b081e 0x40c06c807300fa) (w 0x183c3098dd901fa 0x1d620cfc257059e 0x35445c88b0b079a 0x58452d8cb70e4e)) (q (w 0x183c0cf812502ba 0x95c08180fd0c26 0x103c30a807d1102 0x1f60398dd90116) (w 0x6c02680dd00c9 0x369c25182fb0b9a 0x1d7c5158765083e 0x151438d87190dea))) (q (q (w 0x1d64437844f079a 0xd1c52d81cf0f8e 0x5640ae8349081e 0x22c1c88dd900e6) (w 0x1345ae40658306 0x369c17d841f0b9a 0xd241a383cd0a8a 0x60c227808b0722)) (q (w 0x3b04307894c833f 0x67a12bc07d0226 0x1c6437a875f0eca 0x16cc77e81d10e36) (w 0x113c0458391079a 0x6f46148926833f 0x67c3f0880704ae 0x19400c814b024a)))) (q (q (q (w 0x5742b286611a3a 0x103c0398dd902c2 0x67e03e81130116 0xf3440384f7124d) (w 0x1c1c38b84db09ae 0x494227819f0b2e 0x15943308d1d0296 0x1cc6ec816102ba)) (q (w 0x2f320cfc08b081e 0x268c0868573019a 0x3a1c387870b0cf6 0x22c1c885650692) (w 0x12bc48840cd8a8a 0x58403e81130fae 0x2d02086c0731bb2 0x2ca439483d112ca))) (q (q (w 0xd2404589110a7e 0x24642a2884d0032 0x103c64f42578306 0x37412b89110116) (w 0x334c48c810d019a 0x213448987fd0fae 0x34740328019033e 0x44c169840f0cc2)) (q (w 0x52c0b0815d00fa 0xe442b28dd900e6 0x21f2032c6130116 0x1f24066c1bd1852) (w 0x21206ec07d0226 0x1f408987c90966 0x1fbc30980dd010b 0x584092806510f6)))))) (q (q (q (q (w 0x1966ec80730296 0x21ec3f780850199 0x49403e81130f92 0x3764039814b02c2) (w 0x6f43a48924810b 0x1f7c48b8805079a 0x23c13d86151286 0x1f4089808b0206)) (q (w 0x1cc0a58161024a 0x185439340cd9bb2 0x3764039815902ba 0x33430a85a881bb) (w 0x1f4089808501ba 0x2782032c61300ca 0x56403288790b32 0x1966ec807302ba))) (q (q (w 0x38da042cdd9035e 0x1cc04281010586 0x21e42cc88c900ca 0x21e471e8dd900fa) (w 0xf3440940859bb2 0x1eec2a280cd8116 0x1ec404580850722 0x1d143868a6c81bb)) (q (w 0x1eec3cc84090966 0x103c06e8cd5088a 0x1b404281130116 0x376430783530106) (w 0x256c492807d00ca 0x3764006860f06a6 0x8bc1128599043a 0x95430980730462)))) (q (q (q (w 0x1ddc4b28408801b 0x22c2bf86270c26 0x214259807d05a6 0x44c3e486151106) (w 0x1cc11a888500fa 0xba400740dd801a 0x8ac06e888905da 0x3e006807d00e6)) (q (w 0x37640078b9d035d 0x21f2007c00d00ca 0x6a40d8808b14d6 0x220c1c880651bb2) (w 0x21ea06ec08b010a 0x90406682f9053a 0x103c442823b0a8a 0x164309806d043a))) (q (q (w 0x194039800d001e 0x22e04580850722 0x2e3c25982ed1111 0x220c045822d01ba) (w 0x44c3e4808500e6 0x1645ce806d00fa 0x2aec0068dd9001e 0x19403e80730c2a)) (q (w 0x3e18e8072801b 0x1f4032800d0589 0x1664294400d80e6 0x3416382c11bb2) (w 0x166032807300fa 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425470),(1,14794586003383372562438),(4,98967590600839),(6,12282282047),(7,97867944640575),(9,98967590600851),(11,80274013634694),(17,6937391256114866212516770131591240),(19,1035919732711039073),(20,12214255649),(21,933974),(22,1058466322915647623),(23,14161666199),(27,711617125005131806),(29,1491030),(30,70125667467950870095929479),(33,9187428918740993122419),(36,3948013103325702045758),(43,9297996782740024262710),(44,12282355775),(45,8634058122827817435232),(47,788217356501590155),(48,113813011087519),(49,16913219758),(50,12282191935),(52,481939041164967978),(53,3579078221850168524829),(57,1523775),(58,1117019163707097185),(59,4612122917624391122976),(60,842266599142613106),(61,13892894855),(62,12349530175),(70,113648325319747527796129848),(72,13893132430),(73,3984978655114472964138),(75,927828394523099279),(76,94909826965273894745161758),(77,136349911810081),(78,2535598340524221206902139148058656),(79,614088081851533396103170089075),(80,6899870500373311791134),(82,102265050841121),(88,155185874952025959905368638676399080857622),(90,70730646467700851309264934),(91,16616688734915927710245041187701604370),(96,116561924391106),(97,1040434329803808883),(98,120960977551507),(100,5131929998821941100668092343787657),(104,74961887160650264221007992),(106,8296213649545309759541139105619982),(107,547234786332095277797200773256),(109,136129065463146919049809389030130734678022),(111,100066162573335),(113,1630431714076123171),(130,138555109113945),(131,1139532216458084546),(135,542264284430116438528821035030),(136,69823546711526053099217038),(138,950359589014364275),(139,767579045237236939775961128998),(142,4464548962834483437600),(147,123615100178952994481725446),(148,990912328102273181),(151,68726725247035),(152,32438411829274),(158,61816606602597340968607646540515205139),(159,3539006),(160,8486326512911813492857),(162,2312442301564637782956087240310816),(169,1022419930287661190),(175,986384536400289931),(179,837756402579759239),(181,9150287690829002162204),(183,3166841946426044148030950735741811172514701338),(184,34458075482583139919085586),(185,614084151698538661635347169312),(186,96722736381154319212675104),(187,1441184320109928477),(188,12987070831177367224352),(189,5903665253400881897533),(190,247617327702780955757522616354),(192,579425459663898580503449682054),(193,67),(194,13892927647),(195,837769598262763635),(196,8117414156033902870561),(202,1523798),(203,10551816850933027127318),(204,10551816850933027127310),(205,10551816850933027094542),(206,10551816850382935736334),(208,626464157661498782072014315655),(209,396364600662540310),(210,70729760938410322925436954),(211,5866771763054372855950),(218,10551974491763392094230),(219,7140235153751439452691640003190854),(220,30226724568579882954801181),(223,62265435778904875726471230),(230,936862535235526801),(231,80273610948643),(236,873790146729820294),(237,873792345753075846),(238,873796743799586950),(239,124804368777350),(240,1058472370161983627),(241,851283145655648413),(242,873793445264703622),(243,9150621002285968646241),(246,711649014735487009),(248,13892927630),(249,623987672086694259518555537438),(250,107214464712872),(253,161631833481222),(254,161635054706694),(255,9774940824157369249809953751065190918939457241098),(261,819750800968704134),(262,788217356233130129),(263,1035927981128999046),(265,4612203991215320317994),(266,128104850071694),(269,12765628834200420999194),(272,163831125205002),(273,163834346430474),(275,792356585406468019264755843104),(276,129204361732238),(281,8670902060383414247575),(283,36573843362474465589395478),(284,1121498023584948377),(285,1053937981860438154),(286,1053944578930204810),(287,1053944579064422538),(289,70730204160225930347069582),(290,1135036313881780394),(291,16913375373),(292,113810057846814),(293,9150566911256583331915),(296,13893066891),(309,11289668611578937106450),(310,203417369329699),(311,7018293144695921463842028973703194),(312,52896887902251792209158279),(314,6936818041063652671602),(315,1116995523670302840),(316,102816619585650),(318,9150571451694414192754),(319,114363102445727),(320,819754100241612915),(321,7637740256724490731654),(322,76473745623137275432468674),(323,282280555275775397087943393303),(324,824254950284402785),(327,9150301219222755262584),(328,93702598165050352866877490),(331,126034796609696959604080660),(332,96722736412686113674035232),(333,1035914782559707169),(336,37783211944481459865616416),(337,7969808679346279465096),(338,4612167953620597448730),(339,11585073225236054728730),(340,1103503417425625244),(341,76473560930495114746503321),(343,9335169515515353694236),(344,7018293144695921571928420030791706),(348,932332543839125638),(356,4612231017210392854588),(357,76473708729631534216478835),(358,9150639005135713271863),(366,4464503913093844582425),(367,123624471422195407838773273),(371,55315034689386229911437448),(375,981886983817895994),(377,563008783467921468),(378,995415927595483293),(379,1121515617918664857),(381,111829881547431942942285874),(382,9150643509288452178040),(384,18740527172059267785285654),(387,1414163272303001642),(388,1414163272303001626),(389,123314123386405015691821122),(390,117570471193471488694116358),(394,1139532215182966941),(403,788217356300238993),(404,3800425643785434152982),(408,581900129672843494267743715462),(409,37480390031619712922959900),(415,4243030392569445408790),(417,8080606260471344087182),(418,98968060395688),(421,37783396411922744837668895),(422,539798078894364325772527927310),(423,3357586677029776121870),(424,2332724718724998253256490438705158),(431,1612345298024800326),(432,1414162721943052317),(433,130872677081341031656710166),(434,71032730817071915745009831),(435,86441553765685858700353547),(441,14794739153262386675778),(447,76472638683373868250513522),(449,9335038905077705801922),(451,98967590625448),(453,846816880043695580120248672326),(459,8670987648569691291822),(460,12027664488512367419398),(461,12027736546106405347334),(462,12027736550504451858438),(463,1116994974383554617),(466,810744151738220686),(472,13208332681419567013961),(473,503678055741790088286143465109240276279323),(474,547231159739103878495264227476),(475,1040427732532715665),(476,954878033860771985),(477,1053969871657287846),(478,32342566113845914806902846),(479,1612348596895367238),(480,98967590600871),(481,6899915544067912818842),(490,8670956116774357254286),(491,262473514573395310948597170186),(492,31243321878943707634555287773012210295862385197087),(494,544983938322907169),(497,767597784472799113673240363039),(498,76472675203001665087537184),(499,626472924144736061691226816706),(500,1053955576194228362),(501,9298217483321558556807),(502,68312389427989571186147442),(503,517946396431958042),(508,123617277223554400372670496),(510,7564079388915934544008),(511,12986944727638216384544),(512,37783174879837282938126358),(513,12322906976431257542670),(514,139102919286941),(516,108203325485547936780312655),(517,2028471242300489109506482273075206),(518,4442367667335618643084914249162766),(524,1504246261309063238),(525,1504246261309063182),(526,826973265903848965673133989902),(527,1504245711217672206),(528,9335043393282626437235),(529,3547423),(542,247617025176164644919093821506),(543,589388002770728511383774110774541081034758),(548,4243192540849809039422),(550,199018853261347),(555,2535600817008836460937697976139808),(556,1139531116141191283),(557,13087522849),(558,120410819158130),(559,14698438810),(560,120410684416114),(561,626468692350924552582513311886),(562,927843784329928762),(563,76169041660440417046806560),(565,87971601793039),(569,20605062415814434980143671402727637026),(570,1135036313881764015),(572,7859263322892843270280),(573,70730241049186286936604787),(574,136123914156996099916325082968517188337670),(575,156546838408197013808908361227100949307414),(576,8043618172539943247899),(577,126457729998987),(578,129207784562827),(579,76473708729631534552023155),(580,73752592536779443454320793),(581,13355960682153647882282),(584,8080547706528893100187),(586,117570471175457090184601610),(587,684594975807381527),(589,10604478497),(590,1540279456911474758),(591,1540279456911474710),(592,1540279456911376406),(593,1540278906820018198),(603,940943845724080294949532033122),(605,1139531115805499549),(606,113260301500449),(607,2434136767347830231678982132613144),(609,75263491412736369298186390),(611,4612122911575868964893),(612,113652235457531251960594505),(615,1058466322848489614),(618,1558296054712647754),(620,1558296054712582170),(621,1558295504352788506),(622,3187027),(625,4464548963384239259680),(629,990912328102002771),(638,4243237584543737692202),(643,20771215915279992866218294565293760538),(644,4612231017211399487548),(649,9334894774494520754291),(650,76471716269595242729095282),(653,129205167054863),(655,6899870500923605393498),(656,1693419988130267169),(658,12987052816778052313120),(661,12765628834750780792858),(662,12765628834200420605963),(663,12322888959833724805134),(664,67962582269071984779177599206112215050),(667,927827290380279867),(668,10200817688),(669,1585320401323098144),(670,1585320401323032608),(672,842269348189184030),(673,60149335686491133622616095),(675,194620672491619),(676,194621209362531),(677,194621209395299),(678,9298145413631751454874),(679,916146359718113031114648567858),(680,15705333875),(691,8744810645413869043827),(695,1053968764360220768),(696,2039922),(698,13892837519),(704,1657384043413250121),(706,716157562769244193),(707,8275470735617547397922289581555737),(709,136355079848104),(711,1032479775976032704315389599826),(713,569518308771681508285745709098),(715,103367400792108542871592982),(719,129204025663563),(724,1035911484024758359),(725,37480722275694266527842370),(726,1139539913509298381),(728,1892466),(730,824246703410520199),(731,7158106903557298151558),(740,3357640721874572009491),(746,13893034119),(747,76170370343966166537732126),(748,134704335839346),(750,15235178610),(751,921139219441970303187357958226),(752,788217356300263559),(757,3383355),(763,7626493056676983223133020365422626),(764,433321934859509808119773667354),(765,921139219441970303187357696050),(766,139104664330354),(767,117269494288334069109948482),(768,544759810254353795049513738282),(769,13825605713),(770,103367622153040725921095702),(771,1117027411990839411),(772,4243161012903638188054),(776,37783396492990838746046526),(777,1499250),(779,136354878374003),(788,1062978719843836079),(791,37783396438947093260394558),(792,1117006518786801784),(793,7018560560291902968517783527350291),(796,102262702350425),(798,117581244339748101895807014),(805,108207347195519275251580986),(806,5829828728713110102049),(807,14351864145614343323654),(808,1035941727305842822),(809,14499438098204019736582),(810,10470162465),(811,213311967100962),(812,540494631138484247),(813,14942159955973048975366),(814,15089733908562725388294),(815,224856839192610),(816,15436898419),(817,9298086821201158496334),(818,1139547609620979900),(819,3514655),(820,3547451),(822,1139531116342124698),(824,7870515857365382719099762630737952),(825,309521583517151596751792594978),(826,6899793937529641377825),(828,581900130890490747562029564038),(830,107212852961311),(832,3514653),(833,3383583),(835,247715023680618510),(836,932333094467477639),(837,1058448728514674830),(838,216060746170402),(839,10201727009),(840,14499591248083033849922),(841,118477903405421912725274630),(842,222108060123170),(843,76170370235879774339989534),(844,162184676409378),(847,3186987),(848,777461105199692869803893530679),(850,1139547609687875765),(851,3186995),(852,1338782651207984607975840436797446),(853,12618117929805699014681),(854,680077632351952946),(855,3187015),(856,1058448728514551943),(857,990912328639144083),(858,3449191),(859,12618009843414642122777),(860,7158178972145177116786),(861,3547447),(863,1585388571379490848),(864,6899798441129268748321),(865,936862535503962271),(866,14942268070955837972498),(867,1117005969499996217),(868,37480390031619712855851036),(873,932341340871843987),(874,3547457),(875,3252597),(876,2028448957264014187361744988487686),(877,14647165200672710262850),(878,3285347),(879,3318099),(880,14942313105852063088706),(881,15052993570294320398402),(882,80273610948709),(886,9335043406478376927403),(887,990912328773484659),(888,279256165937053721),(890,3481935),(891,3514703),(893,2028466291749516060052333485178886),(894,986399381619105906),(895,12987052816778924843040),(896,711649014735487006),(897,9298217483321558556787),(898,3514715),(900,3357663246472329019406),(902,3514711),(905,7504798598752878621158328693571618),(906,12987052816778589241376),(915,1035908187906162790),(919,11437373169657520209951),(920,4612122911026113151005),(921,990912325082046578),(922,702641815480746012),(923,1116972981198831736),(926,12618090910408166268998),(927,8486430102296889712670),(929,1058442130840871051),(931,477436539572674570),(933,62476251402708054862894843431422951458),(934,3416427),(935,11437499272096421175318),(936,8080516178032161185927),(938,279253966913945622),(939,9150638961153368858711),(940,1053922586415644778),(943,3481963),(944,129207784136843),(945,5756041752418271895585),(946,3449203),(947,1139513522210095258),(948,8634058125027579355278),(954,15705358563),(956,9150404802557564420126),(957,6899902034917157068915),(959,2040035),(960,76473708738656327737770163),(963,10551929453568162258970),(964,58639839069350577686233202),(965,6936818044912748806259),(966,4206308040108220506130),(967,9335038905074752634913),(968,396364600662482975),(969,3473470),(970,986375740105891990),(983,1855536378696818720),(994,990912327095312498),(997,107212988104737),(1002,1139531114798792861),(1010,792356584151810166637734625335),(1013,1103481976277581939),(1014,13577366652532061610064),(1019,16617195862012035674647215643683971087),(1028,6899902032168378056819),(1032,122408203798455938494070850),(1046,203424281813093),(1049,581890458266250536891381235826),(1050,873778601589293190),(1052,819735405792378934),(1054,837749804301860922),(1056,225331384312137681361747558431),(1057,842260551895662620),(1059,927821796849270862),(1060,1139514621990125736),(1063,981864992377716826),(1065,8634062628076712550547),(1067,4612231017761222754366),(1068,12618009843415447429145),(1070,544992185666748472),(1072,1441184320109936669),(1073,9298212975323011350570),(1074,4237642504136567911243672469065987765041569826),(1076,9298001285247925452954),(1083,409860003831472150),(1091,107212988186657),(1093,13208413755560050876454),(1105,109412029908202684592807978),(1111,102262702284858),(1118,7342856269032351456755143421026400),(1136,70730646877534465519370282),(1137,1117012560395837527),(1140,1134987379708313724),(1148,7600896276281699024928),(1153,12215115830),(1159,29319845736439718850330655),(1165,104576326557677773400432651),(1172,1282428977981014572093470082025969995745591327),(1179,927841584702537782),(1180,767579046122680660263902314521),(1184,136129065503743931046839593349617379590150),(1186,6899902034917492613235),(1189,1040427732599824519),(1192,1135043460169924701),(1195,8043618185727237677083),(1196,1504255607157899334),(1197,1035928528602734689),(1198,196819561537571),(1201,113813011112078),(1202,3383655),(1203,136354877743200),(1204,102264782405665),(1206,708176663915671796788658708502),(1207,1058459725644046478),(1208,102816283074587),(1209,3449209),(1210,824246703410585742),(1211,837722313356206107),(1212,100066228953142),(1213,13892706439),(1215,12986944727088460202013),(1217,13873068562593222656096),(1218,1585320401054597151),(1219,1693419988130259032),(1220,2892063),(1221,3506238),(1222,113811735830663),(1223,7637740263871517638790),(1224,544992735422562360),(1225,819742001720664094),(1226,589388002770738416113124974973249449615389),(1227,614087779583022854368356139064),(1228,544999332492329016),(1229,436899746759032864),(1230,436897547735777312),(1233,3481959),(1234,4243233078742872473638),(1235,544999333499174974),(1236,1445722004530806822),(1237,4243233078743140909098),(1238,563008784273375294),(1239,13355924648406880313355),(1240,9150404781668655423511),(1241,113811198918815),(1242,100953940049995798590119950),(1246,10551929453568162258958),(1248,10604380193),(1251,4206308038458818846738),(1252,1396182408629731366),(1253,916177787583101432530488442964),(1254,8043618171432042995739),(1255,139104596893867),(1256,8670987648019868377263),(1257,7490080713748104462364),(1259,2028478672963555933725056765018140),(1260,13892706443),(1261,1139513522008596634),(1263,932341340871843994),(1264,80273610948694),(1265,61479310120983581885907998329176211490),(1266,6862585156171788140576),(1269,3514721),(1270,76168082668444313947979808),(1271,3449143),(1273,96218408665131),(1275,707150362641645626),(1277,3357586662186302021646),(1278,8195009592078595304595242908794914),(1279,3416379),(1280,2580767),(1281,846779546028318867),(1282,995415924709228640),(1283,80273610948704),(1284,6862904954082770862138),(1285,30226244885683271100694562),(1286,3440702),(1287,1139531116141191322),(1288,129204361617547),(1289,8043708259925788049435),(1290,1058466322915647686),(1292,104576031409769848825667615),(1293,986395533261389980),(1295,120410617782426),(1296,14765744323),(1297,1630361895557537869),(1299,9298212975317508284491),(1301,3449175),(1305,2547999),(1307,1116992773749678110),(1309,136351656386614),(1311,3416445),(1312,136351656443961),(1313,932341340804694166),(1314,932333094467510411),(1316,14315123807345938333762),(1318,788217906391629963),(1319,720663361889706131),(1320,842261101920067731),(1321,9150512868059779678240),(1322,986391133402873998),(1323,436899747295903776),(1324,11806479223651947700256),(1325,842260551895662682),(1329,9298140911124588765262),(1330,127005875363982),(1331,12618090908207934595091),(1332,138550948626493),(1334,12618036865563303231567),(1336,13960339651),(1337,62569069307998211073687698),(1338,1035930179346415677),(1341,1135035759427665981),(1342,13087408262),(1343,1612355193964904486),(1344,414381199000584218),(1345,8633787858466026315806),(1346,886440030163260558101455781967),(1348,981870487116439579),(1349,8486322015906839584791),(1351,279240771163570190),(1354,138553096110173),(1356,93468018327591),(1358,454634856505789181738788928763192979030086),(1360,3948017612972844769342),(1361,1040445877024571527),(1362,1657391190574424144),(1363,55497419007054343473973257905663180870),(1365,59485062437019639940397353020015870024),(1367,1711436585058926652),(1369,67797767440828522424378892325744795677),(1370,3039543),(1371,13893132447),(1372,1544801199621603384),(1374,102816082665614),(1375,2028466290842674116885172300431366),(1376,8634067138824709456076),(1378,704545),(1379,129205167054990),(1380,445884951620042758),(1382,1116981228945514616),(1383,282270278373146871828672757766),(1384,1116981228945211420),(1385,9298275992726473170974),(1386,3416435),(1387,129205704024239),(1388,8053899350),(1389,1117021357562339383),(1393,8634062628074900676755),(1394,986391685037965471),(1395,136349642858551),(1398,9334926302439818911901),(1399,1657384043480358991),(1400,114363101986891),(1402,10470228001),(1403,136351924822074),(1404,14020088512500852416604),(1405,1630371791766306890),(1408,8634112156672665083962),(1409,16710811702),(1410,86441553801710807428620317),(1411,136352528539703),(1415,8634112154473641828406),(1416,11745288327),(1417,4464548962835691454496),(1419,87971601694743),(1421,262466865186225991416331493382),(1422,1693419987324829721),(1423,11437499272096353820694),(1426,986376289995956366),(1430,279240771163602966),(1432,1932087675817869326),(1433,215419400557778545337688121373),(1434,1612355193965133894),(1435,1396146674501828630),(1436,450391852064268298),(1439,436897547668668448),(1441,4612122915973915475997),(1442,53330340937759),(1444,9298217465724473000070),(1445,57128644878783260614418486),(1446,1585320401323024416),(1447,104576326557677776622018591),(1448,109417084888105854285119562),(1449,87421510402081),(1450,32438948806682),(1452,1711436585058967581),(1455,7505070978810781734718419558088734),(1456,927841585306673206),(1459,136351656902713),(1460,32989308600346),(1461,13208332681418425622535),(1464,1058448728716075162),(1465,11806461176817912307744),(1466,14020088499304430796829),(1467,247614002861602096447494873094),(1469,12322888965331752706122),(1470,13892722831),(1471,5756041752418271371295),(1472,4612122918172938952736),(1473,1139544861848600780),(1475,1504255607157899278),(1476,16617114724944771795730637837180223498),(1480,71032435610619941236367519),(1481,981886983818403975),(1482,1630371791766110250),(1484,20605488388509700368837798718706532384),(1485,11745321099),(1487,129207784521837),(1488,1139544860908806301),(1489,1135036313882042570),(1490,9298217483321558556876),(1492,873794546387083410),(1493,4427691511732232421410),(1494,391858252256100374),(1496,36271648796553706618847303),(1498,4464575989931483578424),(1501,581900130410798836606309752970),(1502,87971601784967),(1504,13577366647034503503951),(1507,123615100291544634567647238),(1508,11806479223652149010464),(1509,522480785270915134),(1513,827042477460455760500823244872),(1515,931043344219167655751412547668),(1516,986403780672577695),(1517,1504253408134668358),(1518,8296332496021207130562548075782162),(1519,846853145309220565352855535686),(1520,2515266406971510306941989988876316),(1521,500916249595990120877827675837286534676546),(1522,1630361895557636173),(1523,130305953980587),(1525,1441220604195176480),(1526,102816485294234),(1538,1139531114798727325),(1539,7707625170971151912696707281289250),(1540,136128068501605072126751667825461470355474),(1542,119857371365409),(1544,102816753819818),(1545,1657393389329195085),(1546,1657393389329047629),(1547,981870490338205789),(1549,856730678146176996341057290266),(1550,86871888756769),(1551,3407934),(1553,113811668459574),(1557,75263602025646816876478609),(1558,1139540462862295197),(1559,34760417753075723381891134),(1560,130306826453197),(1567,8670987639222433071242),(1568,70730204160225930347012234),(1569,127005338247303),(1570,1058449279075868826),(1572,986375739837407374),(1573,11437373169657520111647),(1577,30226724537062932370325538),(1584,1666430276136091730),(1585,128653464518689),(1586,1040445326933483655),(1588,8634058125027579117706),(1589,23576488605835282509545478),(1592,8670987648019868237962),(1596,28723388447),(1597,113811198886033),(1598,10604445729),(1600,127005338452137),(1601,103366643761299),(1602,4206308038458818846743),(1605,13651113095330943262770),(1609,11745214503),(1611,873796744135131270),(1615,981897974974726225),(1616,100617059156103),(1619,986376289995858059),(1622,11437499272096421175334),(1624,13872514559911175979064),(1625,986404327542382734),(1630,1135036313881641130),(1632,85770296361021),(1634,7600896314770914394139),(1637,752189109372567687),(1639,2435231450148756340742),(1642,8634062630277010899082),(1643,986391134678106271),(1644,788217906391597191),(1645,788217906391621767),(1646,986376289995923603),(1649,9298217483319410811034),(1650,120410617364573),(1652,873801694353678506),(1654,810742502202261534),(1657,986399381686542483),(1659,1135026963334570077),(1660,101716571013289),(1661,87421443252359),(1664,1139544861848338604),(1665,130307833036971),(1666,837758052048511034),(1667,128653061865505),(1669,1139539913509036205),(1671,96217938935951),(1672,716157561896435770),(1674,2028466291749516073564784185065478),(1677,1058470170803527855),(1678,71032730812578761746538634),(1683,1053929182612791326),(1684,96218610016391),(1686,6457072074813548388382),(1688,788223404620783751),(1690,1058466873409249419),(1691,179776862453794),(1693,1139547610761617589),(1694,8634058098081557733406),(1696,990912328639144093),(1699,1058466322915647630),(1703,136355079921832),(1704,74959009283906837427200087),(1705,10201538649),(1706,136349643120727),(1709,16644243545),(1711,927825092632322126),(1713,128653061865561),(1715,11745411211),(1717,657601420891267097),(1724,58639839069350577686372486),(1727,13208386729564038815782),(1729,1116992773615460380),(1730,224308023345251),(1734,117570471080877648846643206),(1735,1135043460975263849),(1737,120410617364555),(1738,222109201014823),(1740,1117021365884239977),(1744,927828391167139870),(1747,13355924648408021327914),(1748,1117020814115725454),(1750,138554169466976),(1755,1058452577677959343),(1758,109417084888092659004588074),(1760,981897975645864011),(1761,8043483057952845250653),(1762,98967590600800),(1765,702645114417979425),(1772,1294399),(1775,87421711687819),(1777,1950125162796302374),(1778,122408351372412926619615298),(1781,123315045737123898500644930),(1785,7158178969948368552070),(1787,3383358),(1790,720663362091032723),(1791,8670956117324985655441),(1792,4161069071),(1794,788217906391629969),(1795,1657384043480326221),(1796,3763586179589405425670),(1797,1135026962529263709),(1799,102816082436235),(1802,1058466873409659027),(1804,819734302857355287),(1809,14955417426364607916704153666395979791),(1811,563008783870550058),(1815,12765664863547799822362),(1816,34088887451680),(1817,68723436568618),(1820,68723436617760),(1824,8670879544034477555811),(1825,1932097572630552608),(1826,100617059377294),(1827,32989308665882),(1829,792340264944765192415224463392),(1831,136350046027809),(1832,136351656837177),(1834,55011954670742183938793606),(1835,123314123386407213708361757),(1836,1842027227269840925),(1839,206716307021912),(1841,981884780364947479),(1843,3579078220201102409754),(1844,76472675437228434505547921),(1845,309515236545922659105995464738),(1849,76472675473257231524511897),(1850,65288783476248604570755222),(1852,842259452384034912),(1853,517946946456313882),(1856,13872496536165609562167),(1857,13208332681419566997542),(1859,846820508149126327687409426454),(1864,9150404814659709632569),(1865,1842027227001577506),(1867,111829881506892948957519927),(1868,9298212975316300472413),(1869,986403780672307293),(1871,1292586425543950368),(1872,7018293135022669957784852675117087),(1874,113648177664765879021682744),(1875,12986944727088460570656),(1878,1135035762783133774),(1880,12281905238),(1884,114852565094406982996860957),(1890,7158178974346951868550),(1897,4464548965584940433470),(1901,12322888965331752706062),(1911,1585320401054588960),(1916,4243165518152533000218),(1917,15827824379233628250182),(1918,12765664862997775466522),(1919,9150638968851158327395),(1922,96720928460580076518834208),(1925,927825094242844729),(1928,3408030),(1929,4280162589091381624882),(1930,199018785882147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19403988490631 0x1f400682c10422 0x9041e1408580b2 0x3c042806315ca) (w 0x19400682c100b2 0x25e40398dd900fa 0x1062006cdd90692 0x1b62007c4d50a6a)) (q (w 0x135426d804b17b6 0x12c42548abf0e12 0x1660068183089e 0x107c26d8d8d0e21) (w 0x18e0c18abf0982 0x7440eb8e8310b5 0x1ce2d4890680cb 0x1f60068b13105d))) (q (q (w 0x2160068b1311f5 0x4fa045c00d167d 0x12542ff40cd801a 0x295c333843306ce) (w 0x340c1898b133a 0x17fc1d5804881bb 0x4360c1800d0a6a 0x26f2089c1831711)) (q (w 0x28cc0cb413f8a36 0xa620cfc00d0576 0x262437f41bd801a 0x68c20a899c8423) (w 0x7e432d422b801a 0x3c439782bf1b2a 0x128a116c00d0306 0x8d600689a5056e)))) (q (q (q (w 0x9061ea85431429 0x266a12bc00d0de1 0x7f4217839117b6 0x196c32e869d0616) (w 0x2a3c09b80710456 0x344c586f7165a 0x28041b041fd8306 0x71c70241b5836a)) (q (w 0x65e006819684f7 0x6620cdc00d0335 0x340ce4199801a 0xa6600682bc833b) (w 0xafa14ec00d06b9 0x3454742b7801a 0xaf60068a568577 0xb7215fc00d0ea9))) (q (q (w 0x3442042c1801a 0xb160068df68587 0x215a163c00d1331 0x3450642cf801a) (w 0xb960068c1e85bb 0x1e4a174c00d1315 0x3455042ed801a 0xd1e0c1881085f3)) (q (w 0x196a001c1830005 0x60c32e43498306 0x340c1853086a7 0xe160c18be286bb) (w 0x1b6a1e1c18317c1 0x60c1b944158306 0x12ce0c186e086e7 0x1b8a260c1831491))))) (q (q (q (q (w 0x60c34844d78306 0x143e0c1864e89bf 0x2f72288c1830ca5 0x3459645198306) (w 0x14760c18c068a37 0x275a1ecc18307b1 0x3461745238306 0x600680008a4f)) (q (w 0x2f1a294c00d1791 0x344ce45318306 0x14fe0c18cce8a67 0x26922a1c00d1359) (w 0x345e54553801a 0x157e006899a8abb 0x269a093c183024d 0x60c3a54561801a))) (q (q (w 0x15ce0c18de48ac7 0x37aa164c00d0591 0x3438445798306 0x12560c184948b07) (w 0x26aa186c1830619 0x60c2d54599801a 0x16ae0c18e568b53 0x399a2d7c00d1c01)) (q (w 0x60c56745b3801a 0x16ee0c18e228b73 0x17160c1800d1731 0x18ba2edc00d10b9) (w 0x344c845f5801a 0x18be0068b428c17 0x138a0dfc00d037d 0x60c0dc44e3801a)))) (q (q (q (w 0xf9600683e48373 0x2a02321c00d1c95 0x3477c4645801a 0x194e0068ed28c9f) (w 0x3c1232dc1830ce5 0x60c05b465d801a 0x5160068144816f 0x11f6006818308f9)) (q (w 0xca206ac18301a9 0x60c21e4329801a 0x12fe0c184be887b 0xc2a335c00d13f5) (w 0x34034430b8306 0x24e006809280d3 0xef2263c00d098d 0x3408743bd801a))) (q (q (w 0x68e00681a2821f 0x2652337c18318d5 0x2d2339c183001a 0x344f640b5801a) (w 0x1a1600689e48cf7 0x294a0bac00d02e9 0x347184691801a 0x1b2e0c18c528d7b)) (q (w 0xd3a0b7c18302dd 0x60c559434f801a 0x1b460068a988d9f 0x692338c00d0ce1) (w 0x345c041a5801a 0x1b6e0c188648db3 0x161e0c1800d0b0d 0x5aa370c00d0fc9)))))) (q (q (q (q (q (w 0x60c22b416b801a 0x1aa60c186a888af 0x141e0c1800d0a0d 0x1722206c00d0819) (w 0x3439845c9801a 0x60c00681fe8dc7 0xfe600683f883ff 0x17fa375c1831cd5)) (q (w 0x60c50545ff8306 0x36e0c180da8de3 0x1ab2180c00d0601 0x3430046ad801a) (w 0x12600680488c03 0x1072308c00d0c21 0x34589441d801a 0x18ce00686328de7))) (q (q (w 0xf72284c00d0a11 0x340b943dd801a 0x476006811c82e7 0x2ed237cc00d16e5) (w 0x341094707801a 0x7ce00681f28427 0x2eb21a6c00d0699 0x3419f4709801a)) (q (w 0x18260068608867f 0x23e22fcc00d0bf1 0x3403b470b801a 0xbce00682f280ef) (w 0x164a27ec00d09f9 0x341484593801a 0x1c3e00689368523 0x1c460c1800d1251)))) (q (q (q (w 0x112202bc00d00ad 0x340584449801a 0x3404e40b18306 0x60e0068362813b) (w 0x89a1b1c00d06cd 0x3421f4227801a 0x10fe006846686cf 0x11ca0bec00d02f9)) (q (w 0x347894467801a 0x36006847e88e7 0x273223fc9710d79 0x634240471782da) (w 0x9f62b8827c8903 0x338a360c6c10ce9 0x108c06647199a16 0xf8400883428e37))) (q (q (w 0x111438443e193b2 0x1cae5cd80008e3b 0xf82398c12b16d1 0x7a410743e18e56) (w 0x1b54728829c841f 0x10b474f429d819a 0x20c2120c241137a 0x1cae41187e9098e)) (q (w 0x77c1f08e150cf1 0xf0a33cc0c507c2 0x26145ed84ab094e 0x1ca417686f50abe) (w 0x1a0c3d74741858a 0x24b40dd88308e8b 0x1d2e29f8da68e93 0x1d4e6bf89a305d9))))) (q (q (q (q (w 0x23aac2310001 0x814000475d958e 0x1db618f86bc840b 0xc2a3c2c22f0001) (w 0x124c28c879397b6 0xfd4205479781d6 0x172c59b440b8752 0x66a2e5c2db0c4a)) (q (w 0xba2115c22b0e8a 0x2312c49f0e1a 0x95400047459942 0xe4453385ba8f43) (w 0xf444d745bb8b2e 0x32c12f82968f47 0x1a3419082e10be6 0x7ec34d851109be))) (q (q (w 0xc1c02883088197 0x391c159851a83f7 0xa5e287865684bf 0xace01683df0cf1) (w 0xc2604180950f59 0x263a26fcccb131d 0x452286890da6 0x69e07b81a68be7)) (q (w 0x1a262bd860d1b51 0x62a34dc1bb102d 0xc1a033c0670682 0x27bc334874f06ae) (w 0x62e13282dd019a 0x206a1a0ce050001 0x1ea606c80f1035e 0xfba3d7c6bb0199)))) (q (q (q (w 0x1ebc15b87a9024a 0x76c132821d03ee 0xda41ba86888f53 0x16c40ed81df0f52) (w 0x206a344c83d1072 0x1d3a3d4c0f11a1e 0x1ea430687af160e 0xab40ed8689107a)) (q (w 0x8fe61f823e8d13 0x77c11f86890329 0x224211fc1db06d6 0x16c40ed823f0c2a) (w 0x82c2c5857a847f 0x13bc327420b8462 0xddc2b38c2d13c2 0x18540f5860d0416))) (q (q (w 0x77c0ed837506d2 0x49417f89f7047e 0x162e11f85b10ece 0x84627782110f0d) (w 0x281c44386ef13c2 0x27c380858b02d2 0xde43b381250b62 0x7bc11d88e71072)) (q (w 0x18540f5860d0416 0x76c1ba836906d6 0x34020b4c23f03be 0x18341058169053e) (w 0x77c0f581ef066e 0x18540ed836906ea 0x35c6a84169847e 0x8dc1658b83094a))))))) (q (q (q (q (q (q (w 0x15f410b821901e2 0x27c2bd87010212 0xda40ef8ad70406 0x2784473883906ee) (w 0x40fa83790c0e 0x181c583844f139e 0x8fc1bc85b113c2 0x185441c81db109e)) (q (w 0x103206bc60d02d2 0x19d41084109886e 0x28844f088e7024a 0x1c04503860d08be) (w 0xdac1b680d717b2 0x185441c823f03b6 0x5a6078851a81af 0x4940ab867d13c2))) (q (q (w 0x1c0430a883908be 0xdac1b6823f17b2 0x2e7c46f41f583b6 0xdac51f858f0c6a) (w 0x179450384f505ca 0x18344f088e7089e 0x16c4474884f03be 0x35e06b81db03ea)) (q (w 0x40ed82830121 0x3182048c1db118a 0x129c55f41f589a6 0x113c31982c30956) (w 0x1c3433383910a4e 0x3d2105c2e90e0a 0x19dc468820b0b0e 0x2d54134851106a6)))) (q (q (q (w 0x20f409d887707de 0x1d7c45188df0462 0x1b940e7821d05da 0x1c9c048800103b6) (w 0x278207ac84f01ae 0x1bec384421181e2 0xe4419483f7075e 0x1d644f08093077a)) (q (w 0x64c09d88ab15ae 0x76c37281cf043a 0x1c406b87270002 0x224210cc09100de) (w 0x86428d82110c26 0x1bc07a884f03b6 0x95207ac09100e2 0x1eaa107c23d041e))) (q (q (w 0x239c30280d9041a 0x76c35b87d10ae2 0xba438683910002 0x84606b87270122) (w 0x22444ad857111cd 0x76c06b89e10422 0x23440ed80f51036 0x1dc09e40f583b6)) (q (w 0x12cc2098abf0ee2 0x12b425584a7001e 0x165c00d8a071d4e 0x27841c88527089e) (w 0x1c3437b86e5039e 0xb743b282e90e0a 0x228c46f8231107a 0xb1417687290ebe))))) (q (q (q (q (w 0x1c9c048821d01ea 0x76c000884f01ae 0x3d60d8846a801f 0x281c473860513c1) (w 0x52c50483ef0ae2 0xba438680f5024a 0x1c9c048821d1072 0x3d600781db01ae)) (q (w 0xe44384844f0c25 0x1c9c04880f513c2 0x234207ac84f01ae 0x3c07a81db0ec6) (w 0x3c0d8806d162e 0x3d43e581da81eb 0xcbc283400f801e 0x27ac35f8a2081eb))) (q (q (w 0x3c3e58a0705d2 0x1cd209ec1db0122 0x117c092814d0262 0x4c65ec883d043a) (w 0x3c1b5836d027a 0xdb4098400f83b6 0x286a098c1db06d6 0x66209eca210a2e)) (q (w 0x199c22f81250c9a 0x281c380800f05d2 0xba2098c1db0262 0x27820e7c3911662) (w 0x1bdc39384370a5e 0x3c06b809105d2 0x173a007c1db11a2 0x13433740918ad2)))) (q (q (q (w 0x76e18f86f881af 0x157c5a2868102dd 0x6620b7cc79057a 0x199c2d782b508fe) (w 0x13bc1f2421185d2 0x106c1f9855e8433 0x8c617486f7085e 0x8de2ab855915dd)) (q (w 0x211dca650001 0x143c2ff423f8452 0x106420d801f0756 0xa0e1b1813509a2) (w 0x130214fc5110d25 0xd8c24a80dd096a 0x203215ac2e90cce 0x19c009416b82d6))) (q (q (w 0x7dc15b4067819e 0xdd62b98694865f 0x2492047c08f0001 0x1a6c459429b8536) (w 0x353c10a800086ef 0xde66948000842b 0x21f2c35b0bb5 0x29a473d420d841a)) (q (w 0x10361dc842687ef 0x2235cd0f0001 0xb344aa40838106 0x39ec1ab833e859b) (w 0x936126800086af 0x5aa23fcd670001 0x2dc400045078366 0x162e3bd80008a23)))))) (q (q (q (q (q (w 0x1bc2050c0a10001 0x194a2c7c5ef1826 0x18842c7843b0fda 0x182c3ad877705ae) (w 0x1d622c7c4ad058a 0x18160d480f71bbe 0x18140a481470eb1 0x1eec0e0880719f6)) (q (w 0x5260d88c631a0e 0x6b2302c6d30001 0x2422303c095005e 0xad2310c60d0eae) (w 0x1ca443b86359d4e 0x1c4298464d858a 0x1b464982b68ca7 0x19d606682bb0d76))) (q (q (w 0x186c2f285a90b85 0x12d425c82c50eb6 0x15a42a346778a6a 0x13cc19989cb195a) (w 0x1b7c259873b0b56 0x250a2a3c6950cbe 0x27242e785690c42 0x188c375854704ba)) (q (w 0x1ddc499885f0cee 0x1aec1728ad5058a 0x12b425a84b9019a 0x17062e086228ad3) (w 0x157c2e085e902f9 0x217c25a86bd0ad2 0x15a616287771266 0x170600e801f0aa5)))) (q (q (q (w 0x146028805300d1 0x1462310c265056d 0xba228cc0e90926 0x89400046779c86) (w 0x9d613a8000844b 0x227a340c39100e5 0x1a2644988970a4e 0x210cc2190579)) (q (w 0x368401b4693988a 0xbf617e8000806f 0x20bac1750001 0x145c3ff4207840e) (w 0x4fe09f80008d37 0x2492321c6430001 0x36141d8456b8ad6 0x127a1d8cd1506a6))) (q (q (w 0x25cc4f78a2b0b96 0x31e43888efa8b97 0x23c4422840a8d6f 0x7c11582bd0a66) (w 0x127c28d82bb0096 0x2205c2e90e1a 0x1afe036825384a6 0x1282101c2030001)) (q (w 0xca438688ef0816 0x8ac492440b85d2 0xa6236fc40b11ea 0x7c33746e583ee) (w 0x8c35785fe8dd7 0x14cc386873d0752 0x1302011c2e9057a 0x13fc2198bdf09ba))))) (q (q (q (q (w 0x14cc51586f517b6 0x137616e82ed057a 0x68e36f873f0345 0x28ac3048e8711d9) (w 0x17fe34482dd01ca 0x1bc0cc8053039d 0x2f6c2198a6d06a2 0x3bc2118a2b0dea)) (q (w 0xb7417682bd0a66 0x10ce1c88329019a 0x2442344cd1b0001 0x2c6c0cc471192ee) (w 0x1c1433385b31dfa 0xd54350473585d2 0x39d2350c74f06ab 0x28ec38742f185e2))) (q (q (w 0x4cc09b866e8e77 0x1cfe08e891c8e7b 0xf62310c0f10c41 0x2d3421b839117b6) (w 0x22c256894707b3 0xba438686f700ca 0x2a723abc2dd0d6a 0x2d3421b84a70956)) (q (w 0x22d43858b7b0722 0x1a823b1c8b9115a 0x2484459889901e2 0x33435d82e513fe) (w 0x5e443586b68d43 0x3c2d04179895a 0x138a3bdc01506d6 0xd4a3d4c82f146e)))) (q (q (q (w 0x16cc18580e901de 0x3423d7c023001a 0x8be39b822f02ca 0x3c441b84331125) (w 0x323dbc0f11136 0x20a442d89171516 0x1c245ed83508f7b 0x24ec5a6839100e2)) (q (w 0xb1439488fb10ce 0x12ac25682e90dee 0x1f1e15d851b0096 0x2d323e4c08b11e9) (w 0x10dc24985190f26 0x1f1c47d88671276 0xba437b82c50e52 0xf345bd4493895a))) (q (q (w 0x12b447188fb129a 0x1f1e01189168f27 0x13023e5c7b70345 0x1c42b6850f0aae) (w 0x299c1e8852f0a8a 0x2dec21b83d917b6 0x1f3e0328b4d0722 0x1f223e8c43b0a65)) (q (w 0xc1a0d1c1a30f6e 0x2faa183c26506b2 0x27fc16286cd06aa 0x246c1a7435985ca) (w 0x226444689570f5e 0x2b5413682e90e0a 0x1c423d7c44f05ca 0x1ebc0788787001a)))))))) (q (q (q (q (q (q (q (w 0x199c56a882d04da 0xec22782e905ca 0x1ebe57b870a801b 0x1c22158c7870561) (w 0x12b42e247b786a2 0x226c2e288a48fbb 0x15fc2c747e3913e 0x1fb608e86908fcb)) (q (w 0x25343f7c4370779 0x1fd647d891d128e 0x1ec45368391036d 0x1ca430187b90f5a) (w 0xba438686f7058a 0x1cae6d0872a836f 0x200e5a686ff11f5 0x20464a380b111f5))) (q (q (w 0x1a64148481390ce 0x146628c830a8d33 0x1bea40cce5f1275 0x149415a48278272) (w 0x3a9c45a88bf111a 0x43215ac2e913d6 0xad4459483d892a 0x255419282a6856b)) (q (w 0x2bdc35b4841914a 0x305c3d94849832a 0x1dc12e84669097 0x10dc15a86bd057e) (w 0x22341cf88b3096a 0x20ec38588ad117e 0x125432b425d916a 0xd3c43b8321009a)))) (q (q (q (w 0x22941328e4716aa 0x213e09d893b10ce 0x37632684b901b9 0x193621b86f30329) (w 0x4740ca4855909e 0x23ec42ec89310af 0x215630a825d10aa 0xd3c432c06f08f9)) (q (w 0x9940cf886d81da 0x226452088511242 0x97409d885511de 0x215c44b419f8c2a) (w 0x67c12ec91d1222 0x21c532419f8c2a 0x138c45948558002 0x32437c8bf073e))) (q (q (w 0x18540cf840f0aca 0x67e57b886e801b 0x3630a800d04b9 0x185401480f106ad) (w 0x2b140c683770e22 0x2702006c00d0376 0x37443b425d90aa 0x3600685b081bb)) (q (w 0x21c644c8a3b09c5 0x140e21785030a79 0x88e11183490d45 0x1a744fe8ab50521) (w 0xa4405686c48523 0x151c14585d1166e 0x2b542d48aef0c36 0x12e425a875b0d76))))) (q (q (q (q (w 0x3c442af86f30d7a 0x22d443782c5019a 0x22cc21b88bf1076 0x18b430a839f111a) (w 0x342658565031a 0x197a148c8ad0b1a 0x12e436685790a52 0x230404582c50abe)) (q (w 0x22fc45984370522 0xa4645a883b115a 0xd544f183210d79 0x334788866915aa) (w 0x24ec43388a504ca 0x20dc3464349831a 0xe743a386e70c02 0x8c45ed806f00e2))) (q (q (w 0x1af40bb83210786 0x2bbc2ab861f0c36 0x1b343ad86f70b52 0x1bcc25c84b509de) (w 0x22c2af85eb05d2 0x159430a8349086e 0xa44006858d0996 0x185442e43498c5a)) (q (w 0x25521a4c34911f6 0xe7649d88a506b2 0x226c41b86db114d 0x1a622a3c2db0c3a) (w 0x21ac49f85578642 0x15c5f586bd04ca 0x1d6c3c186bb0a8e 0x33425c84b50d9a)))) (q (q (q (w 0x18541ce808b0bd6 0xd24148858d0aca 0x18541ac889280af 0xd2402b88f111fa) (w 0x1be202bc2910b1a 0x290413283498aae 0x1aec30a839d9132 0x24ac2f580cd0d9a)) (q (w 0xa4402b88511242 0x140c18540578aca 0x146c03887290a62 0x8ae15d822b058a) (w 0x11f202bc0570b61 0xa4615d806f00e2 0x13b403684450481 0x202c17a8151099e))) (q (q (w 0x13bc0ca80f1036a 0x463287370cf2 0x22fc452892b04ca 0x6d61f083df11ce) (w 0x2232120c0f10b95 0x1ca439682410bd6 0x13bc0ca84ad0dfe 0x16a663280008a8f)) (q (w 0x151e1ef85470cf2 0x2ccc2008a050ffd 0x319433c819501e2 0x226452082650002) (w 0x18540da85471166 0x16c4006805707be 0xe9c32d874880af 0x116c27782f50a2e)))))) (q (q (q (q (q (w 0x3c419f41b58936 0x185419fc0291482 0x6340dd8377158a 0x11e202bc057074f) (w 0x15c2d844018072 0x22b433b88b280af 0x202c13283608a8f 0x2b621b0c8bf114a)) (q (w 0x22fc452829101e2 0x159449d886711f6 0x174672c85aa8b97 0x224c5a282650aad) (w 0x193447888450d8e 0x155e2b282dd13de 0x155c42889210739 0x1b344f785cb0f5e))) (q (q (w 0x159430a82c505ba 0xddc19f8ac4873b 0xe9c1ce433f831a 0x12ac1cd84a2873b) (w 0x19b408786e9088a 0x26f400e81250a62 0xb3407886210f0e 0x219c49588a506c2)) (q (w 0x27bc174870d0cce 0xe6e066866905ba 0x206408884690d95 0x29c41628777095a) (w 0x1e945be86f3085a 0x90441b887105c2 0x1cba088c2dd095a 0x44444c8a4104ca)))) (q (q (q (w 0x27bc30a819f0736 0x342b2819505ba 0x361ce840f00ae 0x27040dd8855067d) (w 0x361ce818d001a 0x4ac191825f02ed 0x66a088c2c50d9a 0x494087417781da)) (q (w 0x906256819b8a36 0x146a006c00d0b61 0xd4a1cdc2bb0ca6 0xe761cd80ed01ce) (w 0x1be41d3c509114d 0x172e16d82cc8aaf 0x180602580af0cdd 0x22c44568ea11165))) (q (q (w 0x6960d289108c9b 0x194e4888dc11df9 0x249a33bc59311c1 0xc8c39846538ca6) (w 0x1ff440080dc8d1b 0xfbc088853703a6 0x19341138361054e 0xb1436682ad0902)) (q (w 0x33433482e90e0a 0x1be436482be81bb 0x22b445f839f056a 0xab445888b51076) (w 0x3740b682c50d9a 0x12cc2d583fe81bb 0xa9e19586950cbe 0x49409582af09d1))))) (q (q (q (q (w 0x4ac1d987fe855f 0x22d442442b5824a 0x119a1d9c8b31076 0x1be475284b50bd2) (w 0xffe446839f10de 0x3ac21d9c3b31161 0x22941a7801b0416 0x24744a388fb12da)) (q (w 0x199c0c6893b10ce 0x211435b420b85d2 0x1bcc2568c9f0116 0xb743b28195105a) (w 0x1206006820b08cf 0x195a29bc84f1239 0x634509830d046e 0xfbc03689f28c9b))) (q (q (w 0x744010864d0332 0x2724180832103ee 0x429b82db0df2 0x1b3424082ad04ca) (w 0xba433382c50eb6 0x162010c2dd13de 0x3a42278a6d0722 0xd3c43b8071032a)) (q (w 0x2484495892511de 0x1bdc010891110a2 0x3417487050e1a 0x120607487348043) (w 0x39c111c04d0445 0x120475888a507de 0x25b409d834f0036 0x199c0c68867123a)))) (q (q (q (w 0x1b2a240c40f05d2 0x15fc17085e712ba 0x12b43e384e3130e 0x1ddc0ca882d0de6) (w 0xb743b286b5058a 0x244c32b4537881e 0x1202326c13b061a 0x29fa240c00d0a6e)) (q (w 0x2c6a29bc3890b5e 0x193c5a780e907e6 0x21dc0ca869d8036 0x24443888851069e) (w 0x1c14010840f0902 0xece1d9858d05d2 0x652240c06f0331 0x251c43388fb07b2))) (q (q (w 0x1c3437b82c50e52 0x79c45246a385d2 0x1684157821d07de 0x24ac351839707be) (w 0x132c2c68661117e 0x12d425c83848d8b 0xb142a3808b0eb6 0x18b44568437116a)) (q (w 0x22e41d986c50b1a 0x10b46ff46c9801a 0xb143ad85c30f4e 0xe5c1ef859b0b46) (w 0x198445c857f0d92 0x1b2600683b30d8a 0x1f4a373c7570329 0x13bc07082d30342))))))) (q (q (q (q (q (q (w 0x200c47a840b0bb6 0x256c0ca86e7095a 0x3b41908e0881c3 0x99414886f91392) (w 0x23d4497885b113e 0xb744f785eb0d9a 0x149425a83848343 0x8dc21b808b169a)) (q (w 0x5f436583848817 0x138c19084b50972 0x23c444986c70df2 0x6842bf895d0816) (w 0x1634316800101c2 0x1b341d986c50996 0x1ad42f5875b0e52 0x38600686c905ba))) (q (q (w 0xb40ca842d0de5 0x4941ea402d92b6 0x227c3dc83ef010e 0x21c28b879a8d97) (w 0x170c2168d470566 0x1a3401686cb0afe 0x166c2d085a3043a 0x1d6c070839707be)) (q (w 0x4f433086c90bd6 0x341d986c5031a 0x1c240c981ce805b 0x19b42748445078a) (w 0x49409587ff0a2e 0x16bc0cc40e18722 0xe4453f80e10d93 0x199c4598925032a)))) (q (q (q (w 0x23bc16e86b505d2 0x3401683b30d8a 0x1ffc28b82b28d97 0x8742e1868d085a) (w 0xf7c2cd85a10b46 0x17ac2bf875b0d96 0x1b1401688b3124a 0xb61d9800d0cc2)) (q (w 0xab4233820b117d 0x374446420b801a 0x82c010802d0c5a 0x3762ea80748043) (w 0xece010820b801a 0x20ec45f83ff1161 0xb143bb86cd116a 0x87e10f866e87ff))) (q (q (w 0xd3c07680e707de 0x25344b688a50276 0x199c0c68867123a 0x1724337446785d2) (w 0x31a42158047078a 0xe24023c06d081e 0xd3459a85c10b87 0x227c41b8897161e)) (q (w 0xb7435a818d1142 0xecc31683ff08ce 0x340168021081e 0xfbc10f81988d1b) (w 0x3b407385690c9a 0x2cdc271832103a2 0x99416d86f91392 0xecc1ff84670d1a))))) (q (q (q (q (w 0x1b343168021081e 0x27bc1748667058a 0x86006802d05ba 0x1724287844b0981) (w 0x1e8c50c838d17ca 0x1c1447781a51b82 0x2144493891105d2 0xe2401280471242)) (q (w 0x249459a834f1116 0x249c45988511256 0x842b789110e22 0x3c443a682dd0d6a) (w 0x86006802d031a 0x251c34884930329 0x5b42f383c2808f 0x10ec3e48819130e))) (q (q (w 0x1bcc256816707ea 0x11c0ca847b1006 0x63403a8005000e 0xb143bb87290c5a) (w 0x84265800d005a 0x12d415383c2808f 0x1c2c2928be50df2 0x2c044568547111a)) (q (w 0x22d441d88bf1176 0x59e16287290d9a 0x2f94285839d0e49 0x2d3423881110f46) (w 0x23ec34888a50a8a 0x1ca44338947129a 0x940654111858a 0x2d3459a87a317ca)))) (q (q (q (w 0x226c587888b0a4a 0xb1439488a11126 0x1ad42bf895d0e9a 0x4440d0885705ba) (w 0x1d34316804702ce 0x34016818d1e22 0xe62023c0210996 0x12e401282951a6e)) (q (w 0x222c37c811d1d4a 0x22341cf886f0c96 0x22fc45d88b91602 0x1ddc36688b51076) (w 0x32e16e86b5058a 0x111427283db1705 0x145c2e785d30bc6 0x22941b0854504ca))) (q (q (w 0xb743b28947129a 0xd22088c0cd0cd2 0x216c44f826505b6 0x27bc16286cd125e) (w 0x2f945bb416785ba 0x1bcc2af84690972 0x103c21683b90a66 0x6840e680008343)) (q (w 0x222c59a8389004a 0x228444d87a5161e 0x59c0c68f110e9a 0x215c00682dd0d6a) (w 0x103c10580cb0222 0x4f4006802d008e 0x1e82023c18d0042 0x1b2444540cb80da)))))) (q (q (q (q (q (w 0x22cc4958925056a 0x84023856f124e 0x199c35a87650e9a 0xb417482dd1e22) (w 0x652010c00d031a 0x1ca448f893f02f2 0x1b6c311402d858a 0x1ddc3c184b50972)) (q (w 0x179416285610eb6 0x22fc46088b90afe 0xb2023c8b51076 0x1d6c20588fd0e06) (w 0x25244aa82c50e52 0x1a8a016c58d0cc2 0x13d400088a503ce 0x44649d86d906b2))) (q (q (w 0x4f61508561122d 0x5e64898359112d 0x179419286390279 0x21209ec00d0222) (w 0x18dc2df81950dce 0xfac16287290f06 0x1794192866112b6 0xb409e84cb0222)) (q (w 0x842c6800d008e 0x20dc25c86da827b 0x13fc16d85611136 0x1af40b3875b0f06) (w 0x179419282c50696 0x11c0168111027a 0xb62c68021001a 0x11c417085630329)))) (q (q (q (w 0xb1416486bd0eee 0x15842bf8325059e 0x24ac492892d0bca 0x3401688b310a2) (w 0x3fc01a402d8042 0x23f43f380810072 0x414313808b05c6 0xd66c7895512b6)) (q (w 0xd445382db0119 0x2cd43e081f70712 0x253c2a28d8f1116 0xb143bb894912aa) (w 0x15e201ac2dd0d6a 0x2abc1fc85a50b02 0x24ec4338947129a 0x20616287830eb6))) (q (q (w 0x18dc284885f08ad 0xc9404085e50a52 0xb143668783006a 0xb4010800d008e) (w 0x2f9423686f0808f 0x1d3416485290992 0x157436687770d6a 0x17ac16e8f11064a)) (q (w 0x24ac492892d0bca 0x249c45988511242 0x8401680470ade 0x176a010c00d031a) (w 0xeac26b402d894a 0x2ac13080b6808f 0x2d32040c51b1c8e 0x1712046c4370506))))) (q (q (q (q (w 0x22e445f88b515ee 0x2de459800d0042 0xc0419080ed0c99 0x4ec42682db0df2) (w 0x255a088c2c50d9a 0x4ec48e81110c26 0x26f2088c021016e 0x44c688a50cde)) (q (w 0x23ec1f087370032 0x219c099813716f6 0xba437b8667078a 0x145c39981951256) (w 0x251c4aa82af1016 0x19b43ff413d8256 0x22640788300834b 0x184c3f141cd9482))) (q (q (w 0x654256810f01e2 0x44409280b7027a 0x281a0f3c00d0042 0x38447783e10baa) (w 0x654230800d124a 0x49409581a50042 0x2dc0f38195039a 0x4142e2412b8222)) (q (w 0x2c20d2c93f1292 0x24b20f3c1cf0326 0x2dc09e812b034a 0x446010800d0222) (w 0x184c45286590a35 0x224a095c1110042 0x4f644b88a10436 0x1cea0d2c0210c25)))) (q (q (q (w 0x12b43f1420b8f0e 0x4ac01081950f0e 0x69417486670222 0x7340ca4111801a) (w 0x2de05b81a50222 0x1c54277842d0565 0x97c35e41118dfe 0x3a43c6412b914a)) (q (w 0x65428d8e470d7a 0xc9409d812b055a 0x8449d88bf123a 0x1fc000421b816e) (w 0x4e40fc85b880ff 0xe7c3c38c4b0e5e 0x3445c88b1111a 0x3a44e3421f8042))) (q (q (w 0x255c44d851b1c8e 0x69410f832514b2 0x1b3433389ef0a52 0x65416282e905ba) (w 0x86e05b80210436 0x13a428784ef0ce1 0xf1402980a901de 0x1b3426581e70162)) (q (w 0x2a609282c50f06 0x79e2ad85590c6d 0x1af415f80af02e1 0x840ca80f1015f) (w 0xe7c446883b116a 0x5a40ca4171834a 0x5c60d2888d02e2 0x1b447d83d50b95))))))))) (q (q (q (q (q (q (q (q (w 0x229407889bd0162 0x132c3168867128e 0x1af40ca82e90cce 0x2dc0d28171064a) (w 0x8410d845f001a 0x15e41d4849c843f 0x64c273835d088a 0x1bfc379810f09de)) (q (w 0x296441b81cd1476 0x1b340928137043e 0xba438686670e52 0x654162878303ce) (w 0x86c0d28171064a 0xb8464241cd816e 0x4ac12f8e470a36 0x1af43c181e7039a))) (q (q (w 0x6940b88325058a 0x162010c021016e 0xe44319859701de 0x1c3437b86670a4e) (w 0x30fa02cc2e90e0a 0x27040f08651010e 0x3bc0ce40b78baa 0x143438f850f0b82)) (q (w 0x14b4308844904d2 0x2dc493856f05f6 0xf141f98059097a 0x199c38287651dfa) (w 0xcfc17482dd0c9e 0x3414d86610366 0x21440c68e4f1166 0x2b1422781bb1242)))) (q (q (q (w 0x63460687110042 0x18ea05bc0210376 0x1bea095c4d90b3e 0x1c403783290962) (w 0x2b1426d81cf0322 0x1c242588c0882e3 0x13e40b884cd14da 0x199c386863309f6)) (q (w 0x2b141c882e90e0a 0xf1c1a38bd6834b 0x1ddc32284d9088e 0x1ce41748705058a) (w 0x29b20e6c6dd0ede 0x2f6c0b88347099a 0x1c3437b8739039a 0x2b141c882e90e0a))) (q (q (w 0xf345ed8170839b 0x5c656283910a56 0x305428e834707b9 0x1ce40e68325034a) (w 0x15fc59a81710a96 0x303456288ef0722 0x6ec4908851031a 0x1bdc16287830eb6)) (q (w 0xb7435a82e90e0a 0x143c2a58b6a839b 0x6742608739009a 0x123c2588347091a) (w 0x10a4036819c8437 0xe1210fc3890932 0x2f5a12fc37107ea 0x1c8436b84150962))))) (q (q (q (q (w 0x11b412f82618a1a 0x9a62bf84db09b2 0x21e59a80871c81 0x122210fc21f084e) (w 0xc542fe835b005a 0x111410f84410772 0xe24043402d958a 0x176a043c425084e)) (q (w 0x11a41ad83850962 0x1914043842d0772 0x78413483c5005a 0x6ec0d98ac50b1a) (w 0x199c16287770eb6 0xb7435a82e90e0a 0x14341b98722805b 0x87e2d38e0683c3))) (q (q (w 0x136c26c846d04c2 0x1c1416287770eb6 0x7453f426185d2 0x12c4246819d0df6) (w 0x184c5204269891e 0x248442882690bb6 0x12c425481e08543 0x11dc1c781e0854f)) (q (w 0x19141538987093a 0x9841e583d30542 0x2b143a4802d124e 0x116c63e849b0366) (w 0x1ddc0dd89211382 0xba43868667058a 0x393c2bf82dd0d6a 0x634010800d0536)))) (q (q (q (w 0x86c21e8542805b 0x114427d83e50962 0x2b1426d84d908da 0xba438286670376) (w 0x7862bf82dd0d6a 0x4ae179812b18c5 0x12c421e854307ad 0x4ac27d84f907ca)) (q (w 0x2da410e81e100aa 0x103c2bf802d064a 0xba43c18705039a 0x303405b8ac5058a) (w 0x393c459800d0536 0x1c444908851031a 0xf72016c0210376 0x128a02acac50962))) (q (q (w 0xec429740b789a6 0xca41e7819101de 0x1c1437b806502e2 0x114416e86b505d2) (w 0x30541e78269158a 0x199c162875b158a 0xb7435a857f12ba 0xba438284d90c8a)) (q (w 0x148c23883e48257 0x1d6c02a8c150cb6 0x7b20b8c57f058a 0x85c1dc80c1007a) (w 0x46c0908479019e 0xfc1f0802f094a 0x371425e83db093e 0x39a407084e9088a)))))) (q (q (q (q (q (w 0x6c434d878f1ce6 0x31f4174870d158a 0x6344e0849b08b6 0x318a01ec18f024a) (w 0x1d2433085090e06 0x2abc10f84d6807f 0x249c29884b10952 0x11141ef8019093e)) (q (w 0x1ccc27384e903da 0xf840da857f007e 0x1d241928171097a 0x2b14092818f007a) (w 0x1e0c3ad84cb0366 0xa6c174870d058a 0x21440c6849b1c9e 0x148201fc1bb1242))) (q (q (w 0x1ddc56284a30b8e 0x386174870d058a 0x314272840103d9 0x6440e783c50dde) (w 0x15bc69a80e101b2 0x270424d8c7d0362 0x15fc0dd81b30d36 0xe4416e86b5166a)) (q (w 0x386562818d0536 0x2b0439c858d0a95 0xe421883fd068e 0x5541e281ed0832) (w 0x1b4222878f09ca 0x6c40ce83290946 0xba438686f70cce 0x1ad459a89c118fa)))) (q (q (q (w 0x1ccc562839105ba 0xa208dc18d0936 0x38408d80f10c26 0x393c14d8ac511de) (w 0x22cc01f8921031a 0x6ec0d9869b001a 0x19a070c02d0042 0x3e4739811905d6)) (q (w 0x7b40a880cf0192 0x116c63e81b10baa 0x19e1f089c10936 0x2cdc12d857f0bed) (w 0xcfc44c8a4101e2 0x1d2434d80e100ce 0xb143bb81b3158a 0x393c14d82dd13de))) (q (q (w 0x22cc4908851031a 0x34010802d0376 0xa6c0d9817080cf 0x6ec4908851031a) (w 0x7b470a8dac8193 0xb242ea863709de 0xb143c1833f0bca 0x12f41f083250c5a)) (q (w 0x22cc72780670192 0x8400684cb0376 0x672070c02d031a 0x2264078826301ae) (w 0x1ccc0f680190baa 0x12f41f080e1036a 0xc947238b690192 0x2144490803f00ce))))) (q (q (q (q (w 0x6344598e4f0936 0xb426581bb158a 0x3401082e90cce 0x226443682908043) (w 0x214449088ef1222 0x8c4285402d9166 0xe7423881930e4a 0x244c299855f0522)) (q (w 0x255c09b813b109a 0x1dc460403f8e2e 0x183401040679162 0x35e03881768193) (w 0x3861148e450749 0x65207cc60f0041 0x2234385808d0f0e 0x22d441d88b1115a))) (q (q (w 0x1bdc33382c50e52 0xfc0cc411b85d2 0x23b444b80d710ca 0x5e44268913193e) (w 0x224a01fc2e90cce 0x129c074826d1282 0x113c0788efd0346 0x4ec00d8195105a)) (q (w 0x46c01f8877069e 0xba416e87050eca 0x163407c80c9031a 0x65201fc0210ae2) (w 0x1c14333813b0562 0x398c148413b85d2 0x213448988ed112e 0xfc07c811b0276)))) (q (q (q (w 0x3e401680210ae2 0xfe1858432805b 0xba437b841d0575 0x8dc36787408237) (w 0xb143ad8729086e 0x79c01f413b8722 0xd4c09d83250a06 0x299c08d807100de)) (q (w 0xb143c187290722 0x177a01fc2e90e1a 0x1b7c3b58445094e 0x33140c9830d0cda) (w 0x2114456818d024a 0x46e31682dd0eca 0xd4c1a8842f0d9d 0x299c384806f0b76))) (q (q (w 0x26f43c380d70956 0x22343e5839101e2 0x22d441d88b9115a 0x199c1628729031a) (w 0x17ea09dc2e90e1a 0xb543b981fd0aaa 0x1884397839b0266 0x199c13280f10f0e)) (q (w 0xb743b289ef05d2 0x24cc1ac894e82a3 0xc940f3822a82ab 0xb143c180f102a2) (w 0x14c4240835282a3 0x8ac1858a6701de 0x229c3e583910a06 0x1940a8889f1136))))))) (q (q (q (q (q (q (w 0x199c1628729031a 0xb7435a82e90e1a 0x2e0c618864082e3 0x173c2e985e3088a) (w 0xfa0bcc54502ef 0xfe44f8893106e 0xb540a88ac90235 0x12c09981d1003a)) (q (w 0x26f43c386210602 0x65409d803f01e2 0xba416e866713de 0x132c01086190192) (w 0x21aa01fc0f9005a 0x74c0eb885f1c4e 0x8ac28185188237 0x20dc453870f16c2))) (q (q (w 0x1ca4449889b111a 0x54617486f7058a 0x1cf20c6c01d0cdd 0x26f43c38845003a) (w 0x4ec0a881710c42 0xb7433389ef032a 0x186401f80c905d2 0xe2a064c0f90042)) (q (w 0x145c24d40f98712 0x5260a489268277 0x2abc0a8c4451d35 0xc1418183c50ba6) (w 0x227c587821315f6 0x7c53f4171824a 0x1ad407681f90576 0x97c2af401f85ba)))) (q (q (q (w 0x28ec3f1418f8872 0x39c0e982228323 0x1f420c9c01b07de 0x11741c141b58972) (w 0x259404383b90882 0xf841ef81110e52 0x7363f28ac4810f 0x2da206dc0db053d)) (q (w 0x99c33741d7863e 0x2c04028883b0cea 0x22e445d82bb0b82 0x1d6c0c74051881e) (w 0x14c5c3418f858a 0x1aaa029c06f0332 0x443bd41e19572 0x25423141e78016))) (q (q (w 0x9520f6c3df0c0e 0x17404a86d309be 0x263a02ec9df1366 0x2a9a0fec6d31422) (w 0x10dc5a68391046e 0x19a10bc4ab094e 0x336c39b406788ca 0x1f66d0807c8437)) (q (w 0x298c4a884ad0115 0x6d4555421f9006 0x15142bf84f309e2 0x23d447888ed11f6) (w 0x322a111c2dd0d6a 0x8a647a88fb0cc6 0x3b6c25585c106a1 0x1e8c5f285d3032a))))) (q (q (q (q (w 0x9940458b4d1506 0x203c40b881d1052 0xba44f586f7104a 0xb943a682dd0eca) (w 0xf442e087b68457 0x2d34255879717b6 0x11941c88b7b1db6 0x1bdc45a88b90e16)) (q (w 0x1ad403282e913d6 0x1abc5e9406585ba 0x85c0ca4231821a 0x12d40c784c084ab) (w 0x95212dc1b50b8a 0x1d6c37b858d00d6 0x27ac21b88bf058a 0x284410d406b85d2))) (q (q (w 0x27ac67b8b4c8437 0x1524034425585d2 0x15cc20883910e72 0x1bcc25686ff09ba) (w 0x97e17489eb0a4a 0x25436184cf0885 0x2e9420386c2812b 0x98e1ef83970b36)) (q (w 0x1a204ac3df0129 0x1d942e984451b26 0x244311426785ba 0x24613285e5195a) (w 0xdbc008836b1775 0x7f45c989de84d3 0x337466d8b488523 0xf14275429f82be)))) (q (q (q (w 0x39ec57d85d3024a 0xb743b28a8304ca 0xa8641582e50e9a 0x2153c0310359) (w 0x80400042098412 0x93e12780008403 0x2044c0890001 0x310400042af8e86)) (q (w 0xad663d80008567 0x2164cc810001 0x34c400042cf99d2 0xb8e5d4800085c3) (w 0x2175ccf90001 0x1a2c00042f39a3a 0xc166bc80008607 0x218aca430001))) (q (q (w 0x280c000433f9622 0xd2655e8000868f 0x21a5ca4d0001 0x310c00043318662) (w 0xd465c88000869f 0x21aec3a50001 0x78c00043618e32 0xdc628f800083c7)) (q (w 0x21b9c9df0001 0x342c00043838c52 0xe3e6db8000870b 0x213ec27d0001) (w 0x124400043978ea2 0xe6e2f080008733 0x2119c2330001 0x2744000439d9c1e)))))) (q (q (q (q (q (w 0xea65398000874b 0x21d5cd2d0001 0x20cc000427184e2 0xece23a80008763) (w 0x21e3c6b10001 0x9dc00040d181a2 0xf3e318800084ef 0x2193c3270001)) (q (w 0xa2400043d18a2a 0xf5e6f980008513 0x202fc05f0001 0xedc00043dd8bf2) (w 0xf963c48000876f 0x21f9ca110001 0x27c00043f59296 0xfe64a28000813f))) (q (q (w 0x21fec5410001 0xd9400041838306 0x9ee13d800086cb 0x21ffc6750001) (w 0x3364000420f841e 0x8be11780008803 0x2184c3090001 0x7b4000405180a2)) (q (w 0x386070800083db 0x210dc21b0001 0x7f400042438486 0x17602e800083fb) (w 0x20afc15f0001 0xa440004095812a 0x614f80008523 0x209440781cd1061)))) (q (q (q (w 0xca407d8d54839b 0xdbc0f3429f906a 0x36405e829e83cf 0x14bc03681ab035a) (w 0x1c9a05ecac50362 0xa7e6538cdd19f6 0x6c46e58bbd002d 0x6fe6ad81be802f)) (q (w 0x33746538cfb1691 0x12cc14a869486df 0x12e431186f9031e 0x1b343bb8ac5096a) (w 0x205c2f587070bb6 0x18b42bf8825101e 0x20bc41482ad146e 0x63e2c680211046))) (q (q (w 0x20c419281cd0d79 0x44401d41cd902e 0x28dc0c781cc8223 0xab4411882f1052) (w 0x1c1c45c418f8042 0xab430b41cd9166 0x10460fb87a0880f 0x105606686bb195a)) (q (w 0x1efa20cc1c50be5 0x10961aa84150106 0xe7c45f81cd0075 0x21c01d41cd855a) (w 0x71c01380a2810f 0x1c54177842d0f42 0x3a043be89eb0a76 0x1e9c043803b115e))))) (q (q (q (q (w 0xab44598269080e 0x15d445c88bf0afe 0x2ef40fe4027831e 0x63c01381b112d2) (w 0x96c35a863c804f 0xea043c57f05ba 0x96e15680a3823a 0x1af43bb83210bed)) (q (w 0x259c177c2db058a 0x96c217c8511242 0x10ce01384070c5a 0x356c0e185db1249) (w 0x6c40fe8bbd0a72 0x10ce16d818f0866 0x2b440fe833f0359 0xb14366857510c2))) (q (q (w 0x24740e481ec8873 0x202c19181b9053a 0xab421c8ae70832 0x14e221cc93b10ce) (w 0x1efc0e181fd19f6 0x63c13484390362 0x9e219892b004e 0x24043ec8d5b03c1)) (q (w 0x96c21788b283c3 0x2f2134c62d080e 0x6da05ec2e90dee 0x265c07b8cdd041a) (w 0x11ac41a41b7977a 0x12b40db8538880f 0x10ce56281b10386 0x3dc0d4820d0b09)))) (q (q (q (w 0xe440f08bbd140e 0x10cc49288ef12ce 0x9a40d88ac505b6 0x9a60c783f3004e) (w 0x6b46ad80fb051d 0x1efc56880830682 0x23ec348806b1016 0x63c01389471256)) (q (w 0x251c21b80bd04d2 0x79c134892b11f6 0x9e013818f07e6 0x73412d8e391259) (w 0x182a035c02705b6 0xa6425081c30ad6 0x2ef406c85391aa6 0x6c42ba81fd035a))) (q (q (w 0x33435d82db158a 0x63c03582e90e1a 0x14e41f981b6817b 0x2b140d881c3095a) (w 0x2f40c7806b05b6 0x17bc2f886f0836f 0x24b44c18055182a 0x214449088ef12ce)) (q (w 0xb143ad8777036e 0x2f4013806b055a 0x25440e4836e80ab 0x24ac15686d9053a) (w 0x1ae4aa832511ce 0x3b6c03681a70435 0x704405841911f6 0x1ac0d88ac50f7e)))))))) (q (q (q (q (q (q (w 0xc9436686f70dc2 0x25544a382c505d2 0x63c02a88bf1256 0x37f432a4027804e) (w 0x1ae19f81fc80ab 0x66205ec1ed0521 0x7e4300418f8326 0x22e43c389bd0e5e)) (q (w 0x33435d8423102e 0xad43ce419383a2 0x7dc0c982650e5e 0x103c06686bb022e) (w 0x113c37587088327 0x1b41ea88b1026a 0x26f407881250096 0x108c41d88170f0e))) (q (q (w 0xab401d840f019a 0x4cc0e8818c836f 0x1e1c4de86210096 0x12e156803b081e) (w 0x6dc025882506a9 0x1634156803b0326 0x108c78889ff03ce 0x9c2b880cd0d76)) (q (w 0xfe01f86a08097 0x85c099c7970b2d 0x20746d0808b169a 0x203c41288231052) (w 0x1634156803b007e 0x1bdc162875b0e52 0x15c402582e90e1a 0x15c4013403f804e)))) (q (q (q (w 0xd5c01e87108097 0xf656281bb01e2 0x6361788c2b19d9 0x62c15b821d0da1) (w 0x25bc17b818d01b2 0x1aec0d881e716fa 0x62e1c28265019a 0xf142d0821d060d)) (q (w 0x208c0c5881d16f6 0x27045628661007a 0x126c0b6837718fa 0xba437b8f1113fe) (w 0x15c4013803f0536 0x8343e6403d804e 0x7dc14c80d901ca 0x33435d87a10f4e))) (q (q (w 0x106468280bc807f 0x79c01f82d90f9a 0xf42ba82ad0076 0x25441683548317) (w 0x79c20c80bd0392 0xb743b280cd0cd2 0x62c20a877f0b5a 0x9c01e85710aea)) (q (w 0x1f6c1aa40958b1a 0x62c20a82d9012a 0x9c2b880cd0cd2 0x25601e85750b1a) (w 0x2d3205ec3550829 0x1c2c3b184650266 0x20ec45a88b9115a 0x1c3437b82c50e52))))) (q (q (q (q (w 0x1074184413385d2 0x1d3c65684150b5e 0xba437b80cd0d76 0x6a42db8c708317) (w 0x101a0c6c1c50f2a 0x7145de818d01ee 0x19a44788354831b 0x8dc1aa4193819a)) (q (w 0xb143ad858d0326 0xec0c580cd0cd2 0x16340998571055a 0x9c156803b0ae2) (w 0x19740c687d88267 0x24841aa83f31272 0x19a404a81331166 0xb1406686cd0d76))) (q (q (w 0x15c43bf81e70b1a 0xab4013803d0076 0x63410686548267 0x6c45de840701ee) (w 0x125c58f89688317 0x1aec04a818b0a72 0x1dfc1f981e7019a 0x9c01e803b0ae2)) (q (w 0x173a013c133055a 0x1e9a01ec55b0aaa 0x32201fc03f0106 0x22cc4558817036e) (w 0x4ce01f803a812b 0x724148418b855a 0x63620c82630f4e 0x1b8c00081c50fe5)))) (q (q (q (w 0x1f340c688ad00ce 0x230404a818b05b2 0x198401388ab1166 0x195c186818e8003) (w 0x2d14180832101da 0x1d9401e80cd0846 0x24b41aa826505ba 0xf41ac883110d6)) (q (w 0x33416e86690eca 0x413280270b1a 0xfac5d1867880cf 0x20c3e0409587be) (w 0xf41ac8355082a 0x33416e86690eca 0x413280270b1a 0x1114272400180ce))) (q (q (w 0x4bc277818880cf 0x167412285a3048e 0x38cc73d821d024a 0xddc1328749064a) (w 0x6260008661004e 0x2ef43d38a0904f5 0x2960d88969014a 0x69a0c5c12507b9)) (q (w 0x1f0440688e90106 0x11aa0c6c1b1177a 0x94c0d4818f81ee 0x38cc73d821d024a) (w 0x70c29c818d064a 0x63613281b10382 0x6a40d5818f0d1d 0x39ec092818f8682)))))) (q (q (q (q (q (w 0x2940c6892d064a 0x6c4013818907e6 0x3645a940018002 0x6000804a804f) (w 0xb1436682df0b0d 0x99416e8765007a 0x2c607880b08097 0x3cc0a180030cfd)) (q (w 0xafc72381fb01d6 0x1ea2001c0cd0cd2 0x50e4178823095a 0x15d415c815b07a9) (w 0x79c2d4803b0286 0x208a0c4c3e107be 0x20b405e418d8f52 0x33416e86690eca))) (q (q (w 0x244205ec5750b1a 0x2f40a141938e7e 0x15c0cf81890076 0x157a05ec2ad0002) (w 0x10920c4c6031096 0x19a40a1858d0de6 0xb743b2803d019a 0xab405e87af04ca)) (q (w 0x1ecc0d3c00100ae 0x9ec0dbc0bd0c06 0x15c1568143029a 0xb6c34841c18002) (w 0x200c20a81a70a6a 0x1b343948083044e 0x1ebc0a185eb036e 0x402b80bd055a)))) (q (q (q (w 0xab401d81c1034f 0x61c15588408383 0xd741698ae705b6 0x8fc20a81ad024a) (w 0x20c0e3827b0bc6 0x6dc2398669076e 0x64c0a18265019a 0x2f43d7803b0382)) (q (w 0x69c156800100ae 0x1a6205ec2ad0076 0x1af4656832103a2 0x1d9401e80cd0d76) (w 0x45a0c3c26505ba 0x1aec07985e91c12 0x99406682bf058e 0x15944118117895a))) (q (q (w 0x20bc4c980bd158a 0x20944078817055a 0x101a02bc00100ae 0x2ef4157820d0b0a) (w 0x14e40fb80d9004e 0xb6c16089c9057e 0x33435d8ac50362 0x62c1a0402784ca)) (q (w 0x6c401387bf0106 0x79c05e8057014a 0x2ef46fe88e8804f 0x1cda02bc1c500be) (w 0x17c5de828f149e 0x16c400040bd838a 0x18340004027804e 0x32440b4001804e))))) (q (q (q (w 0x56c18a40279166 0x9e1bb802682b7 0x94a052c0a506ed 0x64e4e0818b96fa) (w 0xffa0d3c1430075 0x1443c341b781e2 0x334211881701e2 0x146156803b0002)) (q (w 0xd7a0e0c37d07cd 0x13bc2af82bd091a 0x2a0c2e986b502ee 0xa820e1c2dd0eca) (w 0x20c419286d909de 0x6dc41488230386 0xec000805104ca 0x8ac41541c3855a))) (q (q (w 0x6dc0f6c0011046 0xec0e1802704ca 0x16041ba4027855a 0x11f20dbc6d90bda) (w 0x108c4de8787026e 0x1d94132803d019a 0x188400e81d105ba 0x108c156803b137a)) (w 0xe1c0cd0d76 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15772106807),(1,14955579670786459701862723332285382684),(4,98967590600839),(6,136354945515551),(7,94018043199622),(9,98967590600851),(11,48060557371437226769784865),(15,4464575966838048153607),(16,16644522015),(17,2332729674414680884921992781348896),(19,69521315139501862156689440),(20,12214255649),(21,933974),(22,981897980946939935),(23,14161666199),(26,623996741834759888145794998304),(27,7600770180441679593502),(29,1491030),(30,203417369485362),(31,6862904915593353691191),(33,9187428918740993122419),(35,15052993573043636371527),(36,481935193277063238),(37,2332717292293540710066341028298777),(40,569514986845340410900277288992),(41,100955857912324294663462923),(42,5903674260050314133537),(43,1134994527809118332),(44,2454456319384417372527687511588895),(45,8634058122827817435232),(46,13892845727),(47,87421711753355),(48,113813011087519),(49,17377065107396725235215872413134773559489896203139951542550534),(50,313094008960967792800622983084676770881568),(51,120960977551443),(52,58830449360938),(53,1058459722624262295),(57,126454038577241),(58,1117019163707097185),(59,563003285842821152),(60,842266599142613106),(61,13892894855),(62,74961001586287450444267550),(63,9731956871),(64,284756434395002848873172688922),(65,10671497359),(66,74961001311562375147143200),(67,2515318406800611227282286362017824),(68,10671480971),(69,53332220174368),(70,3925385819705525377156455075451391926396510235),(71,10671480967),(72,62481221061005004897964556338986418231),(73,486447589735653418),(74,1135036313882026191),(75,927828394523099279),(76,94909826965273894745161758),(77,136349911810081),(78,309521281802273096545536852000),(79,74961924054142260065067123),(80,842260001467932702),(81,819721659144921120),(82,12482723873),(84,298108124922625973995169074399780937130011),(87,2312442300355638171850018325225494),(88,2312449737668424247279207173062687),(90,8634112117639264075814),(91,103366515276326613540888598),(94,1116980129299636344),(96,116561924391106),(97,1040434329803808883),(98,120960977551507),(100,7600896291127454597151),(101,1359887),(102,432),(104,9150620991289979781240),(106,1012721392360838498943123038222),(107,10551893424771143294983),(109,1115169304274302409716920557152235135409668102),(110,1117019165318111329),(111,100066162573335),(112,129204898660494),(113,1630431714076123171),(122,37782621648639761320222746),(124,846816880670992988658742263895),(130,138555109113945),(131,1139532216458084546),(132,66196436693304502038814734),(134,960673812940915499691307376719),(135,66194370657973198062354454),(136,871580820129416322464325836832),(137,2028456387322359838346022978994186),(138,950359589014364275),(139,2074184382026148151192997910645167933578731554),(141,138554169057315),(142,544988887064698912),(147,15089589791726120427526),(148,990912328102273181),(149,2564755859121368016495882789646172150839894042),(151,68726725247035),(152,986382336437338246),(153,6863008537967201812535),(157,1139532216457740321),(158,856725237389638863758578597914),(159,86446866914381592246091807),(160,8486326512911813492857),(161,9150404802559376359454),(162,282280554242631612774928891936),(164,15704342561),(168,986399379404070995),(169,1022419930287661190),(170,76170960229920369300398112),(173,986402128519151763),(175,120407261962379),(179,69519949787682791498407968),(180,391843406298734618),(181,1135043456009134108),(183,2028481148540296019733353320390682),(184,34714790017238424358510784356969220106534003327003),(185,74961444299138020219158560),(186,1441281085924638752),(187,916152102263339167538985320498),(188,7505118021741274460479368349933618),(189,5903665253400881897533),(190,30226724573093378321186850),(192,579425459663898580503449682054),(193,1950149900264267798),(194,13892927647),(195,4243210536554540228640),(196,8043708243432174264352),(197,13892927633),(198,9150404802559443468318),(199,87971601793057),(200,614087779435349809390254735392),(201,113810863276065),(202,1523798),(203,1288047087694594070),(204,1288047087694594062),(205,66192267688615845080326166),(206,1288046537603203086),(207,1116994974383554592),(208,33068805254270961505160498141812225759252645675014),(209,38219483505852614703033018533909102623),(210,170161290123241283879127072783825478344730),(211,1116992773749473310),(218,66526963638304),(219,500916415668382240009680230477399782080544),(220,3689785713937504026653),(222,11806974659751722811424),(223,9150512887855284232284),(224,76473745623136726280667330),(225,517946396431876127),(230,1117019163907801143),(231,463918595677175822),(235,103907808591898),(236,873790146729820294),(237,1441255792728006688),(238,873796743799586950),(239,124804368777350),(240,614064203131274465238818684983),(241,103916399558813),(242,873793445264703622),(243,1925315),(246,569514684613885507242782097438),(248,13892927630),(249,76170370127770295351386142),(250,111832242766699426004688923),(255,145657968881091017273216750488656086712330),(256,11342766215),(257,15503532199),(258,12282290311),(259,15503646887),(260,15503515783),(261,708176663472931885582551080986),(262,87421443293329),(263,579425458483194354400245137542),(264,56523849355593576647745559),(265,563013182521401386),(266,136355079921806),(267,500954136914023236557900540666777157885984),(268,9334597490184164933664),(271,871585959134110393701902245920),(272,163831125205002),(273,337598327712525131739828678171715879682080),(274,12550774955),(275,96723215992000490632904736),(276,7505115550092805134704699698167858),(278,51509958133631061579194127011230662666),(279,74961887304772047755853944),(280,30510039908002542827154213493213548028575454150728),(281,1058459724167766167),(282,6936868843000473018281953585455155),(283,202316918300751),(284,1121498023584948377),(285,15503646862),(286,1053944578930204810),(288,66193153172863779785138198),(289,8634058125027579314318),(292,113810057846814),(293,9150566911256583331915),(294,11409866894),(295,1392806),(296,13893066891),(297,1392782),(298,9298140883636797956128),(299,32989040082969),(302,1040445325658275873),(303,170161290346365122795687037594315446894624),(304,1382810917918157784275927582863008814499856410),(307,66194370739048437453832234),(309,11289668611578937106450),(310,203417369329699),(311,7018293144695921463842028973703194),(312,6383294111765815763079),(314,846779545558401138),(315,136351992373368),(316,102816619585650),(317,87421711761553),(318,120409073803378),(319,114363102445727),(320,819754100241612915),(321,30512035821975053840924863109280808301809214152731),(322,76473745623137275432468674),(323,282280555275775397087943393303),(324,100616522113121),(331,3689583020615439302662),(333,126454441230369),(334,1116992772810178592),(335,69521315022408824151744614),(337,7969808679346279465096),(338,4612167953620597448730),(339,896304297448423559),(340,1103503417425625244),(344,470998320466051795553780915749505871372314),(345,8634058125027579256970),(346,13892894865),(347,1396146124410372118),(348,932332543839125638),(349,17594266599438),(350,53332488683552),(351,30790016974870),(353,27506272499040244306853919),(354,413),(356,15503540393),(357,76473708729631534216478835),(358,9298276034512545579063),(359,106665245892778),(366,420),(368,93469830946951),(369,106664037671058),(370,416),(371,55315034689386229911437448),(372,428),(373,12416532649),(374,424),(375,2515318406800537426772649834725408),(377,8670987648019868377226),(378,995415927595483293),(380,481935743771099215),(381,111829881547431942942285874),(382,1117021912754765944),(385,129205166981262),(386,7158183480143924879494),(389,15052993577442018517068),(394,113810125045910),(403,87421510402193),(404,463919145969901590),(407,1396207697397170198),(408,71032730672954526699438214),(409,37480390031619712922959900),(415,1237127),(416,87971601793169),(417,8080606260471344087182),(418,98968060395688),(419,103366643785875),(420,12550774926),(421,87971601793163),(422,65893320177534707198853134),(423,15503335559),(424,8670951612624504545439),(425,1841990940500246534),(427,4243016879569996300310),(432,1058470169796780186),(433,10551947481160811274251),(434,8670987648568349089959),(435,71946777681972486200700469567958466566),(440,842260551761535066),(441,113810192195738),(444,11342585991),(447,76472638683373868250513522),(449,129758144512187),(451,98967590625448),(453,846816880043695580120248672326),(455,129205636923579),(459,986391135013560455),(460,986394983707140251),(461,87421510426759),(462,12550545547),(463,1116994974383554617),(466,1058470171877425339),(467,76169041795563252294844470),(468,7637825843261164798098),(469,711649015205322782),(472,71031550081317865295757426),(473,138554237534395),(474,547231159739103878495264227476),(476,954878033860771985),(477,1053969871657287846),(478,3948067152569081397327),(479,1612348596895367238),(480,98967590600871),(481,307039356319764441765379637276),(483,129205166858375),(487,136353334771832),(488,9334926302439617380466),(490,8670956116774357254286),(491,873801143523885190),(492,32156849903345164946041927235266101777245533372447),(496,14698537099),(497,767597784472799113673240363039),(498,7158183480143924740210),(500,1053955576194228362),(502,68312389427989571186147442),(503,517946396431958042),(505,15771885707),(506,127005002817671),(507,76169189527141825707958298),(508,842273196547858547),(510,102814940667934),(511,247725469443809302),(512,87971601760391),(513,12322906976431257542670),(514,139102919286941),(516,108203325485547936780312655),(517,7464798281412636621283651444400160),(518,7822351843439410290830),(520,1163303),(525,1504246261309063182),(527,1504245711217672206),(528,9335043393282626437235),(529,3547423),(535,5030607071604850573647852081700896),(542,30226687643574785756725320),(543,9297978718315480530976),(548,517967839459205205),(550,199018853261347),(556,1139531116141191283),(560,120410684416114),(565,10671505551),(573,70730241049186286936604787),(575,1360011),(577,126457729998987),(578,129207784562827),(579,76473708729631534552023155),(581,13355960682153647882282),(585,5030547647762217621910047659655199),(586,14351814606019314769930),(589,10604478497),(593,1540278906820018198),(601,1824012830304206920),(603,940943845724080294949532033122),(605,1139531115805499549),(606,113260301500449),(607,297135835857889432578000748568),(608,1747451636638908488),(609,75263491412736369298186390),(611,563003285104230429),(618,1558296054712647754),(621,1558295504352788506),(625,544988887131815968),(638,517973337956999210),(641,12987070831176561827872),(643,9298275991626826653727),(644,563016481593188412),(648,129205167079578),(649,9334894774494520754291),(653,17594266632214),(659,4243215057748501389391),(661,12765628834750780792858),(662,12765628834200420605963),(665,53332220182560),(667,1612398076126617615),(668,10200817688),(670,1585320401323032608),(671,261232419095527430),(673,68726658236496),(678,9298145413631751454874),(679,916146359718113031114648567858),(680,15705333875),(681,517972787932479526),(683,792357794184438939187734347808),(686,63779392733266),(687,53332488618016),(689,7626495532557135603380718192197666),(691,8744810645413869043827),(695,1053968764360220768),(696,2039922),(698,13892837519),(704,1657384043413250121),(705,409871001766641678),(709,842273196212314227),(711,309521583664761591883792572450),(713,69521277926230652866912298),(715,103367400792108542871592982),(716,517972787932512298),(725,15052993577442286829597),(728,1892466),(729,436899196801646618),(730,824246703410520199),(736,517972787932028935),(737,38884340954537067292723242084295892998),(740,409868250168680467),(741,9298276034512545062967),(744,30226724577590380878643229),(746,13893034119),(747,76170370343966166537732126),(748,134704335839346),(749,66527366414392),(750,15235178610),(751,921139219441970303187357958226),(757,3383355),(762,4612231010613658845263),(765,921139219441970303187357696050),(767,569518312129322200471960215577),(769,13825605713),(770,113810192195731),(772,517963990832963606),(777,1499250),(779,136354878374003),(784,93695994163116321102151711),(786,48384350765078),(791,563003285641101341),(793,856757880895007686586643243027),(794,3925095868224296973498571404080281983113224215),(801,11806790008317569073184),(807,517964540790104090),(808,1035941727305842822),(809,856725237389638826925878861850),(810,10470162465),(814,11806753962473153822752),(815,224856839192610),(816,15436898419),(818,1139547609620979900),(819,3514655),(820,3547451),(821,409845160357371918),(822,1139531116342124698),(823,2877845207782632013830),(825,8782565635006407011434389515264029),(827,579425459663894030720105799722),(829,9297861653862831292448),(830,107212852961311),(832,8486186869983860613191),(833,3383583),(834,837717914571718688),(835,247715023680618510),(836,129207784521915),(839,10201727009),(840,1117005965339328544),(841,129205234262170),(843,76170370235879774339989534),(846,3858185466848698294028083097479201133080797199),(847,3186987),(850,1139547609687875765),(851,3186995),(852,143617366974359995321851920390),(853,12618117929805699014681),(854,83016886444082),(857,990912328639144083),(858,3449191),(859,2332724721747608004249684594130975),(860,7158178972145177116786),(861,3547447),(862,4026990624),(863,1392655),(864,842258351462817825),(867,1117005969499996217),(872,11409670183),(874,3547457),(876,563003285909757984),(880,96723215838844014482128951),(881,563003285037121565),(882,1396207697464320022),(885,2878011849765139111946),(886,9335043406478376927403),(887,990912328773484659),(889,544988887064903712),(890,3481935),(891,3514703),(892,1441218405239021600),(894,986399381619105906),(895,12987052816778924843040),(896,711649014735487006),(898,3514715),(899,544992186270933048),(900,47834259308566),(902,3514711),(903,113261912195126),(905,7504798598752878621158328693571618),(909,287),(910,116004315774998),(917,76169927405934515883081758),(919,11437373169657520209951),(923,1116972981198831736),(925,136353267761206),(930,12282085511),(932,138549069316129),(933,7342497225312352008643820904333318),(934,3416427),(935,11437499272096421175318),(937,517972787999858726),(938,15772115115),(940,1053922586415644778),(942,15772115086),(943,3481963),(944,129207784136843),(946,3449203),(947,1139513522210095258),(948,8634058125027579355278),(950,12684034080),(954,15705358563),(956,9150404802557564420126),(959,2040035),(960,76473708738656327737770163),(962,12550758539),(963,10551929453568162258970),(965,6936818044912748806259),(968,396364600662482975),(969,6774938896609347625884830577401943),(970,986375740105891990),(971,454633859523945113938808465196839636058135),(976,1360014),(977,13355924648407215857675),(990,38219726894767858523100628846864089120),(994,990912327095312498),(996,8486430071511235362848),(999,2194797043434361205291775083474105274357152362672330899487),(1002,1139531114798792861),(1006,307045703955139225257006260256),(1009,5030607089134385638524969074212896),(1013,1103481976277581939),(1014,74961001311562925372530720),(1015,3948067155867884773455),(1018,614088990132480244039597957207),(1019,16617195862012035674647215643683971087),(1025,106394622638942783038742560),(1028,6899902032168378056819),(1032,337598327468923290506392858406467305463830),(1033,41210733333608800110643659473311490070),(1036,206724829847640),(1043,16617195862012035563948715911994892294),(1046,203424281813093),(1052,819735405792378934),(1054,1193225997186932651774779505996663598293901322),(1057,842260551895662620),(1059,927821796849270862),(1065,8634062628076712550547),(1068,12618009843415447429145),(1073,9298212975323011350570),(1076,9298001285247925452954),(1083,409860003831472150),(1093,13208413755560050876454),(1105,109412029908202684592807978),(1118,7342856269032351456755143421026400),(1136,70730646877534465519370282),(1137,1117012560395837527),(1153,12215115830),(1159,29319845736439718850330655),(1195,8043618185727237677083),(1196,1504255607157899334),(1197,1035928528602734689),(1198,196819561537571),(1201,113813011112078),(1203,136354877743200),(1210,824246703410585742),(1213,13892706439),(1215,12986944727088460202013),(1217,13873068562593222656096),(1233,3481959),(1236,1445722004530806822),(1240,9150404781668655423511),(1242,100953940049995798590119950),(1246,10551929453568162258958),(1248,10604380193),(1257,7490080713748104462364),(1261,1139513522008596634),(1269,3514721),(1283,80273610948704),(1287,1139531116141191322),(1295,120410617782426),(1296,14765744323),(1297,1630361895557537869),(1299,9298212975317508284491),(1301,3449175),(1307,1116992773749678110),(1309,136351656386614),(1312,136351656443961),(1320,842261101920067731),(1322,986391133402873998),(1325,842260551895662682),(1338,1035930179346415677),(1341,1135035759427665981),(1342,13087408262),(1345,8633787858466026315806),(1346,886440030163260558101455781967),(1348,981870487116439579),(1349,8486322015906839584791),(1354,138553096110173),(1361,1040445877024571527),(1362,1657391190574424144),(1367,1711436585058926652),(1371,13893132447),(1378,704545),(1380,445884951620042758),(1382,1116981228945514616),(1385,9298275992726473170974),(1389,1117021357562339383),(1393,8634062628074900676755),(1394,986391685037965471),(1395,136349642858551),(1398,9334926302439818911901),(1399,1657384043480358991),(1400,114363101986891),(1402,10470228001),(1404,14020088512500852416604),(1405,1630371791766306890),(1408,8634112156672665083962),(1409,16710811702),(1410,86441553801710807428620317),(1415,8634112154473641828406),(1422,1693419987324829721),(1426,986376289995956366),(1434,1612355193965133894),(1436,450391852064268298),(1445,57128644878783260614418486),(1446,1585320401323024416),(1448,109417084888105854285119562),(1452,1711436585058967581),(1455,7505070978810781734718419558088734),(1456,927841585306673206),(1459,136351656902713),(1466,14020088499304430796829),(1469,12322888965331752706122),(1470,13892722831),(1471,5756041752418271371295),(1475,1504255607157899278),(1481,981886983818403975),(1482,1630371791766110250),(1488,1139544860908806301),(1493,4427691511732232421410),(1496,36271648796553706618847303),(1502,87971601784967),(1504,13577366647034503503951),(1516,986403780672577695),(1522,1630361895557636173),(1523,130305953980587),(1525,1441220604195176480),(1526,102816485294234),(1538,1139531114798727325),(1542,119857371365409),(1544,102816753819818),(1547,981870490338205789),(1549,856730678146176996341057290266),(1550,86871888756769),(1553,113811668459574),(1572,986375739837407374),(1573,11437373169657520111647),(1585,128653464518689),(1588,8634058125027579117706),(1596,28723388447),(1598,10604445729),(1601,103366643761299),(1611,873796744135131270),(1622,11437499272096421175334),(1624,13872514559911175979064),(1625,986404327542382734),(1630,1135036313881641130),(1632,85770296361021),(1642,8634062630277010899082),(1643,986391134678106271),(1650,120410617364573),(1657,986399381686542483),(1661,87421443252359),(1664,1139544861848338604),(1665,130307833036971),(1672,716157561896435770),(1683,1053929182612791326),(1693,1139547610761617589),(1694,8634058098081557733406),(1696,990912328639144093),(1703,136355079921832),(1706,136349643120727),(1709,16644243545),(1711,927825092632322126),(1713,128653061865561),(1717,657601420891267097),(1727,13208386729564038815782),(1729,1116992773615460380),(1735,1135043460975263849),(1740,1117021365884239977),(1744,927828391167139870),(1750,138554169466976),(1758,109417084888092659004588074),(1760,981897975645864011),(1761,8043483057952845250653),(1762,98967590600800),(1775,87421711687819),(1777,1950125162796302374),(1790,720663362091032723),(1797,1135026962529263709),(1804,819734302857355287),(1815,12765664863547799822362),(1831,136350046027809),(1834,55011954670742183938793606),(1841,981884780364947479),(1852,842259452384034912),(1853,517946946456313882),(1864,9150404814659709632569),(1865,1842027227001577506),(1867,111829881506892948957519927),(1868,9298212975316300472413),(1875,12986944727088460570656),(1878,1135035762783133774),(1884,114852565094406982996860957),(1890,7158178974346951868550),(1911,1585320401054588960),(1918,12765664862997775466522),(1919,9150638968851158327395),(1925,927825094242844729),(1930,199018785882147)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577759 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab40e18b5f0075 0x1d940288265004e 0x7b2028c00105ba 0x9e0138051005a) (w 0x744116813706ad 0x33435d80f10c42 0xa016c265158a 0xb4407832506b6)) (q (w 0x174c22985cf1d2e 0x99416e87650a8a 0x4ec0bb4003958a 0x3a5c60680030e92) (w 0x126c2a2826502da 0x2b14631829b014a 0x416e8765004e 0x1a14246855c8007))) (q (q (w 0x10a4315842d0bc6 0x15f41c487cd098a 0x154c16982d90182 0x7dc01f81c11afe) (w 0x15d43d0803b08b2 0x22ac16e86b5055a 0x73445d8b011172 0xea013c0030002)) (q (w 0x22ec15688ad00ca 0xefa016c8b30002 0x8743b484fd0712 0xb42ba8027030a) (w 0x2c0445c82dd0d6a 0x9e00080031176 0x87404181f10059 0x9c46082130f4e)))) (q (q (q (w 0xc00088b91176 0x13840bc89d2804f 0x39ec0308a750646 0xae4092814d0066) (w 0xadc06c815b062a 0x132c1f087a103ee 0xb743b280cd0d76 0x15d420782650002)) (q (w 0x83c0fb847e805b 0xc5406c8031056e 0x8743b483ef024a 0xab42ba802d030a) (w 0x99400080cd0d76 0x23dc2058942805b 0x1d6c3948927129a 0x9940bb403f858a))) (q (q (w 0x186401803a80a3 0x14616e876500a1 0x89a032c167128d 0x144277851700c2) (w 0xab401f80650a8a 0x18b416287290d9a 0x40018027005a 0x3bbc10b803a826f)) (q (w 0x1ca449388f71286 0xba437b82c50eb6 0xa4c3a7413b8996 0x1dc401d85fb091e) (w 0xaf451183af0966 0x14423784ef0abe 0x1aec15685d30b9e 0xf4172874d019a))))) (q (q (q (q (w 0x18b416e876504ca 0x72414f415b8c32 0x61c16c87df0f72 0x1c4a0adc15b0a8a) (w 0x14428b865d05aa 0x4ec0ad88510ade 0x1b3415681370c32 0x1d94132803d058a)) (q (w 0xb4316800105ba 0xa5a028c003004e 0x7440fc80ad0642 0x1aec656874f0d7a) (w 0x1d94132803d019a 0xe34024413785ba 0x187416c891d097e 0x3bbc21b87a3026e))) (q (q (w 0xf416287290446 0x1d942e785d308de 0x1d345f2826505ba 0xab4032854505ca) (w 0x4ec08e87f48277 0xab4162872900c2 0x23bc3d181368277 0x15142e9813b1482)) (q (w 0x1d94156803f00ca 0x994172874d05ba 0x2ef46fe87588277 0x1f84403805f038a) (w 0x23dc48c804b0372 0x99401e892710be 0x153a02fc2dd0eca 0x1dc20adc2dd0eca)))) (q (q (q (w 0xec2fd84ab0966 0x1e8c5f2813705aa 0x11bc0ad8eef169a 0xab42a285d30b9e) (w 0xb943a682c50e52 0xb743b28265007a 0x13c402341378c32 0x2d3432f8ea70092)) (q (w 0x23d448b82d5086e 0x4dc42d81870f92 0x99401e82c50e52 0x11e02f82dd0eca) (w 0x249448882fb0075 0x14409d805f008e 0x1d94156862d005a 0x994001800105ba))) (q (q (w 0x5341fb402d804e 0x3641974047824a 0x15d4028c3150f42 0x174c1e2815080bf) (w 0x19404882cc826f 0x1ddc15685cb006a 0x1d9406686bb058a 0x2d3201ac00105ba)) (q (w 0x1114162872919ca 0xb743b285450ba6 0x16940db406584ca 0x15142e7806511fa) (w 0x1d94132803d0eb6 0x2f02032c2c505ba 0x23d44a482d51756 0x46c03281870f92)))))) (q (q (q (q (q (w 0x18640aa82c50eb6 0x33435d805f006a 0xb41328003008e 0x4ba01ac0270002) (w 0x24b42b78b51026e 0x1d9402380351b5a 0x4172874d05ba 0xb401382650006)) (q (w 0xfbc0928050806b 0x1aec2ba8185043a 0x9c1328003019a 0x12c02b87e6808f) (w 0x12e47e891f04aa 0x39ec54a812504f5 0x12c19286d91c16 0xd402380030236))) (q (q (w 0x22f40138001005a 0xb401a804702aa 0x4172874d004e 0x49406c8356804f) (w 0x11ac23d81ad005b 0xd60d8815f15c6 0x6c40d6802d0355 0x20c30189b4805b)) (q (w 0x1bdc2a7802d00da 0x99416e876505d2 0x6c4052805d006a 0xe0008003004e) (w 0x106a013c32d1671 0x11540ff804d0b7e 0x1bdc2e985cf08de 0x228c16e876505d2)))) (q (q (q (w 0x1d341e685910b4e 0x228c422403585ca 0x262023c1d3109a 0x19a416286cd0df2) (w 0x1572025c265019a 0x4cc40b4051851a 0xc156800d073e 0x1164083828480bf)) (q (w 0x17c306800280cb 0xc8c05e880a80bf 0x340258ae7146e 0x15940c382db055a) (w 0x12e001805f0c1a 0x28dc411880f022d 0x1594156800d1c9e 0x99401e8ac50006))) (q (q (w 0xb743b2804b014a 0x1a3a001c0030c1a 0x20c0d8846b00aa 0x294001802d001b) (w 0xb62b880038096 0x12e05282ad033e 0x36402ac6e50f41 0x2462bf82ee80bf)) (q (w 0x20a4417880f104a 0x1ed43cf80908133 0xab401d40918f72 0x2440e38226814b) (w 0xb1436682ad023a 0xc02580210132 0xa740e486e08123 0x24ac566880b0646))))) (q (q (q (q (w 0x1b34156805d0122 0x12c0108099058a 0x47421740918006 0xf1403387088133) (w 0xe445bd84ef0f2e 0x23ec3c98061086e 0x251c433892b0d22 0x29404880991276)) (q (w 0xc316804b055a 0xba437b82c50e52 0x28dc38340618002 0x2b1441188291c9e) (w 0x1aec16d805480cf 0x340d680d9019a 0xab401080670362 0x24ac59287f480ab))) (q (q (w 0x3402e80550136 0x8400082ad00ce 0x16c40308ac50362 0xbba016c02d0006) (w 0xb345f5893f1b1e 0x1b3408d80030b96 0xb40258001058a 0x6b2025c0030b62)) (q (w 0x19c2e5800d00be 0x33435d81b1055a 0x401680210096 0xc2b880030b62) (w 0x1d2402b880c8003 0xb625682188007 0x440a80dd1045 0x1d1415c404b8042)))) (q (q (q (w 0x15618a8575028e 0x15d41ef85d50ca1 0x3bf438282e880af 0x1d43288911078a) (w 0x65402a80571726 0x4942ba8661090a 0x44818233062a 0x13d436c40558096)) (q (w 0x223444c88a7112e 0x68413f40578002 0x15b43d280250712 0x2284587888b0afe) (w 0x226c44c88a5113e 0x1d3416e86b50002 0x1540258ab705ca 0x249c208888a804b))) (q (q (w 0x175403a89251256 0x1ad40258575004a 0x2052012c05505ba 0x9401080010c26) (w 0x154309890280ab 0x240a012c0250002 0x185440a40558002 0x17601280210002)) (q (w 0x1742ba823b00a9 0x4940eb4025804a 0x2df420683d50cca 0xf7c2d0821d0f4a) (w 0xea02ec891012a 0x225c28d81990d3a 0x199c382805d12ae 0x20dc44c881518f2))))))) (q (q (q (q (q (q (w 0x942078001111a 0x94307858d0cc2 0x176012860f00aa 0xf143a985bd0b21) (w 0x1d343d0896303ee 0x7040608c2305ca 0x4450889108b2 0x444f8b0f004a)) (q (w 0xd4c3b9405f80ba 0x3a4278852d0bbe 0xb743b2890f089e 0x225c2e08b0310ee) (w 0x1864316805f069a 0x228444c8837111a 0x227c1748705161e 0x440a805d004a))) (q (q (w 0xc940b8808080bf 0x205402f88a700ae 0x1e0c450889b106e 0x1d94000888d0bd6) (w 0x174172874d05ba 0x9430780011206 0x9430680250ae2 0x15e1c081c0804b)) (q (w 0x1d44118605140d 0xa42ea81b10042 0xd2a02ec0250002 0x6c402e804b0906) (w 0x604634404b804a 0x183c025405d84a6 0x12e00080250052 0x17e000825d0051)))) (q (q (q (w 0x81c02f800d0f41 0x401280290096 0x12e2b88020804b 0x84411807d0329) (w 0x32444c405f804a 0x183c0128001102a 0x12c40a405f80be 0x12e02f86130002)) (q (w 0x17e01280010e75 0x180c2ed8cfb1e15 0x21425688f500ea 0x65401288fb0c2a) (w 0x1efa012c04b00be 0x1bcc6ad80fd041a 0x65401284370116 0x1bba012c04b00be))) (q (q (w 0x154025405f878a 0x154307802480ab 0x15607e820c804b 0x1546aa8b1d0fb1) (w 0x15649589670f66 0x1ddc00088990c2a 0x940258195058a 0x430788988097)) (q (w 0x652012c0250096 0x2264162877700aa 0x8f4126404b8002 0xeac144827101c2) (w 0xe41738007000a 0x6c4000802901fe 0x31f424d89c100ea 0x9400080291046))))) (q (q (q (q (w 0xa2010c021105e 0x18601280010c2a 0x1d402540218042 0x344ba404b8b6a) (w 0x9401481b10d1e 0xa40d8804b0002 0x18401280210002 0x401280290c1e)) (q (w 0x16d46ef8d6a8003 0x860d8868f0a72 0x1f4c3eb85970fbd 0x1fe431788fc804b) (w 0xbfc000404b91de 0x1f6270842080c3 0xeb430f8bb1097d 0x42c11b85050a02))) (q (q (w 0x2bbc4ac808b169a 0x1b1c5b38a411b06 0x1ca43ad86f5037a 0x416282ed0d9a) (w 0x168c2d083c507be 0xecc602849b0706 0x20600087550cc2 0x43aa8111079d)) (q (w 0x102c10b890c810b 0x290404286c70116 0x18b4602849b037a 0x1b343aa858d0996) (w 0x1bd4162875b0e52 0xc72042c00105da 0x1d54048c3170732 0xb6c0de40958002)))) (q (q (q (w 0x21424d889f128e 0xb143668755180a 0x17741d940858002 0x40408095010a) (w 0x1a244bd81de8103 0x9441ef81f10dfa 0x93a042c0010eaa 0x2043aa866106ca)) (q (w 0x20604086130002 0xf7c34486610109 0x1f440440858002 0x18fc359407d8002) (w 0x403e8c83018e 0xe0c1d985a10122 0x1f600087550cc2 0x183c03e85710101))) (q (q (w 0x3542d5407d8102 0x1e02040cb4d082e 0x1f5428b866d17ce 0x40ab833d0976) (w 0x2565be86d08123 0x2664a3821312a9 0x253c6cc8adb1961 0xb143bb88a1129a)) (q (w 0x20c443580808137 0x1a459a8559114e 0x151427e82131b7a 0x33421182c50e52) (w 0x6d4176875f1346 0x252437188f48103 0x36b427e40818102 0x1b41a140a5924a)))))) (q (q (q (q (q (w 0x229c3c389bd024a 0xec2cc8213078a 0x23d43718804817b 0x12543b540c98426) (w 0x494222851b0bbe 0x1a41e284e909ca 0x14c2a284ef08e2 0x23f44a4808b169a)) (q (w 0xb1439488a710d6 0xbb437a80cd0846 0x32406ac2dd0eca 0x162c08a8cd48193) (w 0x3860008bed063a 0xaa418c825907fd 0x8e4021862b09ce 0x4940cd84a51ac6))) (q (q (w 0x2284415878701e2 0x126c01d80cd0846 0x411283870b12 0x2df44de87a48217) (w 0x312a088c96300da 0x49c32f801d05aa 0x1e1c4de819b0616 0x24bc4028a8b0b4e)) (q (w 0x16642ca8f15113e 0x1d7c06686bb0846 0x44200ec03b05da 0x108c00e8117878a) (w 0x46e24d803b019a 0x16641e2824912c5 0xf141a141279052 0x42c08d8126825f)))) (q (q (q (w 0x34ec2028065043a 0x185c03e84590ace 0x45c2cc410b8002 0x42c4118925124e) (w 0xec20280650936 0x185c03e80cd0846 0x3952032c001043a 0x10a409181210742)) (q (w 0xdf41dc80410396 0x350401784c28083 0x72c02082f50182 0x358c1a1823907b6) (w 0x26f40cd806d094a 0x108c0ab803b01e2 0x20ac4508225019a 0x2dd426340418002))) (q (q (w 0x1eec0208a7b100e 0x1061628783129e 0x1694036812f0b29 0x2f444f8949137a) (w 0xbb43af80cd0846 0x84c41840c18076 0x2a2c28d410b9052 0xec06080bd024a)) (q (w 0x42c10e80cd0846 0x87430b807d0082 0x294493404180ca 0xa6c1098748814b) (w 0x19405280410292 0x2020c21d00fa 0xcdc000406584e6 0x30619a8000817b))))) (q (q (q (q (w 0x208bc7550001 0x594000411b8d72 0x48e0b180008243 0x2093c1570001) (w 0x574000412f82c2 0x4de18980008267 0x209dc14b0001 0x53c000414782b2)) (q (w 0x53618b80008297 0x20a7c31b0001 0xcf400041518632 0x55e18e800082ab) (w 0x8820acc06104d5 0x9e4000415b80c2 0x57e112800082bb 0x20b0c7850001))) (q (q (w 0xcec0004163861e 0x59e19c800082cb 0x20b8c3110001 0x296c000417794a2) (w 0x606128800082f3 0x20c2c6a50001 0x1e400041879696 0x656641800080f3)) (q (w 0x14fa0cfc58b0001 0x18468841a180c2 0x6e61678000836f 0x20e0c2f30001) (w 0x350400041c38606 0x72e6028000838f 0x20e6cc110001 0x33cc00041d7860a)))) (q (q (q (w 0x7b63b3800083bf 0x20fcc3470001 0x18419941fb8f8a 0x7fe1a4800083fb) (w 0x2103ce790001 0x210c000420d8662 0x54e0a98000841f 0x210bc6430001)) (q (w 0x21a4000421984ea 0x8861a880008437 0x2094c1290001 0x1a4c00042238f16) (w 0x89e2888000844b 0x2115c3610001 0x78c000422d90a6 0x8ce1b8800083c7))) (q (q (w 0x20a2c0610289 0xe3c000423b8706 0x8fe13e8000847b 0x202dc05b0001) (w 0x6f400042458eba 0x91e5ec8000837b 0x2128c7d50001 0x1843394255872e)) (q (w 0x976404800084b7 0x2131cae50001 0x144c000426587da 0x9ae1ce800084d3) (w 0x2050c0a10001 0x5d40004271874a 0x9ce5d0800082eb 0x1aa213ac3b10001)))))))) (q (q (q (q (q (q (q (w 0xecc000427980c2 0x9f61e3800084f7 0x213fc4b70001 0x344000428585fa) (w 0xa265f6800081a3 0x213bc2770001 0x335c000428f95da 0xa4e36080008523)) (q (w 0x214cc3d10001 0xf94000429d87ae 0x27e04f8000853f 0x2150c3f90001) (w 0xff400040c38186 0xaae76280008553 0x2156ca550001 0x1841b342af8976))) (q (q (w 0x4fe09f80008583 0x2163c0610e95 0x8bc00042cd93b6 0x61088000845f) (w 0x9a057c061015d 0x18401a402780c2 0x250c1ec8908806b 0x249c42f882b11ee)) (q (w 0x1bd416287290996 0x1f4174870d05da 0x145c37640618082 0x157a108c155055e) (w 0xf1437784ef0b7e 0x8742a284fd00d2 0x13bc02f801c859f 0x1ca416788f5169a)))) (q (q (q (w 0x15c030821d058a 0x10430b821100fa 0x191c0b884e8803b 0x13bc03485a3078a) (w 0x20a45a6854509fa 0xb14394801d103a 0x760308041043a 0x494251844519a9)) (q (w 0xec3c380f10722 0x2264411892511de 0x1c340668423003a 0x1040b0807d05d2) (w 0xf142778128803b 0x16944708595169a 0xb1439480c901aa 0x42c02bc2ed0ebe))) (q (q (w 0x1f4030801d014a 0x10410e86170c32 0xf141578748803b 0x126c14d85990426) (w 0x1f410e801d0292 0x26f403681f0803b 0x1e944de879c8083 0xec0f8806d16fa)) (q (w 0x224a02fc0cd0846 0x2a2c25584a70f9e 0xb1439481a30f0e 0x268c37a80cd0846) (w 0x146c174870d05da 0x2b458785d280c3 0x682055c0e70156 0x18401d40ad809a))))) (q (q (q (q (w 0x17c07081250996 0xea030c1cb0936 0x33421188990f0e 0x38409280610193) (w 0x1860e5849b00be 0x61400482e10f39 0x208c3808b4d09de 0x4840918061103a)) (q (w 0x9a424d805f01c2 0x2616287290396 0x5fc1da80df0575 0x71c50f82eb00da) (w 0x2fc05c834503e2 0x55c12e8167022a 0x17e0938289029e 0x229c4508b590fe1))) (q (q (w 0x17c01d80411132 0x33421182c50f06 0x1f430b801d0012 0x17c0c5879c80bf) (w 0x1b8c47b405f803a 0x15a030c94f100e 0x18640648061015a 0x66400d81270012)) (q (w 0x146c05580cd0846 0xb743b280e1024a 0x2e6395882280af 0x17c070812700ae) (w 0x1f430b801d0012 0x49c2a2827e80af 0x52424d829b0e92 0x185c00e800900ae)))) (q (q (q (w 0xb1417687830ebe 0x1764324400980fa 0x145c507866d1a06 0x76093815504a2) (w 0x1eec02bc1f70569 0x25344a18933010e 0x3a4c12d405f8c5a 0x9040cd880b0616)) (q (w 0x169c0c880cd01e2 0x3c5403485950aaa 0xdfc01d8111078a 0x334211862d141e) (w 0x642043c2ed0ebe 0x21c092803b0f0e 0x74316821d00be 0xea02fc0cd0846))) (q (q (w 0x226452087ff04b6 0x33400e805f010f 0xcac2e8817c80bf 0x1de43f481b5096a) (w 0x2094411882f031a 0x2400e805f101e 0x2e544aa405f80fa 0x2e5445040bf929a)) (q (w 0x2fc12080f1114e 0x2ba064c2ed0ebe 0x2144520878701e2 0x108c06488991242) (w 0x1bcc45240af819a 0x49c2168787010e 0xf141a18427024a 0x50c098897b015e)))))) (q (q (q (q (q (w 0x334211803b047e 0x58410e800900fa 0x17e004857100be 0x3c404382411025) (w 0x132c066873b0286 0x17c04880878076 0x74440840918012 0x132c07882c10482)) (q (w 0x97c41540af819a 0x209440e882f1062 0x7ec0988019015e 0x874265880309de) (w 0x1e1a057c2c50e52 0x2144477892d0152 0x2bc41189251242 0xec066873b0846))) (q (q (w 0x2402f809102c2 0x17e004857100fa 0x20e4048c97b03e1 0x1040c640a987c2) (w 0x1bfc27781fb0152 0x208a054c3cf095a 0xec05488990082 0xb1406687290846)) (q (w 0x242b8805f0012 0x242b880868083 0x21e02f81cb0082 0x12a054c06d0da1) (w 0x76c0a7404b8116 0x2be16286cd01a2 0x49409387870171 0x33439d8423015e)))) (q (q (q (w 0x2a415b40af8076 0x1aec21180f1137a 0x20c404e882a8153 0x228205cc80f104a) (w 0x20dc44d88a7013a 0xc7c12c80b90152 0x27630c814f02ae 0x226c45380f50fe1)) (q (w 0x1e1c39540a9906e 0x27409281270152 0x27606684230076 0x249442880b111dd) (w 0x132c04e88991046 0x10404380af0076 0x106004807d00be 0x7624d801d0395))) (q (q (w 0x257402fc8190b1d 0xa6c3a484ad0afe 0x740148ac51c9e 0x268c16287770012) (w 0x21e03e804105da 0x17bc25883f10879 0x260c2ed85430b2a 0x290449689671b5a)) (q (w 0x21c49589251242 0xb1417687770ebe 0x742078149158a 0x87403e80090082) (w 0x270404a8c4a803b 0x1aec04388231482 0x1040148ac5019a 0x3c438e401d803a))))) (q (q (q (q (w 0x49c050839119aa 0x126c4e0829b097a 0x1f40148ac502c2 0xafa00ec01d0082) (w 0x55c078825905b6 0x126c4e081270142 0xa4562801d1c9e 0x2600485710082)) (q (w 0x13b4169802f05a1 0x7dc18f83c50d7a 0x15bc05a815100d2 0xaac091892712ce) (w 0x184c2ea829d00ea 0x11ea00ec161043a 0x10603a800702c2 0xda043c48705a1))) (q (q (w 0x36407f851b1ab6 0x49409b8171010e 0x1d4102815f0082 0x41475c8098806f) (w 0x49c0b5804b00c2 0xb143c180370082 0x240201bc613043a 0x249c49280418812)) (q (w 0x23bc30982ed1346 0x1f400e80371256 0x48c0ab401d8012 0xf3c2ea82ab0282) (w 0x6643ce403787c2 0x334211806d00fe 0x81423d8125049a 0x1e03a8005000e)))) (q (q (q (w 0x24944778041124d 0xbb44d180071256 0x2400e80370c26 0x1e004860f00fa) (w 0x1d2418f85090c25 0x126c093825102a2 0x87401b401d9c9e 0x15142048267097a)) (q (w 0x393c00e825902ba 0x268c24d81270292 0x1c14d8ac505da 0x24307807d0012) (w 0x2652086bc800f 0x1fa200eceff128d 0x203c412883101ea 0x33421180a90f0e))) (q (q (w 0x1060a08736806f 0x31a2025c0650595 0x25ec03d80338066 0x1ee3f58d0080c3) (w 0x16941e188a31291 0x6d42c984b507f6 0xf4114808b169a 0xbb43af82c50e52)) (q (w 0xf604c82dd0eca 0xa2c0ea85a503f9 0x1b540408557007a 0x19dc2ac8099019a) (w 0x4b40b7403d8136 0x225c3f8818700fb 0x1be43bc88371136 0x33436a831f02aa))))))) (q (q (q (q (q (q (w 0x12b43c887e28103 0x31a43ce83890056 0xa7c10c897b06f2 0x45c0c0862d0102) (w 0x202c27b807c810f 0x219c49d831f02aa 0x8641bc87be80fb 0x20bc48e807d053e)) (q (w 0xde410c407d810e 0x126c4e0829902aa 0x51402b87b2810f 0x226449088511482) (w 0x185c043800700fa 0x59410083c080af 0x53c0ab81dd0752 0x60402b80790512))) (q (q (w 0x18d40c140578c2e 0x1e943d887b50f5a 0x3341bc879d0f3e 0x86410082c50e52) (w 0x1c0da8081053e 0x146a03ec0570c2e 0x14c0468b4d107a 0x229434888fb123a)) (q (w 0x1f449d8867105e 0xfc21187290dee 0x1c06682c505d2 0x1f608b80570c5a) (w 0x12f414d87ef1819 0x1c03e8ac50292 0x2b2203ec11700ae 0x7c1b185c9052a)))) (q (q (q (w 0x249449588990012 0x21c04ac0cd0846 0x1a416287771306 0x23bc49389111b82) (w 0x87408b807d1046 0x15e02b8617000e 0x55424d808101a1 0x2402b814f000e)) (q (w 0x53c18f81550936 0x10fc44b405780ae 0x2da03ec4ad023a 0x31a43c380f10712) (w 0x9dc45280bf123a 0x185c015814300fa 0x334211821d0302 0xbb43af82e90e1a))) (q (q (w 0x21e08b800700ae 0x12b42bf844d00bd 0x1d24727829b0b4a 0x21c56280290292) (w 0xb1417687770ebe 0x77202fc057022e 0x21e03c81570122 0x10b402d8b7d084d)) (q (w 0x259c49685430f66 0x21c08b805f124e 0x15c30b80070302 0x17e11b88f080b7) (w 0x2d8444b8077114d 0x23ec125894c810f 0x87c01d4091817e 0x27616287290133))))) (q (q (q (q (w 0x2a602d800700ae 0x1d2414d85f50979 0x2b143fa80af895a 0x15c00381170152) (w 0x2bc56240b180b6 0x15c05880d10152 0x45c43140a980b6 0x1be444c40af843a)) (q (w 0x2c60a7831f1256 0x187425485630c6d 0x3c4397832905ae 0xc7c12c80b1158a) (w 0x1e0c057814f02ae 0xb1436a86bb0eee 0x2144477892d019a 0x2264411892b124a))) (q (q (w 0x1c02b805b0152 0x2cd400d85c280af 0x225c58781990a36 0x108c41b8815113e) (w 0x28c17689a3019a 0x154a02dc117024a 0x146c63480010712 0x9dc4a388a5129a)) (q (w 0x494003805b105e 0x45c02b81370302 0x16e56981f28003 0xec63484ad01f1) (w 0x60402d819900da 0xba438680cd0846 0x12b407887e280b7 0xaa051c51b0056)))) (q (q (q (w 0x69c28d80a31362 0x402b81250c5a 0xac03e89b08147 0x405181a70a36) (w 0x602b8125000e 0x6741c4806d0ed1 0x12b408b80f10f22 0x2b140148e4f00ce)) (q (w 0x1c06684230002 0x8f2000c057024a 0x9ec015c3cf0102 0x1b412240678cc2) (w 0x6e2054c1990147 0x26a057c3cf0102 0x1c03380af00b6 0x41e78057024a))) (q (q (w 0x4003802a80b7 0x382c1bc8e908057 0x1af40a981670182 0x12b40928037057a) (w 0x177401d814d063e 0x15c003802b04f6 0xae02d8001079e 0x46c1d4897b0065)) (q (w 0xea019c14d032a 0xac019808100fa 0xf3c0c0800700b6 0x600081930002) (w 0x227c44b88a31125 0x178c27786488057 0x16f42df86230abe 0xb6c2d182c50eee)))))) (q (q (q (q (q (w 0x23ec451891c8067 0x19dc0158033128e 0x5c401e862d007e 0x1d7c02b821d022e) (w 0xae000800705da 0x53201bc7610381 0x9a4040819500f6 0x14c05582c680b7)) (q (w 0x7448e851b01da 0x16c41788a511f6 0x108c092862d007e 0x1d7c17486f7019a) (w 0xac16e876505da 0x15c0008661006e 0x2ac0d0402b800e 0x146c0cc80ed009a))) (q (q (w 0xac2eb8087007a 0xb742118765006e 0x4940038661019a 0x227a015c00100ae) (w 0x6f436382db0816 0x1ca406686d50b1a 0x91201ec2c50eb6 0x18b401e405b84ee)) (q (w 0xb14394805b0132 0x130201ec001000e 0x12d424a866f0792 0x11342ca84e3009e) (w 0x1d7c01982db01ce 0x2b400d81b505da 0xa1a00dc01b01ce 0x4f43ee84b50b66)))) (q (q (q (w 0x6c44f870f112e 0x108c316851b0332 0x17c1748705019a 0x6e0da82c50eb6) (w 0x20a46d080331549 0xfc040801b102a 0x6e162875b0c5a 0x146c5a680531079)) (q (w 0x229434888fb123a 0x17c00d8867105e 0x108c394875b0dee 0x33416282e9007e) (w 0xf401580010c5a 0x2640038057024a 0x400382c50e52 0xe443c880a08037))) (q (q (w 0xa6c25e89c1095a 0x6c0148ac51c9e 0x14dc63440018002 0x268c0cc806d048a) (w 0x1c06682ed0846 0x24944958823024a 0x6e00080570302 0x45c13e81cd0231)) (q (w 0xc425282a28057 0x34c0158c690bb6 0x7fc01c83791b8a 0x2704520820716fa) (w 0x6c44958c7d0936 0xce030805c8057 0x15c0c0802b0035 0x6e0038001124a))))) (q (q (q (q (w 0x290434186cd02e9 0xb1a015c1250152 0x1d7c1b18983012a 0x7c2e484230eee) (w 0x370406682c505da 0x24944958899124e 0x7e01588ef1222 0x249c6e0805904c1)) (q (w 0x6cc103807f048a 0x494316849b1382 0x214449089251046 0xae56288ef1222) (w 0x24b40d280590255 0x23bc00f8ac50056 0x21444b389110036 0x208c49589251242))) (q (q (w 0x1c02b81250002 0x1e7470c82ba8003 0x91400dc06d16fa 0x1c1477e8e62803f) (w 0xae01d82e90a36 0xca00fc01f0075 0x33421189bd00da 0x96416687f08073)) (q (w 0x228444b82fb025a 0x1d9401d81810072 0x14413c403d85ba 0x2284587844f05f6) (w 0x398c07480ef106e 0x65c3c38199009e 0x108c01d803d0056 0xf616e8765019a)))) (q (q (q (w 0x55c1c482490ed1 0x2d7c2278259046a 0xf440a882b1042 0x1c3401d840f0f7a) (w 0x7c16e876505d2 0x3bc41b866e807b 0x1e1c0cc804f01d2 0x108c01d802b032e)) (q (w 0x9cc3f4402b819a 0x157427784f70bc6 0x2084541844f0c9e 0x1ef401e81250056) (w 0x103c2b8803b003e 0xdc0cf81c0803f 0xf62b8877f006f 0x151416681f500d1))) (q (q (w 0xb743b288f70ff2 0x2d340718282809f 0x33421184370116 0xba437b82c50e52) (w 0x13a028c2ed0ebe 0x5540a788f5043a 0x17c028404f8ff2 0x245a028c2c50eb6)) (q (w 0x13a02bc8ed0f9e 0x113c096826d011a 0xac425584a700ae 0x1d9401d882d0346) (w 0x1bdc38687051346 0xbb416e84230e52 0xf406682c505d2 0x56a027c571003e))))))))) (q (q (q (q (q (q (q (w 0x228c34f8403009a 0x15c408686f70ebe 0x14cc2af82e905da 0x20a46d0882b1042) (w 0xf40278825103a 0x1360038001003e 0x108c09282b10075 0x13e1748705019a)) (q (w 0xd42e080b30159 0x2a0c5c384db00d2 0x34f4414882b1042 0x1c140278825103a) (w 0x7c01e82e90dee 0x1c0268571024a 0x2df43d8401f8002 0x247c109821d03e2))) (q (q (w 0x198413d89171232 0xf2c35384c0806b 0x12ac253828d02b2 0x10fc17d8afb0b9a) (w 0x4d44508b0f114e 0xac3de844f0072 0x103c01a803b105a 0x1d94176875f0302)) (q (w 0xae330827b05ba 0x10b42c88b7d15e1 0x20ac693879d1506 0x1d7c41488310d2e) (w 0xac330827b05da 0x42b8801f000e 0xd62e482c68057 0x289c2a2805301ae)))) (q (q (q (w 0x247c4a4894f11fa 0x334211866104f6 0xbb43af82e90dee 0x130434f815a8073) (w 0x84c2d284ff0b02 0x24642818b4d00a6 0x108c4768913122e 0xb143ad8729019a)) (q (w 0x2382026c2e90dee 0x1baa027c4371d5a 0x4e426a84a30826 0x113c07889bd026a) (w 0x13c0e9803b0562 0xe4026807709ea 0x21c211870d0e0a 0x175c13d80cd05d2))) (q (q (w 0x7c01585710cc2 0x4fa00fc001000e 0x912015c03b0e36 0x6ec154403996fa) (w 0xac44c401f803e 0xb32015c01f1046 0xbec0928a8904b2 0x22642b8803b0f0e)) (q (w 0x13440cc404d9222 0x7c4013806d155e 0x2945a8821d07a6 0x15c449689271242) (w 0x24944118001009a 0x1e0c21189271222 0x1d94176875f058a 0x1c01580cd05ba))))) (q (q (q (q (w 0x15bc2b84027803e 0xd8c06b85c9058e 0x1d7c01388ef1b82 0x249c06682ed0846) (w 0x208c44c80010056 0x9e003801f1222 0xf401380391381 0x15c2015c0070002)) (q (w 0x31a41c48709089e 0xe6562818116fa 0xb0c1d784310fed 0xe441de8329039e) (w 0x270401c88ef1b82 0x2b14078802b124e 0x24844288911004e 0x7c44c8823124a))) (q (q (w 0xda000c0070002 0x256c1e7401f8cc2 0x1403a40278baa 0x9e08b80270382) (w 0x126c3ff80a30cd5 0x1754242820d040e 0x244441186610002 0x19840138271000e)) (q (w 0x43098001000e 0x90c5be87b2804f 0x2cd4445838903ee 0x15bc49382ed1346) (w 0x9c06e89251256 0x23b2015c001000e 0xde17689a3150a 0xe647584930d6d)))) (q (q (q (w 0x228c02985c90341 0x108c0238039079a 0x1d7c17486f7019a 0xb143ad805f05da) (w 0x8c201cc0750032 0xf345a68437095a 0x6d401c88f50f92 0x17c17486f70e52)) (q (w 0xd201cc2c50eb6 0x23ec00e83cd00a6 0x1bdc06684230072 0x64176875f05d2) (w 0x207a00cc03700ea 0x20a4417881d0812 0x268c316803f0032 0x3a645a6401d85da))) (q (q (w 0x742eb801911ee 0x393a00cc2c50e52 0x52414d84bd0812 0xbb44d18019158a) (w 0xac0138001000e 0x1c41ca85828033 0x2b142e48363058e 0x15bc6e088ef00b2)) (q (w 0x214448889271256 0x6441189251242 0x33417684230ebe 0x184c00380270056) (w 0x5940fc40078002 0x183c00340198026 0x13dc32740018002 0x15d40c08032800f)))))) (q (q (q (q (q (w 0xacc153805c803b 0x912013c5750302 0xae1f98275011e 0xbc132833f0235) (w 0xac3ba83e1062a 0xd60008617025e 0xb647d86c70059 0x12b46ad839b045d)) (q (w 0x13bc0fd87ed025e 0x1ca401d873b1006 0x185c0008035058a 0xa7c1cd87d8806f) (w 0x24515831f0d56 0x430b803b05ba 0x78201cc92b1132 0xe444b387b30466))) (q (q (w 0x24944958a4111de 0xec01a80371132 0x11aa01ac0010996 0xdcc0d5803795c6) (w 0x4bc01580350362 0xb8a01ac6170002 0x408b802b028e 0x15d4019403d8c2e)) (q (w 0xd400e80008067 0x1db40a8401d807a 0x6bc5b386ad04b2 0xb201fc08f0736) (w 0xfc14c8173086e 0x7401a86170076 0xb600e873b0002 0x202c01fc4f70a55)))) (q (q (q (w 0x47448e894d11f6 0x1cec01681250276 0xd401d82e90e0a 0xb6000803d003a) (w 0x1ecc3558cfb0fb1 0xba401c870d036e 0x249449588ef0722 0x401d802d1132)) (q (w 0x3dc14e402d803a 0xd4016809c807b 0x4ec01c4047803a 0x2449683911982) (w 0xb4023892511de 0x26000803b003a 0x6ac5de8293036d 0x6c4147800d15ea))) (q (q (w 0xb60d8818e803b 0x9a01cc0010012 0xa94423402780d6 0x4cc092820f02f2) (w 0x2ef40df4047828e 0xba43828c1b008e 0x52409d8a95024a 0x20c0d68027048a)) (q (w 0x4ec0998147002e 0x740d880350072 0x6b200bc0010012 0x281a00ec575004e) (w 0x5dc5de81b70696 0xe4438686ab0fb2 0x24ac00e88ef05d2 0x6c40148017124a))))) (q (q (q (q (w 0x401d80350012 0x24043bb80548013 0x412a8075058a 0x356c30440178012) (w 0x6dc18a80d901fa 0x184c06e89111202 0x23c0d740278baa 0x1fea01ac0750206)) (q (w 0x242447f88eb007e 0x23b400387f88073 0xe40b98437000f 0x184c0e182e90e0a) (w 0x51c020808f040a 0xd4092813b0266 0x186c2ae4035804e 0x268c22785270ada))) (q (q (w 0x249c17686130a8a 0x240449283911222 0xd449588ef0442 0x240008017004e) (w 0x4040108af4802f 0x6c400681ad12ea 0x260008009002e 0x1d7c6b1848b00e5)) (q (w 0x99401d82ed021e 0xae464b821d1892 0x2143ba83e103e2 0x15d41a183c501b2) (w 0x40978315005e 0x40978315067e 0x139c31f8cbc801b 0x198408a822b0476)))) (q (q (q (w 0xac11382250512 0x5e000812f022e 0xf1420d859911e9 0x10c3dd8107018a) (w 0x2405e80190c06 0x98c097822d064e 0x4659806d018e 0xdec1f4854c8043)) (q (w 0x7ac252811f008a 0x8e4010821b0cf6 0x240c42c87990f2a 0x111406380bb064e) (w 0x57c14e8cd5045a 0x2407082a1043a 0x1c3437b812f0076 0x3400b800105d2))) (q (q (w 0x8b414e82528043 0xa741484027855a 0x22466a811b08c2 0x40978021004e) (w 0x357a010c00d002e 0xec384810f0d02 0x3354156844501b2 0x84002808f0736)) (q (w 0x4097800d002e 0xc7c12b87d8800b 0xcfc50381d701ee 0x409783e1062a) (w 0x33542228234801b 0x15bc150821d04ce 0x249c44c812f01c2 0x249401d88ef0722))))))) (q (q (q (q (q (q (w 0x242b882e90e1a 0x444c800d002e 0xc402e4005800a 0x60418a82450566) (w 0x305c29e400d8aea 0x20c0d481c50c06 0xb143948001035e 0x860008005001a)) (q (w 0x1e62013c4af0bfd 0x9c0d780210106 0x401d8005001a 0x9401e81568043) (w 0xa8401080d9192e 0x3401382e90e1a 0x15c4000803b000a 0x9c01240218012))) (q (q (w 0x6bc06c8571004b 0x84386808f0736 0xec004800d05d2 0x912010c0050002) (w 0x4cc019402b8aea 0xac030402f8002 0x4cc0a382b9000a 0x38ba018c0010042)) (q (w 0x4ec09281791b86 0x1f5a019c1470266 0x9201ac7c312fe 0xd2012c0d901f6) (w 0xb1439481890392 0x9c09d8125000e 0xcc38680250802 0x8401882e90e0a)))) (q (q (q (w 0x15c4000803b000a 0xac01740078012 0x360028001001a 0x3ac1d7844900c5) (w 0x1bdc38280f301ca 0x15bc384804905f2 0x113c293892705d2 0x21444908899003e)) (q (w 0x249447783911222 0x1c0068571003f 0x2430c803b000a 0x6ac00b8036800b) (w 0x6c4000812f06e6 0x942004007800a 0x1c34382802d0066 0xec30c801f05d2))) (q (q (w 0x1c2b881b1003a 0x183c0008009000a 0x58c16540018012 0x20846938092800b) (w 0x1e4158831103a 0x2645283a71141 0x3624d814b05c5 0x57c14e8379070d)) (q (w 0x7635f8198802f 0x2fa00fc2030f41 0xe1c0f680090df2 0x6c1a183c5003e) (w 0x33417686d50ebe 0x401d815f043a 0x860a8831f044e 0x393c12885090e91))))) (q (q (q (q (w 0xc7c01081490936 0x28ea010c22702a2 0xe2c6c188e3160a 0x1da41c4801f03c6) (w 0x50c18f801b0d7a 0xec174870d0cce 0x113c07887088037 0xec1c588e31476)) (q (w 0x54200fc2e90e1a 0x1da200dc2270036 0x2845be801f0712 0x4010801b1382) (w 0x8542bd401b844e 0x8241d1897b0852 0x400d85b08043 0x50c06589bc8037))) (q (q (w 0x5a012c2e90cce 0x9424d89c10182 0xec104801b0e76 0x5e000829d02a2) (w 0x80c01d80250e75 0x57c00081ed070e 0x35c14b40258036 0xb5449d886700a6)) (q (w 0x1af437c8a410d8e 0xc7c3bc80250012 0x1b5417486f70cce 0x29c113801b019a) (w 0x2be200dc151002e 0xb34001850902f6 0x126c72780cf02da 0x6c4113814918fa)))) (q (q (q (w 0xb143c180170036 0xe0ab80010b62 0x2a8c0f58d4f0775 0xa0410483a312f6) (w 0x5e08b8001053a 0x5c03281170009 0x2262002c15f0006 0xf14064401b87c6)) (q (w 0x1f413b402583be 0x9400f83890ed2 0x87406686bb0036 0x1408b803b0286) (w 0xc12c8163002e 0x58c0af807a800b 0x58c0af804b022e 0x9423d401f822e))) (q (q (w 0xec0a1801b043e 0x33435d82e913d6 0x87412c8005003e 0x45c001816302c2) (w 0x6e00f8002800b 0xe1c10182b51381 0x57c000801700ca 0x1cbc16d8090802f)) (q (w 0x87423d8007800e 0x33435d8ac502c2 0x7e08b82ed0ebe 0x7c0638cd5000d) (w 0x33417686bb0ebe 0x2b14014801b002e 0x45c10e8259000a 0x42d8800302c2)))))) (q (q (q (q (q (w 0x41648018800b 0x1e002825d0512 0x1c13d8577049d 0xd12003c001000a) (w 0x2200bc2690512 0x94c18f82770df2 0xc00b8009829e 0x1c06686d5000a)) (q (w 0x1e00280010592 0x4c5be81671839 0x53c144825304ba 0x28200cc005000e) (w 0x4c04b81670a0e 0x53c144825304ba 0x1400180170032 0x1400082c9000e))) (q (q (w 0x3346f187a4800f 0x7dc13b800304b2 0x8240ec825304d6 0x1403c8001049e) (w 0x26a437c4003800e 0x226451d8022800b 0xec0b4889b112e 0x4940a1840f0aca)) (q (w 0x8414e81230076 0x400181170aa2 0xba4333820a800f 0xd3c3ce40138076) (w 0x4091829d0026 0x4e0018007024a 0x4c01d82b104dd 0x1c17486670e0a)))) (q (q (q (w 0x1e08b8003024a 0x8414e814b0935 0x4e08b85510002 0x194a00bc1270935) (w 0x49400b826f0376 0x4c1748705158a 0x16c408b8003000e 0x49400e40078002)) (q (w 0x85a009c2e90cce 0x1c0018013146e 0xa009c0cd0daa 0x18540098007001a) (w 0xe000860d0002 0x57c003c09f0b61 0x53a006c0030002 0x12009c1e903c6))) (q (q (w 0xc7c12c824f03ee 0xa1411182271206 0x22002c003001a 0x9a400282c50d9a) (w 0x4001800d0186 0x6c41a08654800b 0x340618013000a 0x42d880030002)) (q (w 0x140f78006800b 0x792002c0030002 0x4cc000815f07ea 0x140038003028e) (w 0x7fa001c0030002 0x183400140058106 0x600086150002 0xdb400040038016))))) (q (q (q (q (w 0x261b48000800f 0x2005c0110001 0xdac000400d802a 0x4e41f80008023) (w 0x3a00ac8d50001 0x3e0058003001a 0x49c4688b7f0211 0x34001800709da)) (q (w 0x5e00880010016 0x2324078867d0a35 0x49409386151122 0x44000881b09da) (w 0x11c43124019800e 0xe4c089882705f2 0x107c09c84350862 0x3c41e686870806))) (q (q (w 0x1c3433386330dee 0x5400982e90e0a 0x237c44888c90d7e 0x6446681e70c2a) (w 0x3c00088c51036 0x1406185b0801f 0xc000800f14fa 0x5c20188cc800b)) (q (w 0x3e00088d1086e 0x49c2778b7f0abd 0xc46884ed1442 0x44000800b001a) (w 0x125406d4003800e 0x1440cb85c9021a 0x2b14045855f1d4e 0xc46683cd077a)))) (q (q (w 0x27ac007806f00e2 0x10dc17486670dee 0x1446d88c511a2 0x4c0f388df1036) (w 0x2342001c001002a 0xba41e686f716f6 0x23340f388df1192 0x1446d8003048e)) (q (w 0x1c0088001118a 0x44004842b0007 0x145be8002800b 0xc3d580008007) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h95 h107 h112 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3953,(R u1 Z8 1),(R u1 Z8 1)⟩,Z949,(R u98 Z1937 98),Z3004⟩,⟨⟨Z333,(R Z4027 u23 23),Z333,Z333⟩,Z1285,(R u98 Z2154 98),Z3456⟩,⟨⟨Z550,(R (R Z4115 u107 107) u112 112),Z550,Z550⟩,Z1453,Z2342,Z3704⟩,⟨Z716,(R u98 Z1739 98),(R u56 Z2653 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3971,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1044 u22 22) u23 23),Z1985,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z403 u88 88),Z4045,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u82 Z1325 82),(R Z2195 u59 59),Z3521⟩,⟨⟨Z616,(R Z4133 u112 112),Z616,Z616⟩,(R u32 Z1501 32),(R u63 Z2385 63),Z3745⟩,⟨Z752,Z1779,(R (R Z2752 u119 119) u125 125),(R Z3899 u8 8)⟩⟩,⟨⟨⟨Z185,Z3991,Z185,Z185⟩,(R u82 Z1107 82),Z2044,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4064,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1369,Z2249,Z3591⟩,⟨⟨Z639,Z4152,Z639,Z639⟩,Z1546,(R Z2461 u64 64),Z3787⟩,⟨(R u32 Z793 32),(R u98 Z1840 98),(R u56 (R u24 Z2878 24) 56),(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2109,Z3331⟩,⟨⟨Z519,Z4097,Z519,Z519⟩,(R u32 Z1407 32),Z2311,Z3639⟩,⟨Z660,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3833⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z1893,(R Z2963 u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u98 Z1944 98),Z3017⟩,⟨⟨Z340,(R Z4032 u23 23),Z340,Z340⟩,(R u18 Z1290 18),Z2166,Z3465⟩,⟨⟨(R Z564 u107 107),(R Z4119 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,(R Z1470 u61 61),Z2351,Z3719⟩,⟨Z721,Z1746,Z2693,Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1053,(R (R Z2009 u111 111) u119 119),Z3113⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2226,Z3559⟩,⟨⟨Z620,(R Z4138 u112 112),Z620,Z620⟩,Z1510,(R u63 Z2394 63),Z3758⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1800 34),(R u56 Z2767 56),(R Z3904 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3995 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1126 u88 88),Z2067,(R Z3228 u125 125)⟩,⟨⟨Z455,(R Z4082 u107 107),Z455,Z455⟩,(R u123 Z1376 123),(R (R Z2271 u107 107) u112 112),Z3602⟩,⟨⟨Z646,Z4157,Z646,Z646⟩,(R u63 (R u32 Z1560 32) 63),Z2512,Z3800⟩,⟨Z808,Z1855,Z2921,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z288,Z4014,Z288,Z288⟩,Z1254,Z2117,Z3339⟩,⟨⟨Z525,Z4102,Z525,Z525⟩,Z1424,(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨Z666,(R u98 (R u65 Z1689 65) 98),Z2598,Z3840⟩,⟨(R u82 Z906 82),Z1901,Z2969,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3962,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z998 82),Z1959,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z344,Z4037,Z344,Z344⟩,(R u18 Z1302 18),Z2177,Z3491⟩,⟨⟨Z594,(R Z4124 u112 112),Z594,Z594⟩,Z1481,Z2362,Z3725⟩,⟨Z729,Z1763,(R (R Z2721 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1064,(R u56 Z2014 56),Z3196⟩,⟨⟨(R u1 Z424 1),Z4055,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1343,Z2231,Z3572⟩,⟨⟨Z628,Z4142,Z628,Z628⟩,Z1519,(R u63 Z2401 63),Z3763⟩,⟨Z777,(R u34 Z1811 34),Z2799,(R Z3908 u8 8)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3999 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1178 u88 88) u119 119),Z2077,Z3318⟩,⟨⟨Z488,(R Z4086 u112 112),Z488,Z488⟩,(R Z1388 u95 95),Z2285,Z3616⟩,⟨⟨Z651,Z4165,Z651,Z651⟩,(R u63 Z1572 63),Z2539,Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R (R Z2935 u59 59) u61 61),Z3927⟩⟩,⟨⟨⟨Z318,(R Z4018 u23 23),Z318,Z318⟩,Z1262,(R u34 Z2128 34),Z3385⟩,⟨⟨Z531,Z4106,Z531,Z531⟩,Z1436,Z2330,Z3682⟩,⟨Z695,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z2978,Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u82 Z1012 82),(R Z1979 u55 55),Z3071⟩,⟨⟨Z383,(R Z4041 u112 112),Z383,Z383⟩,(R u82 Z1316 82),Z2185,Z3498⟩,⟨⟨Z612,Z4128,Z612,Z612⟩,(R (R Z1496 u95 95) u125 125),Z2374,Z3737⟩,⟨Z748,Z1768,Z2736,(R Z3895 u8 8)⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,Z1071,(R u56 Z2025 56),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1363 u59 59),Z2240,Z3578⟩,⟨⟨Z633,Z4148,Z633,Z633⟩,Z1534,(R Z2456 u64 64),Z3773⟩,⟨Z784,(R u98 Z1829 98),(R Z2805 u120 120),(R Z3912 u8 8)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2088,Z3324⟩,⟨⟨Z512,Z4091,Z512,Z512⟩,(R u32 Z1400 32),(R Z2300 u61 61),Z3632⟩,⟨Z656,(R u32 (R u24 Z1620 24) 32),(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2948,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z329,(R (R Z4023 u23 23) u107 107),Z329,Z329⟩,Z1274,(R u98 Z2145 98),Z3432⟩,⟨⟨Z541,Z4111,Z541,Z541⟩,(R Z1443 u96 96),Z2335,Z3688⟩,⟨Z705,(R u98 Z1732 98),(R u123 Z2640 123),Z3860⟩,⟨Z937,(R u34 Z1918 34),Z2991,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3954,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u98 Z1938 98),Z3010⟩,⟨⟨Z334,(R Z4028 u23 23),Z334,Z334⟩,Z1286,(R u98 Z2157 98),Z3460⟩,⟨⟨Z555,(R Z4116 u107 107),Z555,Z555⟩,Z1455,Z2343,Z3706⟩,⟨Z718,(R u98 Z1740 98),Z2655,Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3972 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1046 u22 22) u23 23),Z1988,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R Z404 u88 88),Z4047,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u82 Z1328 82),(R Z2196 u59 59),Z3524⟩,⟨⟨Z617,(R Z4134 u112 112),Z617,Z617⟩,(R u32 Z1503 32),(R u63 Z2388 63),Z3746⟩,⟨Z761,Z1791,Z2753,(R (R Z3900 u8 8) u23 23)⟩⟩,⟨⟨⟨Z187,Z3992,Z187,Z187⟩,(R u82 Z1109 82),(R (R Z2063 u112 112) u120 120),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1370,Z2265,Z3594⟩,⟨⟨Z640,Z4153,Z640,Z640⟩,(R Z1547 u96 96),Z2488,Z3789⟩,⟨(R u32 Z796 32),Z1850,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3918⟩⟩,⟨⟨⟨Z244,Z4011,Z244,Z244⟩,Z1247,(R Z2112 u107 107),Z3333⟩,⟨⟨Z521,Z4098,Z521,Z521⟩,(R u32 Z1413 32),Z2320,Z3641⟩,⟨Z663,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨(R u82 Z901 82),Z1894,Z2965,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,Z964,(R u98 Z1948 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z341,(R Z4033 u23 23),Z341,Z341⟩,(R u18 Z1293 18),Z2171,Z3467⟩,⟨⟨Z565,(R Z4121 u107 107),Z565,Z565⟩,(R Z1471 u61 61),Z2354,Z3721⟩,⟨Z723,Z1751,(R Z2699 u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1057,(R (R Z2010 u111 111) u119 119),(R Z3123 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4052,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2228,Z3560⟩,⟨⟨Z621,(R Z4139 u112 112),Z621,Z621⟩,(R u32 Z1512 32),(R u63 Z2396 63),Z3759⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1801 34),(R Z2778 u22 22),(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3996 u107 107),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,Z2070,(R u63 Z3246 63)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R u123 Z1377 123),Z2276,Z3613⟩,⟨⟨Z647,Z4159,Z647,Z647⟩,(R u63 (R u32 Z1563 32) 63),Z2513,Z3801⟩,⟨Z814,Z1860,Z2922,Z3923⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4015,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1256,(R u34 Z2119 34),Z3341⟩,⟨⟨Z528,(R Z4103 u107 107),Z528,Z528⟩,Z1428,(R Z2327 u125 125),Z3661⟩,⟨Z669,(R u98 (R u65 Z1692 65) 98),Z2604,Z3842⟩,⟨(R u82 Z907 82),Z1903,Z2971,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3963 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z1962,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z345,Z4038,Z345,Z345⟩,(R u18 Z1303 18),Z2179,Z3493⟩,⟨⟨Z597,Z4125,Z597,Z597⟩,Z1490,Z2363,Z3726⟩,⟨Z735,Z1764,(R (R Z2722 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3981 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1065,Z2016,Z3197⟩,⟨⟨(R u1 Z426 1),(R Z4056 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1344,Z2233,Z3574⟩,⟨⟨Z630,Z4143,Z630,Z630⟩,(R Z1525 u22 22),(R u63 Z2402 63),Z3764⟩,⟨(R u32 Z780 32),(R u34 Z1813 34),(R Z2800 u120 120),(R (R Z3909 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4000 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2080,Z3319⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,Z1394,Z2294,Z3618⟩,⟨⟨Z652,Z4166,Z652,Z652⟩,(R u32 Z1607 32),Z2541,Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,(R (R Z2938 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u23 23),(R Z4020 u23 23),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,Z1267,(R u34 Z2131 34),Z3390⟩,⟨⟨Z532,Z4107,Z532,Z532⟩,Z1440,Z2331,Z3683⟩,⟨Z702,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3849⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z2981,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3968,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1021 u88 88),(R Z1982 u55 55),Z3085⟩,⟨⟨(R Z400 u88 88),Z4042,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u82 Z1319 82),Z2188,Z3500⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3738⟩,⟨Z749,Z1769,(R (R Z2747 u119 119) u125 125),(R Z3896 u8 8)⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,Z1072,(R u56 Z2028 56),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4060,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1364 u59 59),Z2241,Z3579⟩,⟨⟨Z634,Z4149,Z634,Z634⟩,Z1535,(R Z2458 u64 64),Z3774⟩,⟨(R u32 Z787 32),(R u98 Z1836 98),(R u56 Z2871 56),(R Z3913 u8 8)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4005,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,Z2089,Z3325⟩,⟨⟨Z513,Z4092,Z513,Z513⟩,(R u32 Z1401 32),(R Z2302 u61 61),Z3633⟩,⟨Z657,(R u32 (R u24 Z1623 24) 32),(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R u123 Z2952 123),Z3932⟩⟩,⟨⟨⟨Z330,(R Z4024 u23 23),Z330,Z330⟩,Z1277,(R u98 Z2148 98),Z3439⟩,⟨⟨Z543,Z4112,Z543,Z543⟩,(R Z1445 u96 96),Z2337,Z3691⟩,⟨Z706,(R u98 Z1735 98),(R Z2643 u119 119),Z3861⟩,⟨(R (R Z938 u20 20) u23 23),(R u34 Z1922 34),Z2992,(R Z3950 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3955,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1942 98),Z3013⟩,⟨⟨Z335,(R Z4029 u23 23),Z335,Z335⟩,Z1287,(R u98 Z2160 98),Z3462⟩,⟨⟨(R Z560 u107 107),(R Z4117 u107 107),(R Z560 u107 107),(R Z560 u107 107)⟩,Z1464,Z2344,Z3716⟩,⟨Z719,(R u98 Z1742 98),(R u56 Z2664 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3973,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1051,(R (R Z2005 u111 111) u119 119),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R Z405 u88 88),Z4048,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u82 Z1329 82),Z2223,Z3525⟩,⟨⟨Z618,(R Z4135 u112 112),Z618,Z618⟩,(R u32 Z1504 32),(R u63 Z2390 63),Z3749⟩,⟨(R Z771 u95 95),(R Z1796 u107 107),(R u56 Z2755 56),(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3993,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1120 82),Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u123 Z1371 123),Z2269,Z3595⟩,⟨⟨Z643,Z4155,Z643,Z643⟩,(R Z1552 u96 96),Z2499,Z3791⟩,⟨Z804,Z1852,Z2912,Z3919⟩⟩,⟨⟨⟨Z275,Z4012,Z275,Z275⟩,Z1248,(R Z2114 u107 107),Z3335⟩,⟨⟨Z522,Z4099,Z522,Z522⟩,(R Z1418 u20 20),(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z664,(R u34 (R u1 Z1668 1) 34),Z2594,Z3837⟩,⟨(R u82 Z902 82),Z1898,Z2966,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R u98 Z1950 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z342,Z4034,Z342,Z342⟩,(R u18 Z1297 18),Z2172,Z3488⟩,⟨⟨Z588,(R Z4122 u107 107),Z588,Z588⟩,(R Z1473 u61 61),Z2355,Z3722⟩,⟨Z724,Z1752,Z2700,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1058,Z2011,Z3177⟩,⟨⟨(R u1 Z421 1),Z4053,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,Z2229,Z3561⟩,⟨⟨Z622,(R Z4140 u112 112),Z622,Z622⟩,(R u32 Z1513 32),(R u63 Z2398 63),Z3760⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1802 34),Z2787,(R Z3906 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3997,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1176 u88 88) u95 95),Z2074,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z471,Z4084,Z471,Z471⟩,Z1381,Z2281,Z3614⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,(R u63 Z1566 63),Z2537,Z3803⟩,⟨(R (R Z829 u96 96) u112 112),Z1866,(R (R Z2933 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨Z300,Z4016,Z300,Z300⟩,Z1259,(R u34 Z2122 34),Z3382⟩,⟨⟨Z529,Z4104,Z529,Z529⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨Z671,(R u98 (R u65 Z1694 65) 98),(R (R Z2615 u55 55) u59 59),Z3845⟩,⟨(R u82 Z909 82),Z1904,Z2972,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),Z1965,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z346,(R Z4039 u107 107),Z346,Z346⟩,(R u18 Z1306 18),Z2181,Z3495⟩,⟨⟨Z598,Z4126,Z598,Z598⟩,(R Z1494 u95 95),Z2364,Z3733⟩,⟨Z737,Z1765,(R (R Z2724 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z139,(R Z3982 u23 23),Z139,Z139⟩,Z1069,(R u56 Z2017 56),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1349,Z2235,Z3575⟩,⟨⟨Z631,Z4144,Z631,Z631⟩,Z1532,Z2446,Z3765⟩,⟨Z781,(R u98 Z1826 98),(R Z2801 u120 120),(R Z3910 u8 8)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4002,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2083,Z3321⟩,⟨⟨Z498,Z4089,Z498,Z498⟩,(R u32 Z1395 32),(R Z2297 u61 61),Z3619⟩,⟨⟨Z653,Z4167,Z653,Z653⟩,(R u32 (R u24 Z1617 24) 32),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,(R u123 Z2941 123),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),(R Z4021 u23 23),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1268,(R u34 Z2132 34),Z3422⟩,⟨⟨Z536,Z4108,Z536,Z536⟩,(R Z1441 u96 96),Z2332,Z3684⟩,⟨Z703,(R u98 Z1730 98),(R u123 Z2634 123),Z3854⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),Z2989,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3969,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R Z1983 u55 55),Z3087⟩,⟨⟨Z401,Z4043,Z401,Z401⟩,(R u82 Z1322 82),(R Z2191 u59 59),Z3505⟩,⟨⟨Z614,Z4131,Z614,Z614⟩,(R (R Z1499 u95 95) u125 125),(R Z2377 u112 112),Z3739⟩,⟨Z750,Z1770,(R (R Z2748 u119 119) u125 125),(R Z3897 u8 8)⟩⟩,⟨⟨⟨Z176,Z3986,Z176,Z176⟩,Z1074,(R Z2033 u8 8),Z3222⟩,⟨⟨(R u65 Z443 65),Z4062,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1366 u59 59),Z2242,Z3582⟩,⟨⟨Z637,Z4150,Z637,Z637⟩,Z1536,(R Z2459 u64 64),Z3784⟩,⟨(R u32 Z789 32),(R u98 Z1837 98),(R u56 (R u24 Z2872 24) 56),(R Z3915 u8 8)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1239,Z2096,Z3327⟩,⟨⟨Z516,Z4093,Z516,Z516⟩,Z1404,Z2307,Z3635⟩,⟨Z658,(R (R u32 Z1629 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,(R u123 Z2953 123),Z3933⟩⟩,⟨⟨⟨Z331,(R (R Z4025 u23 23) u112 112),Z331,Z331⟩,Z1280,(R u98 Z2151 98),Z3445⟩,⟨⟨Z544,Z4113,Z544,Z544⟩,(R Z1446 u96 96),Z2339,Z3697⟩,⟨Z707,(R u98 Z1736 98),Z2647,Z3863⟩,⟨(R (R Z940 u20 20) u23 23),(R u98 Z1932 98),Z2997,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1943 98),Z3015⟩,⟨⟨Z336,(R Z4031 u23 23),Z336,Z336⟩,Z1288,(R u98 Z2161 98),Z3463⟩,⟨⟨(R Z562 u107 107),(R Z4118 u107 107),(R Z562 u107 107),(R Z562 u107 107)⟩,(R Z1469 u61 61),Z2345,Z3718⟩,⟨Z720,(R u98 (R Z1745 u66 66) 98),(R Z2671 u20 20),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,(R (R Z2008 u111 111) u119 119),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z406,Z4049,Z406,Z406⟩,(R u82 Z1331 82),Z2224,Z3553⟩,⟨⟨Z619,(R Z4136 u112 112),Z619,Z619⟩,Z1507,(R u63 Z2392 63),Z3756⟩,⟨(R Z772 u111 111),Z1799,(R u56 Z2756 56),(R Z3902 u8 8)⟩⟩,⟨⟨⟨Z194,Z3994,Z194,Z194⟩,(R u82 Z1121 82),Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4081 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1375,(R (R Z2270 u107 107) u112 112),Z3596⟩,⟨⟨Z645,Z4156,Z645,Z645⟩,(R u63 (R u32 Z1557 32) 63),Z2511,Z3799⟩,⟨Z805,Z1854,Z2920,Z3921⟩⟩,⟨⟨⟨Z287,Z4013,Z287,Z287⟩,Z1251,(R Z2116 u107 107),Z3337⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,Z1423,(R (R Z2325 u111 111) u125 125),Z3644⟩,⟨Z665,(R u34 (R u1 Z1669 1) 34),Z2597,Z3839⟩,⟨(R u82 Z903 82),Z1900,Z2968,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3961,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,Z1958,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z343,Z4036,Z343,Z343⟩,(R u18 Z1299 18),Z2174,Z3489⟩,⟨⟨Z590,(R Z4123 u107 107),Z590,Z590⟩,Z1478,Z2361,Z3724⟩,⟨Z725,Z1754,Z2706,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3979,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1063,Z2013,Z3194⟩,⟨⟨(R u1 Z423 1),(R Z4054 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1342,Z2230,Z3564⟩,⟨⟨Z625,Z4141,Z625,Z625⟩,(R u32 Z1516 32),(R u63 Z2399 63),Z3762⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1810 34),Z2788,(R (R Z3907 u8 8) u107 107)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3998,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2076,Z3317⟩,⟨⟨Z486,(R Z4085 u112 112),Z486,Z486⟩,(R u123 Z1383 123),Z2283,Z3615⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,(R u63 Z1569 63),Z2538,Z3805⟩,⟨Z830,Z1867,(R (R Z2934 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨Z315,(R Z4017 u23 23),Z315,Z315⟩,Z1260,(R u34 Z2125 34),Z3384⟩,⟨⟨Z530,(R Z4105 u112 112),Z530,Z530⟩,Z1430,Z2329,Z3680⟩,⟨Z694,(R u98 (R u65 Z1695 65) 98),(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨(R u82 Z910 82),Z1905,Z2977,(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3965,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1011 82),Z1971,(R u123 (R Z3068 u107 107) 123)⟩,⟨⟨Z348,Z4040,Z348,Z348⟩,Z1311,Z2183,Z3496⟩,⟨⟨Z601,Z4127,Z601,Z601⟩,(R (R Z1495 u95 95) u125 125),Z2365,Z3735⟩,⟨Z747,Z1766,(R (R Z2726 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,Z1070,(R u56 Z2019 56),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4058,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1355,Z2236,Z3577⟩,⟨⟨Z632,Z4147,Z632,Z632⟩,Z1533,Z2448,Z3771⟩,⟨(R u32 Z783 32),(R u98 Z1827 98),(R Z2802 u120 120),(R Z3911 u8 8)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4003,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1181 u95 95) u119 119),Z2086,Z3323⟩,⟨⟨(R Z510 u66 66),Z4090,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1398,(R Z2299 u61 61),Z3620⟩,⟨Z654,(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3817⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,(R u123 Z2942 123),Z3930⟩⟩,⟨⟨⟨Z328,(R Z4022 u23 23),Z328,Z328⟩,Z1273,(R u34 Z2134 34),Z3424⟩,⟨⟨Z539,Z4109,Z539,Z539⟩,(R Z1442 u96 96),Z2333,Z3686⟩,⟨Z704,(R u98 Z1731 98),(R u123 Z2635 123),Z3858⟩,⟨Z917,(R u34 Z1917 34),Z2990,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3970 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1043,(R Z1984 u55 55),Z3091⟩,⟨⟨(R Z402 u88 88),Z4044,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u82 Z1323 82),(R Z2193 u59 59),Z3517⟩,⟨⟨Z615,Z4132,Z615,Z615⟩,Z1500,(R Z2381 u112 112),Z3742⟩,⟨Z751,Z1778,(R (R Z2750 u119 119) u125 125),(R Z3898 u8 8)⟩⟩,⟨⟨⟨Z184,Z3990,Z184,Z184⟩,Z1075,Z2041,Z3223⟩,⟨⟨(R u65 Z446 65),Z4063,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1367 u59 59),Z2247,Z3589⟩,⟨⟨Z638,Z4151,Z638,Z638⟩,Z1545,(R Z2460 u64 64),Z3786⟩,⟨Z790,(R u98 Z1838 98),(R u56 (R u24 Z2875 24) 56),(R Z3916 u8 8)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1241,Z2097,Z3328⟩,⟨⟨Z518,Z4094,Z518,Z518⟩,(R u32 Z1406 32),Z2309,Z3637⟩,⟨Z659,Z1659,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 (R u65 Z866 65) 82),Z1892,(R u123 Z2954 123),Z3934⟩⟩,⟨⟨⟨Z332,(R Z4026 u23 23),Z332,Z332⟩,Z1282,(R u98 Z2152 98),Z3446⟩,⟨⟨Z546,(R Z4114 u107 107),Z546,Z546⟩,Z1447,Z2341,Z3703⟩,⟨Z713,(R u98 Z1737 98),(R u56 Z2652 56),Z3866⟩,⟨Z948,(R u98 Z1936 98),Z3003,(R Z3952 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
