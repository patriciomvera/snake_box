import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241770610) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 102157552558725185994768402) (lf 3244303)) (node (node (lf 96217938927759) (lf 138553095848026) (lf 96217938927759) (lf 96217938927759)) (lf 12416639143) (lf 120410617757850) (lf 3440975)) (node (lf 118208171532435) (lf 811075) (lf 1612345298024710182) (lf 3506553)) (node (lf 10805829783) (lf 129206509461643) (lf 134156727894194) (lf 117658213859356))) (node (node (node (lf 4765048839) (lf 12482797626) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 7852433491) (lf 3260709)) (node (node (lf 720655664502898824) (lf 16912449637) (lf 720655664502898824) (lf 720655664502898824)) (lf 136901614182553) (lf 16980222109) (lf 3440987)) (node (lf 828750302635278472) (lf 47834057990151) (lf 136904835915945) (lf 3539327)) (node (lf 123705863954589) (lf 14027432077) (lf 136905641320661) (lf 113260301500446))) (node (node (node (lf 1138699) (lf 1876035) (lf 1138699) (lf 1138699)) (lf 133602945163411) (lf 12617996332616565440534) (lf 3473719)) (node (lf 10403111059) (lf 1548349) (lf 6375989279) (lf 3408231)) (node (lf 87421711769739) (lf 1035941177416278150) (lf 1062978719843958954) (lf 15436218470)) (node (lf 1466531) (lf 113813078204559) (lf 1693419987324829752) (lf 12483584058))) (node (node (node (lf 7453250302387237781643) (lf 119861129461846) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685090997) (lf 66526426865689) (lf 3178821)) (node (lf 47832447000599) (lf 851282596235411612) (lf 1053968771944571042) (lf 3482023)) (node (lf 10537361557) (lf 58829979623499) (lf 893033) (lf 123155503644696)) (node (lf 127005338443943) (lf 123709085573321) (lf 3162371) (lf 16241680498)))) (node (node (node (node (lf 1204359) (lf 12214362166) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 133605092925651) (lf 3277083)) (node (node (lf 113810124955787) (lf 128657893703776) (lf 113810124955787) (lf 113810124955787)) (lf 828762948696850582) (lf 15101288605) (lf 3277139)) (node (lf 118209782145159) (lf 1679561) (lf 127008828350631) (lf 3375485)) (node (lf 720663361889681550) (lf 1053962173263995018) (lf 2007157) (lf 15369207836))) (node (node (node (lf 11208351879) (lf 123157785346106) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 1745107) (lf 3211559)) (node (node (lf 936836693155233928) (lf 136354877866086) (lf 936836693155233928) (lf 936836693155233928)) (lf 33539064487979) (lf 1135030266031079580) (lf 3375457)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 1925227) (lf 1179683)) (node (lf 88521223381137) (lf 1695823) (lf 134706483601589) (lf 10604027934))) (node (node (node (lf 5033287691) (lf 16643981379) (lf 5033287691) (lf 5033287691)) (lf 8929061900174174208146) (lf 14430126230) (lf 3391803)) (node (lf 14161240211) (lf 68723570860085) (lf 1585320401457315920) (lf 3539303)) (node (lf 120407194820755) (lf 5973352521) (lf 1941613) (lf 16912613500)) (node (lf 1482915) (lf 114363102445710) (lf 136905574121656) (lf 14362632278))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 1499191) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 30238650327047) (lf 1499311) (lf 827491) (lf 3391859)) (node (lf 1302559) (lf 58829979607051) (lf 1990771) (lf 128653061865496)) (node (lf 127005875298439) (lf 123709085524113) (lf 3260675) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 133605361377491) (lf 3359007)) (node (node (lf 113811198828687) (lf 15435874405) (lf 113811198828687) (lf 113811198828687)) (lf 8120639543) (lf 14698520733) (lf 3424599)) (node (lf 84122774184073) (lf 1876173) (lf 127558852591782) (lf 3506557)) (node (lf 53328528793629) (lf 7315529805) (lf 68727329415253) (lf 136349911810076))) (node (node (node (lf 13356032135) (lf 128655343566906) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 1745045) (lf 3244331)) (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 1414163272303001626) (lf 6510338135) (lf 3514795)) (node (lf 32437673615371) (lf 127008023060679) (lf 1630362445917470762) (lf 12483428410)) (node (lf 725166411895472272) (lf 43435743043599) (lf 9298262528114529304756) (lf 133051511095326))) (node (node (node (lf 11476770955) (lf 123159127523406) (lf 11476770955) (lf 11476770955)) (lf 7852171315) (lf 66526426882133) (lf 3277117)) (node (lf 117108525703317) (lf 8389107741) (lf 15101206689) (lf 3391851)) (node (lf 6862900449933387776138) (lf 15638012103) (lf 8389501005) (lf 10939990040)) (node (lf 1482925) (lf 5436465229) (lf 208915598835820) (lf 15033720928))) (node (node (node (lf 43432789794823) (lf 138552827412566) (lf 43432789794823) (lf 43432789794823)) (lf 30239992635415) (lf 1558297154224275530) (lf 3342663)) (node (lf 84023517546404981246148614) (lf 499769) (lf 1876195) (lf 3277173)) (node (lf 17044242358287) (lf 120410416455883) (lf 1666395641519816786) (lf 86871887822876)) (node (lf 15637749927) (lf 1728595) (lf 3350935) (lf 13825851470)))) (node (node (node (node (lf 2617368583) (lf 128655075131446) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 981902380739747986) (lf 3522847)) (node (node (lf 7600842271574514024582) (lf 16241279077) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8120639513) (lf 16980385997) (lf 3211609)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 7047274569) (lf 3408255)) (node (lf 2214830105) (lf 15906480331) (lf 112434528969722038816768052) (lf 11678236702))) (node (node (node (lf 110511187435657) (lf 13825065027) (lf 110511187435657) (lf 110511187435657)) (lf 133602945179827) (lf 47834326425623) (lf 3309875)) (node (lf 5570256915) (lf 12685107371) (lf 6376087631) (lf 3260771)) (node (lf 50031738707979) (lf 118211393151111) (lf 130307900137643) (lf 14630912090)) (node (lf 417827) (lf 12322848423038629232654) (lf 66528305946681) (lf 1425571))) (node (node (node (lf 13624270987) (lf 128656685744206) (lf 13624270987) (lf 13624270987)) (lf 7852236853) (lf 66526426882121) (lf 3440961)) (node (lf 47830433718291) (lf 103916399599773) (lf 106993846205060452603936802) (lf 3375473)) (node (lf 33537319477275) (lf 15638012041) (lf 130307900154029) (lf 10201096216)) (node (lf 1368103) (lf 6510223437) (lf 16980549869) (lf 15436374118))) (node (node (node (lf 113809185431691) (lf 126458467762266) (lf 113809185431691) (lf 113809185431691)) (lf 1396146124410372118) (lf 14698569931) (lf 3293515)) (node (lf 100615985504407) (lf 175925887434784) (lf 1892455) (lf 3375481)) (node (lf 10551960966121102950414) (lf 120410282221707) (lf 134706483716307) (lf 100066027552796)) (node (lf 1400875) (lf 63228026216531) (lf 3514795) (lf 1425509))))) (node (node (node (node (node (lf 155659) (lf 16644423800) (lf 155659) (lf 155659)) (lf 129204361732267) (lf 102158438002440724053245970) (lf 3326223)) (node (node (lf 113810124972175) (lf 15033213024) (lf 113810124972175) (lf 113810124972175)) (lf 12416639127) (lf 15101288661) (lf 3457359)) (node (lf 118209782145171) (lf 630857) (lf 128108608643271) (lf 3539321)) (node (lf 10805829775) (lf 129207314768011) (lf 134156727763122) (lf 119857237147676))) (node (node (node (lf 9597689991) (lf 113262180548666) (lf 9597689991) (lf 9597689991)) (lf 96218677297294) (lf 7852466261) (lf 3309861)) (node (node (lf 7674566190327676371080) (lf 16913309820) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 833265998702641304) (lf 1135030266031145164) (lf 3490139)) (node (lf 828750302635262088) (lf 56630151012359) (lf 136904835670185) (lf 10201727000)) (node (lf 88521357598865) (lf 1941709) (lf 136905641320629) (lf 117658348077086))) (node (node (node (lf 1006739467) (lf 15435874371) (lf 1006739467) (lf 1006739467)) (lf 133603213598867) (lf 118211661586583) (lf 3506487)) (node (lf 12013723795) (lf 4094124085) (lf 1843297) (lf 3424615)) (node (lf 120407194837147) (lf 1035945575462789254) (lf 129758144315562) (lf 15704653930)) (node (lf 1859747) (lf 114363102478534) (lf 16712106216) (lf 13825064995))) (node (node (node (lf 86321394720907) (lf 123159664394326) (lf 86321394720907) (lf 86321394720907)) (lf 12416622741) (lf 66526963769417) (lf 3195205)) (node (lf 30238650327059) (lf 1532087) (lf 1089997568963535010) (lf 3506545)) (node (lf 10537312397) (lf 58829979639883) (lf 893009) (lf 10201374744)) (node (lf 127005875314855) (lf 114912858284177) (lf 3187075) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 113261912113206) (lf 1335431) (lf 1335431)) (lf 129204361715851) (lf 118211795902611) (lf 3375389)) (node (node (lf 113811198697611) (lf 133055940280416) (lf 113811198697611) (lf 113811198697611)) (lf 1515577) (lf 16980336853) (lf 3342675)) (node (lf 6715326495144419672198) (lf 1745097) (lf 127558852821190) (lf 3391869)) (node (lf 1318945) (lf 1679437) (lf 68727597867123) (lf 126454307012636))) (node (node (node (lf 13355835527) (lf 12483076154) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 16443416787) (lf 3227943)) (node (node (lf 936836693155217544) (lf 138553901154406) (lf 936836693155217544) (lf 936836693155217544)) (lf 33539064487963) (lf 1135026967093543068) (lf 3408225)) (node (lf 50031738724379) (lf 118211393167559) (lf 59930565173323) (lf 1335440)) (node (lf 123705863938201) (lf 44535523139655) (lf 139104933028053) (lf 15369224222))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 8929061901273685835922) (lf 14430027926) (lf 3440955)) (node (lf 14161436819) (lf 68723570860061) (lf 1585320401457315872) (lf 3309929)) (node (lf 120407194820747) (lf 7047094345) (lf 8389501035) (lf 85772107743256)) (node (lf 1417385) (lf 113813011087502) (lf 16712007864) (lf 14630469667))) (node (node (node (lf 918828892453707914) (lf 128657222615126) (lf 918828892453707914) (lf 918828892453707914)) (lf 31339772796967) (lf 103972048137830297449857048) (lf 3342661)) (node (lf 47830836371463) (lf 1499295) (lf 860261) (lf 3424627)) (node (lf 18144022454295) (lf 99739700883462732043010058) (lf 64329148555347) (lf 133051108442136)) (node (lf 6715398561535624495238) (lf 1008921229322191048) (lf 3285391) (lf 12215238710)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 12684992683) (lf 120410953375891) (lf 3408159)) (node (node (lf 6420178585566483398790) (lf 15436914790) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 66524279136281) (lf 16980336797) (lf 3473751)) (node (lf 101715631349911) (lf 1876181) (lf 127008761233574) (lf 3539325)) (node (lf 2214846489) (lf 5436448781) (lf 68727329415221) (lf 138548935098396))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 63225878437907) (lf 1761367) (lf 3309867)) (node (node (lf 3422740499) (lf 136355683172466) (lf 3422740499) (lf 3422740499)) (lf 1414163272302936090) (lf 6510338127) (lf 3539297)) (node (lf 50029859659787) (lf 118210990497927) (lf 1630362445917274154) (lf 1179715)) (node (lf 1008894837821505688) (lf 12322848423588720623686) (lf 9298276040562678857908) (lf 136350046027806))) (node (node (node (lf 13624254603) (lf 13825253454) (lf 13624254603) (lf 13624254603)) (lf 4094107701) (lf 53332287348809) (lf 3350935)) (node (lf 954862087519248530) (lf 68723570810909) (lf 15101198496) (lf 3457387)) (node (lf 8043618172539944263826) (lf 13490512009) (lf 13429788191944845590604) (lf 11678187544)) (node (lf 1876141) (lf 53331750412361) (lf 1711436585663037500) (lf 1876003))) (node (node (node (lf 1216014781350232070) (lf 123159932829786) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 1396146674501828646) (lf 1558297154224275482) (lf 3162443)) (node (lf 87421443301523) (lf 4094107681) (lf 1908965) (lf 3309941)) (node (lf 52228882915351) (lf 129206509478091) (lf 1666395641519816754) (lf 10469269532)) (node (lf 12416524425) (lf 50033618231379) (lf 3416479) (lf 14362722390)))) (node (node (node (node (lf 4764852231) (lf 133053121708086) (lf 4764852231) (lf 4764852231)) (lf 1062952877763674252) (lf 1089990970819895442) (lf 3178789)) (node (node (lf 88520417992841) (lf 16242221170) (lf 88520417992841) (lf 88520417992841)) (lf 136901614297269) (lf 15101173917) (lf 3342681)) (node (lf 720660063086346376) (lf 56630151028807) (lf 8121032777) (lf 3441023)) (node (lf 6509830173) (lf 13758980237) (lf 112434676543674628493180980) (lf 100066161770526))) (node (node (node (lf 756688309946753158) (lf 14362001475) (lf 756688309946753158) (lf 756688309946753158)) (lf 133603213615283) (lf 12617996333166656897094) (lf 3359031)) (node (lf 5570453523) (lf 12550824107) (lf 6376087583) (lf 3309923)) (node (lf 85232590831888008332066826) (lf 127007486173319) (lf 129207851638955) (lf 15033565280)) (node (lf 811043) (lf 114912858300615) (lf 1693419988130267224) (lf 12214255651))) (node (node (node (lf 11476885643) (lf 133054732320846) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 66526426882073) (lf 3506497)) (node (lf 17044108140551) (lf 139100906021037) (lf 106994141352965631956762658) (lf 3408241)) (node (lf 10478020867438799962132) (lf 1044949476249747592) (lf 1067481769849749676) (lf 113259898847256)) (node (lf 56628540137479) (lf 6510223433) (lf 16980549821) (lf 15704342563))) (node (node (node (lf 87420906365063) (lf 128657491050586) (lf 87420906365063) (lf 87420906365063)) (lf 12416639155) (lf 14698569883) (lf 3342667)) (node (lf 118208171548823) (lf 581699) (lf 1612345848116297798) (lf 3408249)) (node (lf 10551960965571011592206) (lf 129206375243915) (lf 134706483585203) (lf 102265050841116)) (node (lf 58827831861259) (lf 50033618214931) (lf 3547567) (lf 1876142))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912859260) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167038635) (lf 102158438020455122562727954) (lf 3211543)) (node (node (lf 113811198713999) (lf 15369764960) (lf 113811198713999) (lf 113811198713999)) (lf 12282388631) (lf 15101288653) (lf 3490127)) (node (lf 118208171532423) (lf 696393) (lf 128108608643239) (lf 3187075)) (node (lf 10671579279) (lf 1053962173398221003) (lf 1099011914909499570) (lf 123155772080156))) (node (node (node (lf 13355786375) (lf 117660227125306) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 5973385237) (lf 3326245)) (node (node (lf 936828446616682632) (lf 128658296356966) (lf 936828446616682632) (lf 936828446616682632)) (lf 1116994424628740264) (lf 1008926177527169180) (lf 3539291)) (node (lf 1269787) (lf 56630687883271) (lf 1049465172316979368) (lf 10470162460)) (node (lf 123705863954585) (lf 1679501) (lf 139104664576213) (lf 119857371365406))) (node (node (node (lf 1812062219) (lf 15704342595) (lf 1812062219) (lf 1812062219)) (lf 6863008549520194945170) (lf 14430126278) (lf 3522871)) (node (lf 14161207443) (lf 4094124061) (lf 53332690018385) (lf 3457383)) (node (lf 120407060603027) (lf 1646665) (lf 1062978719843958954) (lf 16241524850)) (node (lf 160535408967714) (lf 936862535504150670) (lf 136905574121656) (lf 13825761358))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 16443187381) (lf 66526963769369) (lf 3227973)) (node (lf 47830836371475) (lf 1532079) (lf 1089999767986790562) (lf 3539313)) (node (lf 12684861581) (lf 50033081278475) (lf 860241) (lf 15369175064)) (node (lf 127005875364007) (lf 123709085573265) (lf 3195139) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 117659958689846) (lf 1204363) (lf 1204363)) (lf 129205167022219) (lf 133605361361107) (lf 3391773)) (node (node (lf 113810124955783) (lf 136354475212896) (lf 113810124955783) (lf 113810124955783)) (lf 3825655861) (lf 14698586269) (lf 3359063)) (node (lf 7896026205551422750854) (lf 1876169) (lf 127558852821158) (lf 3416479)) (node (lf 18144022470681) (lf 5436448843) (lf 66528306159701) (lf 128653330300956))) (node (node (node (lf 11208417415) (lf 15369453626) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 14295916693) (lf 3309863)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 33539064422427) (lf 1135030265628426396) (lf 3440993)) (node (lf 32437673615379) (lf 127007486189767) (lf 59930565173291) (lf 1425552)) (node (lf 123705863938193) (lf 44535523139599) (lf 139104933028021) (lf 126454441230366))) (node (node (node (lf 5033385995) (lf 117661569302606) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 118211594469526) (lf 3506491)) (node (lf 86321931657363) (lf 4094074909) (lf 1585320401457250336) (lf 3342697)) (node (lf 120409073868947) (lf 7047159881) (lf 7315742797) (lf 86871619387416)) (node (lf 1482921) (lf 1712209) (lf 136905574121656) (lf 14631067738))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 31339772796951) (lf 1794139) (lf 3162439)) (node (lf 47832447049751) (lf 1433759) (lf 893029) (lf 3506547)) (node (lf 18144022454287) (lf 99740291179273090748661770) (lf 64329148424243) (lf 136349643374616)) (node (lf 8486322021408760414342) (lf 941365585509941392) (lf 3293443) (lf 12483674170)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 133605092909203) (lf 3440927)) (node (node (lf 7600842271574581174410) (lf 15704342629) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3825639449) (lf 16980386005) (lf 3490135)) (node (lf 101715094462601) (lf 125358554317000) (lf 1908841) (lf 3359103)) (node (lf 53328528793625) (lf 14027432139) (lf 68727597867093) (lf 10603487262))) (node (node (node (lf 110511187370119) (lf 136351925076026) (lf 110511187370119) (lf 110511187370119)) (lf 92487031301390908245950482) (lf 48934106587207) (lf 3162419)) (node (node (lf 5570224147) (lf 138554706460786) (lf 5570224147) (lf 5570224147)) (lf 1414162721943142426) (lf 6510338079) (lf 3162467)) (node (lf 50031738740763) (lf 127007083520135) (lf 1630361895557480490) (lf 13825605710)) (node (lf 319523) (lf 12322848423588720623630) (lf 2039929) (lf 138549069316126))) (node (node (node (lf 10403045515) (lf 15369617486) (lf 10403045515) (lf 10403045515)) (lf 3825639445) (lf 66526963769431) (lf 3375425)) (node (lf 1237015) (lf 11658900734477227950108) (lf 1859683) (lf 3244397)) (node (lf 8043618172539944263818) (lf 15638077641) (lf 139104127639757) (lf 100065759117336)) (node (lf 1876149) (lf 5436465225) (lf 208915598835772) (lf 1876131))) (node (node (node (lf 87420906365067) (lf 14630559834) (lf 87420906365067) (lf 87420906365067)) (lf 1396146674501828630) (lf 1558297154224209946) (lf 3195211)) (node (lf 118207768879251) (lf 499745) (lf 1941733) (lf 3342709)) (node (lf 10551960966121102983190) (lf 113813212455051) (lf 1666395641519685682) (lf 10940022812)) (node (lf 15637881001) (lf 63227757764691) (lf 3449251) (lf 14631157850)))) (node (node (node (node (lf 2617434119) (lf 136351656640566) (lf 2617434119) (lf 2617434119)) (lf 11745452199) (lf 1744981) (lf 3195173)) (node (node (lf 114908697059465) (lf 16643981413) (lf 114908697059465) (lf 114908697059465)) (lf 136901614297241) (lf 16980385949) (lf 3359067)) (node (lf 828750302635278484) (lf 56630687899719) (lf 13282196222757368004680) (lf 3473791)) (node (lf 6509830169) (lf 1712333) (lf 112434676557187076642734132) (lf 102265185058846))) (node (node (node (lf 900812294115631238) (lf 14630469699) (lf 900812294115631238) (lf 900812294115631238)) (lf 133602810945683) (lf 12617996333166656897046) (lf 3408183)) (node (lf 12013707411) (lf 12550824091) (lf 6376054863) (lf 3342691)) (node (lf 85232590957988797898440714) (lf 127008023044231) (lf 129758144512202) (lf 1179749)) (node (lf 1368227) (lf 114912858300559) (lf 1693419988130267192) (lf 12215148598))) (node (node (node (lf 13624369291) (lf 136353267253326) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 66526963769429) (lf 3522881)) (node (lf 30238650343447) (lf 139100905971869) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 10478020867438799962124) (lf 1663051) (lf 1135037413527748780) (lf 117657945423896)) (node (lf 1324087979878400006) (lf 123709085573325) (lf 139104597409980) (lf 15704809578))) (node (node (node (lf 96216999387271) (lf 133055537627226) (lf 96216999387271) (lf 96216999387271)) (lf 101717107957927) (lf 14698504347) (lf 3359055)) (node (lf 118207768879239) (lf 614467) (lf 1612345848116297766) (lf 3424633)) (node (lf 88521357615255) (lf 129207314800843) (lf 133605898215603) (lf 10469531676)) (node (lf 1342104577679573002) (lf 63227757748243) (lf 3383707) (lf 15436464230))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 129204227498123) (lf 120410953392339) (lf 3244315)) (node (node (lf 96217938911371) (lf 126458870415456) (lf 96217938911371) (lf 96217938911371)) (lf 100617327796375) (lf 16980386011) (lf 3162451)) (node (lf 118209782210711) (lf 11953940565911115726914) (lf 128108608413863) (lf 3219847)) (node (lf 10671546511) (lf 981897982156300426) (lf 133605831098546) (lf 10469810204))) (node (node (node (lf 10134610055) (lf 119859250413626) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 7852433429) (lf 3162407)) (node (node (lf 936836693155233932) (lf 133056342933606) (lf 936836693155233932) (lf 936836693155233932)) (lf 1531963) (lf 1135030266031145116) (lf 3318163)) (node (lf 32437673631771) (lf 98530627489893313900199942) (lf 1117020815994978472) (lf 10604380190)) (node (lf 123705863954577) (lf 15906480269) (lf 139104664576181) (lf 123155906297886))) (node (node (node (lf 2885804043) (lf 16241279043) (lf 2885804043) (lf 2885804043)) (lf 8929061901273753084066) (lf 118211594469526) (lf 3359035)) (node (lf 12013756563) (lf 8389107771) (lf 53332287299617) (lf 3506535)) (node (lf 120407060603019) (lf 5973286983) (lf 129207784521898) (lf 16644178040)) (node (lf 1417379) (lf 114363102478478) (lf 16712106168) (lf 14362001443))) (node (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 16443220149) (lf 103971162662587912732344344) (lf 3260741)) (node (lf 47832446984211) (lf 1532063) (lf 1876069) (lf 3359091)) (node (lf 6936696433977169445004) (lf 58829174300683) (lf 202317388120144) (lf 126454038577176)) (node (lf 127005338427527) (lf 123709085556881) (lf 3227907) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 119858981978166) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 133604958691475) (lf 3490077)) (node (node (lf 113811198697607) (lf 138553498501216) (lf 113811198697607) (lf 113811198697607)) (lf 3825655833) (lf 16980336845) (lf 3408215)) (node (lf 1253401) (lf 1745101) (lf 1044962122311188646) (lf 3441021)) (node (lf 2214846493) (lf 7315497035) (lf 66528306159669) (lf 133051376877596))) (node (node (node (lf 13355901063) (lf 126456320278586) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 2007253) (lf 3162411)) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 1414163272303001642) (lf 6510338139) (lf 3490145)) (node (lf 50029859659795) (lf 113812943986823) (lf 1630362445917470794) (lf 12214992950)) (node (lf 123705863905425) (lf 44535523106831) (lf 136905641074869) (lf 128653464518686))) (node (node (node (lf 5033517067) (lf 119860592590926) (lf 5033517067) (lf 5033517067)) (lf 4094074931) (lf 53332287348821) (lf 3522875)) (node (lf 99516339658901) (lf 8389107765) (lf 12986944728738332016672) (lf 3359083)) (node (lf 120409073868939) (lf 14027399367) (lf 68726792478797) (lf 10200834072)) (node (lf 1876137) (lf 53331750412365) (lf 2072701) (lf 15033172003))) (node (node (node (lf 43432789794827) (lf 136353804124246) (lf 43432789794827) (lf 43432789794827)) (lf 31339772698647) (lf 50033349713947) (lf 3211591)) (node (lf 47832446984199) (lf 102266796621982) (lf 958565) (lf 3539315)) (node (lf 18144022421519) (lf 99740291233316286277107722) (lf 63228563054643) (lf 138548666662936)) (node (lf 12416524455) (lf 1008921229187940496) (lf 3326211) (lf 1425475)))) (node (node (node (node (lf 1543626759) (lf 126456051843126) (lf 1543626759) (lf 1543626759)) (lf 15906349229) (lf 133605361344659) (lf 3490079)) (node (node (lf 7600842271574581174406) (lf 15705350250) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8120639541) (lf 15101239453) (lf 3178841)) (node (lf 101715631349897) (lf 1630279) (lf 8121032807) (lf 3383707)) (node (lf 6509830175) (lf 1679563) (lf 68727597867061) (lf 10940039198))) (node (node (node (lf 92919001391241) (lf 138550948364346) (lf 92919001391241) (lf 92919001391241)) (lf 92487031319405306755432466) (lf 48934106587159) (lf 3277107)) (node (node (lf 3422773267) (lf 138555109113976) (lf 3422773267) (lf 3422773267)) (lf 12685107379) (lf 6376087639) (lf 3228003)) (node (lf 50031738707987) (lf 127008023109831) (lf 130307900334283) (lf 14362476630)) (node (lf 352291) (lf 12322848423588720590862) (lf 66528306077785) (lf 1425443))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 7852204085) (lf 53332287348761) (lf 3408193)) (node (lf 17044108140563) (lf 103916399665309) (lf 63229100089443) (lf 3285391)) (node (lf 1286173) (lf 14027399305) (lf 139104127639725) (lf 102264782405656)) (node (lf 1026919682631073954) (lf 6510223439) (lf 208915598770236) (lf 15435874339))) (node (node (node (lf 96216999387275) (lf 15369715802) (lf 96216999387275) (lf 96216999387275)) (lf 1396146674501730326) (lf 12765570287405265141786) (lf 3244363)) (node (lf 87421443301511) (lf 466977) (lf 2007269) (lf 3252619)) (node (lf 10551960966121102983182) (lf 129207314784459) (lf 1666395090623021106) (lf 11678220316)) (node (lf 15637749897) (lf 63228026200147) (lf 3482023) (lf 15033811040)))) (node (node (node (node (lf 4764917767) (lf 138550679928886) (lf 4764917767) (lf 4764917767)) (lf 11745452175) (lf 5973385299) (lf 3227941)) (node (node (lf 114909770817679) (lf 16644874360) (lf 114909770817679) (lf 114909770817679)) (lf 136901614280857) (lf 16980287645) (lf 3391835)) (node (lf 828746454143238280) (lf 56630687948871) (lf 136904835915977) (lf 3506559)) (node (lf 88521357631633) (lf 15906513101) (lf 139104933028083) (lf 10603749406))) (node (node (node (lf 900812294652502150) (lf 15033172035) (lf 900812294652502150) (lf 900812294652502150)) (lf 133603213631667) (lf 12617996333166656798742) (lf 3424567)) (node (lf 14161191059) (lf 12550758555) (lf 6376054815) (lf 3359079)) (node (lf 87421711769747) (lf 963883583378350214) (lf 129758144512170) (lf 1876112)) (node (lf 1400995) (lf 114912858267791) (lf 1693419988130136120) (lf 12482723875))) (node (node (node (lf 13624500363) (lf 138552290541646) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 53332287332377) (lf 3547567)) (node (lf 47830836387863) (lf 139100905906333) (lf 133606435250403) (lf 3457393)) (node (lf 86322065875085) (lf 50033081294923) (lf 7315726417) (lf 119856968712216)) (node (lf 1324114368157466630) (lf 114912858316945) (lf 3129438) (lf 16241279011))) (node (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 101717107957911) (lf 120410684874907) (lf 3408207)) (node (lf 118209782161559) (lf 680003) (lf 1612345848116068390) (lf 3449251)) (node (lf 88521357582479) (lf 120410416439435) (lf 134156727894226) (lf 113260167282716)) (node (lf 1342130965958639626) (lf 63228026183699) (lf 3211535) (lf 15704899690))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca45cc4110889 0x13ea45dc3d70966 0x13f245ec2fb0602 0xf1a45fc1b50376) (w 0x1afa460c3cb069e 0x1c5c30848c38e2e 0x5d4462c6550c23 0x23261ef872c918f)) (q (w 0x232e44385171119 0x65c466c13502e9 0x21fc3d98835095e 0x23461ef83c6919f) (w 0x17ec32e48d3810a 0x235637f86fc8cbb 0x23662de88d78cb2 0x1b7637e86ff0db9))) (q (q (w 0x20a246dc3e30e75 0x137c28548dd826a 0x23c03f872c91bf 0x1bf437f86ac91c3) (w 0x16ea471c4cf0dfb 0x4d441748e58a2e 0x184435448e790f2 0x17f438a85de91d3)) (q (w 0x23b638b86f891d7 0x1aa4477c7170e29 0x133c479c5df11e3 0x23de46186f891eb) (w 0x23e628b88e509f6 0x1b12323c7170c8d 0x23f628088fb8bee 0x1be247fc2410025)))) (q (q (q (w 0x24062ef88ef91de 0x23b431d490391ca 0x24160f8852691db 0x1b62483c0270791) (w 0xf8c18a49098e2e 0x17ec30c490b87be 0x199437b86d4921b 0x177a2a9c3070aa6)) (q (w 0x17ec39046d58e3e 0xf2a30cc6190bbe 0xb143c1490f862e 0x8243ce491185f2) (w 0x3f422549138f32 0x245e09a8176922b 0x12d43d24919832e 0x12ec3d3491b895e))) (q (q (w 0x1cea48dc91b10e6 0x115447a491d832e 0x247e4128829106a 0x24860e082430025) (w 0x18d2491c3e50791 0x8d430d86358e0a 0xa441394235838a 0x249e1a7844a924b)) (q (w 0x24262b389090d7d 0x24a60ca80dd02f1 0x1772495c25b0489 0x1952496c213042a) (w 0x167c2c1492f8c8e 0x1c2c38686aa9263 0x24d63e480129267 0x1aba49bc5fd0e11))))) (q (q (q (q (w 0x24ee32d89398d62 0x1a1249ec6e10d05 0x17d431f46858d62 0x18fe47484cc8beb) (w 0x24fe385870d0cad 0x4a4a0c4b70f49 0x1a724a1c145028e 0x251e35489458e2e)) (q (w 0x19224a4c5f90c99 0x2536309894b8e1a 0x4a4a4c9490d45 0x251438447cd8f9a) (w 0x2546249888e929f 0x4a4a9c7e90025 0x1f0400949558fa2 0xc1c2f8866a8f83))) (q (q (w 0xf8418a49578c4a 0x134c24c849512b3 0x257619b83c292b7 0x177a4acc48512b1) (w 0x125418a495f8e36 0x256c42749618932 0x12f4430496390ee 0xb842ee49658972)) (q (w 0x74c0ea84f509ee 0x12cc25e886292cf 0x214404887f692d3 0x213404887f292d7) (w 0x54a4b5c96b0962 0xc520a9c155001a 0x12fc438415587ba 0x12fc426496d8f6a)))) (q (q (q (w 0x12f43d1496f8f42 0x4a4b7c96f0982 0x25c618a87d58faa 0x25ce0a4814b0025) (w 0x16fa31dc7170c75 0x18ec32a48d791ae 0x25de11282b092eb 0x185c13b85f90c85)) (q (w 0x25ee37f869092f3 0x25fe21f897d8c2a 0x1be4346c7170d19 0x260e2fa86149303) (w 0x21ba3dec7bd0025 0xc524c2c80d0522 0x115440e4987891e 0x1aa24c4c811101a))) (q (q (w 0x1c34385498b8d1a 0x17e62fc8616931b 0x185e40882911119 0x2054405895b103d) (w 0x8dc2f58636931f 0x1f240eb45eb8c42 0x1984183463790ce 0x228c3f481d68f93)) (q (w 0x7142f886248fd3 0xc1c12a866b0be3 0x26462cf85c68c4b 0x264e25f84b10f4d) (w 0x20924cac4430795 0x11224cbc8290962 0x21c3f849998826 0x8242a140878112)))))) (q (q (q (q (q (w 0x26762cf85809337 0x11ca4cfc4df0a7d 0x13322f9c5f30d3e 0x1c5c33e49a18962) (w 0x268e386869e8cfb 0xcac1e449a58d1e 0x26a62cf85c2934f 0x26ae3cc84bf0fe5)) (q (w 0x26b63d584bf10cd 0x26be3f884c10f31 0x21824a0c9410f45 0x25064a084bf0976) (w 0x1e4a4d8c3f910f1 0x1e2a4d9c2c7058a 0x20ca4dac82f058a 0x20124dbc78f058a))) (q (q (w 0x21fa4dcc77705a2 0x13fa4ddc7b30976 0x130442e49bd8a2e 0x12fc43749bf8f66) (w 0x1ee400949c18f66 0x1f163e280129387 0x264c43184b50f45 0x221c25a87ac938b)) (q (w 0x272626b87ae938f 0x135c44449cb8f62 0x272c25a888b139b 0x1eac25a8884939f) (w 0x1f4425a879693a3 0x13c427b857e8fa3 0x80c2ac854093a7 0x102c224455986e6)))) (q (q (q (w 0x1c7e358871e93ab 0x17124ebc61902f1 0x1b7a2e2c4f309ee 0x115440145f78bee) (w 0x85c2a149d98fe6 0xe7c2ae42178426 0xc3c1f749db89ea 0x1c5c36749dd8616)) (q (w 0x277e19d83c88d9f 0x192c375c6ff0dd5 0x14402b80a08c97 0x278638b86e680a3) (w 0xbe24f1c54b0bad 0x23c3cc49e5927e 0x27a6367870893cf 0x1c3431e49eb8a5e))) (q (q (w 0x24dc37349ed8dd2 0x24de0fa835a8dcf 0x27be08281010025 0x17444f8c98d0df5) (w 0x24bc15849f38b7a 0x17824fbc2f913eb 0x1430d89f98e0a 0x162c3d949fb838a)) (q (w 0x1ba638686e893fb 0x25a64b4896b1389 0x1ed24b5c291115d 0x178400249fd93fa) (w 0xd3c1a145e18bc6 0x1b6e4c686da8bc7 0xf1a4ffc58b0ae9 0x1db22f1c3cb0bc6))))) (q (q (q (q (w 0x1faa500c28f0522 0x152c2e84a038522 0x281e2a5852e940b 0x282601380c10025) (w 0x21722fdc5fb0c9d 0x13c42714a0b8522 0x191c38444e38386 0xac2507c2b1141b)) (q (w 0x1742a34a11858e 0xdf41e54a1380b6 0x15c02c8546942b 0x286628b85c0942f) (w 0x286e25984b50f41 0x286c42884c10f4d 0x287648d837d1437 0x8bc4fbc2c513ed))) (q (q (w 0x28861178576943f 0x4a511c48b130d 0x25d413a47d18fa2 0x186a512c2f912eb) (w 0x289e0e286870e0a 0x28a63cc84b50fed 0xcac5114a2b8116 0x222425a87ae945b)) (q (w 0x1b4e37086d2945f 0x1fd2518c22f0561 0x1c343684a33895e 0x28d616282b08da3) (w 0x1a1a51bc5fb055d 0x1cb2343c6610e0a 0x1c143394a398106 0xc1c1b586610ce7)))) (q (q (q (w 0x28f62c5885e9477 0x134c4acc48312b1 0x23404889c2947f 0x29061be8480811b) (w 0x112a521c32d0791 0x10442404a458656 0x292637f86c2948f 0xc52525c3370795)) (q (w 0xce42264a4d890a 0x294623c8446949f 0x16c2529c4290629 0x29562e185cb04ca) (w 0x1122526c4831499 0x295e195839d14a6 0x170a52cc3bb0889 0x96c1514a5b8b12))) (q (q (w 0x171c0fa852494bb 0x27ac2eb4a5f8b86 0x5561f0815493d7 0x21da3a8c7510025) (w 0x175a530c8550972 0x19822fec5fd0e12 0x1986183800513f2 0x27e6113822d13f5)) (q (w 0x298e2ed82670b65 0x299642e84b910fd 0x2952533c4290891 0x202a534c5c309ee) (w 0x134a535c80f0972 0x12dc4264a6d873a 0x21524b2c965109e 0x712537c867097a))))))) (q (q (q (q (q (q (w 0x12f439a495792ae 0x12f43f94a718e6e 0x17ec1584a738fe2 0x1fcc25b87f494eb) (w 0x1fac147875294ef 0x138253dc27514f3 0x12cc3fb44e189e2 0xc3c2544a7d8fe2)) (q (w 0x1741e544a7894e 0x1b8a254c0890312 0x104422446e38d62 0x2a060d3872c94ff) (w 0x1034541c42f0afd 0x2a1e1be83c2950b 0x1ff418f87f102aa 0x2a2618b87fb09be))) (q (q (w 0x171a545c5230b85 0x712546c5c303ea 0xe9405245eb8bd6 0xae42ee4a8f873a) (w 0x2a461cb84808573 0x2a4e25f80df02e9 0x184a284c50909c5 0x23bc2df4a958e1a)) (q (w 0x23cc2654a978bbe 0x2a6e4d187189533 0x12bc54ec5df08e2 0xd7c1b28660953f) (w 0xd541a785109543 0x2a9626f857e9547 0xbe2553c2d105f1 0x17f434e48d791ae)))) (q (q (q (w 0xd4c01f469d88e2 0x262c2674aa9804a 0x2a5434f498b887e 0x4d423a88cd152b) (w 0xfec1f986609557 0x2abe0ee8500955b 0x1b84558c71d0bbd 0x2abc55ac6c51567)) (q (w 0x142f686a70c5a 0xd9418f84c101d6 0x1464556844101ca 0x140427d83b70032) (w 0x1b8434886c30d06 0x130438d871d0dfe 0x2ade1af8365063e 0x2ae61b1812908e9))) (q (q (w 0x2aee35186b10da9 0x170255ec12702e9 0x238e28b846511c6 0x2ac0538023007d) (w 0x2afe19b844c807f 0x2b0602e8055078d 0xdb42f786530cf5 0x155429e4ac3800a)) (q (w 0x1aba563c373158b 0x188c0e246e38dc6 0x108c12c89569593 0x2b2e38485d10bae) (w 0x2b3626682f50bad 0x2b3e28c83db0acd 0x160a568c5a10a4d 0x2862569c589044a))))) (q (q (q (q (w 0x260c13a4ad58df2 0x2b6628b84fa95af 0x5d256dc3d70acd 0x66c3bb497f92fe) (w 0x2b7e031806095bb 0x133a570c3d3099d 0x1c5438b86a907ae 0x1b0c56c4ae38bbe)) (q (w 0x2b962ef871b0dfe 0x1a52573c1950ea5 0x10fc38fc5df0e3e 0x2bae30c88cc95d3) (w 0x1fb2576c7190bbd 0x1e62577c79915d6 0x2943964af1832e 0x1c2c386871895e7))) (q (q (w 0x174457ac5df0e17 0x16242d2880515ef 0x2bee1eb84cc95f3 0x174a335c66b060d) (w 0x143257ec7170e12 0x72c568850b0062 0x137c2bf85a50aba 0xa142244aff861e)) (q (w 0x2bba580c5a10b06 0x2bbe3cc84bb032a 0x2b92581c4d50a8d 0x41c18b87990976) (w 0x13543fe8449088a 0x2c04401842f0afe 0x2c163fd8a5e9603 0x2c0a583c5a114bd)))) (q (q (q (w 0x1fec2ae88f9042a 0x1be450185bc9607 0x135427d86bf0e2e 0x157428b82150a8e) (w 0x16242d28445062e 0x2c263fe830f0ff6 0x145c27d88f70b81 0x133247bca030ffa)) (q (w 0x280c13a4b0b879a 0x13ec36286e10c82 0x3543fe87eb0a2e 0x242648484fa961b) (w 0xc5c5864b0f8a2e 0x13541128449088a 0x200c584857f0b06 0x1fd43fd8b01160e))) (q (q (w 0x2c2604183ee9603 0x1742586c5a11609 0x169440284c91266 0x190413a49338b12) (w 0x1b7c076828b0dc2 0x2742b387990232 0xfbc28b8083013e 0x1fb204ec3cd0ffa)) (q (w 0x152404e409f858e 0x43204ec2250986 0x1ee40618013010e 0x2bbc04e8752810f) (w 0x1ee40098921017a 0x1cb204ec79901da 0x2c2404e811980f2 0x1fcc1d487eb010e)))))) (q (q (q (q (q (w 0x4a043c4c31006 0x21c120809d8232 0x24cc18787b90b06 0xf2c2a483cd13b2) (w 0x21e58683430786 0x1fdc320c3e50e59 0x29dc1a183c3010e 0x2422043c7f51602)) (q (w 0x1a52499c51707ae 0xb1c2fe46958d62 0xb9c2ef87ed0e2a 0x24ca577c7990bfb) (w 0x175a580c549063e 0x24ca584c5df0e16 0xc7c57c857f09aa 0x2ba2499c5490972))) (q (q (w 0x8344904ae981da 0x200c49987f295f3 0x16242d28b029267 0x1fc418f8b03861e) (w 0x15fc26a88f69623 0x1ff43f8831f1622 0x1c541638afc91ef 0x2ad427d4afd8bbe)) (q (w 0x2b9657287fc956b 0x1c8409a82c714e9 0x29d617585df0f32 0x2c0c2bf84d515c9) (w 0x2c34401831f0972 0x1fc41a084450fe6 0x2c0e3fe87f5010e 0x8542a384d51569)))) (q (q (q (w 0xc3c3fd855d0a2e 0x1fc425c8b118b4a 0x125456588049627 0x1c5c36c856707a2) (w 0x1fbc28b84fb0d7e 0x135435fc7f90f6e 0x2c0c22c8b130afe 0x1fdc401831f0a92)) (q (w 0x11143f98b0d1266 0x1fd404387f10682 0x17ec39040878ffa 0x175a499c5df056a) (w 0x2c0e16582b1141a 0x31c009814f0fda 0x250c3bb8125044a 0x10bc40285830f72))) (q (q (w 0x152404384810916 0x250e48187fc810f 0x250a58ac2e70f31 0x1c345764b178b12) (w 0x21c29b8a829633 0x239436e8566810f 0x170236ec7fd0a2e 0x191258dc6f91406)) (q (w 0x9d439086458cbe 0xbc2244b1d8bbe 0xf341e14b1f888a 0x152458886dd062e) (w 0x168440185890ffa 0x168458888028dbb 0x1ff436e87f1063e 0x8fc53a87ec8dbb))))) (q (q (q (q (w 0x29dc36e8583044a 0x21c3fa8b1f0fe6 0xf1c01583c29623 0x2c8e47984c89643) (w 0x2c9e5908b25879a 0x1fc418f8ae915dd 0x2c9e3f58549164e 0x200a594c6411641)) (q (w 0x1b7459488f714be 0x1fec5888b270fee 0x21c58f87f314ee 0x2c344ec46dd8ffa) (w 0x2c4a47bc087163e 0x200c59487f1063e 0x116435f4b118b42 0x1fc418f8a5f1006))) (q (q (w 0x2c442bf84d51652 0x2c7c3f985490ff6 0x23dc3fb87fd010e 0xf2a35fc7f50dba) (w 0x1b765278339004e 0x27e3cc82e7013d 0xc5c5828b0f1005 0xf341f7807f0796)) (q (w 0x1ff418785491642 0x2c04582880291ef 0x1fdc3fe88f70fe2 0x15fc26a8b1f0fe6) (w 0x258247bc0870b4a 0x201447b8b018ff6 0x23bc2de46bf8d7e 0x174a477ca030bbe)))) (q (q (q (w 0x1fb2385c5df0e16 0x145c477823f15fa 0x200c4028a7711df 0x16242d085a5163e) (w 0x1afc29b857f0b0e 0x1afe04387fd0a92 0x1c15e85fd02a1 0xb2c15842bd8012)) (q (w 0x20142a482bc8bfb 0x2c7c2c187f30962 0x120c245842f0fee 0x1afc0438481091a) (w 0x201453988ee857b 0x16842d28b1f1006 0xdf42bf85870b12 0x152435f82bd0a6e))) (q (q (w 0x1322043c0870ffa 0x2c6a15ec5670dc6 0x3ec3cc46bf8e2e 0x143414381ea91df) (w 0x157247bc4df15a2 0xc3c22488f70396 0x161c3dc87fb15fe 0x21c26f857f0b4a)) (q (w 0x7ac1c088fe91ef 0x151c285850d067e 0x137c0e5821515a2 0x2bfc18788f70aba) (w 0x16942c387b90ff6 0x21e04384df0afe 0x23de58f83410889 0x23fe39680830f31)))))))) (q (q (q (q (q (q (q (w 0x2b461e18b210685 0x1ee41e38b210139 0x1cb40418af0813b 0x177c35f871495fb) (w 0x21c1d183148d7f 0x251c26640878ff6 0x4d40cb847315ff 0x159c55986de961f)) (q (w 0x2ace1f88a9e8dbf 0x10ea588c0ed02e9 0x24042e04b138e3e 0x2c6e0d787529203) (w 0xe8c593c7fb14a5 0x9ec2e34087810e 0x14340f785ca9653 0x9ec2c04b2b8a42))) (q (q (w 0x14840f1850c84f7 0x2cbe2148418965b 0xc1a598c5810196 0xf5c59146658cca) (w 0x159c36d85d09647 0x1434018833e8db7 0xcec2894b338a16 0x142c4828512966b)) (q (w 0x2cde28a8566920b 0xacc324cb190c91 0x2ce632087f09633 0x23da59dc9b905f1) (w 0x2cf6043853d06e6 0xf1a59fc2c7055d 0xdcc2a18057073a 0x157c52d85d09683)))) (q (q (q (w 0xf0c18b84fb0a2a 0x1c2436184c9079a 0x1c6c38b86ff0d52 0x12bc3fe85df0e2a) (w 0xae4496820e94b7 0x2d0452d88050b3e 0xae61b985430f72 0x20c52dc9d70f31)) (q (w 0x131c1e3872d00da 0x2b9c3cc4b41879a 0x4c4f780f515cf 0x232404e4b438f72) (w 0x2d042668b43001a 0x177c38a87170d52 0x27606a8373095e 0x2d06402859f14bd))) (q (q (w 0x1b7415c809d0891 0x2cf426a808706e6 0x2763fd831511ee 0xf1c5608a090891) (w 0xddc1ce88f70f72 0xc5404e87f51522 0x12ec4eb409d8ff6 0x12140c587990fea)) (q (w 0xf1c269806d0306 0x23dc06a815506e6 0xc5404e87f70892 0x4d415a409d8ff6) (w 0x65c26642b98fda 0x1c5438b86a91413 0x23245684b3d8bbe 0x39c22048c986e6))))) (q (q (q (q (w 0x14040ed8aad1542 0x19a435386bb09ba 0x114c2278365060e 0x1b0c34184c91176) (w 0x1bfc37086a90d22 0x1c5438d871d0e2e 0x177c1eb831f0962 0x1fbc4648b458fe2)) (q (w 0xe2c29487f90f6e 0x1fac3fe87fb062a 0x28a5a3c7f30962 0x1cb44b98b498066) (w 0x64403687530f32 0x26841db84570316 0x1b8435486830992 0x1ee438a871d0e2e))) (q (q (w 0xc7c1eb85df0962 0xe743bb8ad10fe2 0x2a441bb8491074a 0xc542588b470fea) (w 0x25ce3fe87f30ff6 0x5545a3c37315a1 0x26e42ea4b4b862a 0x17442c48b04969b)) (q (w 0x14f426a84fb0abe 0x1c5c384831f072e 0x1c6c37f86c30e2a 0x2c1604387fd0bbe) (w 0x1e6459f82e70fd9 0x2ab422080ed04e2 0x13ec280851903b6 0x14f42a184d503f2)))) (q (q (q (w 0x2c141d9835d06ca 0x193c34886c30d06 0x1c7432f86ff0dc2 0x1fbc2ef87210e36) (w 0xc541c587f90f6e 0x1fc418f8a730fd6 0x15a44b987f71696 0x21c04e87f30ff6)) (q (w 0x12143fa46918ffa 0x25cc3fb8691167f 0x2743fd83150ad2 0x29dc5a287f68d23) (w 0x288c24c8ad10fea 0x1a444028397073a 0x1fe43db87ef0fd6 0xc541c585290ad2))) (q (q (w 0x1ff404e87f30ff6 0x2abc00c85008d23 0x1a9c35d862d09ba 0x114c22783070cd2) (w 0x1b0c34184c9076e 0x1c5c37f86e10d52 0x1fbc38a871b0e3a 0xc7c25887f90f6e)) (q (w 0xf344d0497387ae 0x1fc4354837315a2 0x1c544b981970e2e 0x15a417585df0f32) (w 0x9a43fe838b0a52 0x1fec18a87f30962 0x17524b9c691013a 0x6b439649a18b12)))))) (q (q (q (q (q (w 0xecc26a8ab6955f 0x1b8411286830b0e 0x1e643f6871d14ea 0xbac1718b050bbe) (w 0xc543fc87b70fde 0xc7c539869104d2 0x25cc3fb8b4b0fe2 0x1ff404e87f30ff6)) (q (w 0xc544b987f7167e 0x2763fd8b410ff6 0x11d2341c4d509f5 0xc5c2224691826a) (w 0x1c6c37f86c309f6 0xdcc29e84d50bbe 0x12bc04387fb062a 0x1fdc401851712e7))) (q (q (w 0x160c0e885b294eb 0x4c0a680c7041e 0x29d43fa8a9100b6 0x1ee41b986dd0a86) (w 0x173c3fd8315010e 0x19a6334830694eb 0x188c27d86a70636 0x165c2bf81c509aa)) (q (w 0x1b1c47285890b2a 0x132435786b10e02 0x23da311c3d70a2e 0x1abe04e87fd14ea) (w 0x1ee43cc89ef0891 0x1c0625d85de8d8f 0x1b8438e86c7167e 0xc5c02b84fb0d8a)))) (q (q (q (w 0x150c1e183c709aa 0x145c1b983dd0a7a 0x13542bf46c58ffa 0x239427d85890d8f) (w 0x1c5c37f86f90d86 0x1b0e28b87150e36 0x15fc2c3825f0b65 0x1abc36288f68dc3)) (q (w 0x200c3fd8315010e 0x2c9456846af813a 0x276431187f106e6 0xe2c3fc87b70fde) (w 0x1fcc25b87fd1006 0x1fc418f8ab48d8b 0x12dc36287f71696 0x1ff44018517062a))) (q (q (w 0x2742e786e109aa 0x1b1635787f30ff6 0x1fc453989d90c45 0xe742428ad10fee) (w 0x1abc36287f506ee 0x1ff43fc87b70fde 0x200c3fd83150716 0x25cc3fb4623813a)) (q (w 0x1ff436185de8d5f 0x1abc47b46c3895e 0x1ff404e88030a2e 0xa640cc82f88d5f) (w 0x1fec4b086ae8d8b 0x1b0a357c623100a 0x276446487f1063e 0x1fcc3fa88030ffa))))) (q (q (q (q (w 0x1b0e3fd88051446 0x1abc36189610fed 0x188c4028a230fea 0x27604e87fb062a) (w 0x1d4a311c6fd0b75 0x1abe232844901ea 0x1a8a343c687060d 0x2c3404e46a38d62)) (q (w 0x1bfe0a784808d87 0x9d238dcb150fd9 0xc5c572471d81da 0x10bc04e48c9888a) (w 0x7e415d82b892e7 0x4cc55642b9844a 0x20c54f84750f32 0x2b441e4872d06ba))) (q (q (w 0x1a7c26483cd07b2 0x1c6438b870d0d52 0xc5c18e83250e2a 0x1edc3f78ae50bbe) (w 0x1c563f987fd0ff2 0xae43f6809f055d 0xae611281f90576 0x200a38ac7151005)) (q (w 0x1c5e3fe831f15ca 0x27be094812b0e35 0x11d44f784970eed 0x1a7c15c854306ba) (w 0x1c6432f870d0c9e 0x2742c185df0e42 0x1c5215cc08712e6 0x1fc415c87f713b2)))) (q (q (q (w 0x15fc26a86c30e2e 0xac215cc7f312e6 0x1fb44f786498c92 0x127c16082b70eee) (w 0x21c15c88050bba 0x25cc2c18225013a 0x135436188031192 0x1fca15bc9730afe)) (q (w 0x74412242b98e2e 0x31c0a8820f05d6 0x150c24082bb00b6 0xae2327c37d091a) (w 0x1fd432787f111ee 0x27404387b9056e 0x15fc26a85830d86 0x23dc53942b792e6))) (q (q (w 0x27bc0cc89f68573 0x280c24b87530eee 0xb9c17580fb0fda 0x12ec3fb87990892) (w 0x193c3fa8a77095e 0x160c11282b70572 0x27404387b912e6 0xe1a04ec6c31006)) (q (w 0xade29f853d00be 0xf1a327cad90ff9 0x23c4266465f95fa 0x2a6c239469f8e02) (w 0x1c0609586c38bbe 0x22ea38ac31f0765 0xe5c18a4717863e 0x14f43fd8a830e33))))))) (q (q (q (q (q (q (w 0x276043809d09be 0x2723dcc3370889 0x27bc3bb48c9964e 0x70c27048f188e6) (w 0x9260e0824889c3 0x16c20f5c1bd03d5 0x70c27245b189ee 0x83e0df820e89cb)) (q (w 0x7b2108c1bf0421 0x70412541ed837a 0x91e0e082468497 0x16ca122c1c10489) (w 0x13d42ad45b389ee 0x149627985248ab7 0x1572293c4f30a4d 0x704495455d89ea))) (q (q (w 0x226044808c9257 0x7fa046c42f14c5 0x13bc2cd41ff836e 0xdbe17e836e8b37) (w 0xdaa1b6c2fd06d9 0x13ac28e436b85fa 0x1676277859c8a3b 0x8da2ccc4ef0b31)) (q (w 0x6d40ee42378372 0x101617f840483bb 0x100a200c2ff0801 0x6dc0fe440385fe) (w 0x77e0da81de83fb 0xc9a194c2fb0651 0x6ec26d432785f6 0x13660dd84d889b7)))) (q (q (q (w 0x24a226ec1bb09b9 0x3d44ea4929896a 0x233625d88cc92e7 0x24624eac4af08e9) (w 0x6e411a4919896a 0x27de17e8ac2846b 0x2a824c5c4b11315 0x12bc54c4a0385fa)) (q (w 0x29d617f8aac94c7 0x1234fc4b50d3d 0x17bc00245ed8bda 0x17962f280048bdf) (w 0x122f3c5e70009 0x186c0e240058bd2 0x186e30e81c48bd3 0x71230ec61f0389))) (q (q (w 0x198c18341c58c42 0xc1e33383068c3f 0x18322efc7210bbd 0x1ac4307460d8e1a) (w 0x188638286b48c1f 0x189a331c7050cd9 0x1c1431746278e0a 0x199e38386748c5f)) (q (w 0x186a2f2c7070bc9 0x1c1c30f461b8e0e 0x19b637b86b68c3f 0x179a315c6f70c55) (w 0x1bdc30e45e78dee 0x199637b86648c3b 0x1233ac6d70d71 0x1b5c0e240058dae))))) (q (q (q (q (w 0xc1e36b8306838b 0x17b233cc6a70cf1 0x1a9c33445ed8d4e 0x180e32986028cd3) (w 0x4a2f7c6530bdd 0x72400941bd837a 0x70e0e180128393 0x4a0dfc1bf0025)) (q (w 0x71c00941c18382 0x194e3cb8012838f 0x4a353c7d90025 0x1dd400946b18fc2) (w 0x1ade3f280128d6b 0x4a35cc7dd0025 0x2c0eb40138e56 0x3e00781d68017))) (q (q (w 0x136a008c01103ad 0xc0426c41d78602 0x136e18084dc89b3 0x13620ebc4e903ad) (w 0x13a426d44d989d2 0x137627884e489b7 0x2c42046c4f70119 0x12ec55544e5897e)) (q (w 0x1bde25f8ae88daf 0x200a382c997123d 0x13ec28a85c30c9e 0x160426a895f1492) (w 0xe5c29e47078ffa 0x232404387070af2 0x11443344707813a 0xc7c383470d88b2)))) (q (q (q (w 0x10645a580cb0fe2 0x2743fd8a770fe6 0x1c1e464830f0ffa 0x1ddc390c9ef0d85) (w 0x23241f8872b8936 0x2241e34775813a 0x1fc43cc83dd06e6 0xf0a3cbc4b90976)) (q (w 0x1e5c3ba47d9862e 0x1c1c464809d082a 0x1c1e46484850fea 0x171c0f482bb1255) (w 0x160419d89050a26 0x103c2158387037e 0xe5c02f8315081a 0x14f43fd809d133e))) (q (q (w 0x7a6383808709be 0x32c0e0833d0831 0x1c1e1b187148577 0x24aa2fec12b0bf9) (w 0x13842bf471584fe 0xc54217877583d2 0xbc42de47978ff6 0x263437c85d30fbb)) (q (w 0x1e5a3f0caed11d6 0x1e5e3fd83150852 0x1f96007800b0381 0x1e62464c8eb15a9) (w 0xfc439584bb1502 0x247e16282f88e57 0x1cac53649978532 0x1dd4395c7f50f2e)))))) (q (q (q (q (q (w 0x2a6e14c8aa68eeb 0x2a8620c80cb0b01 0xc3c3fd84990dc1 0x2aae0f4879709c2) (w 0x1e6406a80fb14f5 0x23ac53b84bb0892 0x17f43f6823f0fd6 0x1c4c38486450bf6)) (q (w 0x8942cf88050fea 0x1dd455584e10b0e 0x126c3bb8a0503d2 0x167c40285890ffe) (w 0x1e5c0f487751556 0x29ee47586548eeb 0x18e2395c72b0ee9 0x260421e46398bda))) (q (q (w 0x49c15847758b7e 0x1caa555c2c51303 0x2b42395c797090a 0x191413a479786e2) (w 0x2a0e2148a82955b 0x2ad62c0842b0b0d 0x1b5435189ef08e9 0x2ade3ff8b3906c6)) (q (w 0x2b0e55886d3140d 0x5dc3cc4ad586c6 0xf1c173806d15d3 0x11d42fe835d0fda) (w 0x2bb42fc86a31296 0xe22582c9ef0daa 0xf241e18b0d80b2 0x2b5458287f09623)))) (q (q (q (w 0x201455b84d30316 0x8943ff87f509aa 0x1ee43f84ab78b06 0x2adc56ac4b914ee) (w 0x10bc54187f50eee 0x120c24a84970852 0x2b0e56187fe956f 0xc5439581e9156d)) (q (w 0x3942f74ab78ff6 0x1af2582c17901d6 0xc5c4824b278be2 0x2cfe20487b89673) (w 0x2c22363c3f10d8d 0x152c2e7849b1372 0x7a60f487ff156e 0x161a5a0cabb1571))) (q (q (w 0x1a40534b4589aa 0x2d462f7868a969f 0x3c008800b1385 0x2d561f8858296a7) (w 0x7642884b57844a 0x126455b4b598a2a 0x5d20f4c1e9100a 0x152c58446198c32)) (q (w 0xaca5adc7ff1613 0x13c1b54b5d941a 0x1054226436b8a62 0xcdc1e480890202) (w 0x12ec3f8879907ba 0x12143fa8a770972 0x7a63958ab703d2 0x1c2432082b911d5))))) (q (q (q (q (w 0x10a424b89b90baa 0x20140f488010b16 0xae63fd8315092a 0xeca320c98d0ba9) (w 0xae4401472b862e 0x2ade57a85d48573 0x162c24b8b5f9372 0x20140f4880116c3)) (q (w 0x2d8e3fd8315092a 0x62c381865d1675 0x1fac14984d30b7a 0x1e6407d81070ea6) (w 0x2d8c53b84bb0892 0x120c3fa8429092e 0x20140f488010b16 0x145c3fd8315092a))) (q (q (w 0x197417c41078ffa 0x2d8e4a784729677 0x41a49fc93f154d 0x2012083c8030572) (w 0x2d8440142b996be 0x125440281e91002 0x1fd25afc7fb062a 0x3843ba4ad595aa)) (q (w 0x41c56a8b5e8eeb 0x1fec18a84830852 0x152c1b1869c820f 0x2d861fc872096bf) (w 0x15b42f94b658eee 0x1fac58e82b915da 0x112406a89ef0506 0xa2c3bb8b650fe6)))) (q (q (q (w 0x10bc21484950b8e 0xc5424187f5092e 0x41c0f488010ff6 0xae456a8a5e8573) (w 0xc5421784290906 0xbe2083c1070ff6 0x2d8c2ea42b994f6 0x2d6a2f9c2cb0256)) (q (w 0x15b42394a7b85a2 0xbe256ac5d50bfa 0xb8c3f64b63918a 0x2d9e2a486da96cb) (w 0x1572395c72b0889 0x2dae2a38b69842a 0xeec2718b6d8a7a 0x24125b7c4450f72))) (q (q (w 0x2a6c3a94b71866e 0x1cb438981af0cba 0x62c2c582d10baa 0x2dce070843c9537) (w 0x15c23bac2930ee9 0x2dde26a8b758b12 0x270a365c6690d95 0x3044e14b7980b2)) (q (w 0x1c2a5bdc449163e 0xb1415c470b8a96 0x2dfe2a8895696fb 0x2e060a581491385) (w 0xca25c1c54b0acd 0x2db25c2c5ef0ce2 0xfc42244b6d86fa 0x2e262c485c6970f))))))))) (q (q (q (q (q (q (q (q (w 0x162436d4b8b8516 0x2b560958ad4971b 0x41a5c7c12908e5 0x2a6c4024b9194da) (w 0x1fec24d89610eee 0x2e4e0f48801020e 0x200a5cac1290d85 0x2d4a5c8cb911726)) (q (w 0x1a1c2014b538ff6 0x1a1e1b184708807 0x132254ec3631539 0x24e421d84710756) (w 0x2bb436a897b1346 0x163c5644b9392be 0x1fb411787ea972f 0x2c8c3fb4b9985d6))) (q (q (w 0x2e4a5cec7f11737 0x3ec2244b9387f2 0x127c2508314973f 0x49403681889743) (w 0xfc418b8473076e 0x1e6407d8b9f0896 0xf5c2668ba3832e 0x2bb44d184650ea6)) (q (w 0x2e9636a89390d0a 0x1fc25d1c4c71745 0x200c4ec87f5174a 0x2e9e1f88470974b) (w 0x1a1449c8ba30999 0x2e8e57686d51346 0x2ea629e835d08e1 0x2eae04e84df07e2)))) (q (q (q (w 0x2e763fb8ba51739 0x2bda5d2c19d0ea5 0x152404388010b16 0x16f428b84d8975b) (w 0x2b2412782530ae6 0x17542a886690d76 0x2634231845d0ba2 0x2bb459186eb11aa)) (q (w 0x2e725d7c58b12be 0x2e7623684c30752 0x11125d8c18b0999 0x11c45d9c31707e2) (w 0x2ec45ce4bb59176 0x2e761eb86d51272 0x112c22280c50835 0xb407f81ea9763))) (q (q (w 0x2ee6198850a976f 0x112a5ddc309056d 0x2eec5d54bbd81f6 0x1b825ddc46d09be) (w 0x137c29e4bbf89be 0x170412b859a9783 0x1694204857e9787 0x2f0e5e185ba978b)) (q (w 0x16025e3c0ff0895 0x5c2f74bc98b4e 0x2f2e1db83b30092 0x10ec21f80b50809) (w 0x10145e5868a979b 0x2f3e21d843f016a 0x1a2404e8345060d 0x1fe421d8bcd07e2))))) (q (q (q (q (w 0x2725e6c8010fde 0x2f463fd8315081a 0x10025e9c1451385 0x2f562b985710176) (w 0xedc1d9804906dd 0xe6e1cd80a297af 0x2d0c08280fd15cd 0x2d0e18b844a95cf)) (q (w 0x2f425ecc5f10d99 0x51c2564bdb86ee 0x6444774bdd948e 0x2f7e198844491df) (w 0x1fec5df830b0139 0x2f8e5ef809c97c3 0xe0c184830b17b9 0x2d425eec411013a))) (q (q (w 0x15c42b98bd50176 0x140402085b703b6 0xc5c4e187eb09f6 0x11242228b1f01fe) (w 0x11543db87ef0d5e 0x2ee232875308ba 0x270c118804113f5 0x112c07f80fd0fd6)) (q (w 0x163c27d83170646 0x104c2b885770b6e 0x1fbc3fc80bb07e2 0x11943a987f50f6e) (w 0x23bc22540bb89ae 0x288c24983310eee 0x11943a988ef8ff6 0x2d0a5f2c9d91006)))) (q (q (q (w 0xd741c188bb15ce 0x145c2b385490a7a 0x20145f287fd09c6 0x1fbc3fc8529175e) (w 0x2e743fa89d90f6e 0x17dc34288031646 0x1b5449c84cd1562 0x28125d7c80107ae)) (q (w 0x3ec5784be58b16 0x1fd447789d897cf 0x2c8c2328753173a 0xf5c36a8939099a) (w 0x2ebc3ff8be5100a 0x200c576898d1002 0x23bc05d87fc91df 0x27644008baf0ffe))) (q (q (w 0x29244018b23173a 0x291a05dc95f0dd6 0xd743bb88ef828e 0xc5c3cc88bb0322) (w 0x11242228b9f15ce 0x24e426680bb0822 0x27641eb86d50d0a 0x11943a98b9d0fea)) (q (w 0x157205dc8031646 0x151c04382150612 0xbba5cec4df1782 0xd442864baf82d2) (w 0x68c3964be98a26 0x2f041cb82b68347 0xcf42254beb89be 0x18fe31f817497db)))))) (q (q (q (q (q (w 0xbe25f7c5490a79 0x15e415b48d991b2 0x3f407a89c297e3 0x2fd61f4872c97e7) (w 0xaba5fbc5610b79 0x16545bf452d8a5a 0x175c2ea8bf98b2e 0x2e9e1ae8ba697f7)) (q (w 0x2ff61c3800d0831 0x10ea5ffc0eb1405 0x16e42ea4c01863e 0x11c40978bfe9807) (w 0x1fda602c4730882 0x2d325c8c0bb1722 0x2d36576898d0912 0x2004603c8050b16))) (q (q (w 0x1ffc2a482b69813 0x15c426a8be50ba2 0xc2460487f507f2 0x2ec3fb83a91722) (w 0x26344af86eb0fe6 0x2014400858b15da 0x26e43624b919006 0x134c3fb46c58eee)) (q (w 0x2e440f48bf50176 0x2c6a604c0bb0fee 0x3024362c72d0d8a 0x2ec3fb88030912) (w 0x1ffa58dc5df0cba 0x2fd42694c0b8a96 0x237c3fe4bf583d2 0x12ac5578c08981b)))) (q (q (q (w 0x7a418583091636 0x2c6e05d87f71722 0x1b125c8c2050ab9 0x11e45df46c5955e) (w 0x14f2604c7fb173a 0x159a5c8c5471722 0x1fda607c3d10aa2 0x20042c580bb169a)) (q (w 0x2ec2608c803100a 0x2ec2609c30b069e 0xada60ac30b0662 0x126c0838c1509c6) (w 0x17443ff89b90a92 0x2bb44c68be50baa 0xea4400858b1822 0x1fdc58d88051006))) (q (q (w 0x1fdc5fa8c118176 0x3545c34c178176 0xc5c198864e9833 0x1044370844509aa) (w 0x193e18588030ff6 0x193c557caaf0955 0x305c36286551186 0x30440f483090616)) (q (w 0x2ec3fb8b1b1006 0x1b161f885748c9f 0x2d843f98c1309a5 0x127424387770fea) (w 0x1fdc32787fb12c2 0x2e5a58dc8010176 0x36c5014b618cd2 0x11d40ba83f707fe))))) (q (q (q (q (w 0x1e643a9812908e6 0x1edc3fc81a7035e 0x1a8c5cbc72d0316 0x1ddc3fa86d50bf2) (w 0x258424e8487068a 0x1fdc32787fb1636 0x2fd458dc8010176 0x2a045fac0bb0fee)) (q (w 0x11d2608c0bb0fee 0xfcc1fd861917fe 0x30443cc8b950252 0x1edc3fc8aed1346) (w 0x12743bb818b068a 0x7a45fa84870fea 0x193c05d87f71636 0x2ffe60c84729637))) (q (q (w 0x30443cc81290c32 0x1ddc0c58aed1346 0x2fd424387f5093a 0x1fcc32780bb0fee) (w 0x17c437a40bb9636 0x2c6e211859b0c9f 0x171c04f828b05f1 0x14fc0fc82ae97eb)) (q (w 0x1fb43f58549045e 0x27c17382eb15de 0x3046576894b0f32 0x305e248848d0629) (w 0x305c60dc51f14a9 0x1fec0cd8777091a 0x151c1d18b68983b 0x18c40ff4b698a7a)))) (q (q (q (w 0x4145f64c1f8c3a 0x308e082844a9843 0xf5c612c8f30999 0x3042614c7f7184f) (w 0x30a460e8c2b89c6 0x1fdc40080bb100a 0x2f5c33987c89853 0x1fac1178a34985b)) (q (w 0x28d617382eb0fda 0x1ddc617c19b184d 0x1fdc6148c318926 0x1b2c28e4c298fea) (w 0x30ce01881ea8d97 0x142a5ccc2e71731 0x255a619c50d1866 0x152c5664c35869a))) (q (q (w 0x2bb436a898d1272 0x2b3640283d70ffe 0x16242ef865d17e9 0x2bb44c6809f0baa) (w 0x30e6198844a986f 0x2b3261dc28b0b8d 0x1fd43fb8c291862 0x172c1408c32959b)) (q (w 0x1102614c50d1656 0x142a618c3fd01ca 0x147c5dc4c3d8a3e 0x30fe0848bec9773) (w 0x2952620c44f0991 0x2e2c17c4c43885e 0x1fb4622c2c70baa 0x11e43954c4785c6))))))) (q (q (q (q (q (q (w 0xf5c59e472b86ba 0x138c5b44c498fee 0x2b366248acc9897 0xc525bbcb770b85) (w 0xb1c17c4c498aaa 0x159c1a686ca989b 0x2dc03785e08d97 0xa22627c9d70c32)) (q (w 0xddc5624c51844a 0x315603580a498a7 0x834036806b15e5 0x3542a28179040a) (w 0xd5459b844b0a92 0x2952579c35106b2 0x201262bc30b06aa 0x306c40084e31822))) (q (q (w 0x1fd42418485020e 0x31663fd80bb159a 0xb4462dc5630bad 0x19ea62ec8eb0e12) (w 0x2f5c03780710bde 0x30c618f8c31076e 0x3545798abd0fd9 0x30c43f9844b0e56)) (q (w 0xd440c58c0f18ba 0x315c52a84d30a2a 0x1ddc40287b70fde 0x23ac36c84e30912) (w 0x1b5434a86850bf2 0x41c60d87fd1002 0x2b343fa8483090a 0x316429487fb0176)))) (q (q (q (w 0x17a431781fc95e7 0xb2c1b385311863 0x2d6c561854b05a6 0x1ddc40287b70ff2) (w 0x135c57686d10912 0x306c3fe88010ffe 0x1fd42418485020e 0xb4e3fd80bb159a)) (q (w 0xb4a59bc54b166d 0x2b343fa848715e6 0x257c375857085a7 0x13645cc8576959b) (w 0x30ac579c52909f2 0x1bac1af86690d76 0x1fbc3fc895f153e 0x2e4c227845307f2))) (q (q (w 0x30ae3cc880105a6 0x11cc190812f1405 0x30ac34a86a3180a 0x1edc3fc86d5153e) (w 0x2e4c227845307f2 0x1fdc40082d3100a 0x1d4c1f88b9e9857 0x30dc26a819d0aee)) (q (w 0x1bac3cc8c111732 0x2ec4008c5992be 0x30ac3f988050fee 0x30ac1eb8a089857) (w 0x28263fb88eb0d52 0x11025ffcbff02e9 0x280c19083d71796 0x13e426c8577016e))))) (q (q (q (q (w 0x1aec33583f90f6e 0x1fbc3fc835f0cd2 0x99e13385b09797 0x11c4229844f1795) (w 0x1a8c3758b9308e6 0x1b544af86850d2a 0x14a440082d307f2 0x2e8c3a94b938fee)) (q (w 0x13340c58b23033a 0x2e4c3f988eb0d52 0x2e4e3fb83d705a6 0x2e8e15080370241) (w 0x16b45a982a11749 0x159c28a85c30b96 0xada5e5c5490aae 0x2f2c61787770942))) (q (q (w 0x138c1eb86a9099a 0x23ac36c83a908da 0x1fdc5048b9305a6 0xc3c0834a098176) (w 0x1aec5794b938616 0xeac60286690f32 0x1edc3f787f907aa 0xeda1d5c3f908e2)) (q (w 0x178418c8441002e 0xeac2b385e916fe 0x15dc2c88593016e 0x1fe429e84d50ae2) (w 0x13460787b70fde 0xfe4238835d08e6 0x1a8c60d81070746 0x1a1434a895f0dd6)))) (q (q (q (w 0x145447586d90daa 0x20145c987fb14aa 0x20041698a090176 0x16441ea8a028633) (w 0x745f785d10ace 0xc7c22084ff0162 0xd7418c87fd09c6 0x1a8c524847308e2)) (q (w 0x257c36c87090d2a 0x295428a88eb0daa 0x2ec3db87f90ff6 0xfe44028a091726) (w 0x26218cc2d31002 0x6bc5548a8f00ae 0x140c2a0872d034e 0xea45368521067a))) (q (q (w 0xd4408383a3072e 0x2954169846d1762 0xc643f98b930ff6 0x16c204cca090176) (w 0xeae52f8525039a 0x29545d883510132 0x11b43fd83190fe6 0x28245c980bb05a6)) (q (w 0xfe424e88f08133 0x200416986d50d46 0x1dda18cc0991412 0x304c269849d172e) (w 0x17e43518b01068a 0x2004169846d0daa 0x282404c83190fe6 0x170c2c48a048133)))))) (q (q (q (q (q (w 0xb7416f8b528633 0xfe45da87f285bb 0x1b5454e86850d46 0x2643ff83631002) (w 0x17422a0c7f705a6 0x2b0c3848a9d0ad6 0xb4c1b1880111d6 0x201404c87ff0a96)) (q (w 0xc7c5d887f28ad7 0x25842b545b1862e 0x2ec28f85410ff6 0x2ec04c84dd1852) (w 0x13ec2af852e8ad7 0x1a1452486d10766 0x16c436a895f15da 0x2e4c2b587fd09ae))) (q (q (w 0x2643ff83630a82 0x26640082d308da 0x133a169c5030a79 0xfe46004541833a) (w 0xd44222456b8e3e 0x27942ea45b1813a 0x1c7c1638b648e3f 0xa2c14e8753033a)) (q (w 0x27965958c3291e3 0x2e72504c4110b61 0x2a3e3fe851f17b6 0x2ed2554c4170b0d) (w 0x1772579c67d128a 0xb7456e4b018a92 0x1664182851c85bb 0x2b7606e8174860b)))) (q (q (q (w 0x140c2bf854b1719 0x14541a888f707ae 0x111440287ff0752 0x2e361ce831496cb) (w 0xa743a984570a81 0x2e0e1eb8b828a83 0x159c3ff85491775 0x1b6435183d71706)) (q (w 0xea428a88eb0daa 0xeca5cbc7f70132 0x2e420183d3068e 0x2a742a789d5083e) (w 0x15245dd87ff06c6 0x1a8c2e185890ba2 0x23ac36a87090d0a 0x15a41d487ef0ff2))) (q (q (w 0x2e6c3fb80bb0132 0xa7c5d2454f972e 0xc2c2514b9b96a6 0x11b42928ba58612) (w 0x2ec54688050a9e 0xf5c17a84cc8a9f 0x153c5dac5890baa 0x23ac38486a90fee)) (q (w 0x15e45d4454f900a 0x152436a86a307e2 0x16242e8854b0ffe 0x2ea604c88eb0e12) (w 0x2ea404e83090945 0x1684236854b0ffe 0x153c2e185890ba2 0x23ac38480bb0132))))) (q (q (q (q (w 0xd7c334454f900a 0x10ec2388453089e 0x136c2bf86bb07e2 0x2ea626a85690a52) (w 0xf3c02280190cc1 0xee41f983fb07a6 0xd8c54e870713aa 0xc7c36a86a30d0a)) (q (w 0x1ffc5da8ba88e0f 0xc7c27d84ff0e0e 0x1c2434a86a31492 0x1b544af87fd0d52) (w 0x1fe428a8b9711d6 0x1fdc04c87b70fde 0x27562e180ba8e0f 0x310422982cf16fd))) (q (q (w 0x1fbc3fc83d71646 0x17442ea86a90f6e 0x1c2438389d50b12 0x20142a787f711d6) (w 0x10445048b648a9f 0x76c62787c88e0f 0x9dc1e7879908be 0x1334080875304ea)) (q (w 0xd143fe87eb0996 0x23c457389c317e6 0x1fe45ee809d17c6 0x17d440287b70fde) (w 0x112406a8b1f12be 0xa2c2e185890822 0x153c3fa87070b96 0x2643fb88eb0d52)))) (q (q (q (w 0x16242e88c0b0176 0x1fdc05d87070b86 0x2642a787f5100a 0x2a3a22fc8eb0e12) (w 0x199433b8bd7063e 0x2c8c6078c4108a6 0x1fbc3fc852907ae 0x1fd440287f70176)) (q (w 0x1b6435480990a9e 0x1fcc36a868511d6 0x1ffa383c51508be 0x1fdc28a87071706) (w 0x1c1e47586d9100a 0x23c618b831f1819 0x16242e885511859 0x2c8c62084530b86))) (q (q (w 0x2ec3f787f907ae 0x1aa42a788050fee 0x1b5434288eb0e12 0x1fcc38388f10a52) (w 0x2ea22fc09908be 0x23ac38488050632 0x117e22f87ff0e0e 0x2822a7c2cf0be1)) (q (w 0x26e401c81a900ce 0x1c1e150872d16a6 0x172a4eac1971629 0xb745804a098516) (w 0x1aa436c84cd0ace 0x1fdc1eb88eb151f 0x167c2e18515151a 0x117e05d845f0132)))))))) (q (q (q (q (q (q (q (w 0x15fa557caaf09a5 0x11b45574aa19542 0x7a41aa83091726 0x2a9a580c09908be) (w 0x12243bb88eb0caa 0x2c043fa84d30316 0x171c1458355100a 0x2ec04c845f03d2)) (q (w 0x2c045a687f4962b 0x117c4028b150b12 0x2c5626f8bb89603 0x1112557c34f155d) (w 0x7a418483a917e2 0x23ac38485d10a92 0x2abc22f80990b12 0x152c3ff83091726))) (q (q (w 0x162447587090ba2 0x2640f48b010b86 0x2abe40280bb08be 0x1aec22080d90bd9) (w 0x6426d875314ea 0x1fe427f84fb0e0e 0x1b41a287b70fde 0xecc1db83650ac2)) (q (w 0x1ff455787f311e2 0x15442a587ff1776 0x29242e885d50a92 0x1c2434286950d46) (w 0x1fd447586d512be 0x162440285690752 0x2c042e585c30b46 0x2ec04c845f03d2)))) (q (q (q (w 0x1ddc16587ec81b3 0x12042448b7b029e 0x2c72383c4110e56 0x7742f7824f01ce) (w 0x136c28080190c3a 0x2e74336862b0ffa 0xd7402486770cf6 0x23c41d983b717ae)) (q (w 0x152c3ff87070fe6 0x29242e885d50aa2 0x1b544af87090d0a 0x1fe406c846d11d6) (w 0x20142b487b70fde 0x172c14585c30b12 0x2ec04c845f1602 0x1c242b185d081b3))) (q (q (w 0x170c2c4880511d6 0x36606c80bb1602 0x1ddc2d883f10e41 0x170c24387f5093a) (w 0x117c05d80990b3e 0x2c9c26d45b181b2 0x292417c84fb059a 0xc7c475895f0caa)) (q (w 0x1edc3fc85b10fe6 0x171c14585150ad2 0x134c0c5851f0ffa 0x170c1aa849d0eee) (w 0x2ec04c81e90b3e 0x16c629480d908be 0x13842bf83f11539 0x121c3fa85b10ffe))))) (q (q (q (q (w 0x3642cf85c30a3e 0x2ec04c845f03d2 0x2ee1ae87d88133 0x2da206cc2cb15a9) (w 0xdf456883c30a06 0x2a6417a8b5a88bf 0x4940c28ae88b63 0x1a3421d83f10902)) (q (w 0x132c35986a9121a 0xf1c18b8afd00da 0x61604c87f10786 0x28ea315c3370a15) (w 0x17442988591009e 0x11c41e680ba8cdb 0x1a5435184c90876 0x1fc447586d50d52))) (q (q (w 0x19ee1fc80bb8132 0x1c1e036808915d1 0xca2390c3730629 0x17bc4fb86710606) (w 0x11cc00f804d0162 0x251421e843b08e2 0x7e26486a90d1a 0x2e1a058c215041d)) (q (w 0xd741c08a9f15ce 0x135c27d472b8cbe 0x25743ecc3170ffa 0x1f6422248f18786) (w 0x2a7c3ecc3f10f72 0x1ffc4fbc8f106ba 0x298c4af8a490e56 0x28ee40080990fe2)))) (q (q (q (w 0x1d4c10689731385 0x138c18a89290a8e 0x2c844ae832b00da 0x8363fd83c3078e) (w 0x2b2a494c5151475 0x138c1c5853d0a92 0x1fbc3fc895d041a 0x15bc58e420d8f6e)) (q (w 0x3545f984fb14f2 0x111422487fd062e 0xe0454f83f10f72 0xb8c3f5820d06ba) (w 0x2ffc1a481350fda 0x1ffc3958c37099a 0x145404c87f113ee 0x17e447586a91252))) (q (q (w 0x257c52486d50d46 0x164c4ab420d9002 0xce4483844a9253 0x8361068804920f) (w 0x2a7c58e856f09f5 0x1a7c1ae87eb0abe 0x304429e872b0506 0x172c145854b0ffe)) (q (w 0x1fc43dc84e30ffa 0x35422283170132 0x1fec52a842b0892 0x17442a4895f1492) (w 0x162440088eb0e12 0x836402820d0b86 0xc54215c5ab14bd 0xcac271853d0aaa)))))) (q (q (q (q (q (w 0xc5234fc3c312ba 0x11143bb832b093e 0x11c423a83f113de 0x1fec34f835d06e6) (w 0xd743ec84708d3f 0x30d454c472b91e2 0x1e643f58229032e 0xe2c2248b990506)) (q (w 0x15cc18a83f107ee 0x2ec426b832b0ae2 0x18ac2c485ab0ffa 0x1cac28a85c30b96) (w 0x1fec34f87ff09ba 0x1fc43db87ef0ff2 0x1a8c106846d0132 0x257c3758a490daa))) (q (q (w 0xc2c215420d9002 0xd7403c83ca8857 0x112c4ee8a9f17e6 0x1ee419b83f11762) (w 0x316234fc46d0fee 0x23ac35484cd032e 0x1fdc10683cd1002 0x1a5c234472b900a)) (q (w 0x2ec4193841d0cc6 0x13ec0108317068e 0x1ff426b87d989fa 0x20043f885150d3e) (w 0x1d4c219846d0b6a 0x17540cb809e8d3f 0x1ffa4eec5c30b12 0x257c524872b0d3e)))) (q (q (q (w 0x67440289dd0992 0x8341e686a9099a 0x1fdc04c88eb0e12 0xcdc2148bb08d3f) (w 0xeec562472b8f72 0x10ac6098bb1062a 0x27763fd872b09c6 0x14842258bb70a25)) (q (w 0x1f624fbc3370c56 0x2e643cc47d98866 0x170c2c48573032e 0x1ff426b87d90a2a) (w 0x27743ff84dd13ee 0x6743a985b51002 0x1324266869f0fe2 0x257c3548a490dd6))) (q (q (w 0x11b410683cd11d6 0x270a106c7f70132 0xdb234fc07f00f2 0x1cb23ecc7c90ce6) (w 0x2e6c068816700ce 0x5642e38a8d0eee 0x175c18a85890582 0x1fec4028c570ba2)) (q (w 0x2dda0acc18b024a 0x2f2c2b3853d0a2a 0xe34266865f02b2 0x14a43ec838b071e) (w 0xfe43f887ef0ff2 0x566026835d1002 0x197c0368b0511fd 0x1fc43db87ef078e))))) (q (q (q (q (w 0x15044f2438f8132 0x13ea3eccb370b96 0x170c2f08515064a 0x15c42bb8589016e) (w 0x9442ce48ff89ae 0x1b2a4eec5710aee 0x1ff43ec89dd0a56 0x1bc41c783cd11fe)) (q (w 0xd843e4866b060e 0x1fe40ac87ff09ba 0x16d404c87b70fde 0x1b64354844f08a6) (w 0x29242fc88eb0e12 0x115c3a9895f0dd6 0x11cc026835d0cf6 0xfe436a86a308e2))) (q (q (w 0x65c38d41599002 0x15041c7c7eb045e 0x15c42bb85890b8e 0x115c0ce84ca8d97) (w 0xb742ab85dc8e37 0x2bf41e448ff9736 0x8340ac87f293bb 0x1a7c39641598fee)) (q (w 0x2643f8837d0796 0xdc458588f0841b 0x14543548a49033a 0x23ac4af8753062a) (w 0x13744fb8bb90c56 0x104c203820d0ffe 0x1fec3f987b9066e 0x27de04c87f11002)))) (q (q (q (w 0x170a51dc7fb1445 0x28ec22f8a799886 0xdf43fd83c3065a 0x139451a879888bf) (w 0x120460b81250eee 0x2dca51ac37d0ff6 0x27c4d04aaf88ae 0x2634359865d17ea)) (q (w 0x1b4487409f8d56 0x27c07681790882 0x311c3f58a3507e2 0x197404c87f106fa) (w 0x1a3435985fb121a 0x3074355898d0d52 0x117c3fd880518ae 0x2643f889f70866))) (q (q (w 0x5643fa87f71002 0x7bc14081ea813f 0x147c1e585cb0052 0x1332140c32d1546) (w 0xa0451d809f183a 0x1fc41be845f079a 0x1fd44fb84330132 0x174204fc7f702b2)) (q (w 0x113c2a583d91252 0x1edc3f787f908a6 0x1aa436c87d90e12 0xa062d887ff11d6) (w 0x1374614851f1445 0x117c140880488bf 0x1fec4fb809f09ba 0x5643fa88010fee))))))) (q (q (q (q (q (w 0x104c15f8480813f 0xf1c02b89c3041e 0xd542e14281920e 0x276c51182bf8bb2) (w 0x14f42a382150502 0x1ffa140c7fb06fa 0x17ba18cc8050632 0x15dc3f580410462)) (q (w 0xfc407f8ae70ce2 0x84222844b064e 0x13ec27e8317068e 0x117e3f987b70fde) (w 0x16242b88be7170d 0x1d4c22f85150b86 0x1fcc26684c9033a 0x2b0c2a5866c8ce3))) (q (q (w 0x1c2404c87ef0ff2 0x1ffc57686d111d6 0x1aae5738a988cdb 0x187c1e2842306fe) (w 0x104c33785710d3e 0x1114225832707e2 0x13ec27e83170042 0x2643f887ef0ff2)) (q (w 0x257c3758a490fe6 0x243e51684448fb3 0x170c2c4857107e2 0x19b440287d90a2a) (w 0xf341ec83db0e5a 0x1aa452486eb0ce2 0x1ffc26b88eb12be 0x1fc43fd87f30502)))) (q (q (q (w 0xa0640087f50132 0xd442e185d914a9 0x14f456883c30616 0x28ea336c4e306fa) (w 0x85433689db057e 0x1fec1be853d0a8e 0xd7456142bf89c6 0x145427d83170786)) (q (w 0x2643f888050632 0x2924475870909ae 0xc6640087ff12be 0x5ea336c563151d) (w 0x19ac2f787990096 0xfd41fe84391732 0x19b42c485710ae6 0x14d451185230a9a))) (q (q (w 0xf241ae806d0a5e 0xc5c192831d0786 0x1fe43fd851509f6 0x2643f887b70fde) (w 0x292436a85f909ae 0x2bb4368895f0dd6 0x1144fd432591d6 0x186413b89d703b6)) (q (w 0x8a43cc80ed032e 0x15cc3f583fd1732 0x1624145829d0ae2 0x1d4c19285c30b96) (w 0x1fbc3fc83190e36 0x23ac35484d70f6e 0x1ffc4af86eb0bea 0xa0421982bf1002))))) (q (q (w 0x1fc43fa87fd09c6 0xe3c2b943198132 0x170c2e585890a82 0x1b2c21a84fb0a2a) (w 0xc641e684cd0992 0x257c3548a490dd6 0xafc3ff84d711d6 0x1ff427182810866)) (w 0x1fc40ac87f5013e 0x27e40087f70132 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80274013634694),(15,1182078346846622990121021069342246822857949218),(31,62871522074282909435568268),(40,770203506942501000),(67,1094505017351143598),(68,113810124980367),(70,16645005501),(76,11677712463),(78,1094503916161794222),(79,1121529363156025438),(88,1067455377946534026),(93,52591852244975067410915410),(108,7708172398800109287982643586490397),(131,123708749971630),(140,113811131588747),(169,981886983952629915),(170,1026944424327389391),(194,542280608802884806569345351767),(209,95668317446297),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,220458792681506),(227,95117554827398),(228,99515601338502),(235,194621209362531),(238,161631833481222),(239,161635054706694),(244,133605763907758),(245,819750800968704134),(246,1035927981128999046),(254,163831125205002),(255,163834346430474),(262,8670956111825212686430),(263,837765199746654346),(264,1053944578930204810),(267,129206173802669),(282,4206308038458818846738),(283,11289920815357093109778),(290,837769598330101906),(291,1089973376620331187),(292,1089973376486105234),(293,1089973376620322962),(307,1135041812513849533),(317,1099011914909294775),(347,8707921672962785788108),(348,51681073496096),(349,69823509818040105039192202),(350,3984965147615132581968),(361,8707921676811948867783),(366,9334903777295392841761),(386,921136196979833802676576763956),(387,14794739153262386675778),(403,12027664488512367419398),(404,12027736546106405347334),(437,7343049349592778218679346689310795),(438,12175328513094859710474),(439,12175328519691929477130),(461,62871706699349633019265160),(469,623997044361376266063024128200),(512,12470404365078758055954),(513,2312442308819152052944432278290450),(514,12470512453668838203410),(533,1139547610359300309),(559,33801217433529618160129730818282172633150678220833),(595,138553499271324),(596,7637843847213575487627),(620,194620672491619),(621,194621209395299),(622,16242262243),(624,15705358563),(625,16242229475),(626,10551929453568162258970),(644,133056142303399),(654,1621361843598311496),(658,128108541313192),(659,136355079848104),(662,94904698711896048877920306),(679,1842040973782655010),(681,307042076882518956593744773186),(684,8670987641972487217325),(685,130307833036972),(686,138554371571884),(693,34760417766588171598618703),(716,13724918087124272185396),(717,13724936101522781667380),(718,13724936103172250435636),(728,8633859921557219688536),(729,1135043461982617780),(738,16711983288),(751,3539038),(752,14351864145614343323654),(753,8486466158039661658246),(754,14499438098204019736582),(755,14647012050793696149510),(756,213311967100962),(757,34458075469069042502090770),(758,14942159955973048975366),(759,15089733908562725388294),(760,224856839192610),(761,37783211930970660580843549),(762,3449143),(763,3481969),(764,3514655),(765,3547451),(766,11585118278274758623261),(769,3350799),(774,3416349),(775,3514653),(776,3383583),(779,1117015865104793657),(780,423355959239458838),(781,216060746170402),(782,218259769425954),(783,14499591248083033849922),(784,3187043),(785,1589837196700745816),(786,247613398103517356857225396245),(787,3186983),(789,1044962122311327951),(791,3186987),(794,3186995),(795,963869287847886934),(796,11326598117525976858630),(797,3383607),(799,29319919473846179338600470),(800,229256563949628),(802,3547447),(803,3383611),(804,423371354281492506),(805,3039547),(807,205065629892642),(809,711649014735487006),(814,3547457),(815,7674777890848391307297),(816,2028448957264014187361744988487686),(817,3187015),(818,14647165200672710262850),(819,3219787),(820,14942313105852063088706),(821,15052993570294320398402),(825,3187019),(826,3285347),(828,3318091),(829,52592516341274169305661527),(830,3383631),(833,1612413468148555846),(834,3514703),(835,12765628835850292445263),(838,3383639),(840,12765570287404728147999),(842,3514711),(846,37782916783065481228140604),(847,932340790176391311),(849,3514715),(851,1035908187906162790),(853,64986182951343385610010712),(855,64987511220504433540210777),(856,1089951383434608754),(858,702641815480746012),(859,1116972981198831736),(860,1053922586415644778),(863,6715398535692872826968),(865,51683154083866),(866,1666447868389384242),(867,134156726853715),(871,3383659),(872,3416427),(873,3481963),(874,3506270),(875,3357640720225304567830),(877,563013732344332368),(878,968389382498762887),(879,59380607991888),(880,76171477315282266889027794),(881,3023201),(883,3121523),(884,3416435),(885,3449203),(891,396364600662482975),(894,3088737),(895,986403780672577675),(896,423388398255300637),(898,74961665921324610918760480),(899,708164270802527116120000036890),(901,563013732277141564),(902,122408203798455938494070850),(906,837771247530205330),(907,12322888965331752706122),(908,125358554308808),(910,11437373169657520209951),(911,563013729122713632),(912,8670996651920655474888),(917,1089998118048161999),(936,684627416971264024),(954,299616551824215101230518034457),(971,69521315265630145689002184),(988,127008023134415),(990,819735405792378934),(992,837749804301860922),(994,927821796849270862),(996,14315123807345938333762),(998,981864992377716826),(1000,8264852994036614611039),(1002,125903880405126),(1006,1693419988130267197),(1008,4612231017761222754398),(1010,8412526043962317013138),(1012,1135006073687965820),(1116,133605361377478),(1117,1504255607157899334),(1118,196819561537603),(1119,196819561537571),(1120,113813011112078),(1121,3383655),(1122,2629919),(1123,11843233051280771596310),(1124,544992186069614648),(1125,1117019166458323040),(1126,10551947470165694996502),(1127,708176663915671796788658708502),(1128,932357836364718222),(1129,932357836364963985),(1130,3449209),(1131,4464634531777025081376),(1132,4464634540573118103584),(1133,1008921229389275232),(1134,8264979067335235330075),(1135,1094503917638443206),(1136,13892706439),(1137,299612622926008835875686055961),(1138,1693419988130259032),(1139,8486484160886587252763),(1140,2892063),(1141,3383390),(1142,3088695),(1143,8966104026352293486731),(1144,7261635015195971207121345381752936),(1145,2891870),(1146,436900846807679008),(1147,1035946125889749192),(1148,4464634540025912688710),(1149,3481959),(1150,1914086473058533414),(1151,5132066197616582536104177335803937),(1152,544992735825428536),(1153,544999333499224152),(1154,9150625517433353994438),(1155,118211460325511),(1156,3984965150913935835206),(1157,1026937277300465809),(1158,3547423),(1159,9335079442423026958543),(1160,96722109052197495193927712),(1161,1058439931279917086),(1162,118210788794503),(1163,86441664500191847218667534),(1164,10551974509357457203214),(1165,123159933337695),(1166,123154966257695),(1167,1441184320109936669),(1168,1094477525801844870),(1169,1013423728900579470),(1170,1396182408629731366),(1171,118211527385238),(1173,837771247731761298),(1174,139104596893867),(1175,2629947),(1176,1139547611231568050),(1177,423370803921633306),(1178,963850593868234838),(1179,7674750867052342616200),(1180,3514721),(1181,2892097),(1182,3481935),(1183,1715940181263253533),(1184,119861130018911),(1185,8486285966769795088472),(1186,3383643),(1187,2892123),(1188,2842939),(1189,3416379),(1190,2580767),(1191,3121499),(1192,1008926723591340128),(1193,1134987379708313724),(1194,1008886590141939808),(1195,30226244885683271100694562),(1196,1026944424797151439),(1197,1139536065151492256),(1198,1040449725382910154),(1199,3440734),(1200,139103523578056),(1201,9335065931070697062478),(1202,119861130412127),(1203,139103590367388),(1204,123159664779359),(1205,1117021357562339383),(1206,1135024764445753439),(1207,117661569892447),(1208,7822338331537795268742),(1209,118211795427475),(1210,1445686270402904086),(1211,1414228693312036890),(1212,1292563883072208918),(1213,3449175),(1214,2810143),(1215,232759326963731751916523438102),(1216,11584825526706189361181),(1217,2547999),(1218,1117010367546572857),(1219,1139536064748880072),(1220,9150593984536427307062),(1221,29319698144468883111936022),(1222,3416445),(1223,8301854576270732017718),(1224,139104933011640),(1225,123155906289751),(1226,7933050325029493072014),(1227,11806461175166765604889),(1228,120410952876179),(1229,1062978718233223343),(1230,1139547611231699122),(1231,1094504467595583658),(1232,208923651973180),(1233,3416411),(1234,2842967),(1235,968388282987126926),(1236,139104933011688),(1237,117659422408799),(1238,125908443971679),(1239,113261375897695),(1240,8486484121853924925523),(1241,138548934582331),(1242,1035930179346415677),(1243,1089973374874959933),(1244,138550143320125),(1245,1117012564959494239),(1246,1612355193964904486),(1247,1117005967889727583),(1248,1117010365936238687),(1249,95667310641286),(1250,123159664902239),(1251,1035951070201561183),(1252,8633787858466026315806),(1253,8929278060856559296542),(1254,8634085096041432768608),(1255,73148646171804746002489439),(1256,125909115060319),(1257,16309330130),(1258,102816014934049),(1259,423355959239426062),(1260,1117010367009792089),(1262,7674777888649368051745),(1263,1040445877024571527),(1264,3383667),(1265,208915598762044),(1266,9187523510829667762350),(1267,932331993881960478),(1268,3121515),(1269,4612172466017593278524),(1270,3039543),(1271,95663618760731),(1272,3121529),(1273,4612231017761222754360),(1274,1445688469694595098),(1276,247607957310063223078268256262),(1277,30225580694789332557447174),(1278,9298275992726473170974),(1279,13651153631026661179442),(1280,136349642858551),(1281,2028466290842674116885172300431366),(1282,208915598835819),(1283,1630371791766306890),(1284,16712007737),(1285,1117005962520502327),(1286,3121467),(1287,1715904447336824858),(1288,1414199006430904346),(1289,129207784136843),(1290,1058466322848465038),(1291,129207784038539),(1292,1693419987257720888),(1293,123159128031327),(1294,1058469071358771295),(1295,34758794281953104350126106),(1296,13651108582383788974135),(1297,139103523528904),(1298,2213861520664204410902),(1299,186373932220450),(1300,123156980547679),(1301,8265073677015761117279),(1302,9335079442423026933959),(1303,1053965468711075935),(1304,11585073225236054728730),(1305,119858445164639),(1307,1950091627960090666),(1308,113811131719823),(1310,9298086821201158496334),(1311,1026944424797135008),(1312,1058466323049865370),(1313,1040445877025054862),(1314,118211393167510),(1315,1094495120404332698),(1316,3449191),(1317,1040449725315760270),(1318,125359426855112),(1319,968389382498336903),(1320,986406529518846102),(1321,125358487208136),(1322,9298280542513307353300),(1323,8412683686444298461334),(1324,968389382633021643),(1325,6420178558071242670094),(1326,833265998635532440),(1327,1121530463070748872),(1328,125908712800351),(1329,53332421574688),(1330,1117012568180719711),(1331,14430150806),(1332,1135044011537268948),(1333,981897980679020598),(1334,15101173920),(1335,125908444364895),(1336,117661569777759),(1337,117661570023519),(1338,2028466291749516060052333485178886),(1339,119861130149983),(1340,1135044011537268964),(1341,1053937978705690653),(1342,123159128162399),(1343,133605361377430),(1344,123706736386207),(1345,16309305557),(1346,133605831172309),(1347,1058466322915647686),(1348,4929207434120662326116637918027847),(1349,136905573867689),(1350,16712106153),(1351,8356979228115261837177315580952656),(1352,120410617782426),(1353,10551929440923711389721),(1354,2842911),(1355,544999332895195192),(1356,53332622901280),(1357,68008497545408809605685277),(1358,481936843282726991),(1359,53332421525578),(1360,9003105606939157643476),(1362,1099011915513651410),(1363,1441220603993653277),(1364,1094498968963268755),(1365,1414162721943052317),(1366,1950089428668399638),(1367,103366736668787293322403865),(1368,3473502),(1369,116004987035722),(1370,133605831123122),(1371,68727262134332),(1372,104576031423285595509874717),(1373,2842718),(1374,86441664356061815668711446),(1375,1040449725517127830),(1376,114363102093451),(1377,8633859921557286797386),(1379,1139539913509298381),(1380,222108060123170),(1381,8356662274358996439006875048493090),(1382,522480785271013458),(1383,1657384043413250121),(1384,8486466158589753508040),(1385,133604756594739),(1387,1292563883072307222),(1388,1612355193965133894),(1389,1657384043480358991),(1390,86441664338047417159204889),(1391,61057026490673648194666635),(1392,106389051217824415813804064),(1393,436900846807670816),(1394,8486285966768587128902),(1395,7932883661052659376161),(1396,86444616281004057234194446),(1397,3468397745861227175958),(1398,3407966),(1399,783695061887729694),(1400,95668115611681),(1401,124829523412063004404605002),(1402,3121246),(1403,68727262249054),(1404,8966176068551625236614),(1405,1585320401457242144),(1406,932340789974671393),(1407,1562802403320397856),(1409,4612172439626092617754),(1411,9187573049875947495624),(1412,68726658154556),(1414,1053962173263995023),(1415,29319919523413266318975007),(1416,8634058125577939419334),(1417,423386749323591750),(1418,9187573052624927908041),(1419,9039940519697608065112),(1420,423371354281426970),(1421,37481017459632091525709858),(1422,423369154989801494),(1423,14430126215),(1424,114363102478471),(1425,53332622901327),(1426,114905475432536),(1428,136905573720243),(1429,136904701657257),(1430,1121523315976364201),(1431,119861130453138),(1432,9003105606939157643475),(1433,8560329705974331457736),(1434,1040455772629418119),(1436,9150625517433353994311),(1437,238048294404128),(1438,53332622835743),(1439,1094501717474189519),(1440,3948026620171897790493),(1441,14429634631),(1442,133604757094499),(1443,71032878368518053767520456),(1444,62870046267194771252543623),(1445,581901340111485295569820836040),(1447,7674768860558251925646),(1448,12507189738243388162054),(1450,134156727500883),(1451,134156726722611),(1452,127006881423399),(1453,1053937978705690684),(1454,1715904447336759322),(1455,37782879889577333809078332),(1456,2454461274771351941361429457158178),(1457,157783945576480),(1459,1067421838949023824),(1460,138554237534410),(1461,9298226495469085360330),(1462,9298217483321558556876),(1463,623994928482856447640350613708),(1464,74961924238814036929142984),(1466,1666466560019808338),(1468,914326391666892934),(1470,423370804324204573),(1471,309517956739656724067249455138),(1472,986383986577334406),(1473,13577366647034503503951),(1474,2068998919981883390543564107759622),(1475,14429634643),(1476,16711614581),(1477,16711065657),(1478,125358554357960),(1479,12765570287405264789533),(1480,9298217483320551882939),(1481,15101239470),(1482,423388398255071261),(1485,75262458350038843097096225),(1486,9298253517067185111214),(1487,118211594150041),(1488,139103523373213),(1489,9187239745015581425809),(1490,138553499271369),(1491,1558361483170791515),(1493,7018315433057865028918591479332955),(1494,71637525682697013465915486),(1495,102266796621855),(1496,1089990971021230278),(1497,14429085767),(1500,1121523315976626377),(1502,118210788843673),(1503,623996742166823858302160109778),(1504,1094504467595583690),(1505,931043344219167655751412547668),(1506,1139544311555875029),(1507,118210789040281),(1508,1139544311555596466),(1510,465545327549641549699088304010208299548742),(1511,31243321877580584061201579937868077580969868541986),(1512,8966176086145489240238),(1513,8080457616942011859078),(1514,916177787583101432530488442964),(1515,6775141880085588885621298107613254),(1516,198468560125986),(1518,623995230714351888642495332491),(1519,127008023134409),(1520,76171477315286115515252910),(1522,1711436585998639211),(1524,127008761258150),(1525,8966180598543021719758),(1526,127008022642823),(1529,968369587665166474),(1531,1693419988130308152),(1532,309521584144417471845148147746),(1533,940872213253314431472340795426),(1534,65894353330339971014951115),(1537,14020088512499107201081),(1539,76170628656938791331586142),(1540,623996742166823858301556129966),(1543,1657393389329047629),(1545,1089990971021205705),(1546,1089998118048161993),(1547,125359024046237),(1548,14429085719),(1549,76171514204268464082419913),(1551,3911160132179350274058),(1552,127008022716551),(1553,118210788843655),(1554,53332622835744),(1555,53332622827552),(1558,3724368744495445259213762556098501381221564482),(1560,3689610052110486093834),(1561,8560329705972183711912),(1564,127008023060630),(1565,16712106041),(1566,1121523315976511686),(1567,127008022913159),(1568,12986944728738264948816),(1570,14020966784797604536352),(1572,9335119983616638746824),(1573,1135040162776793290),(1574,1441220604195176480),(1576,828762947891413043),(1577,1139539913509396685),(1578,515044717905901143068024848520),(1579,9298280542513038762185),(1581,208915598549052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25744838b790791 0x1ee42098159866e 0xafe0bc87988503 0x1cb218cc37d16d1) (w 0x112a192ca2307c6 0x1ee419b8159018a 0x1fcc4ec867a82b3 0x27c3fb8159071f)) (q (w 0x150640080990fe2 0x1b406a8187057d 0x27641fc801e830f 0x15041e6872b0fe6) (w 0x1fc43db87ef09f2 0x14a404f87f70132 0x312200fc8010fea 0x270c22488050816))) (q (q (w 0xcac02b8187175a 0xf1c29e85470cbe 0x1fc448387fb0786 0x1abc35541878132) (w 0x11c44e183f10892 0x241c0c3835d0702 0x1a8c2fc80990fe2 0x2b9c22541878daa)) (q (w 0x14f41dd8381057f 0xf3426685670a92 0x24e404c87f1030e 0xe3c55885f70daa) (w 0x7c3fe84e30a2e 0x200404f88030fee 0xcac5d8401f8fea 0x15c1e341878616)))) (q (q (q (w 0x15061c08547071f 0x138c1958bad0a79 0x1fc41be82810786 0x104c10642818132) (w 0x2643f883370f72 0x145c5b3853c8cdb 0xf3433687fd09c6 0x200c400858b0502)) (q (w 0xa0604c87f106fa 0x19b61be8a2d0785 0x249c22280c50419 0x20143368a230656) (w 0x2643f887fb0502 0xa0619683c2841b 0x276459281850fe5 0x27c04c87f106fa))) (q (q (w 0x7c04f820d0fee 0x2640ac87f0803f 0xd5404f8b70830b 0x7c26e862b030a) (w 0x6163fd80990fe2 0x288a106c67b0fe9 0x19c64ee866d865a 0x23ac3848be5100a)) (q (w 0x1fc43ff87fb1532 0x20043f9820d0132 0x19ee2c585d4841b 0x6144ec8b250419) (w 0x7c04f88030fee 0x83637e84ca830b 0x187c010866f064d 0xf6c1ec858d09fa))))) (q (q (q (q (w 0x1fe457289430a2e 0x29243fe80990fde 0xfc422646ab92be 0x1642388ae70d5f) (w 0x1b2e1e183c906ba 0xafa355c6ab0991 0x187a15fc3c306fe 0x1334193866f07b2)) (q (w 0x117e27e845f0042 0xf6c1ec858d16c1 0x1edc3f787f91286 0x1aaa37ec9d90992) (w 0x117a355c8eb0d52 0x1fbc3fc8ae50a2e 0x23ac35487fd0132 0x118c4af86eb1492))) (q (q (w 0x1aac232875308ba 0x23ac35486fd0866 0x1ffc0c287fd09ae 0x27c40187f7003e) (w 0xc2c252401f9002 0x6161ec8956813f 0x170222fc0ed02f1 0x21c5d546ab8aca)) (q (w 0x1c6e1ae83c68dfb 0x105454f872b8d3e 0x1b2c195809d07e2 0x1f66195809c8d97) (w 0x1b2c3fa82bf0822 0x1fc400f86d50d46 0x1cb41e684cb0132 0xafe3fb88f30992)))) (q (q (q (w 0x24a604e840f0629 0x1fec19d832d1386 0x147c494869e93b7 0xdcc4ed88df0792) (w 0x1fec26f8b9d0a82 0x27de1758af09253 0xf242af831709f5 0xf340cb8afd15de)) (q (w 0xfcc33486bb09b6 0x15a43f787f90176 0x132c04c87f10a52 0x292426483db07b2) (w 0xdf432f4a3592be 0xafc3f98a350fea 0x24a43fe84cb100a 0x23cc26483cd0e5a))) (q (q (w 0x2643f8801f0fee 0x281c3638470857f 0x1b3437a83048cbf 0xc1612c85670be2) (w 0x1b3633486f30b31 0x1fdc40282bf0b61 0xdcc5e042bf9006 0x2c545e28087062a)) (q (w 0x23fa2d8c4df0ff6 0x23cc26585c7151a 0x2cfc18a48ff8b3e 0x56439683df07c6) (w 0x86405149298ff6 0xd6420a85dd0d3e 0x297c2bf8b9b05ba 0x13842e385c3151a)))))) (q (q (q (q (q (w 0x62c1e681590e5a 0x1fec47984cb0992 0x23fc2cf80990fe2 0x1fdc00f8803057e) (w 0x5ec00d832885bb 0x17e407686f7026a 0x140c2e143298daa 0x1e6404183c9146b)) (q (w 0x15fc30f866f0652 0x1fe405d83f107e6 0xf641e6859f0fde 0x27dc3f584f907b6) (w 0x27543f684c90e5a 0x23cc26580990fe2 0x20c33683c88653 0xca43fa8baf0f32))) (q (q (w 0x1fc43fd89f713aa 0x1cb41e684cb0132 0x2c4a194c8f30992 0x1fd423c83c5062e) (w 0xfc4065869f0176 0xca4270857f0b02 0x23cc26483cd0e5a 0x167c47f82dd0fe6)) (q (w 0x2643f88803057e 0x56215fc01f0fee 0x1fc447984c9079a 0x2ea16ec7f70132) (w 0xca63f98be107e2 0x20c21f80eb0f31 0xf1c2f7866d862e 0x197c1ae83690786)))) (q (q (q (w 0xf6c2c4872d0cd6 0x13242e883cd07b2 0x1c2434a86a30da2 0x2bb41f983fb0d52) (w 0x152c05d88eb0daa 0x1fbc3fc83290ffe 0x2643f888050f6e 0xdf45ce43298fe6)) (q (w 0x75c1b58ac28cbf 0x16543e486210ce6 0x13242e883d907b6 0x2bb435487090da2) (w 0x197c3ff854b11d6 0x13e416e83290fea 0x2643f887ef0ff2 0xafc40285b50ad2))) (q (q (w 0x2d6a194c7f7003e 0xf3439686cb05e6 0x1be435184c90b82 0x298c47586d50d52) (w 0x1ff428b80990fe2 0x2f745e984ac86d7 0x1b7424083090616 0x19ce208837d013a)) (q (w 0x19cc2708b170afd 0x1fc41b587f50822 0x7c15f88050132 0x255a1b5c3290fee) (w 0x132436ec3d907b6 0x23ac1f985970d52 0x1fbc3fc80bb1286 0xc5c5e647ed8f6e))))) (q (q (q (q (w 0x13241e683d90786 0x1b542ca86a90d2a 0x1fd41be894311d6 0x23fe2b480990fe2) (w 0xaf42cb85950db9 0x23fc3ff854b1286 0x145c1b587f30fda 0x1fe440283290ffa)) (q (w 0x7c3fb87b70fde 0x2ce421d42bd857e 0x15fc55083f10616 0x237c19686fc8653) (w 0xca42c485bb0a2a 0x1ab4346894511aa 0x2643f887fb0d52 0x137c23685b50fe6))) (q (q (w 0x21c1b9853c8653 0x15044ee832d13b6 0xca426584c9079a 0xca604c87f109be) (w 0xf0c1e3866d14e9 0x157c297835d06d2 0x188437881d71786 0xf6c39687c9060e)) (q (w 0x1b4426483cd07b2 0xfcc35486f90d2a 0x2ec47586d515da 0x1fbc3fc83290ffe) (w 0x13e42e785690f6e 0x2ee3f980990fe2 0xcb446f83550785 0x137c1be8c5317a2)))) (q (q (q (w 0x13241e6867083af 0x2ec3fa88f30996 0x2643f887fb05ba 0x7c15e82bf0fee) (w 0x132c4fb86be8177 0x2ec3fe851711e6 0x1b3205dc7f7057e 0x1744182825907b2)) (q (w 0x147c559809c857b 0xe043fa89db11be 0x2e7432f835d06e6 0x1b6438482bc857f) (w 0x1ffc2a58b5b11d6 0x1edc3f787f9057e 0x113c22984f90ad2 0x200c40289290fe6))) (q (q (w 0x11ca15ec0990fe2 0x193c2cc42bf970e 0x174412c842305bb 0x96421186cc860b) (w 0xca61a883c2860f 0x270c1b5c381078d 0x40c224465f8d3e 0x197c396466d882a)) (q (w 0x15fa338c3cd120e 0xc1c2e846bf8b42 0x1f6422243078bae 0x1fec48586ca8dfb) (w 0x102433884cd0e5a 0x1b5435186fd082a 0x1fc43f986730fea 0x19c600f87f70132))))))) (q (q (q (q (q (q (w 0xd741be8a9f0fe9 0x13ec18b84350786 0x19a42af86bb09b6 0x1fe41e683d9060e) (w 0x113c22985290fde 0xf24197865e8ce7 0x106232fc69f07c6 0x1fec32f809d160e)) (q (w 0x1b2e23680990fe2 0x1e6406680f30235 0xe40cd81970eee 0x2b423ecc72d0316) (w 0x2a7c18a835d07be 0x1f6404e83f1081e 0x1fc439687fb0d96 0xf7c5e846cb8132))) (q (q (w 0xdf434f865f078e 0x105c3ec809c8fdb 0x1cb436587f50fda 0x1c245248673099a) (w 0x200c2b488eb12be 0x10cc04c87f10ffa 0x120204ec4570ea6 0x19c2339c417029a)) (q (w 0x201415e88f3013a 0x2763fb801f0176 0x23ac5ad87090609 0x201404e87ff0a96) (w 0x7c2b487b70ff2 0x2cc4552409d8176 0x167c26f85b103ae 0x248412082ee83af)))) (q (q (q (w 0x1a7c03f80830b06 0x1a8c238872d07e2 0x1fd404c87f10daa 0xf241ae837d0702) (w 0x297c1a883550786 0x2643f887fb03ae 0x7c04e859f0b86 0x24a43f840839006)) (q (w 0x77a0ebc01f0132 0x93c13a827301de 0x19a433585f10c5a 0x17d426383d905f2) (w 0x23ac4af8655151e 0xa2c3db87ef0ff2 0x113c22985c30a2a 0x115c3a9829d0fd6))) (q (q (w 0x75c3f98a8d0b8e 0x167c05d87f709f2 0x75e401801f013a 0xd7423c84710fe9) (w 0x1a8c396869f078a 0xfc404c87f10daa 0xd542bf85810196 0x75c52f84e106a2)) (q (w 0x2742cf85c30106 0x20e00f87fb1006 0xf3407d8b3d0f31 0x1d4c19b81590896) (w 0x1fc42da89d908ca 0x23cc338409d8132 0x1fdc05d808308aa 0x159c1ec8aca82b3))))) (q (q (q (q (w 0x1ffc2a588eb0db2 0x1fbc3fc880502b2 0x1ff428b84630f6e 0x20c3fb80bb013a) (w 0x75e1b988d082b3 0x1fec32f869f062a 0x102420a872d057b 0xbbe04c87f10dfa)) (q (w 0xc9a182cb9f15e1 0x14ac57284fd0042 0x19bc18283f108e2 0x13342b3854d0c3e) (w 0x1ff428b87ef0ff2 0x1a8c47586d90d52 0x2644af8a490daa 0x5e40ed8072860b))) (q (q (w 0x1e643f5804109fe 0x35407f8bf3062e 0x14ae2248445173e 0xfc420a872b08e1) (w 0x1cb433586030a56 0xc141e684c707b2 0x145c22a87ef0ff2 0x11743fe82ef0ffe)) (q (w 0x1b5435185f908c6 0x11943a9895f1492 0x2643f885b513b2 0x28b445c409d813a) (w 0x2743fa42ef8ff6 0x16d44ec815905de 0x2643f880bb0106 0x112200fc01f0fee)))) (q (q (q (w 0xc245a34083882a 0x257458683c8813b 0x3b446640bb866e 0xbbe1958b1082b3) (w 0x97412243058612 0x14ae2c48582898f 0x170a2d8c39714a5 0x19a437946038a3e)) (q (w 0x19be1a584fa8cbf 0x2892338c33b0795 0x7ec29a46cb845e 0x112c06287b88dfb) (w 0x30455f472b866e 0xfc43dc47b78192 0x1fb637c85ba8fb3 0x172a311c623099d))) (q (q (w 0x30f23fcc5210542 0x5243cc47fd865a 0x1b4092870702ee 0x23461cf83148e0f) (w 0x133a479c56109f5 0x257c49c88d50d56 0xcbc1e446ab8daa 0x24a61fc843c91ff)) (q (w 0x270a4a1c3f90875 0x55426949d586fe 0x1fc44edcb9313b3 0x7c0d687fb0132) (w 0xcac20a844493bb 0x28b63848bfa93ef 0x28ee23889a50881 0x7a4eec9dd0e59)))))) (q (q (q (q (q (w 0x1fec04c87f113b6 0x200c28a8a5493b7 0x14f43ff8be511e2 0x257c5768a49131a) (w 0x15a427183a3100a 0x2774255839712ba 0x7c3fd8b9302aa 0x2952478c0990fe2)) (q (w 0x2d6c54d880305a6 0x2b441e183a30ad2 0x55425583970612 0x2643f887fb1726) (w 0x1ddc40289db1372 0xb4e4ee801f11e2 0x296a478cc071005 0x294403680d502fe))) (q (q (w 0x55419583c90786 0x1fec04c87f11726 0x7c24281070316 0x138c18c8a7a82ff) (w 0x1fc42b489dd0eee 0x276e40282d30132 0x15a44ed8c1b11e1 0x1fec5c98485020e)) (q (w 0x12aa169c01f05a6 0x7a418489dd1726 0x23c600f82d31002 0x2e4c0aa84d302fe) (w 0x7c04c87f10ff6 0x15e4383848082ff 0xd442ef85c3121a 0xdf45b683c3078e)))) (q (q (q (w 0x554269818b0612 0x7a447887fb1726 0x200404c87f1003e 0x1ddc4028a7b05a6) (w 0x2a24572470793ba 0xc246048b6d09aa 0xb4c40088f103d2 0x7c04c87f11726)) (q (w 0x1c1c401817f0fe6 0x27743bb880514f6 0x1044195844482ff 0x1b40c18ae885a7) (w 0x27bc23a835d078e 0x12743bb84d30316 0x1fc43fd8b9302aa 0x1a8c0bf801f0132))) (q (q (w 0x1fd42ef86d5121a 0x7e00f817f090e 0x11ca04cc5ad0b8d 0x137c482417f8256) (w 0x1c1e0e8855c8307 0x3140de48f18b66 0x2043f549db805a 0x27be1eb880a93bb)) (q (w 0x56c1c984250c49 0x4fc3de462582ba 0x11341e08480827f 0xa6440e43c18826) (w 0x119407d875494a3 0x296e261881d1312 0x175a53dc4df0a8d 0x11fc1e54a898596))))) (q (q (q (q (w 0x112a23fca4f0672 0x146c5bf4a8f8672 0x4fe0a0813e9537 0x2a8e09681310bdd) (w 0x2ace14b82cf05f1 0xb3c17c82570ba9 0x4bc09985ec957f 0x126c24b83149587)) (q (w 0xb0c14a82f8958b 0x2b2e1b988d2852b 0x2054008800f0f79 0x1fac042872e95a3) (w 0x2b96063858295ab 0x1faa568c00b15a1 0x22c1e54ae785da 0x14262b4850895d3))) (q (q (w 0x10ea577c3950711 0x2f0a4d2c477134a 0x2054568465f8cbe 0x7dc1ac803e95a3) (w 0x7c40f6403f8156 0x2f0426f8b6a83db 0x1ef44908aa895e3 0x8ec2d185809243)) (q (w 0x1b1e3638a0695fb 0x2c060608ac10f79 0x1f42582c32d0629 0x7e45ae4a2b9456) (w 0x1f42585c5430baa 0xcdc1e5805513ce 0x12d450d89c50f6e 0x14f449388d08f6f)))) (q (q (q (w 0x89450748d1950e 0x2dbc2a485830bae 0x76411149e78a86 0x230c2808a29141f) (w 0x278c5418709139e 0xb2c4f38a2f09c2 0xefc0a7805b0f3a 0x1dc44e387d1062e)) (q (w 0x3042228b1f0f6a 0x288c60b81250f6e 0x11243d38481085e 0x286c48d8315080e) (w 0x286c52c89d1138a 0x27144e88315080e 0x286c1ef83e31236 0x279e06087d08f6f))) (q (q (w 0x25744e8842f14bd 0x242252cc9c51436 0x135c4fe88f9098a 0x1ec2262c7b30a2e) (w 0x152c27084c51506 0x702262c5cf0a52 0x138c2c180790182 0x2db421783c70902)) (q (w 0x246c2e784c5145e 0x286c4ae89c70f4e 0x296418b89c50f6e 0x27142228b1f0892) (w 0x246c51187b50f6e 0xf12262c9d1062a 0x23e619c8a4f004e 0x286c26288d31451)))))))) (q (q (q (q (q (q (q (w 0x1e44f38480898b 0x1314195844d078a 0x246c50d89c511f2 0x1e41e3444d8f6e) (w 0xf12262c7b71436 0x113247cc33900fe 0x11364e2891b0826 0x23e422684c50fa1)) (q (w 0x11363db8a1b138a 0x131619c807f0791 0x1edc1e480851451 0x286c19587b79436) (w 0x11144e248f9938a 0x274447c8a22949f 0xb443b848f99236 0x2a144e78c1713d6))) (q (q (w 0xcac4e384e1062a 0xd744e289d1066e 0x152c50d891b06e2 0x287451788f90f6a) (w 0x2952226c7b7089a 0x16242e443ab8756 0xc541cf85408f6f 0x274419c832b0fa2)) (q (w 0x287450d853d138a 0x9c02b87d08a83 0x151c2a088d10796 0x104c208840709c6) (w 0x27144e88a1d121e 0x19da02bc91b1436 0x27b413b45418c3a 0x172c2c4828b0ae2)))) (q (q (q (w 0x113439348d18b86 0x11144ed844a889b 0x286c3dc89c491f3 0x13842c48b0a921f) (w 0x20a42c385830596 0x1e143e8814d018e 0x223c1ce8c171582 0x2a441d18a23024a)) (q (w 0x113425a89d106e2 0x293c1958339121e 0x53648d89c51436 0x150c41485491605) (w 0x8943e8805b029e 0x160c09287850182 0x291c447848d0892 0x243c50e8057085e))) (q (q (w 0x53418a891b0672 0x271450d8a4f0656 0x15e22684b513a2 0xc5402b84e11505) (w 0xcac48789d1029a 0x15e4e28a1b149e 0x20a4165854b13d5 0x223c4e389cf145e)) (q (w 0x28a20a6c44d096a 0x12041ae814d05ca 0x123422487850182 0x12d419589d11446) (w 0x1f444878057089a 0x246c50d8a4f0672 0x10bc2e4414d938a 0x1754165878494b3))))) (q (q (q (q (w 0x288c4478b03891a 0x246c4e28a1b0656 0x263422684b513a2 0x273c28a84fb0d82) (w 0x271c527831700ae 0x296652c8b89121e 0x2c2e093848d0f09 0x1e144f1818f127d)) (q (w 0x223c48d848d1366 0x2964145844d096a 0x286c527832b1446 0x28bc4e8891b138a) (w 0x2f541158a26945f 0xb2c2fd89e10562 0x2c0c3c287130e12 0x246c2368993091a))) (q (q (w 0x113425a87cf1106 0x28bc446858b083a 0x223c37f88291616 0x273c0a6837f1446) (w 0x243c4e3891b13a2 0x271450d8a4f0656 0x113425a80571116 0x112402d89e6829b)) (q (w 0x53450e85470902 0x271452783391236 0x243c02b84e31436 0xdc4469873a80af) (w 0x293c1958057062a 0x286c48d89d1138a 0x15e514844d096a 0xc5450d83df0e75)))) (q (q (q (w 0x246c4e28057080e 0x53622684b513a2 0x5344838a2b078d 0x246c02b84131436) (w 0x9c515414d938a 0x534195844b0796 0x271402b84131436 0x236c18a414d9236)) (q (w 0x274402b840706e2 0x5344e2844d096a 0x1f444838a1b1236 0x104c50d814d06fe) (w 0x15e4e2891b00ae 0xb140a6c28f1449 0x536112814c889b 0x2e323e8c0c30381))) (q (q (w 0x236e1a784810852 0x161c2bf825f0489 0x246e57783c8921f 0x16f24c9c2ed00ad) (w 0x10442c349c591aa 0x15fc12f8586938f 0x9142c349cf8822 0x31524e7c411139e)) (q (w 0x7c40f549d183a2 0x1d7a4f3c50b0a26 0x264c3fa4a1b833a 0x289e066811c943b) (w 0x287650e84af0fed 0xcc44f34a299326 0x28be4c987f69457 0x2c62a380b10a79)))))) (q (q (q (q (q (w 0x28bc25989930fe1 0x296619b8512949f 0x25a2044c08900ad 0x15c52780890202) (w 0x2260448a4e95df 0x2240a483c112d1 0x2bbc02b8a4f1452 0x47420380d28113)) (q (w 0xa2c1478751173e 0xf040cd8a1e8783 0x70c0e489cf0d62 0x7263de87c10d6a) (w 0x264c0e4847f0fe1 0xb9c1758a2f0966 0x6240a58143024a 0x50e02b80891452))) (q (q (w 0x1fca0e4c3170a01 0x28bc25889930286 0x12c44c987f28287 0x236c1e343c1945e) (w 0x2654240447f8796 0x4144e1837f0296 0x236e19883148d6b 0x50c1e086b50fe1)) (q (w 0x12cc514899300ae 0x1fca0a1c089145e 0x50c0a481890202 0x28a44c980570112) (w 0x28ca044ca2f0962 0x1fdc02b89931702 0xe8c25241439326 0x135c2b841498bba)))) (q (q (q (w 0x5f454781428d6b 0x15d20a1c08900ae 0x15242a1417d845e 0x264c396496986ba) (w 0x278c15e87fe932b 0x26e422484070826 0x201449f88050fea 0x264c4ca819f0eee)) (q (w 0x60451784af0316 0xf2a15ec0570112 0xdfc3bbc3c714ae 0x11242098a8f0ea2) (w 0xa3c0d1875f0eca 0x264c02b8181057a 0x22651784af0112 0x1faa0d1c39d07dd))) (q (q (w 0x15c17580891326 0xaf637485748113 0xf144c987fb0649 0x50c1bf84810886) (w 0x270c4c98a1d0112 0x15c4c98101020a 0x41611782728113 0x11243bb841313a9)) (q (w 0x1fec2578a8f0fea 0x2264c980890fee 0x13c4279862b1125 0xc9619b844a8287) (w 0x15d618084e913f5 0x112a3a8c2c70f81 0x984151477786a2 0x99a3fbc5c7151a))))) (q (q (q (q (w 0x22453e42678bb6 0xac28940899326 0x264c51c40298052 0x15e02b8089149e) (w 0x226184892705dd 0x174a02bc0570781 0xb2415742ef93e2 0x162c44042c9844e)) (q (w 0x8bc22643c190fa 0x176e1a88342889b 0x1fee53b82ed1281 0x1f942ab82db0bb9) (w 0x170c495825b09e6 0x15fc06585c7151a 0x151a16dc59f0b02 0x7a1ccc53f0732))) (q (q (w 0xf5c39a47ff935e 0x264e076843c900b 0x81429f82e5010d 0x171c12d87e51256) (w 0x32c2e184f3151a 0x1ffa043c5810afe 0x2db4173899585ca 0x15fc065892b1542)) (q (w 0x15c00f49b98b02 0x1ddc151811309a6 0xc2c4dc835505ca 0x81416d8399010e) (w 0x171c12d87e51256 0x32c2e184f3151a 0x177a043c5810afe 0x18ca102c2c7146e)))) (q (q (q (w 0x1ac24dcc1fd0bda 0x270e44d800f0016 0x11ee23d84290835 0x1eac005800f0ca5) (w 0x16f24eac7ab0022 0x145c4e242ef85de 0x9f415249c58e1e 0xcfa4f8c1ef04b6)) (q (w 0x137c2894a1d97d2 0x28be26f850c9453 0x156a01ac0350235 0x14fa2adc5dd0746) (w 0xeca519c2030aae 0x102c18a4a3786c6 0x28e651e885a8817 0x28f63a4858b0e89))) (q (q (w 0x1772527ca6d0955 0x135c40b4a578b3e 0xd941af8a7494ef 0x2bbe2c48b5494fb) (w 0x2c0e184830b0955 0x2c2e2248b1f0215 0xf9e1f383e90629 0x46a586c21513a9)) (q (w 0x198c2f44b118072 0x2c5e28184449627 0x11d2592c6eb0aed 0x26343474b2786c6) (w 0x2ec400483408d1f 0x152c36f4b318836 0x21c59485808dbf 0x9ec0434b378a6e))))))) (q (q (q (q (q (q (w 0x34058427b89be 0x27540f181e1048a 0x15fc2c385a315f2 0x7843cc4b3989be) (w 0x14842864b3f93aa 0xdcc1d18bc0968f 0x2d4e1058798969b 0x149c6194b558a8e)) (q (w 0xc525adc1cb0406 0xcb45a68b5d9506 0xcfa5a6c4df0f56 0x83c0f08be90892) (w 0x17c5a684df13aa 0x30cc1a88b5a96c3 0x30c5b081cb0406 0x24065823d0482))) (q (q (w 0xba41074b5b89be 0x9142938b618396 0xaec3708aa10b4e 0x2ccc3d58387061e) (w 0x2d6c3298335067a 0xaee26f8b4d00be 0x2d964ea82030f31 0x15fc2d4824516c2)) (q (w 0xaec1bb8315081a 0x1eac5ad8653066a 0x244a15dc05f09be 0x106215dc2bb054e) (w 0x194a489c33f0012 0x244a5adc33d082a 0x194a5b0c31506ee 0xc2419a82b7082e)))) (q (q (q (w 0x161c55a8b5b16c2 0x1eac29c805f0576 0x194a15dcb4d09be 0x2ff45b3c4170706) (w 0x97c2ab8b3e96d7 0x2dac2bf85870dc2 0xc2c198833517d2 0xe6429f8b4d0f56)) (q (w 0x2d7259fc4df0576 0x2cfc26f87ab0732 0x2f1457842bb8576 0x2d5259fc4df061e) (w 0x1b825aac4df0576 0x1eac5ad8b3f1892 0x2cfe15d8bc109be 0xc5448985550dc1))) (q (q (w 0xc3c578491389be 0xf541e8865e96bb 0x1a342fb86f90ace 0x1d3422d843b0d26) (w 0x7d41f8842d023e 0x173c2d285270afe 0xbc489841d16ba 0x2ccc19f8515004a)) (q (w 0x12e45aa8b3f0f46 0x1ea43cf87ab0f4a 0x1e8418b84df0ad2 0x2f042a487b3169a) (w 0x16942ae443b8576 0x17de187840d0afe 0xe7c32fc0a50e4d 0x942fb8315074e))))) (q (q (q (q (w 0x2d343d5833f0052 0xaec2a38bc1042a 0x2cfa014c43b09be 0x10ec0148a4700b6) (w 0xa626f82bb0a8e 0x105c2bf85d90dc1 0x1d3422d8774867f 0xfc44ed80bf023e)) (q (w 0x1e6c05882430b0e 0x27540f781e303c2 0x151c5e082150b4e 0x2a84578858909be) (w 0x25bc5aa8653067e 0xcd41a98be90f46 0xa4184830b0662 0x1eac3d982bb1782))) (q (q (w 0x2bc2014cb4d09be 0x2d34184833516d6 0x2c3215dc0290b42 0x2ccc1cc8bc10a42) (w 0x2d6c15d831516c2 0x16845a684df0f56 0x2ce215dc0290b46 0x2754290850d0062)) (q (w 0xa426f8bc1042a 0x78457c820e866b 0x2754290850d0062 0x194a19fc02909be) (w 0x143461980310482 0xe641cb8334873f 0x168c2d087ab062a 0x174219ac4df0052)))) (q (q (q (w 0x14fc47585490e12 0x137c0e5839f0406 0xcfc2ae853e873f 0x147c198896f073e) (w 0xaec2c383350612 0x2d3426f85890b46 0x21a15dc7b50052 0x137c19ac5810472)) (q (w 0x32c5948244867f 0xe7e26f857f0b02 0xcfc1cf823f010d 0xa426f82bb0b02) (w 0x155c496899e8577 0x160411c8b2d13aa 0xcfe26f859f05b6 0x81c29f8b370a8d))) (q (q (w 0x137c014833f0576 0xd3c1a9865e873f 0x14c1cf85a1062a 0x275410385470732) (w 0x285c3d58239165a 0x137c014833f0576 0x10ee17289e4873f 0x2be41cc83150a3e)) (q (w 0x1eac2d085a3048a 0xaec006800709be 0x21c1cf8029067e 0xe7e01484df073e) (w 0xe6418a833116d5 0x1c5a687ab0a8e 0x161c014833f0576 0x2d4c26f839f156a)))))) (q (q (q (q (q (w 0xa6014833f0576 0x169c293830915e1 0x8e42c085a30577 0x82c10389e713aa) (w 0x144c0f8800700be 0x81e01488df09be 0x83c06581e70ca5 0x168c57e857f0b02)) (q (w 0x194c0f3820e8473 0x15fc2c080cb0476 0x275411c82bb0477 0x144c0f882150a72) (w 0x81c01488df09be 0x794171820e8577 0x235414885bc873f 0x1e944a084710d42))) (q (q (w 0x79c3298b67082a 0xfc41cf879b0f32 0x16242d485a70dc2 0x74411c823b0f66) (w 0x145426f85130f56 0xd74103802911be 0x7c45b282bb1782 0xa446f84df0a26)) (q (w 0x285c029865e840f 0xd643cc81e70ca6 0x7c419f852706aa 0x151c01488df0a26) (w 0x91211cc4df040e 0x1e640e881e505ca 0xc2c2d985810477 0x237c28981f10a4e)))) (q (q (q (w 0xe642ae81d10052 0x137c103853f0472 0xc5411d8ab48577 0x1eac2ae82bb0a3e) (w 0x14fc014851311be 0x8e426f82070732 0xc2c2d081828473 0xaee28f83148477)) (q (w 0x27542ab823b0dc2 0x1eac065823d0afe 0xa446f851303e2 0x137c10383990a7e) (w 0x155c2d942398472 0x169c2ae423b93aa 0xc5428f823b03a2 0xe6411c8581156a))) (q (q (w 0x144c0f882070a7e 0x1eac26f802911be 0x81e1be83c68053 0x8e61f28085078d) (w 0x8ee26b88fd1561 0xcfe40e845b0ea9 0x1d821cfc3550a4d 0x223222dc45508b6)) (q (w 0x115e22d876d08ae 0x116e43184650eb9 0x97c2bd80cb0491 0xc2c18783ec8493) (w 0x115c22d886e8b4f 0x11141a888f688af 0x15062a0836c88b7 0x1e8a2d4c3570079))))) (q (q (q (q (w 0xa43d845f781fe 0x1a4e0c68adc8cbf 0x1a8622283510b95 0x1c9a1a9c3530079) (w 0x33c0914775923a 0x3cc07b87bc91fb 0x247621987fa9227 0x11ea133c42f04cd)) (q (w 0x21434f447b8192 0x3e607c89128d3f 0x1f92348c4bb0d21 0x12fc4c947e58022) (w 0x24a625b89289227 0x2e3a4c9c4b91571 0x12c462049e58976 0x245e25d89169573))) (q (q (w 0x1b5222fc4bf08bd 0x6ec2ba4add896a 0x1b864e986e08aeb 0x10aa201c2ff0805) (w 0x13bc366442b8626 0x15ae25c856a8d9b 0x11324dcc1b71371 0xc243cb444d8332)) (q (w 0x2be62768b7e8f2f 0x28ea4d2c4b71349 0x13ac54d4a3b896e 0x2bf62768bf89537) (w 0x25604a8007012d 0x250a04bc4b1155d 0x12cc57d44b1896e 0x250e2598b22896f)))) (q (q (q (w 0x1ca54ec4b91539 0x1602300c5e70c02 0x542557cab50b66 0x8e257dc0070012) (w 0xb4438f4b0d86fa 0x13f2594c8371647 0xdf423f4b2d89ae 0xc428381ec966f)) (q (w 0x7b635e84da8063 0x13c418884f5056d 0x217c18f88aa9673 0x2d361a0844a967f) (w 0xf1c18b835d1349 0x14345f48526934b 0x22ac28b88b696a7 0x14f402f820e96ab))) (q (q (w 0x18a40ee4b5b8a7e 0x14765ec851c83bb 0x2d76047808b0ca5 0x2d8629f83990ab9) (w 0x2c00780110d6d 0x28742894b65913e 0x1c1c085e2943b 0x21b42c5887096cf)) (q (w 0x2dbe1b1853496d7 0x1752106c20d0b81 0x1aa4a7c9e5129e 0x17dc3a6406b874e) (w 0x17de1fc8570874f 0x227c44d858b1145 0x254c2c589c293cb 0x2c00780110d6e))))))))) (q (q (q (q (q (q (q (q (w 0x440e149c393ca 0x2dc6278800b001e 0x19425b9c0110379 0x10bc1d54651838a) (w 0x14941aa832896ef 0x2de628b85bc8653 0x15fa338c08f0ce1 0x104458f4b7b8822)) (q (w 0x2e0616889e296ff 0x172a37fc3830dfd 0x2bd433d4b8d86aa 0x11cc57785d4971f) (w 0x23ac351870915df 0xc7c5e74b978daa 0xa601487ae9733 0x8bc13a4b9b8f62))) (q (q (w 0x16c02f8a46973b 0x2eae17687529753 0x69c3914bad8e9a 0x2ebe3a6805709a6) (w 0xf0a5dac75d097e 0xcac5dbc44508f2 0x120c18a8bb51777 0x2ed602b84850eca)) (q (w 0x2ed43af84bb175d 0x2ebc1f28722975f 0x13045d64baf80ae 0x1ae25d6cbaf0eb6) (w 0x225c008800f0016 0x4400581be975f 0x2f2e0938782976b 0x21ca5e6c177122e)))) (q (q (q (w 0x2f2a5e7c85106c6 0x294c58f4bcb826a 0x3b406e875c94a7 0x1d5c2328a98963f) (w 0x25525e8c0571052 0x2f4e00780110016 0x2f5609581350ee1 0x2f6625c84bb0f41)) (q (w 0x20325edc1290ef5 0x37e58f875501be 0x2f4a5eec1950e75 0xd4445c4bd3910a) (w 0x2f8e1a788b897c3 0x30c0e0837f08b5 0x2dfc45c85830a06 0x2f8418a842f1506))) (q (q (w 0x10445488a7f148e 0x2fbe076827697cf 0x17c25f8c1270d25 0x64c17c4bf38586) (w 0x12c0ff4bf5851e 0x2b225fcc2af0562 0x6fa5fec4ef04ae 0x42a5ffc0f501fa)) (q (w 0x34003829f0536 0x5f61fc817c8537 0x300627b84f30b85 0x1eb2602c00d0489) (w 0x253a603c7670326 0x8fc2c1494f85a2 0xede18f83b6847f 0x30264a0831912dd))))) (q (q (q (q (w 0x23ac3848c5b1849 0xf6421186cc9817 0xb3c6128af71532 0x1b643848acf13c6) (w 0xb72567c54b11d6 0x118c57042dd84ae 0x2cd60f38b3495c3 0x3036323822f17f1)) (q (w 0xb22608c01d03bd 0xd1c57e42c983f2 0x307603181669837 0x277a614c085040d) (w 0xd1c5fd407f80fe 0x263446a8ad90b82 0x2ac4576895f11f6 0x25ba615c517058e))) (q (q (w 0x2fdc2e940818102 0x17a431381de97ef 0x2060428080985f 0x2be2619c6d30a61) (w 0x2aba61ac45d08c6 0x22c49a4c3783a2 0xdfc4ed4c3d811e 0x310e09885e09883)) (q (w 0x17ec11682b30bd2 0x219441d85df040a 0x311e25a82c70f8e 0x2504460840d1695) (w 0x19ec4374c4992de 0xb1c15c4c4f90da 0x261262ac197096a 0x315462cc28b0b8e)))) (q (q (q (w 0xb1c4c2871e98b7 0x7845a34c5d832e 0x4d45cb4b4789be 0x27ea62fc4b5058e) (w 0xacc0bc813100e2 0x17e42fd822d04da 0x213456e85df040a 0xb1c3e388651076)) (q (w 0x27ee1468197096a 0x87c2f18015188d 0x317c43089fb06fa 0x21ac0fc8c55051a) (w 0x31742d18637168e 0x80c4068c5b0b12 0x8bc10249fb90d6 0x203425a89fb10da))) (q (q (w 0x219c62449fb83f2 0x21842448780988f 0x17ec1598135024e 0x137c10f8c470bbe) (w 0xb1c2c085830a76 0x312643581f90f46 0x31560aa821f040d 0x316e2c482c7156d)) (q (w 0x25bc4a0842f18a9 0x312462d8c5590ce 0x21ac3d189fb10c6 0x316e14f85c69893) (w 0x2a346274c5d989e 0x8bc15786470e12 0x313e40682c710da 0x1c246278c5d0c6d)))))) (q (q (q (q (q (w 0x191c32a8bf50eba 0xb1c436822f055e 0x31541024c4f901a 0x3124436822f189e) (w 0x1e8c40689fb10c6 0x27ee435820303f2 0x31262a58c331561 0x24d2627c1f9096a)) (q (w 0x5541e389df00be 0x250420b840d043e 0x31244efc86712de 0x7e43d18c4f10c6) (w 0x160c29484e109aa 0x313e41289fb0b02 0x12d441d8acf10d1 0x12d43854acf832e))) (q (q (w 0x1e0262ac589058e 0x1064244871f031e 0x2abc0e88211001a 0xb1c2e78ab50b0e) (w 0x27a42e94211904a 0x84426a854b0a62 0x14a40fc82c7130a 0x313c62a88630b12)) (q (w 0x84641287a313f6 0x554590821f0bc5 0x23ac299896f06ba 0x152c2e987090d9e) (w 0x2abe0fc82c710ce 0x23ac29889df1689 0x152c2e987090d9e 0x218c10885a1155e)))) (q (q (q (w 0x7e43d182c718aa 0x313c2c4882513f6 0x12d40cb82b88423 0x191c38489e293bf) (w 0x20940fc82c7055e 0x27ec108886d045e 0x2d82108c825101a 0x30f462349fb986e)) (q (w 0x25bc4a0837d082e 0x1524177852b155f 0x25bc4a0837d0a86 0x145c4ef88631856) (w 0x27ec26a84df10d2 0x219441d886f130a 0x1e8c16385cf0f8e 0x134c0c5871e85df))) (q (q (w 0x2ac03386368a57 0x2a341aa8039053e 0x1e0452f85c70b86 0x1cdc3ae818b031e) (w 0x23ac32a8bf505f2 0x218c4338583155e 0x27ee16387a313be 0x219c295c1550a55)) (q (w 0x2abc4b78ab6955f 0x218c4fd85890b42 0x27ee3d182c713be 0x2abe1638057156d) (w 0x18c427e826b17f1 0x152429f861d09aa 0x1c242fd88fb0ba6 0xb1c47585df1562))))) (q (q (q (q (w 0xd4454344fd851a 0x25bc4a08b4b02aa 0x168428a8aaf09fa 0xa2c2e385cb0b12) (w 0x219c432886913f6 0x23aa27ec86b0f8e 0x174c3fe870912de 0xe6455a8589062a)) (q (w 0x267c26f8549010e 0x203443382ef09fa 0x3032177c86b058e 0x38c02585ed0c66) (w 0x2e7415782b1003a 0x8bc31d864704e6 0x2e740b982b089fb 0x27ee1f284d282e7))) (q (q (w 0x25bc324816b1639 0xbe40c5873713f6 0x277c27e88630caa 0x1e8c16387c71076) (w 0x13f6406886d045e 0x17ec30e863117f1 0x1f1c43280570bbe 0x13546044aaf858e)) (q (w 0x2d164f088eb0ae6 0x18c42b9864b17f1 0x152429f861d09aa 0x16245a287090ba6) (w 0xa2c4c2828d0b8e 0x173c3e3886509fa 0x21b4117886b058e 0x14aa177c2ef101a)))) (q (q (q (w 0x25bc2c08ab50b12 0x14a427082c710ce 0x134c24b83e689fb 0x187639b87810a57) (w 0x195417c818b031e 0x218c27e864b91d6 0x1e8c163886713be 0x2b3e567886289fb)) (q (w 0xc5423c85230651 0x25bc4a081550f2e 0x2b3c2e5870b10ce 0x161c2c08ab50b12) (w 0x13f414589850522 0x14a4163880d09c2 0x218a27ec7a30ad2 0x219c325470b93be))) (q (q (w 0xdfc49a464b858e 0x55439b823900fe 0x219c2c1840d082e 0x62c4fd873680ff) (w 0x1c4c32e879785f2 0x152c03f85890ba6 0x62c269407f858e 0x25bc03f8940959f)) (q (w 0xb1c38587a30c96 0xb1c605407f8f46 0x218c0cb80570c97 0x2d160d784d28e17) (w 0x171c2d0873707ce 0x2614147875d0e16 0x219c27e807f0516 0x1fe17787a3101a))))))) (q (q (q (q (q (q (w 0x7142c886890801 0x4b409a85730aee 0xb1c57686490dd2 0x13f60d787368803) (w 0x2c7432a816b05f1 0x5ca2c8c8eb0c92 0x5ce117863b0c8e 0x25bc0b986550f2d)) (q (w 0xb1c4ef88630b22 0x2034436822f0f46 0x9e400c89d682e7 0x7ec096857501d2) (w 0x192420081970c8a 0x15c43185df040a 0x8bc16387c710ca 0x23ac4fd896e8803))) (q (q (w 0x174c39b8709035e 0x10042e385890a96 0x2614146828f0eba 0x1fc43681730516) (w 0xb1c406821105de 0x218a03fc7a3104a 0x62c0cb818f0c3a 0x24e425b421190ce)) (q (w 0x161c55a841885df 0x1fe176807e8b23 0x18764c689a315dd 0x1b32344c6a9096d) (w 0x17541c88349084e 0x132c2eb84cd02b6 0x1e5e0d487368723 0x2fd227ec4fd10c5)))) (q (q (q (w 0x1d7406f828f12ea 0x14ac39b4975901a 0x3a42f04aef90ce 0x30260fc822297f3) (w 0xe42605c2c712e9 0xa4414684fd096a 0x24e432a870905f2 0xac432686470c1e)) (q (w 0x302c3cb8781024e 0x894406883b0316 0x15a43d182c700fe 0x130c3854391904a) (w 0x171a27ec8250f46 0xbe414589851342 0xac432386550e12 0x218c5778781024e))) (q (q (w 0xb1c03f822509fa 0x8441c888250f46 0x100455743918f46 0xd640d7803c8803) (w 0x100408f811d0b9a 0x30c05e81cd04be 0xa2c4c2828d0012 0x5cc125824712ea)) (q (w 0x20343d1839110da 0x2094163807f044a 0xd24330407f85da 0x10c21380af002e) (w 0x132c26685d50726 0x5740ad817702ea 0x183c2fc89390e12 0x49c158864d0c8e))))) (q (q (q (q (w 0x277a057c4b50596 0xb0c0c240bd930a 0x2a5c4ef8c2508ba 0x177443789850b12) (w 0x1f1c432883b14ae 0x2f62cf80bc82e7 0x30220c2c2ab1639 0x6ac4ad41cd80da)) (q (w 0x23ac431824792de 0x219c17c865513be 0x2612125c2c10f46 0x92e125828b1322) (w 0x11cc1f880bd0b05 0x218409a89411576 0xfc436140bd8f46 0x17640b943918b06))) (q (q (w 0xd1443181350722 0x2e8424e88611282 0x2094433824b0926 0x5ce03f88710f46) (w 0x132c1f8893108ad 0x18444d186a908e6 0x218c09a88cd0c26 0x124c24e88611282)) (q (w 0x1e8c412817301be 0x19820b9c07f10e2 0x3a402184250726 0x56c26684cb01c6) (w 0x24e455e817702ba 0x195c32d86110c1a 0xbe2125c1270caa 0x288c1a2824b18b2)))) (q (q (q (w 0x20ec02b8863017a 0x20343e3886710ca 0x1c0205ec2c50f46 0x2f424388611282) (w 0x218a05ec58307e2 0x219441d80570496 0x2504475424b8f8e 0x16f41a6824b090e)) (q (w 0xbe432a865911aa 0x167c437898511ae 0x21c440680bd0b12 0x1e0416287a300fe) (w 0x167205ec82502e6 0x189c2f441738842 0x219c12380568497 0x8bc05e886c848f))) (q (q (w 0x2f64068825044a 0x19821c8c5890d89 0x1241c9c41f071a 0x132c26680e301d2) (w 0x233448b869108e6 0x19342fc86a31272 0xd1443181350562 0x124c5d0849d10c2)) (q (w 0x219c432883b048e 0x27d2123c7a30f8e 0x10c2f04401824e 0x2af40bb80e301d2) (w 0x121c4a04043824e 0x10c2f4442580ae 0x193430785f902ba 0x20ec17c828d0562)))))) (q (q (q (q (q (w 0x49c40687c710ca 0x203412387810802 0xe4a021c4250f46 0x133407180e9008e) (w 0xad434884730996 0x251449c817502ee 0x195432d86110c8e 0x2524348415d826a)) (q (w 0x17840238049056a 0x5d40bb80e301d2 0x219441d85e9026a 0xe344ab42478f8e) (w 0x11cc26584cd083e 0x18444d186a90d22 0x218c09a82470c26 0x2e8424e8861068a))) (q (q (w 0xb1416187810926 0x219c432883b0086 0x10943d1880d0f8e 0x132c20f89568087) (w 0x1aa414a838d08e6 0x18440ae863f1346 0x4d446686d70c26 0x1274430834510c6)) (q (w 0x219441d84931742 0x28920aec7c710ce 0xa3c0ae8781058a 0x1094021875d01be) (w 0x21c44068825017a 0x1e8c10887a300fe 0x68c1e3404385da 0x4b4621407f9182)))) (q (q (q (w 0x5760718bf8817b 0x9d20d1c4630991 0x2762123c0d50516 0x10c3f94295892e) (w 0x15cc0b985768087 0x188437a84d902e7 0xb6a1c9c5e90be2 0x163c2b9440189be)) (q (w 0x109635d8ac909b2 0x1e8a065c0cb0489 0x4d430e445781be 0x1fcc174804289fb) (w 0x188626f8a1c8c3b 0x151c50b805b08fd 0x4d44bb84fc8cb7 0x187c34c846889fb))) (q (q (w 0x99413085dc88d3 0x1b5e26b85768d8b 0x166a08fc039023d 0x166e2de85c10846) (w 0x1f72385c2411551 0xbb43f9475d8a2e 0x46a108c2110f46 0xa4417c479786ae)) (q (w 0x1f1e14887788f47 0x2b4231cc639046d 0x4f216bc2d705b2 0x110209ec5e70c0e) (w 0x18e216cc2fb05fe 0x1392303c1b9016e 0xb5231cc0ed15ae 0xb443bf42d58ca2))))) (q (q (q (q (w 0x218e14685e88ca3 0x4f603780710279 0x21e2bd857d010d 0x1d522bdc5230b95) (w 0x1d322beca0114a2 0x21be21980df01c2 0x316a46bc00f1769 0x10dc23949318b5a)) (q (w 0x1c8429e49758d46 0x1b544ba86188e43 0xa4439749759532 0x1b8c56d49778e8e) (w 0x2a7442246e3896e 0x17c24c2c2ff107a 0x276617c866b059a 0x19224bac13512e9))) (q (q (w 0x4ac3bf49f5844a 0x13ac2dd4a01909e 0xa4415c4a1789de 0x203a512c7b30f36) (w 0x2dc2528c86101da 0xe3423a4aa9853e 0x2abe5768c251346 0x201a12fc25f0fc9)) (q (w 0x18140784ad7826a 0x155c16f8a5681e3 0x2bbe067811c8c0b 0x19225dac0630145) (w 0xf4c0d14bf9845e 0xa7c2d185c68347 0x302e18f850087a7 0x2162606c0470bd9)))) (q (q (q (w 0x1f1c3c84c2b8a96 0x282e505880a8f8f 0x2b46568829116c9 0x2d9611783f90aed) (w 0x17b210dc0670435 0x1b6a61bc1370272 0xda423b46db8a96 0x442c84c3d8266)) (q (w 0x2de441a4c438fca 0x1f942c84c47905e 0x20dc48b87b4989f 0x31660c88abc98ab) (w 0x1c925adc4f516b5 0x1d3262dc731024e 0x313a62ec197033a 0x2172627c01116e2))) (q (q (w 0x20d262fc75b08ca 0x22da630c87f026a 0x317a232c76f08ca 0x317e26584cd07ae) (w 0x65639381950e45 0x30ae42f8c2b0bad 0x2672631c37d0161 0x31544404c658fca)) (q (w 0x20dc09a888098ab 0x3054620895c98cf 0x18ac482839f0f72 0x2d4c27c83370286) (w 0x3c0058b72920b 0x1dec094882696a7 0x2af4466878296e7 0x31a62a58af69883)))))))) (q (q (q (q (q (q (q (w 0x2da2635c1bf0a8d 0x8640354c6d86ee 0x2460488b5c80d7 0x2ff210cc4f317cd) (w 0x9a44374b5d836a 0xede25e83b690df 0x5fa51bc4b9146d 0x12d462c4be7895e)) (q (w 0x30f625d8c3c97fb 0x315a570c4b315c1 0x13ac28e4c57861a 0x30c60db8c308a3b) (w 0x18fa62cc1a90a55 0x64405744b5896a 0x18fe0dc89f8815f 0x68a27ec4af09f9))) (q (q (w 0x12e459341a38966 0x12be2578ab68967 0x235a25ec4bd1731 0x4ac3c94215842a) (w 0x1c8c0c6872493f3 0xb6616c883a831b 0x2c9e41284551051 0x2e6626985a90245)) (q (w 0x21c6447845510e1 0x83641a820d1051 0x25141588b5702fd 0x2f8c2694b578c8e) (w 0x104447b4c6f9606 0x31ce57c85d098e3 0x296419281f11209 0xb2c4c049058c56)))) (q (q (q (w 0x299e53383e69303 0x1c9a5efcbdf0629 0x2c9c41a418d831a 0x12dc4a384b2964f) (w 0x2f2c3d249478256 0x1a7c1e44c7597aa 0x31e60df8b6098ef 0x1d5a4ccc1031331)) (q (w 0x153c3354c7b833a 0x2d9e03c8b6698fb 0x261a60ec1a91839 0x1e41b549878656) (w 0x31fe01c8ba086d7 0xe9a2cdc64f0b35 0x160a1d3c0d50c32 0xba400f464f8812))) (q (q (w 0x66c0cb87709903 0x32160cb87a09907 0x194a643c1970f59 0xe40514c89832e) (w 0x2b2400b8c0c8147 0x107c1268956981b 0x2a64557864907b6 0x4ac6128be705f2)) (q (w 0x1a8c4758655058a 0xdfc23f4c8b8daa 0x323e2498790991b 0x35436a86a3057d) (w 0x2d32648c619057f 0x15da5a6c41b0616 0xe3a649c1b90376 0xfe436b438f80be))))) (q (q (q (q (w 0x2d365a684488daf 0x15602e80550bc5 0x17606380c90b0d 0x1eaa063ca830945) (w 0xb1c27e4c95832e 0x291c2f144fd9296 0x26aa64bc37f0116 0x15a64cc2e905d6)) (q (w 0x12fc4354a3f947e 0x1304427486b8f5e 0x26aa5eccbd90f4a 0xdc45904c9b85d2) (w 0x327e0838056993b 0x291464f83dd1939 0xba464c810900ae 0x1eac2608854993b))) (q (q (w 0x1eb42608856993f 0x328e17489ae9943 0x2c8264ec2eb193a 0x1eb2590c05702aa) (w 0x1ed2652c8790976 0x2a3a653c8810976 0x32745ec8c990212 0x1eac25d88768213)) (q (w 0x4261758108993b 0xf02654c4b90e71 0x2d6a1e0ca390972 0x325a51cc4f103a6) (w 0x2ca43bd405580aa 0x104414285869653 0x1f125adc4110892 0x217a3e2c6530982)))) (q (q (q (w 0x1c7a64bc7b50982 0x23c2594cb291366 0xa0c2a185830d42 0x121c2418315050a) (w 0x11240e183831752 0x2d6c27084850cda 0x15c64c841113a6 0x12ec3e642838212)) (q (w 0x1e40d842858ca6 0x12ec3cc466d878a 0x5541e147998fea 0x193e2d2864e91e3) (w 0x23c25adc0590791 0x23c602b84090886 0x23c2655c2e90f31 0x10240aa844316b6))) (q (q (w 0x22c3cc4cad80ae 0xa0c6554caf878e 0x32c620484488507 0x22c08c4cb382aa) (w 0x90420a85868233 0xa0e17582828483 0x24d649a84bf0ca5 0x21a643484bf0f59)) (q (w 0x112265ac48700ad 0x32aa205ca450816 0x2ecc35a4cb7996a 0x1c2446189e115b2) (w 0xb8c3a84bb389ae 0x152c2c58bb30ba6 0x1d4608486b912a6 0x11e40d8869f0789)))))) (q (q (q (q (q (w 0xf842228a3f01fe 0x29e41d58351148a 0x1d4435b84830912 0x1ac435387d50f8a) (w 0x326c141810900ae 0xeae64d8999196e 0x1a7e43d84bb0f5d 0x31aa1d5c3ab1955)) (q (w 0x4244cc87c506fa 0xeac64d828309c6 0xb8c17480b08ea3 0xa14081840b06e6) (w 0xeac3a88bd9193a 0x326c14184e30212 0xf9439f81548207 0x19b6195866c8757))) (q (q (w 0x15c0aa831509a6 0x1d4664d80ff0206 0x227c3e2cbb317c9 0x226c44b88a313ca) (w 0x326c14187511126 0xc543368a3e8ea3 0x32d43a88c0102aa 0x120c242810306fe)) (q (w 0x326c07f80570912 0x227c5d985d08cdb 0x228c2a5889b13ca 0x224c44b8c010ea3) (w 0x19b452283150fab 0xa0c02b84850906 0x216a336ccb51936 0x130442c49998982)))) (q (q (q (w 0x26643d84a3f8f5e 0x1f162c587c49333 0x1ad62e886e70d69 0x3c032820100c1) (w 0x171c0d8829b00ee 0x3fc4d786b50b12 0x134c1f8847b08f2 0x315c22d87770a46)) (q (w 0xc54244854b14f2 0x15c2418103090a 0x26643e289bf193e 0x32d464b8a3f0506) (w 0x3e3368c9b1942 0x2da2032c2991651 0x138c0078383196a 0x3e65581030506))) (q (q (w 0x1ec2081c42d0235 0x1e62100c87d0976 0x12fc39342838416 0x11ee174872c885b) (w 0xa12007c2eb001d 0xd02336c445195a 0x12e441346e786a2 0x12e442f49af9046)) (q (w 0x70c52c4b299102 0x1cae19b872b11f2 0xcdc5d9c3c900b2 0x3264007810912ba) (w 0x13043ce400f9946 0x31ae16381099046 0x1fd2007c2eb001d 0x1cd23f8c7f10972))))) (q (q (q (q (w 0x12e43c14c999952 0x13043934c9b8efe 0x552654c3e70e6a 0x12fc3ce4cab880e) (w 0xf9423d4825904a 0xbac02b800f1946 0x11ee1f38a70801f 0x3c3cd84c11015)) (q (w 0x14540ec850e8983 0x328e14884c08a1f 0x3c3cd84bf1019 0x162c25f87b0901b) (w 0x1cda5b5c96d16d6 0xb944d5442d885a 0x1e6c25d880e8e6f 0x241c3954cad801e))) (q (q (w 0x1e7265ac95d0702 0xb9425dc8270976 0x32e61488cac996f 0x115a406c2911019) (w 0xdd4395445790de 0x328205dc95d0176 0x162428f854b0d6a 0x1a842e385cb07e2)) (q (w 0x325c4cc8ca3137e 0x143c2de4cbb8516 0x1c3c32288d504ee 0x112c5f280d50e26) (w 0x162c51f84c10662 0x27145f2450f992e 0x325c2c5850f1942 0x28fc2418315090e)))) (q (q (q (w 0x143e02b8485193e 0x3c0d889d10545 0x9c02b8489090a 0x171c089810b000e) (w 0xfc420986b50b12 0xd64291854b1942 0x295428f845b0eee 0x3c269850f137e)) (q (w 0x32ec26e8c971332 0x327c2418315147e 0x143e02b8487090a 0x172c23c851f1895) (w 0x121c65189bf0d42 0x15c2418485062a 0x1ad6145850f193e 0x1be413b8b590b79))) (q (q (w 0x15c437789e10c8a 0x11e406a8b6909aa 0xcc4222844b07e2 0x422377c057090e) (w 0x112406a8b9d132a 0x13042438b6908f2 0x16f4381864500ae 0x1bbc65084e30a2e)) (q (w 0x120c24283150982 0x162c35a850f193e 0x266402b8487192e 0x1ad623c8b688213) (w 0x295428f845b09c6 0xc542438109137e 0x327c02b8483090a 0x2eec18a41098a1e))))))) (q (q (w 0x1bbe19b8bb68a1f 0x138c5b687d50a1d 0x120c24284870dde 0x2c2a084c0570212) (w 0x1b8406186a10226 0x31bc224800f138e 0x120c2428315090e 0x15c244841113a6)) (w 0xa1f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1499231),(8,1026919682631073939),(9,80274013634694),(15,1425502),(20,1094501713648107550),(24,128106460790951),(26,7416311777694326096007),(31,8597119575042276073612),(33,117660227911766),(40,770203506942501000),(42,601708380407960443194759536774),(43,1835103),(46,133605830647955),(50,623978000606390906284822233113),(53,130302598029450),(63,1008920129541636238),(64,963866537256673375),(65,133605092409491),(67,9187573052623585460403),(68,8634058129426230091926),(70,16645005501),(72,932341339932188702),(74,927837191354318991),(75,12618009843415447429145),(76,139104932528309),(78,8671005660219488985293),(79,1008926176990273692),(81,62871558931738411075223692),(87,2535548817783202240660741470543901),(88,8670987639222433071242),(93,70730683825120790760251526),(94,117570471193471488694116358),(99,9298253512118913155276),(101,950361788171845811),(108,7708172398800109287982643586490397),(111,963870386016215063),(120,118477903405421912725274630),(124,716156463526002742),(129,7859263322892843270280),(130,11437499272096421175334),(131,123708749971630),(132,8929210538205277044831),(140,13892706443),(143,7416419864085382987921),(158,14955417426364607916704153666395979791),(159,6715331001493094449206),(161,125908511481958),(164,76473561110659443088392348),(166,6604204624604379160598),(169,981886983952629915),(170,1026944424327389391),(172,86441553801713007995387935),(174,117570471175457090184601610),(185,921139219441970303187357696050),(190,111829918476942290041921591),(191,12765570287405265018909),(193,74962366992199753001402566),(194,28412007529463946202538006),(195,1089990971021189321),(198,711654513233231905),(202,711652313672720417),(209,1585333595798102089),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,220458792681506),(227,95117554827398),(228,1612398074918617126),(230,96218407854095),(235,1058459725644046478),(238,215507903242246),(239,161635054706694),(244,133605763907758),(245,819750800968704134),(246,224308023345251),(254,163831125205002),(255,163834346430474),(256,1089990967195222111),(258,563001634427650090),(259,1058466322915647630),(262,5030592235062102073736408714379296),(263,837765199746654346),(264,14362001441),(266,1067478468093370536),(267,129206173802669),(268,1094502817254269082),(269,8707709974640019611793),(282,4206308038458818846738),(283,11289920815357093109778),(284,1013423729169260689),(285,4243233078744483151910),(287,1099011913835569335),(288,1094498968694874259),(290,837769598330101906),(291,1396217599444312114),(292,134704335896755),(293,162184676409378),(303,1103507265045233832),(307,16443654333),(317,9187577560622870356153),(320,1040445877025063113),(321,8670951593381104541791),(322,8043492065152099991647),(330,1026944423991443613),(333,9187311814154826997899),(347,8707921672962785788108),(348,51681073496096),(349,9187528014429429596364),(350,1878064824006098994),(351,968325603038281751),(356,11585325462549315379253),(361,1094495120404373705),(362,37480390031619712922959900),(363,6973711533059362496566),(364,1540348726613663766),(365,9335174031210683580598),(366,36272091640017462015500322),(375,235851754364960),(386,8634058129426297249993),(387,63140865398124028221031240494364557378),(396,1135036313882026191),(402,127008023109782),(403,12027664488512367419398),(404,1049465170907709608),(410,9187577560622870315189),(415,9150404799260976144438),(425,896308694488260742),(437,1058460275534078091),(438,12175328513094859710474),(439,12175328519691929477130),(455,114363102224523),(456,1666466566462398514),(457,61479310120983581885907998329176211490),(460,129207784546474),(461,62871706699349633019265160),(463,136355079921832),(467,453133812519664054371885465624),(469,123709286916303),(475,12322888959833724805134),(480,76171255841751290015031391),(489,136905506594969),(499,1026944424327389329),(512,9335174031210683621558),(513,282280555275775397087943393298),(514,12470512453668838203410),(517,8412683685344585105555),(530,8195009592078595304595242908794914),(533,139104932905173),(534,117658348552287),(541,9187523510829667803318),(550,4243016879569727856662),(555,7896026205551489114135),(557,1049465171444646094),(559,10551929453568162258958),(562,9298275989428407902297),(564,2434136767347830231678982132613144),(573,68917073716753914773749855),(575,8412701699742960402574),(595,138553499271324),(596,7637843847213575487627),(599,563013731606028348),(600,12618090910408166268998),(601,1558304301049831450),(602,3579028655864109285398),(603,193520556695584),(605,981886983952130106),(606,3813882065134531181969828853543102339344777250),(608,113260301639734),(610,968388282986668167),(611,851282596369686674),(620,194620672491619),(621,194621209395299),(622,16242262243),(624,15705358563),(625,16242229475),(626,10551929453568162258970),(638,126039482375448200147853343),(644,124807925784691),(647,8966135553749580759135),(654,4427691511731091570722),(658,128108541313192),(659,136355079848104),(661,1026944420837302417),(662,94904698711896048877920306),(672,262473514352025374313528180746),(679,1842040973782655010),(681,307042076882518956593744773186),(684,8670987641972487217325),(685,1139544861848338604),(686,138554371571884),(693,4243215057748501389391),(698,445884951620042758),(701,136902688047273),(702,136351656902713),(712,8966135553199758000274),(716,13724918087124272185396),(717,7626493056676983223133020365422626),(718,13724936103172250435636),(723,117112015798416),(724,941344690761965702),(728,125358487199944),(729,1135043461982617780),(738,16711983288),(749,1049465171377447046),(751,3539038),(752,14351864145614343323654),(753,8486466158039661658246),(754,14499438098204019736582),(755,14647012050793696149510),(756,213311967100962),(757,34458075469069042502090770),(758,14942159955973048975366),(759,15089733908562725388294),(760,224856839192610),(761,37783211930970660580843549),(762,3449143),(763,13651113095330339184727),(764,3514655),(765,3547451),(766,11585118278274758623261),(768,23576488605835282509545478),(769,136905574113481),(770,9335174031210683146397),(771,282270278373146871828672757766),(774,3416349),(775,3514653),(776,3383583),(779,1117015865104793657),(780,423355959239458838),(781,216060746170402),(782,14362820694),(783,14499591248083033849922),(784,73450914551752541345202310),(785,299616552193190518950048956448),(786,3166841945927421368051857362902646998715047962),(787,3186983),(789,1044962122311327951),(791,3186987),(794,3186995),(795,963869287847886934),(796,26296202859679909463449626),(797,3383607),(799,30225580726326077035724806),(800,229256563949628),(802,3547447),(803,3383611),(804,423371354281492506),(805,563003286043975712),(807,1139544310817661106),(808,927827293534535741),(809,711649014735487006),(813,71032804635591001771688075),(814,3547457),(815,1058472916629209118),(816,2028448957264014187361744988487686),(817,3187015),(818,14647165200672710262850),(819,3219787),(820,14942313105852063088706),(821,15052993570294320398402),(822,330792348067129726970951530225616920035423),(823,13208332681419164295238),(824,1040445326933483655),(825,1094495119531794579),(826,3285347),(828,3318091),(829,1711436585998639164),(830,3383631),(833,1612413468148555846),(834,3514703),(835,12765628835850292445263),(836,226505905528864),(838,3383639),(839,3121495),(840,1558295503815794719),(841,86441664338046867269173273),(842,3514711),(846,37782916783065481228140604),(847,1053962170176192607),(848,1121514518809747640),(849,3514715),(851,1035908187906162790),(853,4464548966684518973472),(855,118210788769875),(856,1089951383434608754),(858,1135036313882026195),(859,1116972981198831736),(860,1053922586415644778),(863,1121529913046376658),(865,51683154083866),(866,139104060121269),(867,109416789780675346681192522),(869,34758831188952601950683158),(870,297140974714950986839901093940),(871,3383659),(872,3416427),(873,3481963),(874,3506270),(875,111829881547431942942285874),(877,563013732277223504),(878,30226724537062932370325538),(879,563008784273490000),(880,9298276039463033012434),(881,486445940870864928),(883,1049465170840576134),(884,3416435),(885,3449203),(891,396364600662482975),(894,13355924648406880313355),(895,1058466323049701515),(896,423388398255300637),(898,74961665921324610918760480),(899,138554371571893),(901,1094498968963309715),(902,122408203798455938494070850),(906,837771247530205330),(907,12322888965331752706122),(908,125358554308808),(909,114363101986891),(910,11437373169657520209951),(911,563013729122713632),(912,71335294353922738880110792),(917,1040449725315235974),(923,117660294824031),(936,76171477310779216278413415),(942,1693419988130259005),(954,123155906691105),(955,128107534688406),(971,7711644334306893152404),(972,119858445664351),(977,1441218405239021600),(987,136904768422005),(988,127008023134415),(990,819735405792378934),(992,837749804301860922),(994,7932662968176700383335),(995,1116992773615460380),(996,14315123807345938333762),(998,981864992377716826),(1000,98416425255046),(1004,127008023109715),(1006,1693419988130267197),(1008,4612231017761222754398),(1010,1026919683100868776),(1012,1135006073687965820),(1014,1855549574715605080),(1016,119860593279071),(1019,1121530460318908568),(1020,136904701190297),(1021,14631485535),(1022,1121523315976560841),(1023,13825851550),(1026,113259362132049),(1030,963857189796831289),(1042,963872585442648122),(1073,1747451634826797090),(1076,1035945572643422303),(1077,1053959971152937055),(1079,711652309847171095),(1080,9298167937122211668057),(1116,133605361377478),(1117,1504255607157899334),(1118,196819561537603),(1119,196819561537571),(1120,113813011112078),(1121,3383655),(1122,2629919),(1123,11843233051280771596310),(1124,544992186069614648),(1125,1117019166458323040),(1126,10551947470165694996502),(1127,708176663915671796788658708502),(1128,616564261504849560192244039702),(1129,932357836364963985),(1130,3449209),(1131,1026919682631098536),(1132,4464634540573118103584),(1133,8523422700980582056135),(1134,8264979067335235330075),(1135,1094503917638443206),(1136,13892706439),(1137,299612622926008835875686055961),(1138,1693419988130259032),(1139,8486484160886587252763),(1140,2892063),(1141,3383390),(1142,3088695),(1143,8966104026352293486731),(1144,601707775797463172493425696863),(1145,1612348596895367238),(1146,436900846807679008),(1147,1035946125889749192),(1148,118210788909194),(1149,3481959),(1150,6789217058629136621704),(1151,936862535436583047),(1152,544992735825428536),(1153,544999333499224152),(1154,9150675058678522634447),(1155,118211460325511),(1156,3984965150913935835206),(1157,1026937277300465809),(1158,3547423),(1159,8966135548799832473746),(1160,96722109052197495193927712),(1161,12617969311018801094687),(1162,118210788794503),(1163,10551947470165694996494),(1164,10551974509357457203214),(1165,70730204160228680669446282),(1166,14630510679),(1167,1441184320109936669),(1168,601707171482019217629267410998),(1169,1013423728900579470),(1170,1396182408629731366),(1171,118211527385238),(1172,12618090910408166268950),(1173,837771247731761298),(1174,139104596893867),(1175,2629947),(1176,139104932503705),(1177,423370803921633306),(1178,7895918112562423578719),(1179,7674750867052342616200),(1180,3514721),(1181,2892097),(1182,3481935),(1183,1715940181263253533),(1184,119861130018911),(1185,6510280783),(1186,3383643),(1187,32342344752912630836101149),(1188,2842939),(1189,3416379),(1190,2580767),(1191,4612208486017445126173),(1192,1008926723591340128),(1193,1134987379708313724),(1194,1008886590141939808),(1195,30226244885683271100694562),(1196,1026944424797151439),(1197,1139536065151492256),(1198,1040449725382910154),(1199,3440734),(1200,139103523578056),(1201,9335065931070697062478),(1202,119861130412127),(1203,139103590367388),(1204,129204025663563),(1205,1117021357562339383),(1206,1135024764445753439),(1207,117661569892447),(1208,7822338331537795268742),(1209,118211795427475),(1210,29319919523416013688537119),(1211,136351656837177),(1212,1292563883072208918),(1213,3449175),(1214,2810143),(1215,232759326963731751916523438102),(1216,11585118260681968443421),(1217,2547999),(1218,128657490829379),(1219,76472970792329436978602183),(1220,9150593984536427307062),(1221,29319698144468883111936022),(1222,3416445),(1223,8301854576270732017718),(1224,139104933011640),(1225,12765628834200219279389),(1227,11806461175166765604889),(1229,1062978718233223343),(1230,1139547611231699122),(1231,1094504467595583658),(1232,208923651973180),(1233,3416411),(1234,4219253764885110406635521900691482),(1235,968388282987126926),(1236,139104933011688),(1237,117659422408799),(1238,125908443971679),(1239,981897980947456058),(1240,8486484121853924925523),(1241,138548934582331),(1242,1035930179346415677),(1243,1089973374874959933),(1244,2435231450148756340742),(1245,1117012564959494239),(1246,1612355193964904486),(1247,1117005967889727583),(1248,1117010365936238687),(1249,76171477310752275358351477),(1251,1094498968963571890),(1252,8633787858466026315806),(1253,8929278060856559296542),(1254,8634085096041432768608),(1255,73450582456316567458594962),(1257,16309330130),(1258,810742502202261534),(1259,423355959239426062),(1260,53171148280353898930339656251904098333),(1261,116009685147786),(1262,819742553087795254),(1263,53330340937759),(1265,208915598762044),(1266,1135043461781430389),(1267,8523413684433464967302),(1268,3121515),(1269,4612172466017593278524),(1270,3039543),(1271,927841585306673206),(1272,136351858450599),(1273,4612231017761222754360),(1274,806196014372839450),(1275,1094492920844198035),(1276,9297861642867312123931),(1277,123708950970513),(1278,9298275992726473170974),(1279,13651153631026661179442),(1280,8043708243427744768027),(1281,2028466290842674116885172300431366),(1282,208915598835819),(1283,1630371791766306890),(1284,16712007737),(1285,1117005969499996217),(1286,3121467),(1287,96218677100583),(1288,1414199006430904346),(1289,129207784136843),(1290,1058466322848465038),(1291,206716307021912),(1292,1693419987257720888),(1293,981868288160776225),(1294,8523413693231168536710),(1295,34758794281953104350126106),(1296,13651108582383788974135),(1297,139103523528904),(1298,74960116142570261306408990),(1299,6789122481387425939603),(1300,1094503917571063974),(1301,69823804979450584575099014),(1302,1020100375767578769065884745762),(1303,1094503917638443174),(1304,11585073225236054728730),(1305,1139539913509036205),(1306,1121530463137849543),(1307,12322906976431257542726),(1308,129207985717422),(1309,3357699279667662995478),(1310,1135040156668993653),(1312,1058466323049865370),(1313,1040445877025054862),(1314,118211393167510),(1315,1094495120404332698),(1316,3449191),(1317,1040449725315760270),(1318,125359426855112),(1319,9298172442926768193692),(1320,8043744286519219970071),(1321,1026938926232305799),(1322,9298280542513307353300),(1323,1139547611231781052),(1324,1040455773166624934),(1325,74960116147105199498666038),(1326,833265998635532440),(1327,1121530463070748872),(1328,125908712800351),(1329,53332421574688),(1330,1117012568180719711),(1331,8412728725739240865937),(1332,1135044011537268948),(1333,981897980679020598),(1334,15101173920),(1335,125908444364895),(1336,117661569777759),(1337,117661570023519),(1338,2028466291749516060052333485178886),(1339,8486321992267675230262),(1340,1135044011537268964),(1341,1094503917571096746),(1342,2028466291749516073564784185065478),(1343,133605361377430),(1344,123706736386207),(1345,16309305557),(1346,133605831172309),(1347,1058466322915647686),(1348,1711436585125765149),(1349,136905573867689),(1350,16712106153),(1351,118211392749703),(1352,120410617782426),(1353,10551929440923711389721),(1354,2842911),(1355,544999332895195192),(1356,53332622901280),(1357,309521583849251543470790049826),(1358,58829979664463),(1359,53332421525578),(1360,9003105606939157643476),(1361,123615100291544634567647238),(1362,1099011915513651410),(1363,1441220603993653277),(1364,9187500967539139477657),(1365,1414162721943052317),(1366,1950089428668399638),(1367,3579091738697572548634),(1368,3473502),(1369,1441220608355901472),(1370,133605831123122),(1371,68727262134332),(1372,1585320400987529296),(1373,2842718),(1374,86441664356061815668711446),(1375,1711543788650274848),(1376,114363102093451),(1377,122407096840658888262115334),(1378,125359426699421),(1379,1139539913509298381),(1380,222108060123170),(1381,1058459725644292241),(1382,522480785271013458),(1383,15101198369),(1384,9150404814659709632569),(1385,133604756594739),(1386,113811668459574),(1387,6863008500583537827867),(1388,1612355193965133894),(1389,1657384043480358991),(1390,28723388447),(1391,61057026490673648194666635),(1392,12987052816778052313120),(1393,436900846807670816),(1394,1099011913835307155),(1395,12215115830),(1396,932356186829086859),(1397,3468397745861227175958),(1398,3407966),(1399,6789217058629136621718),(1400,9298253517067185127626),(1401,124829523412063004404605002),(1402,3121246),(1403,68727262249054),(1404,37782953631507185939152930),(1405,837756402579759239),(1406,37783396502004084039499810),(1407,1562802403320397856),(1408,62871780391747587306209334),(1409,138553096478876),(1410,8523422699330979070151),(1411,9187573049875947495624),(1412,68726658154556),(1414,8670983144970063831185),(1415,29319919523413266318975007),(1416,7416311777694326096017),(1417,179776862453794),(1418,9187573052624927908041),(1419,1049465722005807314),(1420,423371354281426970),(1421,37481017459632091525709858),(1422,423369154989801494),(1423,963853886832238615),(1424,8412670174545568653407),(1425,563013728854081565),(1426,1896078671618916402),(1427,9150593984536695742522),(1428,1135026966690234463),(1429,136904701657257),(1430,13208386729564038815782),(1431,119861130453138),(1432,599232500292500700848365093064),(1433,8560329705974331457736),(1434,1040455772629491847),(1435,8670996655768945770638),(1436,129207985979598),(1437,238048294404128),(1438,53332622835743),(1439,9298194954321929101383),(1440,3948026620171897790493),(1441,14429634631),(1442,123709018022033),(1443,9187573052624927580329),(1444,62870046267194771252543623),(1445,581901340111485295569820836040),(1446,599232500292500697545736077446),(1447,7674768860558251925646),(1448,12507189738243388162054),(1449,1026919682631073959),(1450,1135043460975263849),(1451,8377239354493023089999500712058906),(1453,936862535571259531),(1454,222109201014823),(1455,37782879889577333809078332),(1456,1135036313881641130),(1457,157783945576480),(1458,111829881506892948957519927),(1459,8671005660219421368459),(1460,138554237534410),(1461,76171255823710503226482783),(1462,9298217483321558556876),(1463,13355924648408021327914),(1464,124806650757288),(1465,8043618171433854951451),(1466,1666466560019808338),(1467,76171514217785310412832968),(1468,1693419988130259000),(1469,1099011914909573335),(1470,423370804324204573),(1471,133605361377415),(1472,208915598762013),(1473,13577366647034503503951),(1474,2068998919981883390543564107759622),(1475,14429634643),(1476,16711614581),(1477,16711065657),(1478,136903225057464),(1479,563016481593081916),(1480,9298217483320551882939),(1481,15101239470),(1482,423388398255071261),(1483,73448811145480599538991130),(1484,557128634464950065476003823750),(1485,1040418382992457758),(1486,11437499272096421175318),(1487,118211594150041),(1488,139103523373213),(1489,9187239745015581425809),(1490,138553499271369),(1491,1558361483170791515),(1492,1094495120404078731),(1493,10671554584),(1494,10201325592),(1495,1053941280395296874),(1496,1089990971021230278),(1497,69823399119559065517736070),(1498,62870046285209169762017416),(1500,1121523315976626377),(1502,118210788843673),(1503,623996742166823858302160109778),(1504,1094504467595583690),(1505,931043344219167655751412547668),(1506,1139544311555875029),(1507,118210789040281),(1508,1139544311555596466),(1509,981870484633411611),(1510,708167594684214036332414230542),(1511,8265123242997524987979),(1512,8264979098123574394912),(1513,1008905284121591904),(1514,711654509138894875),(1515,6775141880085588885621298107613254),(1516,119860593147999),(1517,6862891406993494630427),(1518,1008885483583037465),(1519,8523422700980582105292),(1520,1094502817254269129),(1521,1094495120404390089),(1522,1711436585998639211),(1523,12765583798204147130397),(1524,127008761258150),(1525,8966180598543021719758),(1526,127008022642823),(1527,11437373169657520111647),(1528,86441664356074460052430873),(1529,1842027227270045730),(1530,1441184869798633497),(1531,114861825377949682839814200),(1532,4243174508307478405146),(1533,940872213253314431472340795426),(1534,10551974491763392094230),(1535,968367938397724810),(1536,2040037),(1537,14020088512499107201081),(1538,837769598330101899),(1539,1035914785915191329),(1540,96218408665131),(1541,13208332681419566997542),(1542,247607957051754753504219119631),(1543,1657393389329047629),(1544,161635054706711),(1545,1089990971021205705),(1546,1089998118048161993),(1547,125359024046237),(1548,14429085719),(1549,309521584144417465797767086114),(1550,56825306493165181198278795),(1551,3911160132179350274058),(1552,127008022716551),(1553,118210788843655),(1554,53332622835744),(1555,53332622827552),(1556,8670956117324985655441),(1557,14020660531782042107964),(1558,3724368744495445259213762556098501381221564482),(1559,3763586179589405425670),(1560,450391852064268298),(1561,1914089222441812010),(1562,309521583849215517422550155298),(1563,122407096840672632358789126),(1564,127008023060630),(1565,16712106041),(1566,12765628834200420605963),(1567,127008022913159),(1568,708167594684214036332414230550),(1569,601707776203323071159241900200),(1570,14020966784797604536352),(1571,113648177664765879021682744),(1572,563008783870836778),(1573,1135040162776793290),(1574,1441220604195176480),(1575,73450656238788712510881960),(1576,828762947891413043),(1577,1139539913509396685),(1578,708177872841491411418101317646),(1579,1135044011537080521),(1580,1026944420635943057),(1581,837755302261809179),(1582,86871619936289),(1583,106394622638973019944108064),(1584,9150566947541339070491),(1585,71032730817082911062605962),(1586,626472924476817994559859818664),(1587,9298140900131283918875),(1588,68727262240862),(1589,7600896314768834158653),(1590,1135036313882026189),(1591,76171292766769587997114524),(1592,8966153568148090634440),(1593,940872213068774933141207285794),(1594,981871590654828571),(1595,936862535235289233),(1596,76170997623344365080494214),(1597,837753100084658209),(1598,309515236066230751995881824290),(1599,9335079408334005215369),(1600,1499230),(1601,86871888371745),(1602,927828391167115297),(1603,1035914782559707169),(1604,5829828728713110102049),(1605,2028481149145902771803269584125981),(1606,8412701699739739078795),(1607,1139547059864403996),(1608,7932523340090006822938),(1609,203417369329699),(1610,125904685375521),(1611,1135020366399242335),(1612,119860593033311),(1613,981897978934190108),(1614,125908712407135),(1615,125907907100767),(1616,1035941174596911199),(1617,927828392777867321),(1618,1035947771666677855),(1619,1135026963469008991),(1620,68917073707745066049847391),(1621,68917073739273562312286415),(1622,119857371406390),(1623,65894131946888137339396191),(1624,133605092925590),(1625,73450656270314461604733078),(1626,1058472920455184591),(1627,981880936638177338),(1628,981871588306313273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be413a8ad30b79 0x2b6436488c30c8a 0x13062608ca30a2e 0x1ffc1728c6b0e3d) (w 0x1a842e1828b0b12 0x143c26a84c1137e 0x3542448c6f0316 0x2f842438c970892)) (q (w 0x22e41988ca1062e 0x15c2418485062a 0x1306084841113a6 0x10444e982d30629) (w 0x120c24281090982 0x327c654410980ae 0x130602b81090906 0x50c5b68751175d))) (q (q (w 0x13c40e781d31802 0x1214243895903aa 0x145c36d450f80ae 0x227c4f28893112e) (w 0x143c26046a19146 0x274c18a44c18212 0x424260841117c6 0x42602b8483090a)) (q (w 0x130637d898d1409 0x12243c084bf0ee1 0x2032287c10900ae 0x130443546c98212) (w 0x138c28b83190b7a 0x2dac4b6896f10d2 0x13060848057090e 0x142c2a5851513e5)))) (q (q (q (w 0xcb454384dd10d6 0x25b45b586c90982 0xc544b78959090e 0x15c2418485135a) (w 0x12fc02144c18212 0xd7450387371396 0x148c4b6800f0652 0x2a1c435851f10d2)) (q (w 0x27042438a5506a2 0x120c24283150982 0x15c4b789ad12b2 0x2a2441243298212) (w 0xca436787370e12 0x2a1c435854b0a1e 0x25bc4ac8a5506a2 0x26b418a84c11382))) (q (q (w 0x4244b68483090a 0x27aa194c057090e 0x11e437084d505a2 0x256419683c306ba) (w 0x12144d6831512de 0x152c194850f0906 0x15c243810912da 0x24d402a89aa897f)) (q (w 0x26b418a896f065e 0xca402b8483090a 0x105c1e180558212 0x12fc27086e108f2) (w 0x2564243848310d6 0xca402b896f135a 0x19cc412432f8212 0x4244b680551512))))) (q (q (q (q (w 0xca42878057090e 0x105c572848080ab 0x15242a1838f126a 0x1be42de858900aa) (w 0x145c36088c3131a 0x135418b886915b2 0x2db45438b2115e2 0x1214243832f06fa)) (q (w 0x25bc4d689590906 0x2704364832900ae 0x24fc2e840558212 0x172c2e1828b0b12) (w 0x62c287848712da 0x26b44ac805509a6 0xca6084896f00ae 0xf244d580810859))) (q (q (w 0x152c194835112b2 0x121c4b6886b12de 0x120c24289ad062a 0x2c8a040c10900ae) (w 0x172c2e1828b0b12 0x62c0408a8706a2 0xc54287805509a6 0x25bc4d6896d12b2)) (q (w 0x121c24284830212 0x1f14652405580ae 0x26ec34f84dd120a 0x61c4b08ca70402) (w 0x15c64e894117b2 0xe8c390408180aa 0x1545ec8c9d061e 0x19145ce8cb68213)))) (q (q (q (w 0x32e42de87030f32 0x112406a8055195a 0x145c08483150852 0x162c65a8ca509c6) (w 0x26ec64e8961194e 0x25045ec81870102 0x42602a820100ae 0x2e72194c0551971)) (q (w 0x12ec19485bd11da 0x32942718b910a2e 0x11143dc80d50776 0xf740aa84290892) (w 0x329c2c580810212 0x250402b818712c2 0x26ec6568c9d17b2 0x702040c0550402))) (q (q (w 0x160420a85b1195e 0x32e44f985890afe 0x32744b08ca70a96 0x145c270869f00ae) (w 0x20448380bb194a 0x1544dd894117b2 0x1545ec8941060a 0x1b941948aac8213)) (q (w 0x145c2c28567044a 0x1ee42a58ca509c2 0x102421780d5194e 0x13440aa8cb312b6) (w 0x15c34f8109079a 0x26ec6568c9d17b2 0x42602a89410102 0x2a0c37085b116d1)))))) (q (q (q (q (q (w 0x175c60d8a188383 0x235445f88bd15b2 0x195c32c88c3131a 0x26cc38f82f90caa) (w 0x13543cc82e50976 0x2b1465285170382 0x26ec0c58cb9196a 0x2f6408489410102)) (q (w 0x15c64e8961194e 0x80602b84d300aa 0x27dc52289070cd9 0x20464e82010656) (w 0x80602a8bd91282 0x24242a482830a85 0xc5c1dd87d10a2e 0x137c2228583194a))) (q (q (w 0x704204842f09aa 0x5546598a5312b6 0xf341ee84d107c2 0x26ec04081090402) (w 0x32745ec894100ae 0x2ddc52f408180aa 0x2ec64e89610213 0x2f640408057120e)) (q (w 0x6c20e0c0551282 0xa1420a844901ea 0xf1c3cc88d30116 0x7045418315072e) (w 0x2f6448380bb09c2 0x32744a08ac509a6 0x1e6205dc05500ae 0xe8c1e38543043e)))) (q (q (q (w 0x297c2178315072e 0x32745ec80bb196a 0x2ee04080551282 0x6ac08989911605) (w 0x704483810a8383 0x2ec0c389f7148a 0x2045ec800f09a6 0x2ee02a894100ae)) (q (w 0x10a421787b914bd 0x2ec100c3e102aa 0x25045ec8c9d0102 0x2a0402ac05700aa) (w 0x20602a82ed00ae 0x1c9205dc2ed0e59 0xbb402a42838332 0x20a182c72d050b))) (q (q (w 0x2c8c39243298202 0x102a197ca3d0e92 0x31e2205c0550202 0x12e443e442d838e) (w 0x197448f44b990b6 0xcbe19787468977 0x10b2223c333088d 0xbb4539442d8386)) (q (w 0x2042698056897f 0x130646d88b88103 0x170c14585890e3d 0xce4611450f8b96) (w 0x29742c0452380aa 0x20da2e8c5c7151a 0x195e3bd88311702 0x326232cc2850fe1))))) (q (q (q (q (w 0x16c4478466d87d2 0x1ee439581430952 0xf8402a84f9066e 0x20402b852309a2) (w 0x1614168814c8953 0x10bc141872501aa 0x5545628cb30852 0x3c397873f0e92)) (q (w 0x20402b83e107ca 0x53632c84a909c2 0x15f4197c283065d 0x19641f2800f0953) (w 0x2b14087808100ae 0x53426e89050d42 0x20402b83e1079a 0xa945cc414d8cb2))) (q (q (w 0x6240ea81cf02c2 0x10a41df81550956 0x2eb407d8b9f0896 0xf7402a800f029a) (w 0x15c29184d107ca 0x256a0a6c6590102 0xf94268814d0e7e 0x53632c808100ae)) (q (w 0x1fea0b0c12b143d 0x3004100414d829a 0x20432c814d00ae 0x2f8c526414d8ff6) (w 0x53404080570403 0x2ef42548bac877f 0x122452683e7069e 0x15400780570906)))) (q (q (q (w 0xefe1df814d0102 0xc3418882ed020d 0x121c02a8057077e 0x315a083c14d00ae) (w 0x2042438a4d17c6 0x1b2a1dfc0571802 0xefc08344a9858e 0x29bc23d4107829a)) (q (w 0x120c040810708f7 0x2562083c14d00ae 0x41c268c3e50e7e 0x41e0408057029a) (w 0x23da0a6c3e50609 0x12ac214842f154a 0x2041ce81071606 0x19b4562430592ca))) (q (q (w 0x20402b83050cdb 0x19b464d430594c2 0xc141e0871f0332 0x2ca40408057058e) (w 0x29ac14989af14c2 0x29c2149ca65001e 0x20452683e717c6 0x29ba1e0c0570906)) (q (w 0xf0427884f716f6 0x2041f3832e8783 0x1224007857d175a 0x192197c0570906) (w 0x228c4f287890332 0x12241e0832f113e 0x19602b8bad0526 0x10a422480d50899))))))) (q (q (q (q (q (q (w 0x304c56283151936 0x29ac4d783050972 0x15c007896514c2 0x11ea149c081073a) (w 0x1941498483077e 0xb9c0408057175a 0x53402b406580aa 0x312a032c0650102)) (q (w 0x10a421687b90702 0x41c0aa840b0a46 0x28e4040805707ba 0xc52142c107050a) (w 0x2e7c493840914da 0x15c53081a50102 0xa4e02a896501f6 0x304c5368a6707d9))) (q (q (w 0x259453080fb0526 0x15403281a50102 0x13d429e429380ae 0x249c23c8a4d09e2) (w 0x15402b80fb173e 0xc1608380650102 0x46c090826301a5 0xa4c18284be81a7)) (q (w 0x13c45b4429380aa 0xa142258cb30776 0x3c173804301f6 0xa4c083805500ca) (w 0x2562007c08100ae 0x3c48e8b6d09e2 0x20402b829307ba 0x121c32c400f820e)))) (q (q (q (w 0x15c0a68057001e 0xa0c391400f8102 0x1d5c0cc877a80ab 0x217c259888080af) (w 0x27e444040659162 0x41e1cb83848103 0x11cc0a6c9e310f5 0x3c4c689a300ca)) (q (w 0xa160078a248507 0xae01580270895 0x264c4a287090cad 0x1c92149c8310ef6) (w 0x2bac39c4305831e 0x3743b2432f801e 0x2a743d74385902a 0x11ca1ddc7a50f42))) (q (q (w 0x1cc21dfc00f026a 0x2a541df43c1835a 0xb1c4f143dd919a 0xd02226c7430817) (w 0x4d4648447b8056 0x1d845ee87a68973 0x32144284195832a 0x148e0cb8888897f)) (q (w 0x8d232cc1930ec1 0x2e1c141466d8166 0x65c3d2428381aa 0x148e29187ae8ce7) (w 0x1a7e3d2818f0f05 0x278a350c1930e95 0x1c2429984b3055a 0x1b5447586d30d46))))) (q (q (q (q (w 0xab6007854b1562 0x1d220a6c2c70299 0x27d45cb4533833e 0x2a0c25546c1801e) (w 0x1b265f584df0746 0x1b2e00782ed003d 0x3c5fa80dd118d 0x1b961f88a9c8db7)) (q (w 0x2a644ef898d1805 0x21ca377c00f15da 0xe8c06346fb8ce6 0x30aa063cbeb09be) (w 0xb1c3604703858e 0xab61b182ac8e1f 0x2fb4198807512e1 0x125c24d844b0312))) (q (q (w 0xbac2be87c701f6 0x197462680bb034e 0x1c3c09581250bbe 0x1e3205dc00f0652) (w 0xab43a1471f855a 0xf9c15688968e43 0x2ec0c5872109a6 0x1c3c095871f092e)) (q (w 0x3c576898d0e06 0xab615687ae8177 0x2bb44c687030176 0x274c5ef40bb801e) (w 0x1cb60078b5e8e43 0x2ee05d81350e1d 0x1cde562834517f5 0x1f6c44a88af058e)))) (q (q (q (w 0x1c7c17e8363112e 0x263409584710e06 0x3c576870f1346 0x138454186e107e2) (w 0x2bd40a640bb8176 0x113205dc00f0176 0x11360078aed131a 0x1f6c45781a317f5)) (q (w 0x152c2eb84ed1112 0x1c0c4c282c70bae 0x2bb436a898d1272 0x1b0205dc0bb001e) (w 0xeea39fc2cb0256 0x16dc36f43bb877e 0x3c1eb894318d2 0x263439b877e8b6f))) (q (q (w 0x20e44298aed0e7e 0x3c16388550f86 0x76c2ba473790ba 0xbac27d84ff0ef2) (w 0x4dc5ea85970636 0x17545fd85170272 0x1df4163878b0d82 0x1cdc36487870ee6)) (q (w 0x2bb44c6873f0176 0x4de007895f1492 0x1f5c562834515f1 0x2b622bac8931086) (w 0x17c418d86bd09b6 0x145c45f88bd17f6 0x16545f584ed0aea 0x175c2ea85490b2e)))))) (q (q (q (q (q (w 0x2bb44c685290ad2 0x15d6007895f1492 0x3c5df8ba715e1 0x1cdc16385748ea3) (w 0x134a09bc1370176 0x1d1c0d0857587d2 0xb1c36081350f66 0x4dc44f8791158a)) (q (w 0x11ec0c441378e7e 0x1f0c2a0447b8896 0x1cde0d18afc8a83 0x26f23ccc8870fae) (w 0xc6c61b881103b6 0x22fc57e8ac90346 0xbf42a087990a2e 0xbac47b83f108e2))) (q (q (w 0x15442cb84ed0272 0x1e5439b4139801e 0x4e43d087a70f3e 0x1b042eb85d5026a) (w 0x24e4576898d1346 0x3c4af8a490daa 0x3ec23d4139858e 0x4943d9876d08f7)) (q (w 0x1b0427e818b033a 0x3c1638aed0c96 0x2e940638139111a 0x4de05d8529026e) (w 0x21e433c831b17ad 0x15242cb8beb1592 0x175c2ea830307aa 0x1b544c6868517f6)))) (q (q (q (w 0x21d441e852915da 0x3c163884f0f96 0x2ee05d813710fe 0x126c60082bb0b85) (w 0x1d435c4137892e 0x1da407d8bed0312 0x152c444864b033a 0xb1c2eb8329033e)) (q (w 0xab40078aed131a 0x17542c48137089a 0x2634381871f058e 0x2bb439f8125026a) (w 0x4e600780bb0e1e 0x1b2406384f51589 0x2ec09c8beb162a 0x297c16389a08273))) (q (q (w 0x31320cfcc011606 0x170c1458355159e 0x19742ea85890b8e 0x3c576898d0bbe) (w 0x30040cf8ac5058e 0x67e0078aed131a 0x26342ea858914bd 0xc44163800f15da)) (q (w 0x2e9447b84290946 0x4e605d8139033e 0x147c19885790a15 0x4dc5628721033f) (w 0x30c38a42ad8936 0x18604a80608577 0xfa04acc0114bd 0x15fa01fc39d074a))))) (q (q (q (q (w 0x1d7a181c5c30a06 0x6bc3d2880f17e2 0x7c39c82ed05d2 0xc0c2224311801e) (w 0x10a427ec42f089b 0x1c4c48683108a83 0x1e0c3648a4f029a 0x21dc05d8541055a)) (q (w 0xbb433942ad8272 0x1c4449c801f096e 0xab443980c7029a 0x5360078139109e) (w 0x2c0c04a8589156d 0x3c05d814d058e 0xab60d687388177 0xc4626983e70e71))) (q (q (w 0x21dc05d8497055a 0x3c61240bb8272 0xd040158b48855b 0x1ce450d80fb0896) (w 0xe94156818b0ce6 0x23dc21484a3073a 0x21cc1eb8ba5029a 0x2ee09c884f0176)) (q (w 0x1b240408abb00c9 0x22c2040c00f0176 0x2bb454e89a30ea2 0x4da09cc00f1146) (w 0x1c841f88139033e 0x20424b849b158a 0x2ec440885f1146 0x65c57f86908103)))) (q (q (q (w 0x14cc3da4137801e 0xf5c4588363026e 0x4e6440888f10be 0x1dba0a6c00f15e5) (w 0x1d40ce818901f6 0x5343548749096e 0x30844a981410272 0xd8c09b87b50652)) (q (w 0x223c06383d71162 0x220442f8081094e 0xfc438040818176 0x2204581879311ee) (w 0x4de00780bb0102 0x2b143a481ad0ae9 0x4de05d88a3026e 0x11cc3b7812508f5))) (q (q (w 0x30944d1818b033a 0x1ed209cc00f15da 0xf5c1f88139161e 0x4dc5d2888f11ee) (w 0x20405d885f1102 0x63c3504081801e 0x4de34387ae8177 0x213a09cc3d70559)) (q (w 0xd8c503414187ae 0x2a740bf878c829b 0x3c57689a3001e 0xfc439a8739033f) (w 0xcba23dc34f088a 0x213c50087a1057e 0xf743d042bf801e 0xa645be432f909e)))))))) (q (q (q (q (q (q (q (w 0x3c42e877f0eb6 0x112406a8c408a67 0x67c25983f10f5e 0x17e457689a317aa) (w 0x1e0a0cfc00f0daa 0x67c43f875f132e 0x14cc00785df0cba 0x62c2ba818c8a67)) (q (w 0x67c39c418d8a66 0xfa45a242bf857e 0x62c23d84d28a67 0x1b2c0c68533057e) (w 0xa9c24e896712c2 0xccc48a418d8102 0x11ee6138872857f 0x21444278be70efd))) (q (q (w 0x1e144c987a68a83 0x2bb464189a31112 0x322a0cfc00f033e 0x20e43e1877f097e) (w 0x15d6007885110a6 0x1e9a325c9450d11 0x19e66418785031e 0x213a0cfc19f0ae9)) (q (w 0x63433c819f08f6 0x1e9a0cfc00f0d96 0x11ee4448bcf0d22 0x112448780c30b0d) (w 0xfc422480ff0aeb 0x3fc27085748d0f 0xeec1f884490e42 0x268c49c847b18be)))) (q (q (q (w 0x3c1538aed0daa 0x3c1df81368d13 0x127c2508688826f 0x2aec09b46898102) (w 0x127c250872107e2 0x1a1c62e4137801e 0x2bb44d1847b0776 0x4dc270800f054e)) (q (w 0x6340408689097e 0x309a09bc19f0d96 0x4dc42788730ce6 0x4de007818d0d96) (w 0x636007897902e9 0x67e06680f50235 0xbb418a82eb1455 0x308427a83a3178a))) (q (q (w 0x8d21ddcbeb09be 0xa641d3447b8522 0x1ecc1628a2505f2 0x112406a8aeb0ee2) (w 0x268c32e847307e2 0x2f542198aed0bbe 0x166a1d3c6cb001e 0x173c17c82c31196)) (q (w 0x128644687cf1106 0x1be425082eb0c2d 0xeec2ef88eb0cba 0x20424e81370ad2) (w 0x12e43d344a1801e 0x2041d3849d0942 0x2f1425243a7801e 0x12865f584df0746))))) (q (q (q (q (w 0x56c17c825508f5 0x1924306865d0166 0xb1457685df0c32 0x2aec1df4255801e) (w 0x176455283f108f7 0x1836007808117d6 0x1b2c3d28bcb04a9 0x21fc439849d0f06)) (q (w 0x2042b483a710ea 0x27e184809e84ab 0x13c427b82450b01 0xe9e1758ba103aa) (w 0x1e8225cc00f0971 0x309425c868787ae 0x4e44274689801e 0x95436586890d43))) (q (q (w 0xd541a788de84ab 0x128427a84d312c2 0x1c043c246c197d6 0x259c4b04701801e) (w 0xa9c47b83f10e02 0x1b2c5ea86c28e03 0x134c1a7844507e2 0x2043608701013e)) (q (w 0x3c12a818b026e 0xeec30687a68e03 0x1a0c2ba460d8102 0x112422280ff062e) (w 0xefc0c983f10ec2 0x292446586cb0f4e 0x221c36a895f0d46 0xa9c380849d0c1a)))) (q (q (q (w 0x3c12a81370102 0x21cc24a83108c1b 0x9540c5860d10ee 0x154c56d43118102) (w 0x68c4a1851708ba 0x1e443c3877d0f16 0x1b64351817f0a82 0x130c47586d50d52)) (q (w 0x66c3c14541801e 0x10a4252838b0a82 0x1b0404f88f707e2 0x9540c585290b9e) (w 0xc442618081026e 0x325419483a68a83 0xe447e43a79742 0x237c0f889f10fca))) (q (q (w 0x17642c0877518ba 0xeec19885130aae 0x130c0c58beb09be 0x1dc64443bb861a) (w 0x17740b280a10056 0xbdc2de801f0b12 0x1b6437c8adb0a92 0x65c3d988eb0a2e)) (q (w 0x321c2618775097e 0x3c0c58c5d033e 0x1b2c3ba8c5d0072 0xa9c1d383bb0986) (w 0x4dc12a83110a82 0x19e417c41378102 0x7c5ab865505da 0x21cc3c2812b058a)))))) (q (q (q (q (q (w 0x1742095c00f0b3e 0x134c0e0858104fe 0x147c1aa877709c2 0x170c600899112c2) (w 0x3ec15141658b3e 0x140c0a4844b04c2 0xbac495899d0c9e 0x167c54685c31322)) (q (w 0x24ac2c042558652 0xca412a84e105d6 0x71a12ac9910b3e 0x30fc174803f00c2) (w 0xfe1d281b30546 0xf743b889470f5d 0x1e945e584b480c3 0xcbc055880500c2))) (q (q (w 0x112c06a81150226 0xa74495899d0a06 0x984170892d007e 0x12940a4839d074a) (w 0x11341f884150852 0xa2c0958107151a 0x54c2cf85c31322 0x20409b816504aa)) (q (w 0x27c2cf8095054e 0x19e4040813702ca 0x4dc0b282a704aa 0x105438a403f8102) (w 0x1ddc270845b0b02 0xa9c01f8ba10a3e 0x167c2e18c011322 0x9ea01fc081026e)))) (q (q (q (w 0x12ec35240618b3e 0x2f541ee84730ee2 0x2d8c55e4107801e 0x41c3c187a5058a) (w 0x134c06a818b0302 0x30044b083550eee 0x2644145859f0b86 0x27c04a4107801e)) (q (w 0x1842cf81070227 0x1e9a083c3f11322 0x203a095c87307ba 0x197417482f9030a) (w 0x12dc00f84b50d66 0x1a2442787a507ae 0x3c06a828b0256 0x21cc23d87a68257))) (q (q (w 0x18145b84153801e 0x317414f829d05b6 0x1ddc365812b02a6 0xfc4083849d1742) (w 0x264401f806108b6 0x167c2e18a8d1802 0x309201fc081026e 0x1382030c00f0d0e)) (q (w 0x23f2040c5750e42 0xac2083c2451256 0x13540a6412b97aa 0x1c241f886cf0dc2) (w 0x1dec16886570e5a 0x4de4118831106e 0x54e007857d0571 0x4dc0b2c2e503d1))))) (q (q (q (q (w 0x4de58184a7007e 0x2ec3a681990ee1 0x616328885e8177 0xb444588b410f69) (w 0x2c0c0b241b3801e 0x2bb4141861884ab 0x2c243c6427b801e 0xa1413d81290f26)) (q (w 0x2bd45c0427b801e 0x3c0c787b50f5e 0x1b442c486c684ff 0xd8c5768c69153a) (w 0x1e4c3bf878d0507 0x2e0213fc00f04fe 0x20dc3bd814d13d2 0x1de20a6c8231062))) (q (q (w 0x6140d987c7163a 0x61600782e704f6 0x8fc0c282e704fd 0x135406a8225029a) (w 0x10bc54184490b06 0x4de01f81370852 0xfc43658b950f39 0x1dec3648b0311ee)) (q (w 0x23da0a6c00f007e 0x53409b41858852 0x5344cd81e8829b 0x61425583a3072e) (w 0x2c0c25381370d92 0x5360c78792826f 0xfc4138255094d 0x3c1414137826e)))) (q (q (q (w 0x208c149879c8367 0xfc0f482e505da 0x209a0f4c4a71606 0x2c0c01f81e902ca) (w 0x3c5764165894e 0x2542bc853c83d3 0x6142d884ab0746 0x30040b286c911ee)) (q (w 0x100a09bcb03026e 0x3c00f416588ba 0x7a12ac2e5047f 0xb943fa427b85ca) (w 0x6cc418427f904e 0x7a20d9c8371046 0x9ec0d942839346 0x209a0d9c00f007e))) (q (q (w 0x1fd401f81b305ca 0x117463e41b38366 0x277c6128a99079e 0x68c176879d032e) (w 0x201c14886d51272 0x208441588230f7e 0xfc4148837106a 0x303c3354293801e)) (q (w 0x9642ca85170be2 0x1d445fd8c47105e 0x268c4c686d90df2 0x201c1488aed11d6) (w 0x208441587bf105a 0xba40078837106a 0x125c24d8ac5068a 0x208c0d9882d026e))))))) (q (q (q (q (q (q (w 0x2cf43ce42a7807e 0x20a414983d705d6 0x3c01f8823054e 0x2c626a80b08527) (w 0xa9e4148c7b17a1 0xa4e0078293003d 0xae61d183971335 0xa4a173c197096d)) (q (w 0xa4e007801f05ca 0xf0426983e70e61 0x4dc24b803f1802 0x4de007829304f6) (w 0x7c17682e70f39 0x1aa400788291046 0x3c09b803f11d6 0x9ec15c801e84f7))) (q (q (w 0x6cc06381850946 0x31e0078137174a 0x320209bc42f0129 0xfc13f41b3801e) (w 0x2a7441340c7818e 0x125404083f11062 0x3540c640818932 0xcc45f4844b03b2)) (q (w 0x23542cd427b89be 0x1a4c36d8615059a 0x9fe007818f0522 0x9fc3ab85330e61) (w 0x63c13d882f0a2e 0x15a4176879d0252 0x20ac41387bf0b9e 0x201c00f88350522)))) (q (q (q (w 0x29213dc00f0ef6 0x295c14d802b00d6 0x1fdc151810b0362 0x134c20a81c10302) (w 0x1ddc1ac835508b6 0x2c544c88a8b0b86 0x20b44b0827b0b3e 0x31c4118081093a)) (q (w 0xf3c0b2406b807e 0x1e740cb84cd0996 0x68c25980b9173e 0xa9c1f886a90d46) (w 0x20d454e88eb0daa 0x20c4414882b0866 0x264a040c00f1046 0x296176879d0c96))) (q (q (w 0x20c427086e50afd 0x66c052801e82cb 0x3c41488270ef6 0x7c3018ba0803f) (w 0x15a4040859f02ca 0x208c413882d018e 0x7e01f883100d6 0x1174231865d13b1)) (q (w 0x145c25b820d0d66 0x20ac41187bf0716 0x1dec0cd88351042 0x31c250882f1052) (w 0x1292040c00f007e 0x27c2508081030a 0xa4400f806b018e 0x20601f8835100e))))) (q (q (q (q (w 0xeec46f85150dc5 0x208c5f583310a92 0x31c01f882d1742 0x311c12c82d4813f) (w 0x1ab432e88d505f2 0x1e740cb84b70d66 0x20ac41187bf0b9e 0x55c41a88070522)) (q (w 0x20404f80c70d96 0xfc0358829003e 0x27e2cf81128103 0x14542a48c7b0dc5) (w 0x26442e186c5053e 0x2e843028a8b16e2 0x167c414882d013e 0x7c040840105b6))) (q (q (w 0x31c01f882300d6 0x69c269401f84aa 0xb943f5403f87d2 0x22340cb87b280d7) (w 0x20440cb879a8103 0x317432c87a6813f 0x31e00786c2814b 0x7a089cb7118c9)) (q (w 0xc14393401f8366 0x23dc0c28b3082cb 0x283433d4181803e 0x1b450741a38562) (w 0x2434322817904ee 0x3c0ba41a7801e 0x5e6007817882eb 0x132a0d8c00f099d)))) (q (q (q (w 0x3c0bb41c1801e 0x5ee007817a82ef 0x11c2106c00f08e9 0x3c266427b801e) (w 0xa4e00784c884ff 0x1102153c00f087d 0x3c21e42b9801e 0xb560078476859b)) (q (w 0xeca173c00f0769 0x3c1dc42eb801e 0xc4600789d6860b 0x2a62194c00f0d39) (w 0x3c55e432f801e 0xe9e00788e2874b 0x23aa1d9c00f1639 0x3c2f943b5801e))) (q (q (w 0xeee0078a968773 0x177a1eec00f0fc1 0x3c4af43e9801e 0x10fe00786d4887b) (w 0x24ca220c00f1561 0x3c30c444d801e 0x36600780d888e3 0x23d2239c00f1859)) (q (w 0x3c1024475801e 0x5fe007817e840b 0x8ea23bc00f0dbd 0x3c566423b801e) (w 0x126e007862288f7 0x1a4a250c00f1205 0x3c57b44a3801e 0x129e0078bcc894b)))))) (q (q (q (q (q (w 0x1922255c00f171d 0x3c62444bb801e 0x132e00789748993 0x2c62266c00f155d) (w 0x3c5fc44cf801e 0x154e00788c88a83 0x31022bcc00f18d1 0x3c4804595801e)) (q (w 0xb6600782d88ba3 0x1aaa2efc00f15c5 0x3c4bf45f3801e 0x18360078aea8c07) (w 0x602007c00f1915 0x1a541534615949a 0x37c22b879a8c33 0x2a842d18c4281bf))) (q (q (w 0x188e4be82b888af 0x2f6a324c94902fd 0x9ea325c175119a 0x23e452c464f86ba) (w 0x194619b837d09ba 0x194232bc223047d 0x23a413f465186fe 0x1a0e60c82d48cb3)) (q (w 0xa8a344c2ed1001 0xba440042a384ca 0xa2417182488d27 0xf3c13f42498b8e) (w 0xb8e2d6855a8513 0x14921e7c39507d5 0x49c0bb45258eee 0x1a2634487b08ab7)))) (q (q (q (w 0x24341f4469d832e 0x21f2356c17b0d57 0xed451646b3826a 0x1e45da46c1858e) (w 0x1e3c0c786888d87 0x1a74445889b18b2 0x26340f446898e8a 0x64c17687b08d3b)) (q (w 0x1a2640086890ed6 0x6c2349c6931035 0x246c1e541b187ae 0x7960f285128d8b) (w 0x18e2363c3f9018d 0xfe416a46c9824e 0x1b5654a82d48d9f 0xa86150829f11ad))) (q (q (w 0xe1a01fc03f12c1 0x1142f046db801a 0x4d436a89168dbf 0x1b961fc82b88dc7) (w 0x1c06414891f0f09 0x16562ca864b104d 0x142a381c6eb0879 0x13ea285cb33069e)) (q (w 0x1a8c1df470f863a 0xeca38ac5770dda 0x64c549471f845e 0x1cb634a843e8e43) (w 0x174a39bc6950571 0xaf40f447518d3a 0x14d23ccc3f9057b 0x2a723e2c1b70376))))) (q (q (q (q (w 0xec415c47d587f2 0x128a1d8c2d502f6 0x2cec1f444a38252 0x1f401980a88fc3) (w 0xcc0c580aa80fb 0x2ae1f380aa8fcb 0x172a3f8c8c502e9 0x1102151c5c30546)) (q (w 0x152c3a847f58da6 0x6960d2895a8ea3 0xf1c1e483711609 0x14cc4b047f79216) (w 0x93c05985ea8ff7 0x191417c827304ee 0x17aa3ffc3e90cba 0x74417145eb849e))) (q (q (w 0x10c17287f283a3 0xb8e342843e8087 0x175a3f9c36305a9 0x12433048058d3a) (w 0x5fc34880b5083e 0x5dc00b86a3099a 0x49c238843f0bf2 0x5fe156832f0692)) (q (w 0x11c40bb8c0d0565 0x7a44a5843f0bf2 0x113c229866a8cc3 0xf541e8866a901b) (w 0xee62c583b8904b 0xc7c30cc619087d 0x2016163880490d3 0xea435c58b0949)))) (q (q (q (w 0x7bc04d8023022e 0x172c1ad85110792 0x8e28f832d09a6 0xbe201dc18f123d) (w 0x1fd429a409b8fe2 0x7be0c7878c822f 0x1dea1adc2911069 0x14d63b887830d22)) (q (w 0x1fc6413869f1221 0x1fc429a81290419 0xfa40f4865d1346 0x1fd60c787908a6b) (w 0x113245ec2c70ea1 0x25344c048c7845e 0xc0429788449193 0x76c34948d385fa))) (q (q (w 0x2fcc4ef4693914e 0x1ec417288330522 0x211c1ec866b05da 0x118c40d87df1132) (w 0x1c6246dc8b308ba 0xe3c19586b112e6 0x1c6644d83c70792 0x18fc23f86b30899)) (q (w 0x1ac4020805f00b6 0x7e438c890b12e6 0x211c1d3876b0446 0x214344889b1132) (w 0xbb43d882e51066 0x1a4c0ec88b30522 0x17e174881b09f2 0xa4434488db0be5))))))))) (q (q (q (q (q (q (q (q (w 0xba402f881b1166 0x3f41d3876a80bf 0x1a242628a8f079a 0x21f40928c8c898b) (w 0x63644d860d031a 0x5742f482c313bd 0x25cc3588041031a 0x1f7c44c88471216)) (q (w 0x206c04286891136 0x1ec4172883305d2 0x23ec220418d85da 0x1a4e1e48317137a) (w 0x17c1d3876b031a 0xba440d8291010a 0x26da0c6c8b30d12 0xfa432e82f9158a))) (q (q (w 0x226c1f283c90656 0xa4417280850d12 0x1a4a1d3c2e91036 0x21402f818d079a) (w 0x131445983a71116 0x22cc14883a71116 0xb5202fc2e91036 0x21f435281350fb2)) (q (w 0x14ec06a837d034e 0x292c19284dd06ba 0xa4402f88a7120a 0x206c04286891166) (w 0x1ec4172883305d2 0xfc416a405f85da 0x4d430987b91346 0x194406a887d119a)))) (q (q (q (w 0x1a24525832506ba 0x1ec41728833010a 0x10ac084418d85da 0xe9e44d83e31216) (w 0x131646681350d05 0xc5421588bd1169 0x21f41038371115a 0x226c04a8589098a)) (q (w 0xcac1e3835d0d12 0xfa44d1890d0792 0x17c0c683a703d2 0x1ec41728833010a) (w 0x102c45a405f85da 0x1e3c10388ad0926 0x13940ac812710fa 0xba4176881b0f62))) (q (q (w 0x107c202418d8d12 0x222a153c2a70572 0x12343c743a7896e 0x3b4485887d074a) (w 0x214436818d02b2 0x1ec4344889b00be 0x17e174881b0d96 0x6362f4828d0e39)) (q (w 0x17b415882c31591 0x38c074806f0c7e 0x17ec486847102ee 0x12241d344c587d2) (w 0x4d4093887d0f1e 0x243402f885b098a 0xed41f486a90e12 0x1a243ef8899108e))))) (q (q (q (q (w 0xba440d86cb0f62 0x17e41988010e8a 0xac41d3c2c30bd1 0x218a262c17102ba) (w 0x131423883b3017a 0x13161f485fb0c7e 0x14ee1c0820b0a8d 0xe6a31fc37d0cb5)) (q (w 0x3743064395872a 0x19460d48b108737 0x230232dc3d71045 0x1274439468386fa) (w 0x290a339c69f0ce6 0x188c22f46899216 0x1b5c426469381da 0x213c42d885910ae))) (q (q (w 0x1ac64e688868d4b 0x1ebc3d08b830f69 0x1b9618f86e48d67 0xf3a38ccc951109) (w 0x82429f435586aa 0xf3e35589168413 0x27ea3a2cabf0bd1 0x23241d2476b835a)) (q (w 0x1f6604283c88f1f 0x7023efc30b1445 0x13d410a41c188aa 0x206e2498678842b) (w 0x15fa419c6a90361 0xf8401148478b3e 0x1f7e18987de8047 0x31b242dcc0114f1)))) (q (q (q (w 0xc2c583486398a6 0x616185818490db 0x1a2243ec1b7183d 0x300408446898616) (w 0x3e0cd800e8213 0x1a22436c31310d9 0x5a429a4689861a 0x222e1d18a568a6b)) (q (w 0x226e443861716f1 0x702453c2910f35 0x22b63d382f91276 0x2e82459c7fb0e5d) (w 0x27fa464c01f1182 0xaec2c148db87f2 0xc0e2d0830291c7 0x23a63af80dd101d))) (q (q (w 0x20d2032cc6700c9 0x208a475c7570532 0x23b63d0884f026a 0x1fca101c203047d) (w 0xe6c41447f3826a 0x1e9c43988110ec2 0x83e602820e91e3 0x129e2538b7302ed)) (q (w 0x23d620a82430b0d 0x1fca47bc16d05cd 0x226c44647f39346 0x23e645387b29137) (w 0x31321adc35b100d 0x240643f88fd8522 0x202c411839b0eb5 0x20da481c7a1109e)))))) (q (q (q (q (q (w 0x24264d9877b05a2 0x151a488c4b71045 0x22d210ac53d042a 0xacc15a82c7045e) (w 0x22d6519823e856b 0x295a477c38311dd 0xcd210bc557042e 0xe9219ac2150b46)) (q (w 0xb1c28745a381da 0xabc025887c8a1f 0xb1409549158562 0xd24312412b8ee2) (w 0x11545bf861c8693 0x246e34e8b808c4b 0x257234ec69d13c5 0x1ee4214815516b6))) (q (q (w 0x246c3da491d866e 0x1eac562877112c2 0x141c124492b8052 0x3fc14e844b0892) (w 0x1dc448d87ae8493 0x1eac4b087b5158a 0x246e12a879c8a0f 0x1ec43d982d10955)) (q (w 0x1dc449589610f6a 0x1ed2496c7ab158a 0x2b143b8896105a2 0x266c11f49338f56) (w 0x3643ce827b06ba 0x29343d281e91346 0x2b143b883e90bf6 0x24cc2eb85490f62)))) (q (q (q (w 0x24ac28383b50e12 0x141e3d589610f6a 0x10c2e382470891 0x141c1f883f90ada) (w 0x24b449985d50b12 0xed41f487090c8a 0x1ec43cd8a4d0f4a 0x25843da81b31256)) (q (w 0x82411f42478f56 0x2e042eb87af0a92 0x3643ce84e305a2 0x1c243d8843f0d46) (w 0x1e941f485fb076a 0x1dc44b087b5149a 0x36612387ab158a 0x1dc406c873f1235))) (q (q (w 0x258456287a50f6a 0x2da206cc7ab149a 0xbac27d835d09aa 0x1e22104c93d11f6) (w 0x141e06c8247831e 0x12ca123c2470f55 0x135c56c47b18506 0x98c08d48fb863e)) (q (w 0x2f543bd42638242 0x1e244b041298252 0x20b44b0491b893a 0x3640c7891a9257) (w 0x2f2c094882681b3 0x24b628f89608253 0x1dfa499c59f1519 0x2b5c4074935858a))))) (q (q (q (q (w 0x44e49981129277 0x24fe3c884a10f15 0x21e24a0c321054d 0x21fc43d886111f6) (w 0x241c5d9895c90c3 0x251614c874a91f7 0x1d8202ec4df00b9 0x1e124a3c74b0336)) (q (w 0x251e4a3819d0332 0x252641884d7105d 0x11d24acca771031 0x1a14182495d88aa) (w 0x25962998a4c92bf 0x6224b3c38115d1 0x2bea07bc07b01ee 0x25b61858b37182e))) (q (q (w 0x21924b7c13505a9 0x13a443a88990bee 0x236c3a445f789de 0x1eba432c7390e8e) (w 0x22663d687a50dae 0x236e3b681930f65 0x8fa4b8cae9047d 0x30452049758a76)) (q (w 0x141c5334979818a 0x5940c5853309a6 0x3fc283c6790176 0x21411f497d8176) (w 0x23de47b820c92ff 0x1e2c28b831f0411 0x23dc1b1878d154a 0x7a422089a3127a)))) (q (q (q (w 0x91c33c87fb0fea 0x8263b881650176 0x2a9428a84770f19 0x10a410480950b86) (w 0x293c3bf83cd085e 0x62c4fd853309a6 0x2ec12387fb029a 0x19e434f877102ca)) (q (w 0x1dfc0c589fa8413 0x201223bc67902ca 0x147234fc2ad0ac6 0x1b4349434d869a) (w 0x7dc293451d862e 0xa5c63941f786b2 0xa4c2af886a86b3 0x1092149c3b50d52))) (q (q (w 0x16f45bc8a9b049e 0x154433483590b16 0x12ac43587090dd6 0x1dcc3c383b5087a) (w 0x10962c585790efa 0x117423183b50df2 0x1fb2349c7850f22 0x1e1434983b50526)) (q (w 0x2f7a149c7910b16 0xfd43c18781090a 0x136423d83f107ee 0x2a6c2f8841d0d7a) (w 0x1e24255886b04a6 0x15e43be87730f0e 0x12842df85bb0b16 0xed437c42538b16))))))) (q (q (q (q (q (q (w 0x162c149893f04a6 0x146c3ee42538f22 0x293c4b2872487eb 0x6bc39245bb8f12) (w 0x1074230874b0b76 0x12ac37c83f5084a 0x162c2e78253076a 0x19e2129c2930f22)) (q (w 0xa4e0c5816513f6 0x236263808d0b05 0xcde00f833711f5 0x16121fac8e30b8d) (w 0x112215dc5c70576 0xfd620485a107ea 0x10242d082bb0891 0x1aa433e82ea8577))) (q (q (w 0x118651a8444884b 0xaea2c2c8e30b91 0xc5215dc409162e 0x140c2ba44fd89fa) (w 0x140c47a4575888a 0x15122bac4450aea 0x2dbc3ed45458a92 0x21422ddc1b70376)) (q (w 0x1eca33ec8890f62 0x152c402469385da 0x1e0641a88af0d7b 0x14aa349c6931005) (w 0x30d424d47b1835a 0x17a24dc5610ac6 0x18fc631405f85ca 0x11c405a82d48fbb)))) (q (q (q (w 0x1fb621f86a3025e 0x20021c4c0630711 0xaac13a405f80be 0xfa432280dd08e2) (w 0x200e14787e09003 0xec61fd80e50761 0xf2a471c4550be5 0x23e1be8339011e)) (q (w 0xeca171c2e3146d 0x23de23887e10556 0x1c8a47dc1b30af9 0x26063a5893f8f62) (w 0x160a3a8c58b0ea1 0x26a24c2c42f0852 0x120c260492d925a 0x1d2a48ec91d003e))) (q (q (w 0x2eac3a6803b093a 0x1ec4093874a9327 0x23ee47d8992932b 0x1d5439189950a81) (w 0x1d343b282f10366 0xec4c049939756 0x264c5d5874d0eca 0x260602f83b50caa)) (q (w 0x1d5a4c9c2f70b79 0x24fc05d49819302 0x183249fcbab0eca 0x2dfc5f6875f01aa) (w 0x29341ce8336932b 0x143c15d851f062a 0x1d5c3b2892d0ede 0x54a15dc981127e))))) (q (q (q (q (w 0x24fc0a9c2c705d2 0x7a15dc2bb0eae 0x1264243891d0e56 0x26543b282bb0ede) (w 0x1d343ab8981127e 0x1d5a15dc7531756 0x1dba19bc65511f6 0x24fc3ab833702a6)) (q (w 0x27dc0854153847e 0x24cc4b082e90a4a 0x241c622876f1352 0x1c240a9886d02aa) (w 0x1d5c5d587650caa 0x8fc15d893f1302 0x2fec21382dc82a7 0x31342ea812702b6))) (q (q (w 0x12243b7874b1212 0x185400f8345090e 0x1954305870902a6 0x15a449f82bb076a) (w 0x1d643a787571302 0x2eac3a687650ec6 0x80400f415384aa 0x56e514805e82ab)) (q (w 0x222c02f4201862e 0xb761fa83148577 0x17a19bc3df169d 0x271c02f42db85b6) (w 0x109e06e815287bf 0x17a12fc4f704bd 0x13542b7850f8b0e 0x2fac02f456f87e2)))) (q (q (q (w 0x182e07680428b0f 0xb8a213c427163d 0x18c419186650cde 0xd8c08b81fd1372) (w 0xc120fec43d1492 0x20c02f42e386c6 0x27ec4b2801e8107 0x63c4b282088647)) (q (w 0x19e40b280bb048e 0x2c0c04a42098422 0x2e042ea80290b12 0x1ed416883b50e12) (w 0x91c3b887fb12ca 0xa633c81650176 0xa4104c3230411 0x2ec0b282470316))) (q (q (w 0x7d409140298cf2 0x2ea091c1f70a4e 0x19e40b282470412 0xbdc2e841f58316) (w 0x2fec28d845903ef 0x1ed416883b50e12 0x1e7c3ca87b30ff6 0x8440fa87710f52)) (q (w 0x594123818b0646 0x7d601486790176 0x25020fbc51b03ed 0x64c39142098002) (w 0x162c23d42d18e4e 0x4d4508432387f2 0x12962a884a48a37 0x149e099836505a9)))))) (q (q (q (q (q (w 0x20ba1d8c12f0761 0xa3448a461595b2 0x1dc56f4631845e 0x19964cf805e80ef) (w 0x17a208c41100bd 0x160402f423d847a 0x15fe2bf805e8b03 0x17a2c1c58300bd)) (q (w 0x15a426e44df89be 0x106e2b4841a89bb 0x17a2cfc59f00bd 0x102402f45a58b4a) (w 0x1036206805e8813 0x17a207c40f00bd 0x105402f4417882e 0x16862d0805e882b))) (q (q (w 0x17a121c24300bd 0x15a4271466f948e 0x1c8e2b48a6889c7 0x17a395ca8500bd) (w 0x2efc02f46e18dc2 0x1d4e2b48bb08e97 0x17a3accbc500bd 0x2a0c02f486d91be)) (q (w 0x237e55a805e9117 0x305247dcbc100bd 0x22e402f491d8ad2 0x24fe2b48c569173) (w 0x61a4a0caa100bd 0x60c02f41878ad2 0x26064fb805e8307 0x17a169c2d300bd)))) (q (q (q (w 0x2bc402f4995939e 0x2486490805e932f 0x99a42dc56910b5 0x267402f42678ad2) (w 0x266e5bf805e9333 0x270a4cecb7b00bd 0x295c02f499f8ad2 0x26b65e4805e9357)) (q (w 0x17a487c90f00bd 0x86402f49af9752 0x26ce53f805e8433 0x17a4c8c99100bd) (w 0x100402f45918b22 0x26de53d805e8803 0x24124dccb4700bd 0x2a9402f49058ad2))) (q (q (w 0x26fe638805e9377 0x17a4e0cc6f00bd 0x1c2c02f42418482 0x270e659805e8e17) (w 0x17a4e2c5691699 0x181402f401f803e 0x1306260805e8c0b 0x42239fc73f00bd)) (q (w 0x21c02f41098ad2 0x271e627805e810f 0x17a22bc45700bd 0x26a402f4847908e) (w 0x272e517805e9353 0x17a352c5690d49 0xc0c02f48c99192 0x1afe35f805e8607))))) (q (q (q (q (w 0x17a10bc21700bd 0x15a415a41138226 0x24ce499805e856b 0x17a312c62500bd) (w 0x23d402f48ef91de 0xcd619a805e91eb 0x17a02ec05d00bd 0x13f402f408d811a)) (q (w 0x15a62b485f689fb 0x17a2c2c58500bd 0x32c402f43f587ea 0x15d62ba805e8bef) (w 0x17a310c62100bd 0x24b402f4985930a 0x5560aa805e925b 0x17a16ec2dd00bd))) (q (q (w 0xa402f43d387a6 0x17e0fa805e8053 0x2dba0fac2c50fc1 0x119444749cd89ae) (w 0x17f632485fc88cb 0x192622084d71865 0x273e418823b105d 0x208a4e8c5171659)) (q (w 0x5ea4e9c8290bbe 0x205445949d780e2 0x1cb449449d99022 0x27963a8881e93c3) (w 0x1de24f4c0490d9d 0x674408849d0332 0x22cc408419d8eaa 0x6760ce88150336)))) (q (q (q (w 0x1de424e8ae7013d 0x2b9c3cd419d833a 0x27ae3bc818f1167 0x1ee03a807b0f79) (w 0x1ef24f8cc59013d 0x46c066815f01ee 0x27ac031818b01f2 0x3de4f5881513e2)) (q (w 0x27ac0c588150a55 0x3e403a80a082bf 0x3dc0c5815f013e 0x2ae055809e80eb) (w 0x57e0c580f70141 0x20540af807b0155 0x46c06680d101ee 0x1d64f5818b00ea))) (q (q (w 0x205462c89dd013d 0x31644f5407b93d6 0xe456240ab902a 0xc541ce80a681ef) (w 0x20542c1808d0b42 0x1a3c494415f898e 0x171c40e8a5b0cf6 0x203c597815f04ce)) (q (w 0x3cc0218063182e 0x35408a80fb01f2 0xb5c04f813f0312 0x207c0c588150582) (w 0xcc01c89eb033a 0x204403d8075006e 0x307407c40f38156 0x62c09f81890222)))))))) (q (q (q (q (q (q (q (w 0x1ec03a803313d6 0x1cbc055809f01e6 0x1d540c988b280eb 0x20543d8407b80ea) (w 0x1e6c06f860c813f 0xb1c3f040ab80f6 0x201c03d881f01e7 0x27e04f872e81f3)) (q (w 0x3ee5f781050f39 0x4563bf81f51045 0x21ec3c681611061 0x57e30b8700827f) (w 0x9ca0b0c29111b1 0x2420c4c2751822 0x1f344aa87c11232 0xf3c3cd409180da))) (q (q (w 0x154a0cec807101e 0x1b2c052426788aa 0x6643c44273893a 0x251c05d803f0eca) (w 0x59201fc27300aa 0x14cc06c40558d96 0x15633c8055007e 0x26ca06cc4871035)) (q (w 0x30e4ca83df0186 0x1ec1eb842504fd 0x172c1458b228333 0x121c3bc881f0dc2) (w 0x202c0cc8811013e 0xd7445c82d3062e 0x1cac3378a91062a 0x1624208807b0432)))) (q (q (q (w 0x1bfc40a84e1133a 0x2a444cd84c10f7a 0x30c1ef82430822 0x266c4904243902a) (w 0x90a139c0c3029e 0x1e6a121c2731116 0x2c040a583cd096a 0x29044bc81250f7a)) (q (w 0x1ee452684e11022 0x104440a807b05a6 0x26cc06a899b0486 0x121c25b881084e7) (w 0x26343548a89103e 0xe942a486130c22 0x201c3cd87790a86 0x1bfc0a588ef135e))) (q (q (w 0x1ec23e80c10f7a 0x202c4d980d51336 0x662060c41104e6 0x9cc45c880b062e) (w 0x666060866f06ba 0xe9416586410c25 0x207c3f582e5100e 0x204404f84870ef2)) (q (w 0x160c3cd85890332 0xe0c0e187d10202 0x104403d80c10cde 0x26cc06a899b0486) (w 0x175417787108183 0x2044139880b00f6 0x305c3bc82cb149a 0x13841988a23103e))))) (q (q (q (q (w 0x40640a88b90486 0x2bc3cd8a5b065d 0x16242c18585044a 0x1eec40988070202) (w 0x26cc208807b1012 0x204460b87790a06 0xcc4511881f149a 0x205445c824309c2)) (q (w 0x1cba035c06b0182 0xab2057c81512ca 0x2042060c3d700f6 0x5a406f80c1015e) (w 0xd2c38740af80d6 0x202c2ef88108183 0x27b45b2410180f6 0x114c5014199820a))) (q (q (w 0x6ac55387888487 0x152c32442738316 0xb1448d88a285af 0xb82177c30d058e) (w 0x13dc0ea85dd093a 0x1602170c4f503a6 0x1724568434b844a 0x10f42fa8bef0516)) (q (w 0x7540e784f309ee 0x18ac31b881503a6 0x6cc0e981d5039e 0x13c4279850d03b2) (w 0x9dc0b884b2884b 0x10f40f485f51346 0x2ce440a8877112e 0x109442a8c0115a2)))) (q (q (q (w 0x7640e981d5039e 0x13c427981b30a1a 0x9dc06a844a82e3 0x7540e78c0115a2) (w 0x2b42212c81503a6 0x73c0ea828b0b8a 0x19141f4447d83a6 0x5c41718854896b)) (q (w 0x5c643b88930286 0x50c0b88b39112d 0x1104524893d137a 0x219c2128317087a) (w 0x227c23e84b517de 0x50e0d988151802 0x250411782551059 0x9d418984f709e2))) (q (q (w 0x18dc1f480ed0c8a 0x7540e781d308fa 0x7a0b8c1b3102a 0x134c012803d07ca) (w 0xe1422582730242 0x1954152830d01aa 0x11f46008171076a 0x960d981d5039e)) (q (w 0x13c4012834b04e9 0x6cc40a847d09ee 0x2de42868892804b 0x13c43f48025133e) (w 0x7540e7847d09e6 0x23540a181d903a6 0x6cc600889f087a 0x9412a82e0804b)))))) (q (q (q (q (q (w 0x1eaa012c43d0bea 0x1f82012c0250d96 0x9a423e882d05de 0xba440a403d84aa) (w 0xf611f803d0287 0xf41768489048d 0x238a012c23f004a 0xbb438c403d8522)) (q (w 0x1b741564171804a 0x1f8422e82c3048f 0x21043e984e70be6 0x2b4444f8025110a) (w 0x74c13481cf03aa 0x20b40b881431802 0x9611f82e5047e 0x32244aa41438ff6))) (q (q (w 0x1e448583c482e3 0x233409a86d4839f 0x756439882903a7 0x10fa0e7c025039d) (w 0x21c445b42738e6e 0xbc23c83ca854b 0x6cc062810d004e 0xbc0628b2e805f)) (q (w 0x3144858c76805f 0x9401784090886 0x3140458012821b 0xbc07e810d047e) (w 0xf2c1c0801285c3 0x110c06280fd05c2 0x23c2170c10d005e 0xf340868195055a)))) (q (q (q (w 0x8fc172802f120e 0x3140d982e10216 0xb864b3823e821b 0x434171c4290ea5) (w 0x151a086c02f0886 0x9c17081bf0386 0x3140868a1506fa 0x5e2086c02f0886)) (q (w 0x9c32989551912 0xf2c06280d500da 0xbc221843f0bf2 0x11e4017844312e2) (w 0xbbe01386c485c3 0xb8422180c50ca6 0xf2a186c10d005e 0x110c1f8827b06ba))) (q (q (w 0xb8421f86a30f4a 0x4661868119005e 0x74e44081d3106d 0xb8a186c29111ed) (w 0xb8e170802f0886 0x135c21e822f1649 0xc4e35c86a70f82 0xd741e6827f03a9)) (q (w 0x1b411f8ae90792 0xfc41da83110d52 0x46417080d504aa 0xc5208cc02f0886) (w 0x73c1ba80530146 0x1dd4012890b00f2 0x1c08581190316 0x102422181b3018a))))) (q (q (q (q (w 0x4a03cc02f05c6 0xb8422180c505de 0x4660178079021a 0x46411f80850d89) (w 0x110c08682e100f2 0x2140094079805e 0xf22009c0c5004e 0x110c00986c51956)) (q (w 0x8fc0128079005e 0x24c17287c08027 0x134c0c581af0dc6 0x2a1c1e187cd06ba) (w 0x1b4017844307e2 0x9c32981b30216 0x24e06280790026 0x70c04983bd0a8d))) (q (q (w 0x4c0628027037e 0x9e1f085b08027 0x4c03c83c90796 0x4e012802f0886) (w 0x22c57480270791 0x110c03c8013047e 0x4e3658025005e 0x160a013c479165d)) (q (w 0x44406785b3020e 0x7a017c1670862 0x162c15240798836 0xc52049c5bd0b82) (w 0x944ad40c5804a 0x41e0128960819f 0x2d2a085c0251445 0x943a5410d804a)))) (q (q (q (w 0x4601280108223 0x305a005c0250015 0x940c14119804a 0x70e0128ba08307) (w 0xf9a0e7c02508fd 0x9414a41d5804a 0xa560128c5884ff 0x270a170c02511ad)) (q (w 0x944c342e3804a 0xc5601284c085df 0x2b121a5c0251499 0x941504375804a) (w 0xe0601289c68543 0x6921c2c02508ad 0x9448541a5804a 0xf16012863e877b))) (q (q (w 0x23221f0c02516a5 0x9408943e7804a 0x1096012852a8227 0x2cda218c0250fed) (w 0x943d84443804a 0x11e601284fc88af 0x25b223ec0250fb9 0x94496447f804a)) (q (w 0x13060128964896b 0x55216ec02505b9 0x9463f4155804a 0x9601280f6898f) (w 0x107c05c8b510809 0x1c418f886904e6 0x2e61888471008a 0x3b401d88c50749))))))) (q (q (q (q (w 0x3b416c40f7831e 0x4c19242d99076 0xbb43cf44058f72 0xbfc1808a2089cf) (w 0xbfc17e896e89e3 0x20fa27ac4e709e7 0xa40cb8733084a 0x13c2014c18b0f3e)) (q (w 0xb4c08544f18e06 0x13f61e682ac89ef 0x1df441f8ac10322 0x25e408c834b02a2) (w 0x10444d982d31482 0xa0c279415182d2 0x20840a88283907a 0x1fba0a8c7ef05ca))) (q (q (w 0x1a8c279452b85ca 0x2084061828289e7 0x9a40a884e10a56 0x1fba0a8c7ef09ce) (w 0x3b4139428385da 0x54441d82830f3e 0x20820a8c2ff05f6 0x544141c52b09e2)) (q (w 0xb6616c84e682a3 0x157c4d488051095 0x13ec17588490a2a 0x1104524893d15b2) (w 0xc0417e82fb087a 0x210c27881511072 0x5463f782e51042 0x17602e84171481)))) (q (q (w 0x1e7c01d84930ef9 0xbae3f7829105da 0xa441f85630559 0xbac42482ed090e) (w 0x110432e86d311a6 0x1fbc295882107d2 0x2084279879e8053 0xbae17282ed087e)) (w 0x13d441e80c305b1 0x137c21f86a30d2a 0x54414182e51042 0xa8c2690fde))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,30226724568579882954801181),(8,98967590600851),(9,14161666199),(15,119861197521010),(17,1121523315909451977),(18,1013396238089986185),(19,117661905805458),(20,9335106464014012014647),(21,14429577351),(23,188591442872195216207427061292494920106301537737867378),(24,128106460790951),(26,7416311777694326096007),(29,1441184320109928477),(30,544988887064698912),(31,16979787809),(33,14362787926),(40,770203506942501000),(42,139098825392161),(43,837755302798901281),(46,8671010166567827824754),(47,86871888511009),(48,927828391166738462),(50,856730678146176996345218301983),(53,986406528108871734),(58,100065826226209),(59,61057211016662830317445259),(60,8043748806619643363474),(61,12214255649),(62,7674633752569162375303),(63,1008920129541636238),(64,1117015863494377505),(65,118207567519858),(67,9187537010630480781426),(68,8634058129426230091926),(70,74961149299900563212877938),(71,8670956121173276352647),(72,47524444648866386333053929133809156230),(73,7626810007714493832351594782195768),(74,136905574105288),(75,12618009843415447429145),(76,139104932528309),(77,2213861508018545573910),(78,8671005660219488985293),(79,123707273224246),(81,62871558931738411075223692),(82,123155906756641),(85,64684246675877801239207990),(87,66195403752197569445617687),(88,8670879544034477555811),(92,18943588250979731433760804757630607382),(93,86871888822305),(94,117570471193471488694116358),(96,13208332681419567013961),(97,8338914727845095194738),(98,14228750536),(99,6107578394),(101,950361788171845811),(103,139103322103968),(105,64078972100324597892792456),(108,139102919049249),(111,963870386419859479),(120,118477903405421912725274630),(121,68723436617760),(123,3209999211993493659677),(124,1135009372893020214),(125,767579045237236939775961128998),(128,1008919578443186230),(129,7859263322892843270280),(130,11437499272096421175334),(131,16980385992),(132,1135044010731700339),(133,16980336840),(134,71032878418060948539039944),(136,76171477279255118197964914),(137,1139547607003398258),(138,7600896313666168094752),(139,58830449360938),(140,14698479773),(143,7416419864085382987921),(145,9150634509235016376468),(148,8043618172539943247899),(149,94906506713487256041439262),(155,136904634441928),(156,6510207008),(158,14955417426364607916704153666395979791),(159,4746623645332425819207001845456928),(160,981897974974726225),(161,139103321661585),(164,76473561110659443088392348),(166,1134992876326101023),(168,15771131959),(169,123709487775768),(170,1013428127685787762),(172,86441553801713007995387935),(173,1058472919313989746),(174,117570471175457090184601610),(175,792356586808438597562869219360),(176,4464634540573118095392),(178,86871888756769),(184,8264852994036614610977),(185,921139219441970303187357696050),(186,1288047087694594070),(187,1288047087694594062),(188,1288047087694561294),(189,1288046537603203086),(190,111829918476942290041921591),(191,2028481148238286038349670804348957),(192,1035947775492735176),(193,9150643533479386071154),(194,126458267345102),(195,981902930159935603),(196,11438305440069220491314),(198,960735165926215885232177168415),(202,1008893188151312417),(204,284755831075917288663650066470),(206,65893320177534707198853134),(207,7932820613957418115208),(209,37783396492969945877331994),(210,1139534414675697817),(211,1072108970797892674968132771862),(216,1585320401054588960),(217,183),(222,91819019944070),(223,94018043199622),(224,1585333595798167584),(225,16980181149),(226,220458792681506),(227,95117554827398),(228,1612398074918617126),(230,96218407854095),(231,986402131404865678),(232,1139547610627408053),(233,5111707018196975146580953457221654),(234,123709286916241),(235,1058459725644046478),(238,215507903242246),(239,161635054706694),(242,1040455772025577647),(244,416),(245,819750800968704134),(246,224308023345251),(247,1053928081825472543),(250,32439351377949),(251,66526359658529),(254,1193230081073897613502191620003075063078338570),(255,163834346430474),(256,1058472917166080071),(257,15772000427),(258,68723436568618),(259,1058466322915647630),(260,846853145309220564802562342919),(262,190221619118106),(263,56221766037669437796352171),(264,14362001441),(266,1058470170803470504),(267,9335174026810422042738),(268,1049459124130234482),(269,8707709974640019611793),(282,4206308038458818846738),(283,11289920815357093109778),(284,1013423729169260689),(285,517972787932479526),(286,99517816004722),(287,174),(288,1017931725567844466),(289,136129065503743931046839593349617379590150),(290,837769598330101906),(291,30226724537054685093445664),(292,9187528014428556943513),(293,162184676409378),(297,1116978477884399644),(298,187),(303,134702188298408),(305,815239503753166984),(307,544992186270933048),(313,47834259308566),(317,190221619183690),(319,123708950970525),(320,1040445877025063113),(321,7718068279),(322,9150404802557564420126),(324,1585320400450592800),(329,113810057953313),(330,123705595469969),(333,9187311814154826997899),(336,1121498023584948377),(337,1121523862779265176),(338,9298276029016866521177),(339,846853145309220564801958363154),(342,6510215200),(346,94909974516707936260407322),(347,8707921672962785788108),(348,1540278906820018198),(349,1139547608681250930),(350,63779392602162),(351,118210990121095),(356,11585325462549315379253),(358,1540279456911474710),(360,86871620321313),(361,986406529787306098),(362,1558295504352788506),(363,563013182521401386),(365,9335174026812032729202),(366,9187446934790850691186),(368,98967590625448),(369,8302003222002040750194),(371,1504246261309063182),(373,11744796739),(375,9335038907827156017351),(385,9187518997333362139250),(386,1504245711217672206),(387,63140865398124028221031240494364557378),(390,4464377808454443851798),(392,17594266599438),(393,4746653355892999837050313785360439),(394,8523382168583935721586),(396,1135036313882026191),(401,4612231017210795745367),(402,127008023109782),(403,12027664488512367419398),(404,4612172457220426514492),(407,6510280736),(410,9187537018878160076914),(411,7637875372410832822414),(415,9150404799260976144438),(420,386577385977468426903657640620680349458458),(421,15101288648),(422,4427691511732232421410),(425,896308694488260742),(426,1049461872507076811),(428,7707625170971742172478268967952418),(429,1116994974383554617),(437,1058460275534078091),(438,12175328513094859710474),(439,12175328519691929477130),(442,15101132957),(448,8043744285425212391538),(450,616562451916671906465533198450),(452,70730204146717879035895949),(455,114363102224523),(456,1666466566462398514),(457,61479310120983581885907998329176211490),(458,7564079388915934544008),(460,129207784546474),(461,3357573164031870754841),(463,136355079921832),(466,10551803340134145040406),(467,1747451635095265314),(469,123709286916303),(472,856757880895007686586643243027),(473,30790016974870),(474,413),(475,12322888959833724805134),(476,37783396492986989851140125),(477,66528238829624),(478,116562259992721),(479,1558295504352665631),(480,1013412181545558074),(482,1058470171944542347),(487,409860003831472142),(489,136901345615986),(494,563016481660305512),(495,1017933926738837618),(496,98967590600871),(499,76472601839426413760987250),(500,432),(506,1121514519010951282),(512,9335174026812368273522),(513,282280555275775397087943393298),(514,15503909071),(516,118211795902578),(517,208915598762043),(518,120410819158130),(519,117112149532786),(520,120410953375858),(522,118211661160562),(525,981901281160478835),(530,123705796829329),(531,1013393482733314071),(533,139104932905173),(534,1135036308512653446),(536,8523382166934332252302),(541,9187523510829667803318),(542,420),(543,428),(544,424),(545,1058466322848104590),(547,968389382095683719),(550,32438948806682),(555,15100780689),(557,1049465171444646094),(559,10551929453568162258958),(560,9187577554025263587538),(562,9298276029012705771609),(564,2434136767347830231678982132613144),(568,17594266632214),(569,454634856505781752285016908601761049657410),(570,53332220182560),(571,711654508266266652),(572,75264155635162102235725938),(573,63779392733266),(574,8670987648569691291822),(575,581898015011997952938223976583),(589,2535600817008836460937697976139808),(592,66528238952536),(593,10551947467966604615705),(594,8389558349),(595,86446239720617418101612558),(596,37783174879837282938126358),(597,68727597850684),(599,563013731606028348),(600,12618090910408166268998),(601,1558304301049831450),(602,1139547610426384498),(603,193520556695584),(604,968323951623405599),(605,32989308665882),(606,3813882065134531181969828853543102339344777250),(607,1008919576832491553),(608,123709756219537),(610,16616688732438838041762871605100363782),(611,1139497027656360073),(612,68726658187306),(613,3579078225698459222047),(614,436899196801646618),(615,32989308600346),(616,123709756678351),(620,194620672491619),(621,194621209395299),(622,15705333875),(623,129208120270962),(624,15705358563),(625,15436898419),(626,10551929453568162258970),(635,1139531116678078578),(638,14026547232),(643,968360791773462561),(644,124807925784691),(645,8560329705974331482318),(647,124258908258418),(653,11585118278274758623263),(654,60149335686491133622616095),(657,1053965468711075873),(658,1049465171444301974),(659,12765556771658379026443),(662,94904698711896048877920306),(666,8043618171434928898079),(669,1058470171138973835),(672,517946946456313882),(674,1058470170803388525),(679,1842040973782655010),(681,66527366414392),(684,8670987641972487217325),(685,10551803340134145040398),(686,138554371571884),(692,1666451723256750181),(693,4243215057748501389391),(695,97863179329587),(698,70428452356703584060072050),(700,8389558379),(701,136902688047273),(702,136351656902713),(703,134155586912370),(705,134154512908402),(707,8707921675711564857458),(712,8338910223695174844530),(714,86446239720617418101612566),(716,13724918087124272185396),(717,7626493056676983223133020365422626),(718,13724936103172250435636),(719,139104933027954),(720,136905641074802),(721,86441406101657428185833501),(722,139104664330354),(723,117112015798416),(724,941344690761965702),(731,563016481056235599),(733,1630431714076123171),(744,66527433523256),(749,1049465171377447046),(751,53332220174368),(752,14351864145614343323654),(753,8486466158039661658246),(754,14499438098204019736582),(755,14647012050793696149510),(756,213311967100962),(757,34458075482583139919085586),(758,14942159955973048975366),(759,15089733908562725388294),(760,224856839192610),(761,544988887131815968),(762,3449143),(763,118211795402866),(764,3514655),(765,3547451),(766,4612095891077415190557),(768,23576488605835282509545478),(769,26599578080260235488083990),(770,9335174026808475754610),(771,282270278373146871828672757766),(773,963870379506655255),(774,409860003831472150),(775,3514653),(776,3383583),(778,108207347195519275251580986),(779,1117015865104793657),(780,48384350666774),(781,216060746170402),(782,14362820694),(783,14499591248083033849922),(784,71032915262005098922950770),(785,1292580927314640918),(786,66195551420748845068066905),(787,3186983),(791,3186987),(792,777461105199692869803893530679),(794,3186995),(796,26296202859679909463449626),(797,3383607),(802,3547447),(803,3383611),(805,86445058993852977741291542),(807,190229135450194),(808,7416298266895443984529),(811,11409866894),(812,157786428801056),(813,927843784329928762),(814,3547457),(815,1058472916629209118),(816,16616688734915927710245041187701604370),(817,3187015),(818,1062978720179241074),(819,3219787),(820,14942313105852063088706),(821,15052993570294320398402),(822,4206308038458818846743),(823,986406529451376754),(824,1040445326933483655),(825,1139530563096100897),(826,3285347),(828,123155906789409),(829,1711436585998639164),(830,8634085146068742004762),(833,1058466322848489614),(834,3514703),(835,927828391167139870),(836,1040445326866129038),(838,3383639),(840,1558295503815794719),(841,16643981342),(842,3514711),(846,8389484604),(847,68725986779168),(848,981897974974726176),(849,3514715),(850,7505070978810781986970028349177906),(853,287),(854,17044175241230),(855,118210788769875),(856,8634112177563386011744),(857,911200039874679658851469107230),(858,1135036313882026195),(859,1116972981198831736),(862,8389484603),(863,1121520566325100658),(864,37783396425422549006376994),(865,62871780292669494613074056),(866,8634058125027579117706),(867,63228026216474),(868,215419400557778545337688121373),(869,159),(870,297140974714950986839901093940),(871,12765664862997775466522),(872,3416427),(873,3481963),(875,111829881547431942942285874),(877,981897982156300435),(878,30226724537062932370325538),(879,117570471080877648846643206),(882,103367400792108542871592982),(883,1049465170840576134),(884,3416435),(885,3449203),(887,4612231007312640475167),(891,396364600662482975),(893,1008926173902356513),(894,13355924648406880313355),(896,96722330548270654896406560),(897,371),(898,74961665921324610918760480),(899,138554371571893),(901,1017933924591100018),(902,122408203798455938494070850),(906,34760233285631685872205855),(907,12322888965331752706122),(909,114363101986891),(910,11437373169657520209951),(911,517946396499173398),(912,1288077324264357913),(913,1135044010866016371),(917,124259512524914),(918,343),(927,563012631691485213),(930,117279825469335656152186912),(936,563016481593188412),(937,981902930495455347),(940,1139534964968824946),(942,1693419988130259005),(949,123708950945937),(954,123155906691105),(955,128107534688406),(960,1117021362931605624),(967,37781108803955435071840278),(971,7711644334306893152404),(972,522480784801194034),(977,1441218405239021600),(987,136904768422005),(992,837749804301860922),(994,199018785882147),(995,1116992773615460380),(996,14315123807345938333762),(998,981864992377716826),(1000,98416425255046),(1002,517972787127312463),(1004,936862535235526801),(1007,16980336853),(1008,4026990624),(1010,7674534665130150518817),(1014,409868250168680467),(1016,96722109187342873920225336),(1017,126034464707929516676702239),(1018,1116978477548183583),(1020,136904701190297),(1022,1121523315976560841),(1023,282280554242631612774928891936),(1024,18438295717155610491609113),(1025,32989040082969),(1026,8389492795),(1030,123314123386405015691821122),(1042,15052993570294656000066),(1049,1855536378696818720),(1059,1139547610090717298),(1069,138555177107571),(1072,7261716727097430492021553269260367),(1073,129207784661197),(1074,916151800548384049514618216498),(1076,463919145969901590),(1077,68727597850732),(1078,1058473471284658290),(1079,711652309847171095),(1086,477436539572674570),(1093,15168348274),(1100,7505070978810781734718419558088734),(1101,113648177664786774172270688),(1107,819742001720664094),(1110,554644894634229053001608462366),(1113,12214255646),(1114,139103993348269),(1116,120410953269362),(1117,1504255607157899334),(1118,68727262240827),(1119,196819561537571),(1120,113813011112078),(1121,3383655),(1123,517946396431958042),(1125,1117019166458323040),(1126,10551947470165694996502),(1127,708176663915671796788658708502),(1128,616564261504849560192244039702),(1130,3449209),(1133,1116979579208007713),(1134,8264979067335235330075),(1135,124259109585010),(1136,13892706439),(1138,1693419988130259032),(1139,8486484160886587252763),(1140,8043600154838469697559),(1141,1116994972370288697),(1142,8043708259925788049435),(1143,8670956121169920614514),(1145,1612348596895367238),(1146,1017931725836279922),(1147,2176968032515577339926),(1148,1116992773749678110),(1149,1062978720179503218),(1150,11806479223651947700256),(1151,936862535436583047),(1152,792356586586802898517040226336),(1153,539804123671144490682269941792),(1154,9150625516333104226419),(1156,138550948626493),(1158,3547423),(1159,8338874179505261527154),(1160,12987435671675854077984),(1161,12617969311018801094687),(1162,94904587999884968685109298),(1163,10551947470165694996494),(1164,10551974509357457203214),(1166,1040451375120064627),(1167,1441184320109936669),(1169,1013423728900579470),(1170,1396182408629731366),(1171,118211527385238),(1173,1139534414206156858),(1175,2629947),(1176,139104932503705),(1177,139104932405362),(1178,927827290380279867),(1179,7674750867052342616200),(1180,3514721),(1181,8043618185727237677083),(1183,1135044009322422387),(1184,9003029041347177382002),(1185,6510280783),(1186,702645112874147868),(1188,8634112156672665083962),(1189,3416379),(1190,2580767),(1191,4612208486017445126173),(1192,1008926723591340128),(1193,1134987379708313724),(1194,1008886590141939808),(1195,30226244885683271100694562),(1196,8634112154473641828406),(1198,544988887064903712),(1199,1932087675817869326),(1201,9335065931070697062478),(1204,129204025663563),(1205,1117021357562339383),(1209,118211795427475),(1210,129207784562827),(1211,136351656837177),(1212,1058466322848080019),(1213,3449175),(1214,968374535803076641),(1215,13892722831),(1216,968387732828217458),(1217,2547999),(1218,14295646322),(1220,9150593984536427307062),(1221,29319698144468883111936022),(1222,3416445),(1223,8301854576270732017718),(1224,139104932528242),(1225,1693419988130267169),(1227,9298217486069330952306),(1228,1139547610090455154),(1232,208923651973180),(1234,4219253764885110406635521900691482),(1235,968388282987126926),(1236,139104932921458),(1237,1139547610761625714),(1238,1139534962686836850),(1240,8486484121853924925523),(1241,120410952876146),(1242,1035930179346415677),(1243,1058472919582457970),(1244,9187537021625127215218),(1245,1099007517198532722),(1246,1612355193964904486),(1247,8486488680436113932402),(1248,76170628638939238846660722),(1250,569518312461471699435135221875),(1252,8633787858466026315806),(1253,1058473471284396146),(1254,109412029908202684592807978),(1255,70730646787462470421659686),(1256,13208413755560050876454),(1257,8265069188805604884512),(1258,810742502202261534),(1259,10551893411576601034759),(1260,1139510771551305782),(1261,116009685147786),(1263,53330340937759),(1264,517963990832963606),(1265,208915598762044),(1266,76169041795563252294844470),(1267,8523413684433464967302),(1268,104576326557677773400432651),(1270,3039543),(1271,927841585306673206),(1277,123708950970513),(1278,9298275992726473170974),(1279,13651153631026661179442),(1281,2028466290842674116885172300431366),(1283,1630371791766306890),(1284,16712007737),(1285,1117005969499996217),(1289,129207784136843),(1290,1058466322848465038),(1291,206716307021912),(1294,8523413693231168536710),(1299,6789122481387425939603),(1304,11585073225236054728730),(1305,1139539913509036205),(1307,12322906976431257542726),(1309,3357699279667662995478),(1312,1058466323049865370),(1316,3449191),(1317,1040449725315760270),(1320,8043744286519219970071),(1329,53332421574688),(1334,15101173920),(1338,2028466291749516060052333485178886),(1342,2028466291749516073564784185065478),(1347,1058466322915647686),(1350,16712106153),(1351,118211392749703),(1352,120410617782426),(1358,58829979664463),(1359,53332421525578),(1361,123615100291544634567647238),(1364,9187500967539139477657),(1365,1414162721943052317),(1369,1441220608355901472),(1372,1585320400987529296),(1375,1711543788650274848),(1377,122407096840658888262115334),(1379,1139539913509298381),(1380,222108060123170),(1381,1058459725644292241),(1383,15101198369),(1386,113811668459574),(1388,1612355193965133894),(1389,1657384043480358991),(1390,28723388447),(1392,12987052816778052313120),(1396,932356186829086859),(1399,6789217058629136621718),(1404,37782953631507185939152930),(1409,138553096478876),(1414,8670983144970063831185),(1417,179776862453794),(1421,37481017459632091525709858),(1427,9150593984536695742522),(1429,136904701657257),(1431,119861130453138),(1434,1040455772629491847),(1439,9298194954321929101383),(1441,14429634631),(1450,1135043460975263849),(1454,222109201014823),(1456,1135036313881641130),(1458,111829881506892948957519927),(1459,8671005660219421368459),(1460,138554237534410),(1464,124806650757288),(1466,1666466560019808338),(1468,1693419988130259000),(1474,2068998919981883390543564107759622),(1476,16711614581),(1477,16711065657),(1478,136903225057464),(1481,15101239470),(1485,1040418382992457758),(1486,11437499272096421175318),(1489,9187239745015581425809),(1500,1121523315976626377),(1505,931043344219167655751412547668),(1507,118210789040281),(1509,981870484633411611),(1511,8265123242997524987979),(1513,1008905284121591904),(1522,1711436585998639211),(1524,127008761258150),(1526,127008022642823),(1527,11437373169657520111647),(1529,1842027227270045730),(1530,1441184869798633497),(1531,114861825377949682839814200),(1533,940872213253314431472340795426),(1534,10551974491763392094230),(1535,968367938397724810),(1539,1035914785915191329),(1540,96218408665131),(1541,13208332681419566997542),(1543,1657393389329047629),(1548,14429085719),(1556,8670956117324985655441),(1559,3763586179589405425670),(1560,450391852064268298),(1564,127008023060630),(1565,16712106041),(1566,12765628834200420605963),(1570,14020966784797604536352),(1571,113648177664765879021682744),(1574,1441220604195176480),(1576,828762947891413043),(1578,708177872841491411418101317646),(1581,837755302261809179),(1584,9150566947541339070491),(1587,9298140900131283918875),(1594,981871590654828571),(1603,1035914782559707169),(1607,1139547059864403996),(1609,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c01482eb1079 0x211422086d3140e 0xc0417e828302a2 0xb9406140298fde) (w 0xba4404415189be 0x13ea014c7ef0052 0x21c0c142838aca 0x21e26f830b11be)) (q (w 0x60e0ad81e7047d 0x1afa0f3c405003d 0xeac1cf82d9881e 0x7c40de83870792) (w 0x243c0438418837b 0x26dc1cc81bd001a 0x56c172821d0442 0x60c26f89e710da))) (q (q (w 0xc244cb408783ce 0x21e0d980868307 0x97c2e585570221 0x2fa433281e304fa) (w 0x6f626f8399018a 0x243c2ec843b0221 0x342c88419037a 0xd4419883871282)) (q (w 0x26dc33280c5065a 0x222c04384df0732 0x7c4a041bd89be 0x2e4a0f1c88b0bb2) (w 0x26ec20781bf0416 0xcec19680c50b4a 0x15540de84df03c6 0xdcc06241e3810e)))) (q (q (q (w 0x23ec0f3c587065a 0x78e04381e3092a 0x222c47d81e7010d 0xc3c4cb408789be) (w 0x6f4043853903c6 0x21c1d180c483cf 0x78c0c141e783ce 0x79c0de80870a72)) (q (w 0x1bc0998176810f 0xaf45c583b28307 0x1d6c390884c837b 0x15dc18b86ae83c7) (w 0x1d6406241e789f6 0x97e1be866e83e3 0x9f605d845705a1 0x91e01482f5048d))) (q (q (w 0xbae2fb8c390189 0xbac1cc820b047d 0x72c107420b89be 0x272c11e821d03d6) (w 0x23d412085750a1e 0x2fb410581bf082a 0x72e26f82eb0732 0x7ae12782590f31)) (q (w 0x114097801b1709 0xc44238827308a6 0x82e01483f913c2 0x11642288a0304f5) (w 0x1b7c34b420f87f2 0x280c235830505aa 0xb7c10d42418052 0x6ec60587d68437))))) (q (q (q (q (w 0x260c0ba42d5836a 0xcf40ad417584ea 0x9ea016cbed005a 0x7cc08e415b883e) (w 0x7ce06681ab033e 0xb7e30c83af08e9 0x9e45ae81db0bd9 0xbae01480ed0e3a)) (q (w 0xbb6221851d150d 0xbee5fe894d1555 0x961f280250151 0x28a17ec1ab04fd) (w 0x2140d48067077a 0xbfe07a84488147 0x179a180c0290e19 0xa4002433b8052))) (q (q (w 0xcf601485ec800b 0x19a21a8c0290bdd 0xa43e443878052 0xebe014866a873f) (w 0x1782207c0290c3d 0xa42f244178052 0xc1e01483068833 0x2fea20fc0290d99)) (q (w 0xa4239443b8052 0x11ce0148af88883 0x2a8a273c0291585 0xa425e44f18052) (w 0x576014815c897b 0x181a05ec0290179 0xa409e44f38052 0x3e014800e827b)))) (q (q (q (w 0x198227ac0290d81 0xa4262451d8052 0x11a60148468898b 0x2092295c0291019) (w 0xa40bf45338052 0x14e6014860082ff 0xd222aac0290db9 0xa41ac43498052)) (q (w 0x126e014849a86b3 0x255a0fec02903f9 0xa405c455f8052 0x2e60b481288053) (w 0x5fa03cc079165d 0x49c26741298322 0xdfc460810a82ff 0x204c28e41918116))) (q (q (w 0x8ac119879b00f6 0x273c25d85410372 0xf14111831703b2 0x24240928ae909c6) (w 0x6cc02d82e50322 0x52c045837f1496 0x1c1c1224575828e 0x13842568543130a)) (q (w 0x15d4061834b073a 0x3402d81470322 0x292c17283c71182 0x360d9808b06fe) (w 0x73a122c97705f1 0x36045837f001a 0xdfc04588c10695 0x216c018822285cb)))))) (q (q (q (q (q (w 0x1034181403180b6 0x188c27240318062 0xe7406242f981da 0xf1c57488c10062) (w 0x22c00685e30366 0x2304085837f000e 0x1e9a018c37f0116 0x1eba181c98b0c06)) (q (w 0xa9434e896b0136 0xc0e02183031312 0x103647c88ad0f65 0x3b440c869d103d) (w 0x24240218303081a 0xc5c17280310322 0x22c1e383cd15d2 0x4940d9800d06fe))) (q (q (w 0x51c0a58293029e 0x26dc28482228063 0x178c5748031078a 0x1c02d837f0116) (w 0xdfc04581cf001a 0x20c447e88ae800f 0x1962006c8b11032 0xc6176845f079a)) (q (w 0x1312003c007047d 0x20ca02dc7e71142 0x65c3da408b8c22 0x115c0a6414b911e) (w 0x9d20a6c7490f6a 0x53e14885bf0ada 0x22e16f808b02f1 0xac20c8c3670df9)))) (q (q (q (w 0x11c2157c2af0096 0x1872158c4bb04da 0x21f216fc0d5064a 0x231c1e782e5808e) (w 0x24cc29242ed851a 0x105c2f443039352 0xdfe365877486cf 0x1ea1e2c1970f39)) (q (w 0xa7408e440d8a82 0x8565b88214853b 0x10fa0f2c1e5047d 0x5d220bc31f12be) (w 0x11c29c450981ba 0x28c449787a28a4b 0x277c30783488aeb 0xd2656e832f055a))) (q (q (w 0x2b6a2c0c0490a71 0x3c2275c4eb09da 0x245c46680710832 0x11741cf40f18306) (w 0x17e40c1815d065e 0xcc131439f887e 0x344062426381fa 0x104c0a28a408b0b)) (q (w 0x99412d85828b0f 0x94e129879284cb 0x34e06981030891 0x40e45c83310215) (w 0x28201ac0fd0069 0x24da1d0c0a90742 0x19c062800b0666 0x134c3ba400b80d2))))) (q (q (q (q (w 0x1b2c0c587e500cf 0x169626980a48667 0xcce365818b0666 0x1696365818b0b49) (w 0xd61ba81630069 0x48408d80d10015 0xd43ba803304c6 0x62c19985a501fa)) (q (w 0x134c33c400b8d96 0x2e365818b0016 0x20a201acc87110d 0xdd40b24163878a) (w 0x2c1ab86cb0eea 0x29422b80ba84c7 0x1b2c13180330667 0x98e365827c8067))) (q (q (w 0x12241ba8079088d 0x2c00480d10756 0x62c13180fd0236 0x98c07e80d30066) (w 0x2e01980090316 0xac15f83a10189 0xcc07e811b01a2 0x62c3ba8679014a)) (q (w 0x1da005c6cb0016 0x5c40c5823f00a2 0x29401c86790016 0x5c40a381190eea) (w 0x462015c6790016 0xac07a80cd0ca2 0xae3ba8679014a 0xce06280390141)))) (q (q (q (w 0x14633c84930295 0x1641bc848d0065 0x19e4052818b00c6 0xe40cf40338eea) (w 0x62c01981710232 0x1dd433c80a50016 0xce244802b8056 0x16605d84c102c9)) (q (w 0xae365802b0066 0x12aa019c3bd078d 0x31d42a04063858e 0x1dec0c7879c80ef) (w 0x1dc0a189088143 0x2ec4be80a100f6 0x2ee365802b00be 0x1092069c781116d))) (q (q (w 0x16a205dc0bb0316 0x62c07a819f03e6 0x29b41f6411b8016 0x1c7a0a3c9270316) (w 0x7c131c54105e6 0x1cc409a814701aa 0x1c9c05d802b0e72 0x1c9a0a3c6cb0176)) (q (w 0x1cc451b867f0fe6 0xfc420d80870e86 0x112c22483170682 0x51c03d80ff124e) (w 0x1ce439a811b0b4e 0x2c05d82d102ca 0x2ee1e686cb0056 0xfaa08dc4c7033d))))))) (q (q (q (q (q (q (w 0x51e05d834f073a 0x111215fc1b300f5 0x1e422242f38852 0x51c179802b028e) (w 0x1e407a844a80f3 0x1b2c05d80a5028e 0x13d40e1814a80f3 0x23e428b85d108c6)) (q (w 0x1ea433c80810366 0x2ee01a81970f2a 0x12bc0a3c5890129 0x2ec215814b058e) (w 0x160a05dc4050df6 0xa72179c4090b42 0xbcc2a0807501fe 0x52c163851b044a))) (q (q (w 0x19e4068818b0856 0x10140f4894b026a 0xd1c4de4075814a 0x88c34d81d908ce) (w 0x174412881f90be2 0xbd417b84bb099e 0x232c11f8993010a 0x1be452480750102)) (q (w 0x1e9c09a83b5087a 0xd405d87cf1106 0xf8c1de841d080a 0x1dd40b186fb021e) (w 0x1b2c0158433014a 0xbf40b2407580f2 0x1e41f286cb05a2 0x4c222407580ea)))) (q (q (q (w 0x19e0c5806680f3 0x31205dc075159d 0x5c4053897300d2 0x19e4005818b071e) (w 0x7641118067010a 0x2141e48317137a 0x1d4033843d1492 0x1b2c05d80350102)) (q (w 0x67c0b840d1847e 0x19e406880390d86 0x19c005818b0176 0x19c19986cb00ea) (w 0x292033c0750d96 0x59636580d184fa 0x289a128c58b07b9 0x14fc1bd817117fe))) (q (q (w 0x9442a4853d056e 0x62c28b8b790516 0x19e427181650016 0xd401583b50df2) (w 0x2ec040858b00ce 0x2ec365814b0d96 0x9f611782be84a3 0x1ba429184d70ae6)) (q (w 0x944040858b03d2 0x2ec0b180350296 0x16342af42518d96 0x1ec11785730b1e) (w 0x2b6418b831b178e 0x145c45f84d70a9a 0xa76276843d1492 0xadc1bd811b02e1))))) (q (q (q (q (w 0x19e4005818b0a7a 0xa74297411b8eea 0x1a6214ec4d706c6 0x16f42118467081e) (w 0xbdc1e883d50aa6 0x152456d85671106 0x145c14e85230236 0x1bec271810f0866)) (q (w 0xed437c86d90102 0xd40f486e90da2 0x2ec0b18251097e 0xac365806702ca) (w 0x20e07a80828237 0xac033811b003d 0x2542c4857880cf 0x148c01c81c30296))) (q (q (w 0x2940c5836b0d86 0x5c208dc7750cf2 0x2c00f811b0106 0x20e0c584d3014a) (w 0x19e40c381c30211 0x46e041818b09a6 0x3fc145871f00f5 0x1b9c4e285cb01aa)) (q (w 0x61401c8753033e 0x2c041811b0302 0x134c05287750cf2 0x134c0b1802b0316) (w 0x19c365818b00ea 0x2a742a1852280cf 0x59c13080110426 0x47401b83f10192)))) (q (q (q (w 0x3d40c5819f0892 0x12fc01586fb019a 0xe8c1cb84050d96 0x25cc1ba80c500d2) (w 0x33407a865100ce 0x112c1a9819e8023 0x62c008877503e6 0x141c07a86cb0016)) (q (w 0x1032008c6cb01ea 0x68a01bc85b0492 0x4d401b808104fa 0x52c0b182c70df6) (w 0x101400f891d0386 0x2ec33c80670056 0x164c43e40378d96 0x8bc257869d040a))) (q (q (w 0xb1c42d824900f6 0x1e9c25580810f52 0x1bec0b182c7006e 0x2c00881710082) (w 0x7c48e81c30296 0x19e4033802b080a 0x1b2c06886cb0176 0x4619580c48017)) (q (w 0x148a005c2550015 0x3064063402b8d96 0x19dc1b7403788e2 0xc2c18a40678676) (w 0x15942de407588f2 0x2ee2c782468107 0x11743f082ad0106 0xed437c88950fb6)))))) (q (q (q (q (q (w 0x6400d823a8107 0x12c02681168193 0x46e117827881a3 0x42a08ec57b0189) (w 0x59e4d481658a3e 0x15ba0c0c2c71005 0x275c53e419f844a 0x7ce0cf82728347)) (q (w 0x802109c4930f09 0x7b4060420183b2 0xb32060ca7d06a2 0x23542fa897b029e) (w 0x27841978872829f 0x92600d853883db 0x77c128c33d0c59 0x8bc1fc882684c3))) (q (q (w 0x21ca13ec5730ae2 0xbc4318429d91ba 0x1ab2166cb9d056f 0x18a420c806f0262) (w 0x1914117827903be 0xa7c57742f387d2 0x4064c48100853f 0xbd609681310a71)) (q (w 0xc5632285fb0599 0xb3208dc0ed0235 0x220c414881101da 0xfa432281e91296) (w 0x1ecc47c85f2859b 0x39407583508637 0xcbc10584cd0a56 0xcee61e85388667)))) (q (q (q (w 0xed432a82b71899 0x20da1a0c1e91296 0xd3e440881f02b2 0xee42ba809f0ef1) (w 0x27a41e74353858e 0x2044403893b0666 0x1ba4649843f0d46 0xa72199c3f903d2)) (q (w 0xccc07684e50416 0x17e437485691926 0x10c1fc843f03d2 0x21fc14880f68667) (w 0xcba07bc80f0f06 0x1af4444435788aa 0x1af40a5436b911e 0xde6076847086df))) (q (q (w 0xdee40386bd1031 0x2be07680af1015 0xe3e25b81c110b9 0x2272125c24b0311) (w 0x4a440743a1942e 0x204c3dd88070ef2 0xab41d6820c8253 0x4a609488108757)) (q (w 0x20d44038ae1073d 0x10fc49c82891056 0x17e41d58176873f 0xe7c41443ab887e) (w 0x26dc1cc86da873f 0x133c11281f90b22 0x50c21343998a36 0x22dc1638a30875b))))) (q (q (q (q (w 0x15f401d43b9903a 0xf1639787790286 0x18721e8c2c70ae9 0xf5606a80ed0396) (w 0x13121f5c1430e61 0xf3c46380e903f6 0x23b442c880b0c1a 0x5a442987c31046)) (q (w 0x1026202861c87db 0x217440588fd10bd 0x26941e4440d9046 0x23340ac82de8833) (w 0x20741dc864d0bf2 0x8f44d642df826a 0x2e4484809a847b 0x106e26588108137))) (q (q (w 0x1f841d98229048d 0xd6c414845d073e 0x274c4118835100e 0x17a2223c82b0f7e) (w 0xb0c023846782ba 0x11341e7860d08f3 0x1f8c40e822f0976 0xeaa283c135113a)) (q (w 0xeae09a843f0d46 0x187442f891d0385 0x15d401e83d1126a 0x4d41d5885d1016) (w 0x13121d5c1b3088e 0x3a41e7855f80de 0x220c11781750acb 0x214440886170f9e)))) (q (q (q (w 0x6cc22381350756 0x213c09c88728757 0x192a1d5c3ab088f 0x15be0a1842708ae) (w 0x162c2de856110d5 0x1be4398856f106e 0xd6c21f83b50bf2 0x13122b7c835100e)) (q (w 0x15c639787290e7a 0x109c1e2c09f0789 0x16c40f457b8286 0x12ac40f405b858e) (w 0x15ec02d85410b4b 0x197403780710ae2 0x141c1f483cf0c1a 0xeac0d9856f026a))) (q (q (w 0x24d424e885e80b7 0x2174405857507a2 0x6cc2b7813500b6 0x50c39c405b8756) (w 0x23f45ce888111d2 0x19140d9880f0522 0x209c43f83e90cba 0x2c9a02dc3ab00b6)) (q (w 0x17cc41443ab880a 0xcca2b7c83506b6 0x16c1d484f9080a 0xeac2b7457b8366) (w 0x203c01e84088757 0x16c2bd887f10e6 0x109c0ba457b8366 0x8bc3a381430afa)))))))) (q (q (q (q (q (q (q (w 0x20d440e82df026a 0xfe40768a3a82eb 0x10141ae83170c3a 0xf9404282390792) (w 0x15ec403823f0e62 0x18e216fc05b0366 0x101430e872f045e 0x207a2d3c13512ee)) (q (w 0xbe41a9833f0286 0x187418b83f90832 0x8fc04284051246 0xb7c09a85a707ca) (w 0x15ec0d9805b02ea 0x6b44b1888082eb 0x187452880f70952 0x203c1488739080a))) (q (q (w 0x15ec0ba882710fe 0x16e02d83a90366 0x1ec07bc0ed04c5 0x5a40b1829d0366) (w 0x16c00581970422 0xcf419084b082eb 0x149c26c86bb0602 0x1f5419184a50762)) (q (w 0x243434a86a30b16 0x50c1f4843f106e 0x208c41a87310eae 0xb7e1fc882b0f7e) (w 0xbe639c82950ebd 0x64c16f813504c5 0xb7e005821101da 0x209c43f82910e3d)))) (q (q (q (w 0x6cc03d80ed05be 0x2c10884f902ea 0x25fc01242df80b6 0xc863988757004b) (w 0x33c5ce89ed10c9 0x2c108818b12ee 0xdd2191c07b045e 0xf9404283c9065a)) (q (w 0x11dc190823f0646 0x5a40d9807b01da 0x64c0c782110316 0xb7c1d4805b0016) (w 0x3b4204405b82ea 0xeba16fc60d02eb 0x93c123432397e6 0xe7c3f083b308ba))) (q (q (w 0x20d43df882b0bbe 0xcfe1ad8829100e 0x20443f0815d074d 0x4e43e788830c2e) (w 0xcfc1e7860d00de 0xcec42c433f8366 0xf5407184030d46 0x1834266843f002e)) (q (w 0x208c3e18853079e 0xf42f9846308ba 0x2174428880b1416 0x6cc0b4833f11da) (w 0x94219dc44700b6 0x17ac1d9818901d2 0x20c43d183630fda 0x20ac41a880706b6))))) (q (q (q (q (w 0x24340c186450cba 0x7a436885bb07d2 0x20641d6800c84a3 0x183403885710966) (w 0x60c1288135079e 0x1a8c1f4890d0cba 0x12744404251887e 0x203c14888fd0fe2)) (q (w 0x19740b4882710fe 0xcfe19d81b307d2 0x240c20681430e69 0xfa432e833f04a2) (w 0x5a419d80870366 0x17ca128c05b09f2 0x1c7219dc8111312 0x10143f6861d0bd6))) (q (q (w 0x1914398823906ba 0xeac1f487e1047e 0x20ac3df880706b6 0xcfe0d9825100b6) (w 0x185a1a9c2df1039 0x3b4306439f8996 0x101430e839f0676 0xcfc0d9825106a6)) (q (w 0xb14072851c873f 0x1eec04f87790c1a 0x4d414882971026 0x27c0fa8778874f) (w 0x101430e83a705be 0x94419f839f06a6 0xf430e41f58366 0x3541928a5085bf)))) (q (q (q (w 0x21fc407829111ee 0x9440d981f5104e 0x1cc414a875683eb 0x236c14a874684a3) (w 0xcfe17c86fa864b 0x16440ec80090c41 0xecc322822517de 0x21c26f861707d2)) (q (w 0x84403d80ed00b6 0x19f2004c1f50016 0x94402f4353853a 0x241a981690326) (w 0x16c0fa81970366 0x10fc3518064873f 0xb1c60484ce80cb 0x8fc036813500ca))) (q (q (w 0x34c1488bef03b2 0xe7c09a86ad093a 0x16c0b4805f06a6 0x1914108807b01da) (w 0x6cc004800b07d2 0x17c19f81f5032e 0x7d40c9805b02d2 0x2fa42c281228013)) (q (w 0xe02032c4df1396 0x48e26f8a33047a 0x146c159822705c9 0x5ec091814b058e) (w 0x190c31e85f91296 0x5c40ec81e117de 0x2b2c59a853b00ca 0xa744418617047e)))))) (q (q (q (q (q (w 0x2940b186fb0eea 0x62c294808709be 0x65c02d816900be 0x6cc03d80ed0012) (w 0x1960fa800b0422 0xfc408b84d50a1d 0x14e461e81fb06d2 0x2fbc00c843f0d46)) (q (w 0xecc3228225045a 0x185c29186ad07d2 0x58c37d829d0f9e 0x1ec076819702d2) (w 0xb42091c00b0422 0x29a0b8c16905fa 0x8e404283370712 0x17c0c5817107ca))) (q (q (w 0x6cc032812302d2 0x16c0fa80090752 0xcf43194009847e 0x4e4414405b83fe) (w 0xb0c3f040659046 0x17ec37482b70726 0x207411783e903d2 0x1dfa091c89d0fc6)) (q (w 0x191c55581718926 0x124c49a41e1845e 0x202c0f086550f46 0x4e442e823f05d2) (w 0x22da0f0c0650012 0x7d644e881d0682 0x16e43dd8359103d 0xb0c125423d8522)))) (q (q (q (w 0x8bc3f388a10567 0x8f407c8c4d0fc2 0x117432a87090c8a 0x177c1da83e908c6) (w 0x14a427c81b303ea 0x202a11ec1e100ca 0x217c11f82e90682 0x14a40f0823d10a6)) (q (w 0xacc3d141e180ca 0x204430b822f047b 0xfa432a86450366 0x1f3c441888d076a) (w 0x78627c806503c2 0xba40a88b2708e9 0x2441483d7047e 0xa24295415183c2))) (q (q (w 0x11c403886a909e2 0x1f8c188808b076a 0x1c42624289913a 0xb4618882b380de) (w 0x22a19bc127191d 0x1874057828908aa 0x137c00481b30186 0xb42045c15103c2)) (q (w 0x220c0d9881107aa 0x7840a8808b0f9e 0x272c50982188117 0xb41ef82870fa2) (w 0xb7a016c4df0396 0x21440d9880b0186 0x78426f808b10ba 0xfc4018408b8012))))) (q (q (q (q (w 0x1a0c240803180da 0xbec3c88119028a 0x1adc202861d01da 0x2234117823f0ce2) (w 0x1c1be8835103a 0x53e076814e82a3 0x10140f0c3570c39 0xa1e338823e8433)) (q (w 0x1b2425489510f09 0x8bc202861d01da 0x86441488110c2e 0x2404581b302a2) (w 0x2cd402e81be82a3 0x54426f89b708fa 0x24045837d000e 0x2424255883680bb))) (q (q (w 0x7d2045c489090e 0x48e41a81230b9e 0x156a0a8c1430e49 0xa5c2fc887d00de) (w 0x204c07c843f099e 0x94c48481270aea 0x6fe1a0885e81f3 0x49c40583d110bd)) (q (w 0x1224243825301f2 0x7d6076830c81f3 0x13e409180f90115 0x17400485290366) (w 0x2da401381108117 0x1c2c24384df0906 0x137c004805d005a 0x137c39540278116)))) (q (q (q (w 0x1f842448908805b 0x207207cc00906b6 0x48e44e87e305a2 0x8663bc812708e1) (w 0x242410c82910fc1 0xc3404f42198246 0x121c07c81230432 0x137c061861d015e)) (q (w 0x174004808b004e 0x2fbc10082b881f3 0x103432a863b0d1a 0xfc407c880b1416) (w 0x2bc01684870222 0x137c01380c30c3a 0x9e004805d0116 0xdf41a584d10501))) (q (q (w 0x2402e80270117 0x4b403882f2804f 0xd1427a814a80bb 0x3e633c81190926) (w 0x1ec30b80ed0e3d 0x2c0b182110366 0x9c091c169032e 0xcb41f183c28403)) (q (w 0x124c35a81108433 0x2426f8679091a 0x446100802702d2 0x1ec4bb871f0e61) (w 0xa0624480588403 0x9c00481690222 0x44619881e4804f 0x7044c485a30f21))))))) (q (q (q (q (q (q (w 0x1aa42fc815f065e 0x18741da843f0caa 0x28c42d283b883cb 0x1f842fd87c7024e) (w 0x1743bc428987d2 0x11c41888c930efe 0x111406a83f117fa 0x1bac21f85f90896)) (q (w 0x2424144405d887a 0x57c02e83310216 0x1941da81e50caa 0x17600484f90366) (w 0x7964468be5111d 0x44430e838f1112 0x13741da86a90e12 0x3425b81e48223))) (q (q (w 0x19543548709081a 0x124c08c8111076a 0x176013800900ba 0x124c031c063111d) (w 0x58c0408679032e 0x176004816900ba 0x20743c8822f1555 0x124c0694111906a)) (q (w 0xfa42fd811103cb 0xb7e20e85548513 0x1be422a83a10862 0x1cbc4bf895d076a) (w 0xbce3dd833b052e 0x53e21e8455029e 0x204430b822f0e39 0x6cc1d58289029e)))) (q (q (q (w 0x241430e843d0bea 0x17401384dd0012 0xac401d405d8246 0xed432a8127058a) (w 0x53e4d9861c8077 0xec40e428981da 0xc340f28790861b 0x5a404088350366)) (q (w 0x5e20f2c009004e 0x40c382417981d2 0x174004882307ae 0xc3606a89b28207) (w 0xcee035829111ee 0xcec30e81f50201 0x17400481030203 0x20da081c1b303ca))) (q (q (w 0x40441188310b6e 0x79402e80090206 0x642080c0270366 0x2b24061833d09aa) (w 0x38c30e86d10586 0x7d40f487e101d2 0x2144408861705a2 0x222441487cf1106)) (q (w 0x17401380090202 0x77a080c1b303ca 0x17a434586270412 0x2fbc21f86950be2) (w 0x10f41d985f5044e 0x3b43e788830c2e 0x58c25f819700f6 0x6cc080800b0422))))) (q (q (q (q (w 0x2423684f902d2 0x7d430e405d80ba 0xbcc30e4101880a 0x2402e81b3080a) (w 0x101430e803d03ca 0x2042081c1e500ba 0x17408188290202 0x3e202ec1e50366)) (q (w 0x65c07cc7cf1106 0x240f2805d02c6 0x121c004405d82d2 0x1e8c4f2410180ba) (w 0x3424489090222 0xfa432a85fb0202 0x1740138009076a 0x411b400d8366))) (q (q (w 0x189c31a818903be 0x20dc3ff8ab30bd2 0x1efc41a880706b6 0x17d400684f91056) (w 0x6cc1da8655087a 0x2cc28e40018202 0x204c3dd8103849a 0x49c01d8aab074a)) (q (w 0x17e448487e10f8e 0x6261f485fb087e 0x7d447b830d0c39 0x62404f80d30522) (w 0x2400681010002 0x60d9805d004e 0x34a006c0850861 0x2dc29c40d38522)))) (q (q (q (w 0x13043ab4101808a 0x34c100871f03bf 0x3b40c9848700f6 0x6cc03d800b0422) (w 0x24013805d0002 0x77e0ef873080f7 0x5a40f2c48900bd 0x2402e800100f6)) (q (w 0x2633e88728003 0x1764398bcf0d9d 0x213a03dc2c502fd 0x302411f417f87da) (w 0x806093821283eb 0x1e8c623845d0175 0x2ee403835b0ade 0xed432a86f90366))) (q (q (w 0x20ac3df88351052 0x6cc40e42098002 0x8de25b880a844f 0xbce1da86a90366) (w 0x17a219dc50710fd 0x5a447680bd09d6 0x5dc0e688c6867f 0x7640da801d067e)) (q (w 0x1e8c49288f70586 0x8bc11f833b0522 0x1b6432a82f304d2 0x17d421f85f9076a) (w 0x163c43e41cd887a 0xba4408889b118e 0x22344288183047e 0x734439829d1106)))))) (q (q (q (q (q (w 0x10fc2fc83b50df2 0x11c02d41cd8002 0x207446380e305e7 0x4d41e780170366) (w 0x5a43f1887f119e 0x1a4219dc43f0bf2 0xcfe21f86a30092 0x1fb42ff866706d9)) (q (w 0xcfc1a5c53900e6 0xf3c30684cd002e 0xcfe3dd880f1276 0x4d405e88750bd1) (w 0x231c03681f486a7 0x6d400e835302ee 0x249447b82c303b2 0xcfc11782910f46))) (q (q (w 0xed432a833b0366 0x10f42fa843f0bf2 0x163c172401d8752 0x6cc408889b118e) (w 0xa74441888d079e 0x1be40e6801d10e6 0x8242948001076a 0x2f40378176803b)) (q (w 0x1f8416185e902ba 0x207416882b701d2 0x1f8c44e885d0366 0x17ec21f85f9106a) (w 0x231c11341cd87d2 0xdf42a3833703f2 0x14a42718835039a 0x1cc41e68c28839b)))) (q (q (q (w 0x15241da86d90ace 0x19423e837d0a7a 0x734271882f0a2e 0x30ba0fac001003a) (w 0x1e8c49280e90586 0x1f5c40b822f05a2 0xed432a88571122 0x91a104c43d0bea)) (q (w 0x17cc19dc2c308ba 0x214c4058a0b0f46 0x82428b88bf096e 0x195400e81cd0366) (w 0x10f452483b50d52 0x110a19fc00103ea 0x1d044638085024a 0x124c392436d902e))) (q (q (w 0x159c1e68207010a 0x1ec0d9836d0a2e 0x14f42a3854903f2 0x1b6419f847d06fa) (w 0x73427181f5076a 0x57a0e6c001003a 0x7411f82e90926 0x760e683b50caa)) (q (w 0x1aa40d984b702fd 0x20d20afc01d076a 0x195441587bf0176 0x14e205dc3b50df2) (w 0x38c463817f83f6 0x207409a83cf01d2 0x1f8c43f88af119e 0x73621f85f902d2))))) (q (q (q (q (w 0x1041ae87ed0a71 0x1b41d486c50796 0x2b64064831703eb 0x1eec4078959033a) (w 0x29240b48819102e 0x6cc05d81cd087a 0x400e815f0752 0x231c0bf8176833b)) (q (w 0x3a4071808306a6 0x9d42f982c3036a 0x8bc14887a3124a 0x6cc05d81cd033a) (w 0xed432a815f0752 0x10f42fa843f0bf2 0x2205dc001003a 0x274418b802103ea))) (q (q (w 0x22344438ad9079e 0xa7444488290f9e 0x292405d86b110e6 0x26000801d087a) (w 0xed435484b710b9 0xed435482368177 0x20c26b81e682bf 0x20e2f9861d01aa)) (q (w 0x8bc148803d04ea 0x2ec104851702be 0x29242fa81b300ca 0x400e843d0dd6) (w 0x96458983268177 0xf462384630042 0x15bc30a89d10f46 0x20bc4a4880706b6)))) (q (q (q (w 0x20ac3df88351062 0x29241da86f90caa 0x124c088417f887a 0x8f2088c3e90bf6) (w 0x1f5c40b822f0522 0x17d41da86551122 0x1f6411f419d887a 0x256456c831709fa)) (q (w 0x10f4524819d0e5e 0x20c47b41cd8002 0x7341178291007a 0x5fc088819d0a2e) (w 0x292405d83a90366 0x400e843d0dd6 0x139430e403d8012 0x8fc174844b1022))) (q (q (w 0x2b64238831701aa 0x20a444688870402 0x2924004803d0d62 0x7421f843d0bf2) (w 0x11e415a40098002 0x18340d9881f0f46 0x319c45087e718aa 0xed432a81691102)) (q (w 0xfa42fd843f0bf2 0xf605e85e8803b 0x1c2c3808f0f81 0x118c1ac85bc8107) (w 0x128437c870908ba 0x20bc28b858b076a 0x2ee3df8835106e 0x12dc42f83190039))))))))) (q (q (q (q (q (q (q (q (w 0x138c45b83b50d52 0xd04113401d8176 0xb1c3774111913a 0x405d801d0222) (w 0x204200ec5290012 0xb1c11f816105d2 0x221c447858b0a2e 0x400e8829111a)) (q (w 0x354357401d8012 0xa441d985770126 0xc5c0d9881f045e 0x22c426b8b5515b2) (w 0xed437c88ab116e 0x24e21e86eb1492 0xed438489e3115d 0x1d443ed849a8223))) (q (q (w 0x4442c58ab30ba6 0x19543848093058e 0x2400080bb076a 0x18c446401d803a) (w 0x26004801d1052 0x147409a848710fd 0x22742b982330456 0x7621e86eb0fc6)) (q (w 0x89a031c2e91039 0x17ec41a889d056e 0x1e42049c52907d2 0x20d4049891f093a) (w 0xcf2049c3b50caa 0x5dc08b80170092 0x8cc15582a908e2 0x17c456486f502e6)))) (q (q (q (w 0x1bac21f85f90586 0xcdc43f4049887a 0x8cc2b6851d077e 0x95c2f886f502e6) (w 0x1f8c44e8049003a 0x1bac21f86a3116e 0x1f8200ec4d7087a 0x22bc26b801d0092)) (q (w 0x22a441a88b70126 0x24000889d0fc6 0x1262138b9c803b 0x35c29a85330b01) (w 0x129c3ab856701b6 0x50c24e85490b2a 0x1cc42f885dd090e 0x311c2c4858f0b1a))) (q (q (w 0x1be436c82c105e2 0x2421f85f9076a 0x7428b87bf1056 0x23aa049c001105e) (w 0x2404987e107d6 0x12740d987788127 0xb1421e85f50092 0x35e24e81508177)) (q (w 0x2ee16282f10176 0x17e403d82e50ab5 0x12744a240db887e 0xa6414b876301b6) (w 0x5c119805a82c3 0x156c55581b7008e 0x10fc2fc807b074a 0x35c02dc3e90bf6))))) (q (q (q (q (w 0x14a405d87e102c2 0x2ee0498009003a 0x7720b0c1430e81 0x135c30d84fb0042) (w 0x1e1c010c51713a2 0x12744da878d0ee6 0x10f452485f50092 0x35c17882c3058a)) (q (w 0x843b34049858a 0x863b487630e9e 0x14740ec89d11121 0x1b4119823f0446) (w 0x2aac02d81b703f2 0x544093807b0ab6 0x10f4524843f0bf2 0x1f8414b83e90bf6))) (q (q (w 0xa5c14c8021093a 0x2ec02487e10f46 0x195400e80090126 0x421e8a49076a) (w 0x12622b87488043 0x6cc40f407b9212 0x74004807b0f46 0x7601083b50caa)) (q (w 0x2274294834100c5 0xb1c0888835047e 0x7646284021906a 0xc5c1f889bd13fe) (w 0x187407f8bc70892 0x23ac2a88ac90602 0xf74559828b06b6 0x1be452486eb0b7a)))) (q (q (q (w 0xed421e85170caa 0x20ac3df882f0942 0x6cc04f40638b16 0xa442e7805b04a6) (w 0x152c01082c70fc2 0x162c1da87090ba6 0x240108063058e 0x1472004c01d0002)) (q (w 0x11c425d80b30456 0x311c12c8246803b 0x6cc403835b0f46 0x1efc415832f08ba) (w 0xed437c8655106a 0x127441440218002 0x8663380b90042 0x23dc16180e906a5))) (q (q (w 0x4d43e582910f46 0x24ea02dc3b50caa 0x4d443f805b0366 0x6b40ea84d280b7) (w 0x8602d802080c7 0x22e43ef82ef1221 0x20dc261832f164e 0x16c243882880b7)) (q (w 0x2441b83b50d52 0x1ee19b88b680b7 0x23da049c4870425 0x1f1c3bc80bb81da) (w 0x185c05d881081af 0x12dc169877e81ff 0xed435484930216 0x16c03d812703c2)))))) (q (q (q (q (q (w 0x49c04980090042 0xba088c02100b6 0x254c0d4808d00a6 0x26cc33780f50366) (w 0x119431287490822 0xbe261832f054a 0x1e4c0178489111d 0x16c093807b0222)) (q (w 0x8609280090042 0x2c6a017c4570e61 0x1f842a98c4704b2 0xed437c81b306b6) (w 0x20d43df882b0012 0x312029c001105e 0xe5202dc3bd134e 0x1b402d8033098e))) (q (q (w 0x1d1c0d4885d093e 0x1e443b6861d0abe 0xec1cd80ed01d2 0x6cc40e8471079e) (w 0x22743f188b710fe 0x1d9a03dc0530042 0xc8a046c88702c2 0x13343f0845d08c6)) (q (w 0x282c42987c3065e 0x2042088c139109e 0x7c30e84e5078a 0x10fc2fc83b50caa) (w 0x1ec00481b30222 0x16a088c02100a6 0x1d040a8c1d70bee 0x2b1c0f8416181aa)))) (q (q (q (w 0xcac0b08ad909aa 0x10f4524844b062e 0x10fc2fc817700da 0xca0b0c47101aa) (w 0x1f320bfc741072e 0x136c0398041187a 0xfc420a86bb0bfe 0x118c2248387081e)) (q (w 0x2b64274832f08ba 0x31418b838b02fe 0xea454780890896 0x10f4524843f0d46) (w 0x1d6406a801700da 0x1ec004816109c2 0x17e40bb84710222 0x7840108001087e))) (q (q (w 0x374046404180f6 0x2042039c471102e 0x11c226408d820e 0x23407182710a72) (w 0x2242258317137a 0x22fc00b80d50752 0x10fc2fc81770a2e 0x1cc21e8a4908e2)) (q (w 0x6bc397407382c2 0x37c27280ff131e 0x17e402080730c3a 0xea40d9843f08e2) (w 0x2400081690222 0x10603d80530042 0x1f9c450855f10bd 0x312039c881079e))))) (q (q (q (q (w 0x29c05480690072 0x17dc0d48073077a 0x18743c9876f0e92 0x207c1a7803b01ba) (w 0x5c2fc80d50366 0xf3c21f847100da 0x8400480411102 0xa2440e404180a6)) (q (w 0xd5c4ec405381aa 0x26cc30e80df09ca 0x24020816900a6 0x11c421f85f901aa) (w 0x207a029c0210366 0x11c406a80530512 0x10401080090366 0x207415887e08043))) (q (q (w 0xb8c15688288083 0x3141b983c7079a 0x354225832b0bee 0x4cc0ed84f280a7) (w 0xd6c2728bef0e3a 0x44178827100e 0x17ac13a40698012 0xdc099812f08ce)) (q (w 0x201c1ad8ab30f46 0x20ac3df8835104e 0xed432a843d0bea 0x1ce00481b30042) (w 0x1ee49d81351201 0x5c29c80f1101d 0xac40dc80b3008e 0x11c425d84cf02ee)))) (q (q (q (w 0x31342be810f00f6 0x17e42198073058e 0x841da8655087e 0x2acc03440738366) (w 0x27c20d4069906a 0x62403d84e5101e 0x17d4039861d00d2 0x10fc21e86550bf2)) (q (w 0x842e781b3076a 0xe34026806680d3 0x174a026c3b7060a 0x4f2033c4ef09da) (w 0x55c1d98311016e 0x201c3df85cf095a 0x1852039c82301aa 0x1e8c18b86551186))) (q (q (w 0x1cc24489091172 0x1354270825f030a 0x104406189b31522 0x11b401085cf0002) (w 0x201c41a800900d2 0x1ce09281b306b6 0x1f841d980b70bd5 0x24039861d01da)) (q (w 0xd6c40387bf1056 0xc3423880738366 0x187203dc0690012 0x1cc03d808986f2) (w 0x1ada039c1b3100e 0x23bc4d980fd01ea 0xec47e84e10f8e 0xb1c3f0806b0186))))))) (q (q (q (q (q (q (w 0x34a035c3b50caa 0xa4036885d0886 0x22a440e80ed08be 0x17e423685cf0fc6) (w 0x15f4035861d087e 0x6cc03982c70fc2 0x2403480010042 0x27c0e080fe80f7)) (q (w 0x49c06b807b11fa 0xed43548655024a 0x1f842be806b0c3a 0x1a40d98073058e) (w 0x1a600080090042 0x12ec23882970cd9 0x19c03480410562 0xb1c1da87e10e12))) (q (q (w 0x2401081b300e6 0x49403684428013 0x106272845f0043 0xec437280eb041d) (w 0x1a8c34a85f90ad6 0x48c0044069887e 0x22a4372887e80d7 0x209c163867a80e7)) (q (w 0x319c03988e70dca 0x5ac05c88ed093a 0xed4384821102d2 0x1ce005843f0d2a) (w 0x2c10886c710fd 0x23614a8c0680f7 0x63c053c7410f16 0x4004816900d6)))) (q (q (q (w 0x116422883588153 0x22042c584a116f2 0x1a439c875f0286 0x64c10882d50152) (w 0x29241da87090df2 0x2c21e86eb0ad2 0x24035807300f6 0x1b1c42740698002)) (q (w 0x1ac108807300d2 0x1a600080090016 0x2e40c9818b0641 0x1ee2c5899280e7) (w 0x1d7c0a1851718ce 0x318403981350e72 0x1be4035819311ce 0x1a40048001076a))) (q (q (w 0x1fd417e88da80e7 0x5a405340a982d2 0x1b1c10840a7831e 0x1ec44040b38016) (w 0x1ce43af81430a2e 0x1cc05480a70166 0x41da86f900d2 0x1a603580090326)) (q (w 0x1ae10689690bad 0xfcc1af83011785 0xed437c80c7041a 0x1bc435d843f0d46) (w 0x1ce00582110cea 0x303c21d830103ed 0x136c35d8073058e 0xc7c28b8ad90966))))) (q (q (q (q (w 0x1bec005821110a2 0x65c44187cf02d2 0x1a8c1da87090db2 0x1ee21e8a49087e) (w 0x10e41e4806d02f5 0x21405840a7862e 0x21605383c715b2 0x84404283e30385)) (q (w 0x8341ae80c70016 0x1a8c2fc800b16ce 0x21621e8a49087e 0x29e21f86a30419) (w 0x5ec53a80191379 0x2a621b8459086a 0x2a447285890afd 0x31c44187cf07e2))) (q (q (w 0x2224053836106d2 0x8440a5808509c2 0x1be40cb877500be 0x292421f85f9076a) (w 0xd4040800b087a 0x2160b480090002 0x7e434e806b0a45 0x1ec04282c7099e)) (q (w 0xed421f87090d46 0x401a86fb00d2 0xa740b480811052 0x2fda035c009032e) (w 0x1d0203dc2970b2e 0x17c0008085811a 0x1ac004816900d2 0x1a4192805e811b)))) (q (q (q (w 0x29e004806b02d2 0xc7c20b846f0571 0x2c419088ec8163 0x62c0b5816d026a) (w 0x1a402f81930422 0x1a54046806b02d2 0x2c6004800b087e 0x5bc07580c1076d)) (q (w 0xb54259886906ca 0x292421f86a30d0a 0x2c10883fb087a 0x1d5c0a188368167) (w 0x1cc26d40b78e62 0x228421f86a30966 0x127442f8b3f15b2 0x17c00582110a2e))) (q (q (w 0x1ce21e8a4902d2 0x303c1b280a90165 0xed436c800b0422 0x292428b88bf0bf2) (w 0x1a8c10680c7087a 0xa540f140a9887e 0x5a402f80a90e6a 0x2c4039843f0bf2)) (q (w 0x1a4035808d014e 0x2a600080090016 0x2ce277875d00cd 0x1c2437c80730152) (w 0x23405380b1076a 0x4004806900d6 0x1d24012876e80e7 0x17c0c9818b093a)))))) (q (q (q (q (q (w 0x24034806b02d2 0x1bdc11a402580e6 0x13d403d831d08b2 0xfec12882c70a36) (w 0xed438486f9018e 0x145c45f83e90bf6 0x64c108843d1492 0x2c401280b30016)) (q (w 0x5a4034805f014e 0x1c2437c808d00d6 0x64c17c8009076a 0x240b4806900be) (w 0x3e4040402580d6 0x940cb81691052 0x21402c40698012 0x5a4140806880d7))) (q (q (w 0xa9a004c0250012 0x134345868112f6 0x5ac0b6812d09e2 0x960058211063e) (w 0xda026c5ab0189 0x5040b483d711da 0x20442b282d080d3 0x214443981b300e7)) (q (w 0x1a441487cf1106 0xba41eb833280d3 0x1ee27c8141047e 0xa7402e81b30599) (w 0x187421f86a300f6 0x1cc439405d80d2 0x20a43e7888310a2 0x1a402e82ac80d3)))) (q (q (q (w 0x7c044405d8366 0x50432d813500e7 0x1cc408407b93de 0x1ec1564073853a) (w 0x1ce0d9807300f7 0x196c1eb869f10bd 0x1c60388178810b 0x1ca042c0850559)) (q (w 0x1aa4488407380ba 0x90c4054089876a 0xcbc22780e51926 0x15a41fc80ed0d9e) (w 0x4d425c80170c3a 0x224350860d079e 0x10fc21e86a30dd6 0x1a40d9807b0366))) (q (q (w 0x116c2e140698366 0x22541a088b080f7 0x7641f888d0811b 0x30e4288844501aa) (w 0x42a053c51f0662 0xfc45ba40a99772 0x4e40b840b1812a 0x1a40af80890076)) (q (w 0x10bc23040b38366 0x147c06240c1880e 0x1f9a060c0c10e46 0x6dc0dd87db0992) (w 0x37e059808481af 0x207a072c0190a71 0x6d413040eb8d3e 0x1044242807481e3))))) (q (q (q (q (w 0x4b4078827880eb 0x16842e340f1845e 0x3e603684a681eb 0x4e00987d10a1d) (w 0x2a1c0ca80bf0f2d 0x51419682191482 0x25e41be818b0232 0x3f6145871c817f)) (q (w 0xa2c28789db0241 0x76413c8277044a 0xddc0628be90072 0xbd201cc4df0706) (w 0xab207fc1350052 0x6dc179411187b2 0x5e00b88c701c6 0x2854062847f0685))) (q (q (w 0x2d0c4e741218d06 0x354057814e8247 0x209c3728822815f 0x11c2099c72d105e) (w 0x13f4543413d98b6 0x53e1fc8a9e8283 0x1e820afc41305fd 0x27242b94161896e)) (q (w 0x101404a87ad0b12 0x5ae21e86eb030e 0x32e4cc80cb108d 0x8bc5ce80d503cd) (w 0x29241f486451392 0x27020b6c43d0dd6 0x1cfa0b7c9bf0912 0x1dc416587a500ee)))) (q (q (q (w 0x5e610e823e82e3 0x8fa0bdc21f047d 0x156411f417f8442 0x626565823e830b) (w 0x8fa0c9c239047d 0x26e411f4195961a 0x69e0d3823e835b 0x8fa03ec07d047d)) (q (w 0x2cd411f408f811e 0x246048823e8383 0x8fa051c0a3047d 0x20c11f400d801a) (w 0x73600582108107 0x171a0dec3f90379 0x137a026c51f009a 0x2b220eec4d516ca))) (q (q (w 0x1e8c088838704b2 0x73422e84630b7a 0x99c2a986550df2 0x145c3d48795076a) (w 0x75e0eb81208223 0x1eb413488f90221 0x1b2c00487a70f66 0x1be4161859a8223)) (q (w 0x78614883b50fc2 0xb140f1c49d0ee1 0x9a40f3c8f90fc2 0x7c407987b483e3) (w 0x2447c879d0222 0x127402a40f384d2 0x154c22c84f480ab 0x1ed43d687a90f2a)))))))) (q (q (q (q (q (w 0x73413488f900aa 0x243ce811101e6 0x2434940f38d96 0x5c0bb40f381e6) (w 0x171c1c8845a8223 0xf4c08941778b96 0x5ec2a341f18c0a 0x3140c3837d0d06)) (q (w 0x7d62718ac70856 0x117c38e81db0201 0x24343ce882f09ca 0x4060da83e90c8a) (w 0x127c4ea82a10239 0x6a44bf829f0cae 0x1dc406a886f0e4e 0x8bc48f8b9d0e3a))) (q (q (w 0x195407d81d90202 0xea41f48645076a 0xfe41248272823b 0x1b42218827025e) (w 0x117c0768125008a 0x24343df879d09ca 0x9a402183a907d2 0x4b40da80e4825f)) (q (w 0x139422f811b008a 0x39613480430752 0x4bc07287a9056d 0x2b1c0fa8043023a) (w 0x14a413484e3116a 0x191448681e91296 0x242096c0f307d2 0xc0c4c0829b11c2)))) (q (q (q (w 0xb744c8811307ce 0xaec0a485570a6e 0xfd427b859f1356 0x44e14589908123) (w 0x24416081498fc2 0x24616d83e9121a 0x1efc41581010ffd 0x6a622782468203)) (q (w 0x1e543d487a7065e 0x1f8408082c30176 0x4b404880430226 0x40607982690752) (w 0x4b63ce80b31051 0x7de01d80b30125 0x5843d341fb80d2 0x4b41da86a903f6))) (q (q (w 0x2cc16641018202 0x58603087a6825b 0xa7204ec39d0139 0x65c07682630126) (w 0x2e8c4ea4093839a 0x6f433941fb853e 0x62c0fd80d501b2 0x24c45a822f039a)) (q (w 0x58c052877509c6 0x3cc080867902ae 0x404052867903e2 0x312049c6cb01e6) (w 0x15ca080c1870856 0x4720dec4ef09d2 0x3b42ca411d8d96 0x6940d584870f3a))))) (q (q (q (q (w 0x22d408e828f0eae 0x2b1c06783e9121a 0x3cc0fa804309c6 0x4720d2c09304d2) (w 0x17ec11781bd056e 0x69421e86eb07d2 0x9a40fa8ac70086 0x138c45a80f30a52)) (q (w 0x115c2438594823b 0x173c05b873101ba 0x1ddc2e140dd8f3a 0xfc415e8589012a) (w 0xa2c5ce80d50892 0x1b2c06e822f02ee 0xfa4322890d0126 0x474079843d0dd6))) (q (q (w 0x3b4243813281bb 0x7ee365879c834b 0x10c08e8093034a 0x21ba08ec26901ba) (w 0x2ec5ce87270286 0xf20d2c3e90c8a 0x46c2728019036a 0xadc0d2403d88be)) (q (w 0x8bc0de83e90bf6 0x14a4365843d0dd6 0x9a406e8043023a 0x1b2c02a40dd8126) (w 0x37604980dd023b 0x1e743bd84a3016d 0x8520d2c3e9121a 0xfc41ae8265042e)))) (q (q (q (w 0x69463a80c7041a 0x10fc32a86a30fe2 0xa2c24e8487076a 0x37436589911266) (w 0x24e04980f30b9e 0x25fc15682df00b5 0x277c16787310312 0x31e41b882b0f7e)) (q (w 0xab441383d90695 0x1b409280450886 0x9bc0ed831108e2 0xea441787bf0a52) (w 0xaf428a87b681bb 0x112418b83f109fe 0x191413c80d50896 0x69621e8a4907d2))) (q (q (w 0x16c531841d08d1 0x209c1ed83d90312 0x49422182ad0e62 0x9b4188847100da) (w 0xa2c14780dd034a 0x37c0978433018e 0x20a441585b50f3a 0x1b2c41780f30126)) (q (w 0x17a405e811080b7 0x277c47b82c301d2 0x1bac0de83e9121a 0xadc05ec22f087a) (w 0xd043da87e7111e 0x10f42fd86eb037a 0x8bc049852907d2 0x2dc6cb00b6))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354945515551),(2,1805962143481282566),(3,14698537099),(4,16644522015),(5,1761313),(6,1040451924674601105),(7,3689785713937504026653),(8,968390482010407111),(9,8338860649461973041266),(11,284758247746820766621336002575),(14,284756434395002848873172688922),(15,119861197521010),(16,1058466322847064079),(17,1121523315909451977),(18,155186373676203131736270024878639024398342),(19,1117021915707818015),(20,2312449737668424247267662166745110),(21,128657893703713),(22,1058472920723660914),(23,123707541659706),(24,319901816802167747823279740456116011925535),(25,954876934013198478),(26,1035951070201561121),(27,968323949811458074),(28,3456935409583053020034272996305668249305407510),(29,265742616732360733),(30,51513385890568569843890812899433906207),(31,16979787809),(32,708172734943746073946409402399),(33,14362787926),(36,138553565880444),(38,9335174025712856826040),(40,1008926723658448929),(41,4766898633643809256572113561845783),(42,139103321702433),(43,837755302798901281),(44,1013430323286081569),(45,71032878413541949238075424),(46,571996006039452366160080928799),(47,86871888511009),(48,927828391166738462),(49,123709286490257),(50,1008919578711375904),(51,208915598712892),(52,8265123243002826063903),(53,8486515704229679382561),(56,10551893424771143294983),(57,69823731205987837665345567),(58,9187519003931036016754),(59,65892287042749350055206967),(60,118211393142935),(61,9187577553474702426318),(62,936836693692129415),(63,1008920129541636238),(64,1117015863494377505),(65,71032472544651480619262010),(66,1135020368278069280),(67,1058472921126355058),(68,927843784329740320),(69,1058472921126363343),(70,76170960229920369300398112),(71,1058466323385409671),(72,2821383227902314967166746533790325620731691040),(73,1139539913777561655),(74,136905574105288),(75,12618009843415447429145),(76,139104932528309),(77,623987673119892043589476409366),(78,1058472370632253645),(79,123707273224246),(80,837756402578964513),(81,64080706296940505408413841),(82,123155906756641),(83,75264155635157148459876407),(84,9335174024613009776855),(85,64684246675877801239207990),(87,66196289520228909550133271),(88,111834825828845832211685474),(89,76472823159814101508816927),(91,1013412179061719064),(92,981886983817388059),(93,3209999211993493667871),(94,2332739577026898693059485710417951),(95,4766938252864218899970120836341793),(96,623997043955520868795463336051),(97,8338914727845095194738),(98,14228750536),(100,517972787932028935),(101,76473745587089785239273586),(103,139103322103968),(104,58830448975883),(105,9298276034512545062967),(107,16913350691),(108,139102919049249),(109,32040223834343382504955933),(111,8265069188806208651295),(114,6288255143519657888316463230746655),(117,9297978721612069257248),(120,51509917566327511716459643920892116998),(121,136354878406711),(122,136903493353586),(123,34759827313132031034253338),(124,86446239720617425550704671),(125,767579045237236939775961128998),(126,11437814539463432749087),(127,155185874891109392850543657232135100686342),(128,626472923997157606601636020339),(129,16616567037981821221848441492389183511),(130,11437499272096421175334),(131,16980385992),(132,1135044010731700339),(133,16980336840),(134,71032878418060948539039944),(137,139104931954745),(138,7600896313666168094752),(139,58830449360938),(140,14698479773),(141,93695994163116321102151711),(142,16980385825),(143,7416419864085382987921),(144,4766935775472798587275838187880590),(145,579425459553123513527223926822),(148,67707889516604967866515487),(149,94906506713487256041439262),(150,42041379136536700406079431048096383007),(153,569518312129340214870402351126),(155,136904634441928),(156,6510207008),(158,6862891436128807936022),(159,4746623645332425819207001845456928),(160,8670956116774625222688),(161,139103321661585),(163,136904634335349),(164,1139547602573295648),(165,1135030262003892257),(166,1135030811759706145),(167,517967289569173578),(168,71032324934638755090907250),(169,123709487775768),(170,1013428127685787762),(172,86441553801713007995387935),(173,1558295504822640714),(174,14351814606019314769930),(175,120410952900755),(176,1008919576832114718),(177,1008908581716049953),(178,1139547610560651483),(179,1139547610426335346),(181,5050899413142041694812495491252254),(182,38884279985997387260458263161680093214),(183,623991301336480739425722302578),(184,65892287042754847546204190),(185,921139219441970303187357696050),(186,8523328109434951163927),(187,916150893189923075179802419250),(188,1400999),(189,1400975),(190,111829918476942290041921591),(191,1368207),(192,562982392705581081),(193,10551947481160811274251),(194,1058470171139219629),(195,981902930159935603),(196,129206509478033),(198,960735165926215885232177168415),(200,13355924648407215857675),(201,123708951314577),(202,1058469622188728465),(204,284755831075917288663650066470),(206,69519949787682791498407968),(207,6644457523),(209,3189142691458380711835854386085780607027331094),(211,130872492118500487259742230),(212,30226724559584228706517026),(214,1121525515335049330),(216,1585320401054588960),(217,183),(222,203417369485362),(223,5111677286176934997575028611407904),(224,127008761307271),(225,16980181149),(226,220458792681506),(227,95117554827398),(228,1612398074918617126),(229,1058472920454709362),(230,704545),(231,986402131404865678),(232,1139547610627408053),(233,5111707018196975146580953457221654),(234,123709286916241),(235,4766935775472798587265940704075918),(238,916146661986501892092209881143),(239,1013430325164326936),(240,2515318406800537426772649834725408),(241,1139534411386306588),(242,1013430323285737505),(243,626472621581073101274646577182),(244,416),(245,517963990765641781),(246,67707889196797712646012950),(247,1053928081825472543),(248,9335174026807401980018),(249,445904196563525654),(250,76473745627646373356232819),(251,5132004293057761987783095008624671),(253,12482723870),(254,145657968881091017273216750488656086712330),(255,163834346430474),(257,15772000427),(258,68723436568618),(259,1058466322915647630),(261,19109721485375612037220243545558081558),(269,9335115445928258150545),(285,517972787932479526),(288,17377065107396725235215872413134773559489896203139951542550534),(290,11807033199946923212832),(291,3689785710089347694626),(293,767553655654936990042514931746),(298,187),(303,8670956121173276180594),(305,4243016879569996300310),(307,544992186270933048),(313,47834259308566),(317,190221619183690),(318,916141522391061676920597569591),(319,123708950970525),(320,123709756260385),(321,1612345298024800326),(322,9150404802557564420126),(323,127007486197895),(329,113810057953313),(330,123705595469969),(334,8265123232001669980187),(336,1121498023584948377),(337,1121523862779265176),(342,6510215200),(343,1414163272303001611),(344,18136064266755552825303066),(345,247611886318976961277103169551),(347,94904920068321883453857847),(350,63779392602162),(351,442401),(356,11585325462549315379253),(360,247611886318976961277103169558),(362,1612415116274950179),(363,563013182521401386),(364,1121520566324584562),(368,98967590625448),(371,1504246261309063182),(373,51509958133631061579194127011230662666),(374,19109802622441665846501988808920391706),(381,3578934090167539179542),(382,123708950945945),(387,7707625170669437038700102599409736),(392,17594266599438),(393,4746653355892999837050313785360439),(394,130870463201857101401350166),(396,1135036313882026191),(397,74960116142571912452898846),(403,12027664488512367419398),(404,4612172457220426514492),(407,6510280736),(409,304929226564942226107159912208006857883679),(410,9187537018878160076914),(413,36573695829055370661683234),(416,37783175091530654948974624),(420,247617326521964138564054917146),(422,4427691511732232421410),(423,5801393134317497750423480742182943),(424,1841990940500246534),(426,1049461872507076811),(435,3689583020615439302662),(437,1135035763990986811),(439,9298167906334744731681),(442,15101132957),(445,1053944579600916534),(447,15033565217),(450,616562451916671906465533198450),(460,234984163611756619906168451888676577853507117722624026),(472,856757880895007686586643243027),(473,30790016974870),(474,413),(477,66528238829624),(479,1558295504352665631),(480,1013412181545558074),(489,136901345615986),(490,71032915135853724371771415),(496,98967590600871),(500,432),(512,9335174026812368273522),(514,15503909071),(517,208915598762043),(527,36272091640008665385730100),(530,123705796829329),(531,1013393482733314071),(533,139104932905173),(534,1135036308512653446),(542,420),(543,428),(544,55497419007053436558229603100800909382),(545,1058466322848104590),(559,10551929453568162258958),(560,9187577554025263587538),(563,30225174866419711819833354),(568,17594266632214),(569,4612176956971091918882),(573,63779392733266),(596,37783174879837282938126358),(599,563013731606028348),(601,1558304301049831450),(602,1139547610426384498),(603,193520556695584),(605,32989308665882),(606,465561775529117575924051373723523234783266),(607,1008919576832491553),(608,123709756219537),(610,2028387053913787259697558139781126),(613,3579078225698459222047),(615,32989308600346),(616,123709756678351),(622,15705333875),(623,129208120270962),(624,15705358563),(625,15436898419),(626,10551929453568162258970),(627,14942272545964605792262),(638,14026547232),(644,16926990841650492131721241),(645,8560329705974331482318),(653,11585118278274758623263),(657,1053965468711075873),(658,2877885748975572738054),(662,94904698711896048877920306),(668,2877845207782632013830),(672,517946946456313882),(674,1058470170803388525),(679,1842040973782655010),(681,66527366414392),(686,138554371571884),(687,2028436572725059266782029164961798),(693,4243215057748501389391),(700,8389558379),(705,134154512908402),(707,8670956121173276205203),(714,86446239720617418101612566),(716,13724918087124272185396),(718,13724936103172250435636),(749,1049465171377447046),(756,213311967100962),(757,34458075482583139919085586),(764,3514655),(765,3547451),(766,4612095891077415190557),(773,963870379506655255),(774,409860003831472150),(782,14362820694),(791,3186987),(802,3547447),(807,190229135450194),(811,11409866894),(815,1058472916629209118),(817,3187015),(828,123155906789409),(833,1058466322848489614),(834,3514703),(835,927828391167139870),(836,1040445326866129038),(840,1558295503815794719),(841,16643981342),(842,3514711),(846,8389484604),(847,68725986779168),(849,3514715),(850,7505070978810781986970028349177906),(853,287),(854,17044175241230),(857,911200039874679658851469107230),(862,8389484603),(867,63228026216474),(869,159),(872,3416427),(875,111829881547431942942285874),(882,103367400792108542871592982),(884,3416435),(885,3449203),(891,396364600662482975),(893,1008926173902356513),(896,96722330548270654896406560),(897,371),(906,34760233285631685872205855),(907,12322888965331752706122),(909,114363101986891),(910,11437373169657520209951),(917,124259512524914),(930,117279825469335656152186912),(937,981902930495455347),(949,123708950945937),(954,123155906691105),(967,37781108803955435071840278),(977,1441218405239021600),(992,837749804301860922),(994,199018785882147),(1002,517972787127312463),(1007,16980336853),(1008,4026990624),(1020,136904701190297),(1022,1121523315976560841),(1024,18438295717155610491609113),(1025,32989040082969),(1026,8389492795),(1072,7261716727097430492021553269260367),(1073,129207784661197),(1086,477436539572674570),(1100,7505070978810781734718419558088734),(1107,819742001720664094),(1113,12214255646),(1114,139103993348269),(1117,1504255607157899334),(1118,68727262240827),(1120,113813011112078),(1123,517946396431958042),(1126,10551947470165694996502),(1136,13892706439),(1139,8486484160886587252763),(1145,1612348596895367238),(1147,2176968032515577339926),(1148,1116992773749678110),(1151,936862535436583047),(1156,138550948626493),(1158,3547423),(1161,12617969311018801094687),(1162,94904587999884968685109298),(1164,10551974509357457203214),(1166,1040451375120064627),(1167,1441184320109936669),(1169,1013423728900579470),(1173,1139534414206156858),(1176,139104932503705),(1181,8043618185727237677083),(1183,1135044009322422387),(1185,6510280783),(1188,8634112156672665083962),(1190,2580767),(1191,4612208486017445126173),(1193,1134987379708313724),(1194,1008886590141939808),(1196,8634112154473641828406),(1205,1117021357562339383),(1210,129207784562827),(1215,13892722831),(1222,3416445),(1224,139104932528242),(1228,1139547610090455154),(1232,208923651973180),(1236,139104932921458),(1237,1139547610761625714),(1240,8486484121853924925523),(1252,8633787858466026315806),(1254,109412029908202684592807978),(1255,70730646787462470421659686),(1256,13208413755560050876454),(1258,810742502202261534),(1259,10551893411576601034759),(1263,53330340937759),(1277,123708950970513),(1278,9298275992726473170974),(1279,13651153631026661179442),(1283,1630371791766306890),(1284,16712007737),(1294,8523413693231168536710),(1312,1058466323049865370),(1316,3449191),(1329,53332421574688),(1350,16712106153),(1351,118211392749703),(1358,58829979664463),(1359,53332421525578),(1364,9187500967539139477657),(1372,1585320400987529296),(1375,1711543788650274848),(1386,113811668459574),(1388,1612355193965133894),(1389,1657384043480358991),(1390,28723388447),(1409,138553096478876),(1429,136904701657257),(1456,1135036313881641130),(1458,111829881506892948957519927),(1460,138554237534410),(1464,124806650757288),(1476,16711614581),(1478,136903225057464),(1485,1040418382992457758),(1486,11437499272096421175318),(1500,1121523315976626377),(1509,981870484633411611),(1513,1008905284121591904),(1524,127008761258150),(1530,1441184869798633497),(1559,3763586179589405425670),(1560,450391852064268298),(1565,16712106041),(1570,14020966784797604536352),(1574,1441220604195176480),(1578,708177872841491411418101317646),(1587,9298140900131283918875),(1609,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20140fc835d0a89 0x4d43d38205153e 0x73437d83f90d8e 0x2012063c22f0296) (w 0x8140fc853f0a92 0x24c0b1822f0296 0x16e365805b09c6 0x42206ec76b0e61)) (q (w 0x1cc2088c4d3127e 0x24244018757035e 0x24c088812f8782 0x11c2088c0f300b6) (w 0x1ed462a8c67002e 0x243437581bd0682 0x5e11783e9087a 0x1ed401d80490f25))) (q (q (w 0x10f437581bd0682 0x24c2948111045e 0x1cc2088c6cb00b6 0x62c05081a5884a) (w 0x1ed463380f68143 0x62c13f40f7839a 0x1ce409a8726835f 0xb1c2a08077084a)) (q (w 0x284140820181ee 0x4440c5805b0126 0x68413f405b8d96 0x1dec09283488223) (w 0x1efc041825f1212 0x10402140839056 0x16c13480830083 0x20e049843f0bf2)))) (q (q (q (w 0xc1c239835d02b5 0xf6c1ec8abf078e 0x25fc1568a63079a 0x16d40418731104e) (w 0x1a8c41587bf00b6 0x1c240498837087e 0x22407983b50caa 0x254a041c8290f3a)) (q (w 0x1040038587011e 0x9a43da803b0f26 0xc42020c3e9121a 0x502010c2b10042) (w 0x843d687a70392 0xa3448a826b04da 0x1041638c4d00ce 0x1954294831909aa))) (q (q (w 0xfa42fd83b50e12 0x1d22044c43d1492 0x11c402180d502a2 0x3154633834f00da) (w 0x16c13480930f6a 0x13fa047c3e9121a 0x14e42b081418036 0xac402288e7100a)) (q (w 0xb1c21e8a490622 0x5461da8655189a 0x5440adc69f0f4d 0x6e4135826d045a) (w 0x3134033828d122a 0xea4044808f058e 0x195404180930a52 0xfa42fd83b50e12))))) (q (q (q (q (w 0x223c25b885e8113 0x215a0a8c3b50d52 0xb4429c85610282 0x19c21e8a49100a) (w 0xac409883110e12 0xb1c1da8655189a 0x8b4136826b0372 0xfa42fd828d122a)) (q (w 0x1c240338655189a 0x56c0a0c2c7076a 0x5820a8c52902a2 0x2240a8415b80d2) (w 0x2902041c0830126 0x1cc2018c4430062 0x5bc0214089832a 0x208c057812f0052))) (q (q (w 0x9a4049846d0112 0x22641787bf00b6 0x10c17e80f900a5 0x14e13480ed084e) (w 0x16c02980dd0b29 0x10a029c3e9121a 0x7e13480ed003e 0x4bc00f81a50b29)) (q (w 0x24c3ce808900a6 0xfa4486808300b6 0x841368914803f 0xb1c6268067051a) (w 0x195404985290082 0xfa42fd83b50e12 0xb4442f4021803e 0x2bc0a087e71142)))) (q (q (q (w 0x24c29482690042 0x1d32010c01f00b6 0x1ed40c087270982 0x7c04180930042) (w 0x2f2c17e875e8043 0x60462682b1026a 0xed432a808f058e 0x1c42af40418106)) (q (w 0x1f9c4508c5510be 0x24c29480410282 0x8400f83e9121a 0x1c9c14a874c8083) (w 0x1043da81710302 0x20c049801f0042 0x25fc0eb401f8d96 0x86365800b0eea))) (q (q (w 0x2a3418580a313a9 0x65c2578589012a 0x7cc280404187a6 0x11c29c81db0036) (w 0x146c35684cf045a 0x1f3c3d380ed053a 0x10f452483e90bf6 0x1bec1638041058e)) (q (w 0x58c0a58775014a 0x3cc049805f006a 0x7c01083a9039a 0x1102010c6cb00b6) (w 0x12f422988050aa2 0xc7c0cb86871572 0x76c0124041839a 0x160c11284bb04f2)))))) (q (q (q (q (q (w 0x3b413983f11342 0xb1c03380410f4e 0x1c24354852908da 0x1a141f48645076a) (w 0xc7c0a5843f0d2a 0x292425f82d5006a 0x107a012c1cd087a 0x152422985430592)) (q (w 0x250c55c835d06be 0x1a1c2578717100a 0xed435481cd032e 0x10fc34283e90bf6) (w 0x14642354041858e 0x1bc1a884fb0d36 0x1ab44eb819f07e6 0x146c1d886f704e6))) (q (q (w 0x1043d380ed053a 0xc7c16a80250df6 0x52c05284bf021e 0x24c2da803502c6) (w 0x243400f81cd00b6 0x1a8c34a83e90bf6 0x3cc21e8a49087e 0x17a010c6cb0042)) (q (w 0x27ec3984025835e 0x134426940418316 0x2c0c09b810c80a7 0x24c012811100a6) (w 0x7c005818b00b6 0x68a012c0f30042 0x4d41df86910e7a 0x1ce41a2872701da)))) (q (q (q (w 0x1cd416a848906ea 0x62c02f80a1084a 0x1a8c1f4890d039a 0x1b2c21e8a49087e) (w 0x8400f805b004a 0x13940928030803f 0x9614785088043 0x14e0ac894d0a35)) (q (w 0x14fc1ae85490651 0x6f40df405b8a8e 0x17e117843d0dd6 0x19e14780e10951) (w 0x1ed445580ed0051 0xa621e8a4905aa 0x1dbc147880117e9 0x1be1da86550f6a))) (q (q (w 0x3bc09d80050c11 0xecc25d82af01ce 0x1e3a002c3e90bf6 0xd3c3da408381da) (w 0x1e9c22a831a8113 0x10c365808f8f66 0x28e18d87a68127 0x9a400f80270125)) (q (w 0x582049c01f080a 0x24c365801f004e 0xb140f187b48127 0x1e743d482850682) (w 0x7c013852904d2 0x92a049c0930d96 0x1f8408282c3036a 0x1bac0de83e90c8a))))) (q (q (q (q (w 0xadc057c22f087a 0x10f42fd86eb037a 0x3ea079c22f07d2 0x1914077858f185e) (w 0x8bc1f483b30776 0x1e9c07dc45501f3 0x229c04981cd09f2 0x1e543ce82690f66)) (q (w 0x43600f80270f52 0x10dc4ff80550f69 0x7a41d980f90dd2 0x1e5413488a7039a) (w 0x4343ce822f0f52 0x7c01384f90f66 0x197a049c6cb0126 0x24c00f80270d96))) (q (q (w 0x4b42fc8020804f 0x24e294826915ba 0x10a07cc1650545 0x7c054810d8126) (w 0x1e72087c269004e 0x13e40878111815e 0x1014059410f803e 0x7ac0d440b3803e)) (q (w 0x7b43df882b104e 0x7c27c80af13be 0x2cc134804301da 0x7c27c810f0222) (w 0x2754498874c821f 0x2cac05480430126 0x9a4013801f116a 0xccc07288268127)))) (q (q (q (w 0xfa42fc83a90c8a 0x13e41348add00ba 0x2ce05980a9803e 0x24c059809913a9) (w 0x22d4087828b051e 0x24e013801f1656 0x7c01380a70215 0x9a4086409989aa)) (q (w 0x2ba053c0930132 0x5942e540b389f2 0x29c3ce80b30516 0x172053c027003e) (w 0x1182059c01f080a 0x247406285ab0852 0x29c05980a881cb 0x13602685ca8153))) (q (q (w 0x24c43a6828f015d 0x2824057410d89f2 0x150a087c4f90a42 0x155c10180e5072e) (w 0x436086810f16e2 0x155c101864f0a85 0x1d3449887f916e2 0x1bb434a86a3012e)) (q (w 0x43402181dd07f2 0x29c054879d0f4a 0x9a4013801f0126 0x2f4c49880f88127) (w 0x9c1348b2b116a 0x5fc28840a7803e 0x42c28f832d0d06 0x10c07682d110a2))))))) (q (q (q (q (q (q (w 0x9c00f80a70132 0x220c3e7882904d2 0x2f4a04cc0930f4e 0x9c59588b51262) (w 0xa740128761003e 0x1c52012c829045e 0x1354059804307f2 0x8bc04c8873004a)) (q (w 0x9a404988290f4e 0x65c4ea40258d96 0x2cac45a80a51262 0x9400f80270d96) (w 0x155c101821a8127 0x19e449887f916e2 0x9c3658775014a 0xfa04cc025003e))) (q (q (w 0x1bac13e403f9262 0x26404940a7887a 0xfc45a8bd28127 0x9400f80271656) (w 0x1b2c06c403f8126 0x1c0c0ee4099804a 0x20a401f809910e6 0x940e6801f0126)) (q (w 0xf845f48106804b 0x170c28f8106807f 0x22d4595803f0b5a 0x24e2438024807f) (w 0x147c2e18589014d 0x13540728043020e 0x7c0138025007e 0x9424c809304d2)))) (q (q (q (w 0x1c0445d8114804b 0xc642e3828b0232 0xed432a8317004a 0xfe013843f0d0a) (w 0x1dd4052807d1439 0x16bc01f818b0016 0x144c5f48355018a 0x5e41ae82e10a1a)) (q (w 0x157429e86cb1656 0x94013831916c2 0x120201fc863003e 0x231c2bb812507e2) (w 0x1f621e86eb045e 0x24e41480df0f39 0x20a43ce81630041 0x7e403e86cb0043))) (q (q (w 0xfa4486837d0a86 0x2660b1806480fb 0x17c1a08139111d 0x8bc0de80250a52) (w 0x17e21e86eb0132 0x171a054c0bf0cf1 0x15cc2c487f91552 0x26402f822f014a)) (q (w 0x157426a807d0d96 0x9401f80c10086 0x10f43758269003e 0x5ec03f403f804e) (w 0xfc1bb85430312 0x1b2c33c805e80fb 0xe8c01f807d0922 0x53c413403f807e))))) (q (q (q (q (w 0x14a400b405f9052 0x1b2c03fc02500fb 0x2fe36580c68167 0x2fc0ee86cb0df5) (w 0x1bac012801f0166 0x25fc1f740b3887a 0x147c28183c30796 0xa8405385890b92)) (q (w 0x14f42a1875709aa 0x17c1fc835d012e 0x1a540598829104e 0x942ae803f087e) (w 0x9c00f84050086 0x1b2c0b1405f84d2 0x3b41fc81d2812f 0x192059c7b51102))) (q (q (w 0x1f6365802500fa 0x26205fc05f007e 0x77437d40c18d96 0x1b2c063c1cd018e) (w 0xfc00f843d0dd6 0x17c05f80c1004a 0x62403f873080bf 0xdfc365803f00be)) (q (w 0x31a02fc05f0312 0x9400f843d0dd6 0x1f603e80c10d96 0x8201fc03f00be) (w 0xbec3c940218d56 0x1ed401880ed028a 0xc543894031900a 0x1e9c16380ed0bae)))) (q (q (q (w 0x8bc0188883111e 0x1b2c0e380430042 0x150c1438549080a 0x14a4134800706fa) (w 0xfc1018025003e 0x1014199879c8043 0x13e413488270d96 0xc601083a9003e)) (q (w 0x1b2c018802100fd 0x19429480f28043 0x8600f802109f2 0xa1c36580a9038d) (w 0xfc00f837d000e 0xa3443e40318042 0x81425d80050096 0x52c3ca87a9058e))) (q (q (w 0x11b40e685290d96 0x17e11781970336 0x7fc3d3862f0319 0x8bc0e685290d96) (w 0x12c32288830f9e 0xb1c10283e90976 0x304117805f111e 0xc60188021004a)) (q (w 0x13542828a090331 0xb1c32b81d900b6 0x1dd40a583f912fe 0x1b2c10181cd0df6) (w 0x94013801f012e 0x860188021007e 0x86010803100f9 0xbf42c4894f0ef5)))))) (q (q (q (q (q (w 0xa2c14787570b8e 0xdd404d4031804e 0x20dc01180ed0062 0x22c41383f9004a) (w 0x9c01084050086 0x8e0fd8269003e 0x2cc1ae81930e91 0x22c2028043004a)) (q (w 0xc6134801f0042 0x20c3af82fd0f05 0x17f43b8403f80a6 0x1e943a683f905fa) (w 0x10c0188067007e 0x7c010808b080a 0x1b2c011822f04d2 0xc60d782928047))) (q (q (w 0x84011803f8d96 0x242440181de8047 0x13e429480f30912 0x12e0108025003e) (w 0x10942ca815d0e89 0x1c2448681830e62 0xed41f4812f0caa 0x20dc41388230f3a)) (q (w 0x8401287bf1056 0x9429480170046 0x80200bc6cb0096 0x8405082810316) (w 0x5e3658025002e 0xb641c281850189 0x25d421680130396 0x1ff418c81ad0382)))) (q (q (q (w 0x9c010c40109be 0x8e00f801704d2 0x2142012c0df1051 0xc443e788830566) (w 0x8c01283d501be 0x7c00b85291736 0xf5409e40238d96 0x134c2608b9b0356)) (q (w 0x147c28582a30d96 0x2cac19a8377018a 0x21c01680750632 0x137c20085290046) (w 0x5c134801f004e 0xb401c8b688047 0x5c0c584df0802 0xfa43228269003e))) (q (q (w 0xe62016c0270046 0x17ec01686fb053a 0xf540cb82c707d2 0x2e6c3ba80a50296) (w 0x8426f84010a52 0x7c01380170016 0x1b2c011809704d2 0x21c36581e4804f)) (q (w 0x7c00b8023004e 0x10c28b816c802f 0x1eb43ce88f9011e 0x5c13480090f66) (w 0xcbc21a8282803f 0x27242bb8a49055a 0x1e2011c43d0dd6 0x1112013ca8f0672))))) (q (q (q (q (w 0x42a008c48b0022 0x422008c0110612 0xd74398897f1182 0x104c0088837140e) (w 0x1b444a488310f82 0x9c003801703d2 0xfc42098312805b 0x1a7c4aa4039802e)) (q (w 0x1af4037404b92a6 0x44025815f011a 0x5c013802d0072 0x30c2008c007003e) (w 0x7e40d38027851a 0x1140e7835d022e 0x117c272806d024a 0x2524418879d01da))) (q (q (w 0x5c1f4890d1056 0xb613480110086 0x2e34145871d0e4d 0xe61f4864507c6) (w 0x172a029c8e111fd 0x1b414583c90bb6 0x9a4021845f0e3a 0x1eb401187a680b7)) (q (w 0x31401c805300b6 0x1914486848f0916 0x10c00f801707d2 0xb411782690022) (w 0x4c400c84c48047 0x243422f84e50236 0x9a402183e90c8a 0x10f4375822f037a)))) (q (q (q (w 0x1e9c34f87b48073 0x131201cc0d70072 0x243422f84e50262 0x1bac11781bd07d2) (w 0x8c01c4053887a 0x4600b8011005a 0x8e04c81f702c1 0x8c00b808506d5)) (q (w 0x1f82008c0110132 0x9ac11483f7048e 0x162411d857308f6 0xc3c3a98095062e) (w 0x10f43758101030e 0x2524417882b0f7e 0x8e41380171062 0x32427386f30b39))) (q (q (w 0x139411489130846 0x1b5c1fc80a708be 0x9a42e780230086 0x10fc34a83e9121a) (w 0x1efc2da843d0dd6 0x5c4188949105e 0xf3438d4023904e 0x1cc41568a0712fe)) (q (w 0x20a43ce8023106e 0x7a436889491062 0x8e008801f002e 0x2f443d813505d9) (w 0x1bac11781bd0fb6 0x51c2b9402d887a 0x10f4375822f09ae 0x38c07485248073)))))))) (q (q (q (q (q (q (q (w 0x239c4668919118e 0xfa4486803910f2 0x231a02dc017005a 0x324c3e287cb08de) (w 0x1bac016805b036e 0x5c0f486d1087a 0x221c01c8888805b 0x5c1d48187005a)) (q (w 0x640da8052805b 0xb4021845f0236 0xfa4322890d04d2 0x22640b58042805b) (w 0x4400f8269005a 0x10f43758023045e 0x46008815b002e 0x6d4175813104c5))) (q (q (w 0xfa432280ed0236 0x1200fc22f039a 0x7c3ca82c705ee 0x15dc1fe857316ca) (w 0x8bc21e86eb09ae 0x1bec0288005839a 0x19e426b815716ca 0x7342918035012e)) (q (w 0x5c21e86eb0022 0x7e18b88f28023 0xd9a011c19d1151 0x6d40ed80b50586) (w 0x19140828b9d0fc2 0x1bac11781bd07d2 0x1b2c008402d887a 0x35413881228023)))) (q (q (q (w 0x9a427284710086 0xd600b83e9121a 0x30c2028c4870021 0x9c3f0405b859e) (w 0xb5c503804f00b6 0x25244188051106e 0x7a4368882b105e 0xa542134027802e)) (q (w 0xec168878d0e86 0x1e2a027c7af10b2 0xa3c01d876705fa 0x10a02dc0af0f5a) (w 0x164c3a68153007a 0x2434134806f0302 0x15cc0de83e90c8a 0xf6117843d0dd6))) (q (q (w 0x24243f08c3b0489 0x195413482fd0982 0x244fe405f876a 0x162402f803c80cb) (w 0x10f437584d70ae6 0x234008805b045e 0x1b2c013801700a2 0xb440bb860a80bf)) (q (w 0x1eb442b80230516 0x9a40dd84d7015e 0x10f4375822f037a 0x117c064805280cf) (w 0x14a03ac3e9121a 0x1c9c22f811b0032 0xf4260807b0086 0x1914486826901ae))))) (q (q (q (q (w 0x16242bb83f107d2 0x1bac04680670ae6 0x15cc032822f087a 0x10f4375808d00ce) (w 0x9c1178011002e 0x9e365805f00a2 0x162402181870129 0x2e201ec5730dae)) (q (w 0x2401e803501ba 0x20bc21e86eb04d2 0x209c00b88311292 0xd6008802703f6) (w 0x7f4023856305cd 0x15dc2b9842107fe 0x10f4375843f0d0a 0xd8c297854d139a))) (q (q (w 0x12ca023c1e90da2 0x11c1148c3101a2 0x1a8c01a8823139a 0x20ac0f486d1087e) (w 0x209c4188949105e 0x1e3201ac017004e 0x5c3d7803b093a 0x11e00880350d96)) (q (w 0x243d2849d0255 0x10c0c3803880a3 0x1f2c3d2826900ea 0x11c26b8051007a) (w 0x17ec13486cb00b6 0x4421e86eb07d2 0xe601a822f004e 0x1ce401d876b0f05)))) (q (q (q (w 0x15cc032803d0f4a 0x10f4375805b09ae 0x44013822f011a 0xd400b803904d2) (w 0x1f6c02740398d96 0x9a400481e6807b 0x3b416a82d0808f 0x9a402186a51132)) (q (w 0x1bac11781bd1492 0x11c03d804f887a 0x15dc2b983f10b12 0x8bc0de803d00ce) (w 0xd401c843d0dd6 0xf600b8011004e 0x5c4b5849d027d 0x1274145813e808f))) (q (q (w 0x41a028c01702ee 0x3bc2118241068a 0x5f42b580e101ce 0x10c18f86e507f2) (w 0x21ec02385b500a2 0x9a43ed8859114a 0x10fc35186950d0a 0x1bac11781bd0986)) (q (w 0xc9a023c017087a 0xb40ed83470322 0xa444e88ad90aa6 0x71433186f102e6) (w 0x7a43688a490bd2 0x1bac26b8577037a 0x146161822f087a 0x6dc3e589cd0f85)))))) (q (q (q (q (q (w 0x19543d1869280a7 0x2184352405b876a 0x16c02884330dae 0x2924134802300a6) (w 0x7a4368843d0dd6 0x1732011c22f002e 0xb427d828b0a2a 0x10c3528191063e)) (q (w 0x15cc1f8858900f6 0x292413484d70aee 0x7a4368843d0dd6 0x26c454e402d845e) (w 0x21e414581770086 0x8c01680af10ae 0x10f43758269008e 0xd401c85cf045e))) (q (q (w 0x5a400b8011004e 0x1ec0324023807a 0x15dc2b983f10b12 0x10f43758067009e) (w 0x9c01c808d045e 0x1b2c01a80170046 0x9e0c580ce8047 0xc7c36b8271139d)) (q (w 0x20c441381331046 0x42016c017105e 0x15a01ac023023a 0xb439884c1084a) (w 0x4421e86eb0082 0xb601181cd0316 0x1ebc0f784250e85 0x1402440398316)))) (q (q (q (w 0x1ed201ec18f00b2 0xed4384803d0816 0x44365803900d6 0x5c0118035005a) (w 0x1f540028878807b 0x3dc44c8039031e 0xfc11786a5039a 0x10f43758011006a)) (q (w 0x8c01e800b005a 0x3c2002c6cb002e 0x1394005c1310032 0x4608d80ed08be) (w 0x8e002800103f5 0xb600284050125 0x42c41340358d96 0x3b41d487fd0416))) (q (q (w 0x5c26e879d0126 0x20a43df800509f2 0xd436582690086 0x2ee449540358046) (w 0x8c002801709ba 0x1ff4495403d806a 0x8a41b3403f89ba 0x2dc147871d0462)) (q (w 0x11401f882300e2 0x173c002845f09ca 0x1efc1f48645121a 0x9a402180171056) (w 0x8c01a803d03f6 0x436588f88047 0xd627c80af04d2 0x14b201ec10b00b9))))) (q (q (q (q (w 0x15cc36c8adb05e2 0x1ebc3d385c70b12 0x282428a803d0f42 0x17ec1da8bb9080a) (w 0x8bc21e86eb07d2 0x137427c80af0516 0x140118035002e 0x1e945c4817c807b)) (q (w 0x10c21e86eb091e 0x10c008804d04d2 0x19144868269007a 0x13e4057828b07d2) (w 0x1b2c0028023006a 0x13745dc8106807b 0x1d340a18726807f 0x9a401f80430022))) (q (q (w 0x5c1f48645121a 0x2bc01a803d051e 0x1b2c00284f90046 0xd8c1fc827a8047) (w 0x9c2438823104e 0x1a8c0e68831012e 0x3ea013c017087e 0x20447c87a70f2a)) (q (w 0x1427c82690002 0x9c11781bd039a 0x621e86eb0046 0x19e400087fd0385) (w 0x5c011800509ba 0x1bea000c0230062 0xac25f87d501b2 0x400b8023039a)))) (q (q (q (w 0x6365802300aa 0x9e4139856d0af1 0x2b429c80190036 0x11441380070f82) (w 0x3b422f84e50416 0xea40e0802d0086 0x137413488290132 0xfa4322890d09f2)) (q (w 0x441b88310f7e 0x66002879d002e 0x75424b89090d39 0x20dc09784d30e62) (w 0x400c80171062 0xb4415784668033 0x1f3c4478851058e 0x6f41f485fb01be))) (q (q (w 0x6e21e86eb045e 0x1e84359834d0361 0x13e400d87a70f2a 0xed436c86a9000a) (w 0x6e1468291002e 0xb1c2a58b890ba5 0x101402180110f6a 0xed438482690036)) (q (w 0x2341f48645121a 0x2bc1458001002e 0x1400c803509f2 0xc4400584708037) (w 0xfa4322822f04f2 0x2c45e87b48017 0xaf41f8844901aa 0xa2c11785c70b12))))))) (q (q (q (q (q (q (w 0x130403b400b815e 0x1c9c3a682c7052a 0x2c02180110f6a 0x23401a828f0036) (w 0x13e41348019015e 0x19144868001000a 0x16365801707d2 0xaa005c0a1012d)) (q (w 0x2c000801706de 0x102c0a64011800a 0x2c00880198072 0xed438480050002) (w 0x7ea000c6cb002e 0x9740e840058012 0x5c13489990196 0x3f402140118002))) (q (q (w 0x6e13484051322 0x17ac29880031861 0x26ac00d8549049e 0x1efc01281490582) (w 0xfa432288311056 0x138426a81e90da2 0x400b80050022 0x12d4270400383f6)) (q (w 0x4002801b8022 0x1662001c003002e 0x1bd42bc832f0846 0x16d434e82cf0a9e) (w 0x20ac3df8829000a 0x1a740178908800b 0x5c4188837000a 0x2a001c0030002)))) (q (q (q (w 0x26a2001c0030d96 0x782002c1c30a3e 0x1ecc3ca87a90a2e 0x173c00486cb0f5a) (w 0x99a005c0010006 0x1e9c3d6808111f2 0x2413486cb039a 0x1ea419d400b8016)) (q (w 0x28c14287b30f2a 0x9a400480030f4e 0x1a240e140238d96 0x250c25f402592fe) (w 0x1e9c0408455004a 0x1b2c0e686790eea 0x2e00480230016 0x1384001817511ed))) (q (q (w 0x408980170022 0x1cea011c00b01be 0x1e1400884e1004a 0x2c00180170076) (w 0x59c03940238046 0x5c00884e10046 0x32011c00b0002 0x247c3d2828b01ea)) (q (w 0x1e540128771001e 0x1b2c1da86550f52 0x1e9c365872700c2 0x138436580030046) (w 0x2c00080170022 0x3c0028678801f 0x4427080010d96 0x1ed2002c0170016))))) (q (q (q (q (w 0x34c626800b8d96 0xdba007c3b50caa 0x32008c02b0d96 0xdc440400d891a) (w 0x413480c318ce 0x8e00b800509c2 0x4c3a480cd023d 0x3fc06280150096)) (q (w 0x1c39581cf06e2 0xd3c036828b024a 0x117c07680bb09ca 0x413480230086) (w 0x22ac1f4890d09c2 0x1bc01d87930fce 0x5c002800302d2 0x30c0148042800f))) (q (q (w 0x1c034885f08da 0x1384002800104d2 0xc34f8169002e 0x1c002800a800f) (w 0x1d22003c0030d3e 0x1e4c021834f001a 0x9a406f803b080a 0xfa448680070006)) (q (w 0x1a7c002800b000a 0x14001836b0006 0x5c0028011002e 0xb143b840058006) (w 0x1b2c393828500c6 0xc00284950012 0x400b801b04d2 0x240074007800a)))) (q (q (q (w 0x2e00b8003000e 0x122462280890085 0xbf40d584d302aa 0x1e4c35e878c801b) (w 0x4134803b001a 0x195400580050006 0xfa448683b50e12 0x1eba000c017000e)) (q (w 0x1da2005c7b50d7a 0x403781810d7a 0x5c00180070016 0x1408e80018d96) (w 0x7a44c68018800f 0x1c00080050006 0x2642000c6cb002e 0xe4cc80cb04b6))) (q (q (w 0x2400081b30f35 0x3ac40840058d96 0xca003c001100e 0xdf4397897f0fbe) (w 0x1b1c021400b8632 0x24ec003880f03ea 0x14000879b0016 0x2e36581b309c6)) (q (w 0x3621e8a49003d 0xf22007c3e30e5d 0x23041ae852f001a 0x3c56a81e90da2) (w 0x2064215848f018a 0x2c000881712b2 0x2c4224400d800a 0x3542658043030e)))))) (q (q (q (q (w 0x201c006880f0c1a 0x10f437589591022 0x43cd800b000a 0x2e0d986cb000e) (w 0x203c09481f10155 0x201c048809d0242 0x2c00184e10f36 0x456a80050002)) (q (w 0x1e36581b3000e 0x204456a84fd040d 0x1ff408580ea8017 0x2e408800b09ba) (w 0x10140058333101d 0xea400088070f36 0x6cc00384f9000a 0x132c407400b8d96))) (q (q (w 0x201c202861d02ce 0x1c00580011022 0xdec40f400d800a 0x2c010800d001f) (w 0x22cc0008005000e 0xafa002c1b30002 0xafc00240078002 0x93406d40058002)) (q (w 0x49c16284bb0fc2 0x1de440988070a52 0x22cc0008005013e 0xafc0d9800b8002) (w 0x23cc297400d8002 0x25fc491835d062e 0x2924368872f0326 0x205c26b843d03d2)))) (q (q (q (w 0x24001800e8023 0x3440c801109c2 0x44598001000a 0x7440340038366) (w 0x3600088130f76 0x49c00684b5001d 0xb14001879b0012 0x201c002809f0ef2)) (q (w 0x6cc36580010016 0x2042001c001057e 0xc000879b01be 0x1f82001c6cb0366) (w 0xb1423884bb0206 0x27c3cd8779024e 0x440387bb1026 0x1c36581b30006))) (w 0x4aa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h24 h32 h55 h56 h59 h61 h95 h97 h108 h110 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4031 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,Z2086,Z3385⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,(R u95 Z1372 95),(R (R Z2328 u111 111) u125 125),Z3683⟩,⟨Z551,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3863⟩,⟨(R u95 Z756 95),Z1894,(R (R Z2960 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1172 95),(R u34 Z2125 34),Z3493⟩,⟨⟨(R Z400 u88 88),Z4151,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1440,(R u110 Z2375 110),Z3737⟩,⟨(R Z616 u108 108),Z1764,Z2682,Z3886⟩,⟨Z807,(R u98 Z1944 98),Z2994,Z3969⟩⟩,⟨⟨⟨Z194,Z4088,Z194,Z194⟩,Z1277,(R Z2196 u59 59),Z3577⟩,⟨(R u65 Z443 65),Z1500,(R u63 Z2402 63),Z3786⟩,⟨Z646,(R Z1795 u97 97),(R Z2749 u119 119),(R Z3912 u8 8)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1997,(R (R Z3096 u59 59) u64 64),Z3986⟩⟩,⟨⟨⟨Z244,Z4114,Z244,Z244⟩,(R u82 Z1325 82),Z2239,Z3632⟩,⟨Z522,(R Z1547 u96 96),(R Z2537 u97 97),Z3830⟩,⟨(R u110 Z704 110),Z1860,(R u56 (R u24 Z2872 24) 56),Z3931⟩,⟨Z950,Z2042,Z3317,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1064,Z2093,Z3446⟩,⟨⟨Z341,Z4136,Z341,Z341⟩,(R Z1391 u123 123),(R u110 Z2359 110),Z3703⟩,⟨Z558,(R u98 Z1735 98),Z2636,Z3873⟩,⟨(R Z772 u111 111),(R Z1903 u97 97),Z2965,Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,(R u110 (R u98 Z2148 98) 110),Z3500⟩,⟨⟨(R Z404 u88 88),Z4156,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1452,(R u110 Z2379 110),Z3758⟩,⟨Z622,Z1769,Z2700,(R Z3898 u8 8)⟩,⟨Z814,Z1958,Z3001,Z3973⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4099,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1286,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3591⟩,⟨(R u65 Z450 65),Z1507,(R (R Z2456 u46 46) u64 64),Z3792⟩,⟨Z657,(R u34 Z1810 34),Z2753,(R Z3917 u8 8)⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),(R (R Z3121 u108 108) u123 123),Z3996⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,Z1341,Z2247,Z3639⟩,⟨Z529,(R u127 (R u95 Z1597 95) 127),(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z724,Z1872,Z2912,Z3935⟩,⟨Z963,Z2055,Z3323,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,Z2102,Z3460⟩,⟨⟨Z346,Z4141,Z346,Z346⟩,(R u32 Z1401 32),(R u110 Z2364 110),Z3719⟩,⟨Z593,(R u98 Z1740 98),(R (R Z2645 u119 119) u123 123),Z3878⟩,⟨Z781,(R u34 Z1917 34),Z2971,Z3959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,(R u110 (R u98 Z2161 98) 110),Z3521⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2388 63),Z3763⟩,⟨Z632,Z1780,(R (R Z2722 u55 55) u61 61),(R Z3902 u8 8)⟩,⟨(R Z824 u96 96),Z1971,Z3016,Z3978⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4105,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1297 18),Z2226,Z3602⟩,⟨Z498,(R u32 Z1516 32),(R u110 Z2476 110),Z3803⟩,⟨Z665,(R u98 Z1828 98),(R u56 Z2767 56),Z3921⟩,⟨(R u82 Z910 82),(R u56 Z2014 56),(R (R (R Z3198 u46 46) u61 61) u64 64),Z4000⟩⟩,⟨⟨⟨Z318,Z4123,Z318,Z318⟩,Z1355,(R (R Z2297 u46 46) u61 61),Z3651⟩,⟨Z536,(R u32 (R u24 Z1617 24) 32),(R u98 (R u82 Z2577 82) 98),Z3847⟩,⟨Z735,Z1880,(R (R Z2933 u59 59) u61 61),Z3940⟩,⟨(R u82 Z1000 82),Z2064,Z3328,(R Z4022 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1121 82),(R Z2112 u97 97),Z3467⟩,⟨⟨Z352,Z4147,Z352,Z352⟩,(R u32 Z1413 32),(R u110 Z2369 110),Z3726⟩,⟨Z612,Z1751,(R u56 Z2653 56),Z3882⟩,⟨(R u32 Z789 32),(R u98 Z1937 98),Z2989,(R Z3963 u23 23)⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,Z1265,Z2185,Z3560⟩,⟨(R u1 Z424 1),(R u95 Z1475 95),(R u63 Z2396 63),Z3771⟩,⟨Z638,Z1790,Z2736,(R Z3908 u8 8)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1984 u55 55),Z3087,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4109,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1306 18),Z2231,Z3616⟩,⟨Z516,Z1534,Z2511,Z3826⟩,⟨Z674,(R u98 Z1841 98),Z2789,Z3926⟩,⟨Z917,(R u56 Z2025 56),(R u110 Z3220 110),Z4006⟩⟩,⟨⟨⟨Z330,Z4127,Z330,Z330⟩,(R (R Z1367 u31 31) u59 59),(R u110 Z2307 110),Z3668⟩,⟨Z544,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2594,Z3858⟩,⟨(R Z749 u31 31),Z1887,Z2946,Z3944⟩,⟨Z1023,Z2076,Z3337,(R Z4026 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4032 u23 23),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1053,Z2088,Z3390⟩,⟨⟨Z335,Z4133,Z335,Z335⟩,(R u95 Z1373 95),(R u110 Z2356 110),Z3684⟩,⟨Z554,(R u34 Z1719 34),Z2623,Z3864⟩,⟨(R u95 Z758 95),Z1898,(R (R Z2961 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4053,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1178 u88 88) u119 119),(R u34 Z2131 34),Z3495⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,(R Z1441 u96 96),(R u110 Z2376 110),Z3739⟩,⟨(R Z617 u108 108),Z1765,Z2693,(R Z3895 u8 8)⟩,⟨Z808,(R u110 (R u98 Z1948 98) 110),Z2995,Z3970⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4091,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1280,Z2211,Z3578⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),Z2435,Z3787⟩,⟨Z648,(R Z1796 u97 97),(R (R Z2750 u119 119) u125 125),(R Z3913 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2005 u111 111) u119 119),(R (R (R Z3118 u108 108) u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z275,Z4115,Z275,Z275⟩,(R u82 Z1328 82),Z2240,Z3633⟩,⟨Z524,(R u127 (R u95 Z1592 95) 127),(R Z2538 u97 97),Z3831⟩,⟨(R u110 Z715 110),Z1866,(R u56 (R u24 Z2875 24) 56),Z3932⟩,⟨Z952,Z2044,Z3318,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1065,Z2094,Z3451⟩,⟨⟨Z342,Z4138,Z342,Z342⟩,Z1394,(R u110 Z2361 110),Z3706⟩,⟨Z559,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨Z777,Z1905,Z2966,Z3955⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,(R u98 Z2151 98),Z3501⟩,⟨⟨(R Z405 u88 88),Z4157,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1453,(R u110 Z2380 110),Z3759⟩,⟨Z628,Z1777,Z2706,(R Z3899 u8 8)⟩,⟨Z816,Z1959,Z3003,Z3974⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1287,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3593⟩,⟨(R u65 Z452 65),Z1510,(R (R Z2458 u46 46) u64 64),Z3799⟩,⟨Z659,(R u34 Z1811 34),(R u56 Z2755 56),Z3918⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128),Z3997⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4119,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1343,Z2249,Z3641⟩,⟨Z530,(R u127 (R u95 Z1598 95) 127),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z725,Z1874,Z2920,Z3937⟩,⟨Z964,(R Z2058 u120 120),Z3324,(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1107 82),Z2103,Z3462⟩,⟨⟨Z347,Z4142,Z347,Z347⟩,Z1404,(R u110 Z2365 110),Z3721⟩,⟨Z597,(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3879⟩,⟨(R u32 Z783 32),(R u34 Z1918 34),Z2972,Z3960⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,Z1254,Z2170,Z3524⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2390 63),Z3764⟩,⟨Z633,Z1781,(R (R Z2724 u55 55) u61 61),(R Z3904 u8 8)⟩,⟨(R Z826 u96 96),(R Z1979 u55 55),Z3017,Z3979⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4106,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1299 18),Z2228,Z3613⟩,⟨(R Z510 u66 66),Z1519,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3806⟩,⟨Z667,(R u98 Z1829 98),(R Z2778 u22 22),(R Z3922 u23 23)⟩,⟨(R u82 Z912 82),Z2016,(R (R Z3199 u61 61) u64 64),Z4002⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u23 23),Z4124,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2299 u46 46) u61 61),Z3661⟩,⟨Z539,(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3848⟩,⟨Z737,Z1881,(R (R Z2934 u59 59) u61 61),Z3941⟩,⟨(R u82 Z1010 82),Z2065,Z3331,(R Z4023 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4047,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1126 u88 88),(R Z2115 u97 97),Z3488⟩,⟨⟨Z384,Z4148,Z384,Z384⟩,Z1424,(R u110 Z2370 110),Z3732⟩,⟨(R Z613 u108 108),Z1752,(R u56 Z2664 56),Z3883⟩,⟨(R u32 Z793 32),(R u98 Z1938 98),Z2990,Z3964⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4081,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1268,(R Z2191 u59 59),Z3572⟩,⟨(R u1 Z426 1),(R u95 Z1484 95),(R u63 Z2398 63),Z3773⟩,⟨Z640,Z1791,Z2745,(R Z3909 u8 8)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1985,(R (R Z3092 u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4111,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),Z2233,Z3618⟩,⟨Z517,Z1535,Z2512,Z3827⟩,⟨(R Z694 u46 46),(R Z1850 u108 108),(R Z2802 u120 120),Z3928⟩,⟨Z937,(R u56 Z2028 56),(R u110 Z3222 110),Z4007⟩⟩,⟨⟨⟨Z331,Z4128,Z331,Z331⟩,(R u95 Z1368 95),(R u110 Z2309 110),Z3670⟩,⟨Z545,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3859⟩,⟨(R Z750 u31 31),Z1888,Z2948,Z3945⟩,⟨Z1043,Z2077,Z3339,(R Z4027 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4033 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1058,Z2089,Z3424⟩,⟨⟨Z336,Z4134,Z336,Z336⟩,(R u95 Z1379 95),(R u110 Z2357 110),Z3686⟩,⟨Z556,(R u34 Z1720 34),Z2624,Z3866⟩,⟨(R u95 Z764 95),(R Z1899 u97 97),(R Z2962 u123 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u34 Z2132 34),Z3496⟩,⟨⟨(R Z402 u88 88),Z4153,(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1442 u96 96),(R u110 Z2377 110),Z3741⟩,⟨Z618,Z1766,(R Z2696 u120 120),(R Z3896 u8 8)⟩,⟨Z810,(R u110 (R u98 Z1949 98) 110),Z2997,Z3971⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4093,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1282,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3579⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),Z2440,Z3789⟩,⟨Z651,Z1799,(R Z2751 u125 125),(R Z3915 u8 8)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128),Z3994⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,(R u82 Z1329 82),Z2242,Z3635⟩,⟨Z525,(R u127 (R u95 Z1594 95) 127),(R Z2539 u97 97),Z3832⟩,⟨(R u110 Z717 110),Z1867,(R u56 (R u24 Z2878 24) 56),Z3933⟩,⟨Z961,Z2046,Z3319,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4039,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1069,Z2096,Z3452⟩,⟨⟨Z344,Z4139,Z344,Z344⟩,(R u32 Z1395 32),(R u110 Z2362 110),Z3716⟩,⟨Z564,(R u98 Z1737 98),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨Z778,(R u34 Z1906 34),Z2968,Z3956⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,(R u98 Z2152 98),Z3505⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,Z1455,(R u110 Z2381 110),Z3760⟩,⟨Z630,Z1778,Z2707,(R (R Z3900 u8 8) u23 23)⟩,⟨Z818,Z1962,Z3004,Z3975⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4103,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3595⟩,⟨Z486,(R u32 Z1512 32),(R (R Z2459 u46 46) u64 64),Z3800⟩,⟨Z663,(R u34 Z1813 34),(R u56 Z2756 56),Z3919⟩,⟨(R u82 Z907 82),Z2011,(R (R Z3123 u108 108) u128 128),Z3998⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,Z1344,Z2276,Z3642⟩,⟨Z531,(R u127 (R u95 Z1599 95) 127),(R u34 (R u18 Z2560 18) 34),Z3840⟩,⟨Z726,Z1875,Z2922,Z3938⟩,⟨Z967,(R Z2060 u120 120),Z3325,(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u82 Z1109 82),Z2106,Z3463⟩,⟨⟨Z350,Z4143,Z350,Z350⟩,(R u32 Z1406 32),(R u110 Z2367 110),Z3722⟩,⟨Z599,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3880⟩,⟨Z784,(R u98 Z1932 98),Z2977,Z3961⟩⟩,⟨⟨⟨Z176,Z4063,Z176,Z176⟩,Z1259,Z2172,Z3553⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2392 63),Z3765⟩,⟨Z634,Z1782,(R (R Z2726 u55 55) u61 61),(R Z3906 u8 8)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1982 u55 55),Z3071,Z3980⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4107,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1302 18),Z2229,Z3614⟩,⟨Z512,(R Z1525 u22 22),Z2488,Z3813⟩,⟨Z668,(R u98 Z1837 98),Z2787,Z3923⟩,⟨(R u82 Z914 82),(R u56 Z2017 56),(R (R (R Z3200 u46 46) u61 61) u64 64),Z4004⟩⟩,⟨⟨⟨Z328,Z4125,Z328,Z328⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2300 u46 46) u61 61),Z3663⟩,⟨Z542,(R u32 (R u24 Z1620 24) 32),(R u98 (R u82 Z2586 82) 98),Z3849⟩,⟨(R Z747 u31 31),Z1882,(R (R Z2935 u59 59) u61 61),Z3942⟩,⟨(R u82 Z1011 82),Z2067,Z3333,(R Z4024 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u95 Z1166 95),Z2117,Z3489⟩,⟨⟨Z386,Z4149,Z386,Z386⟩,Z1430,(R u110 Z2371 110),Z3733⟩,⟨(R Z614 u108 108),Z1754,(R Z2671 u20 20),Z3884⟩,⟨(R u32 Z796 32),(R u110 (R u98 Z1942 98) 110),Z2991,Z3965⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4083,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1271,(R Z2193 u59 59),Z3574⟩,⟨(R u65 Z440 65),(R u95 Z1485 95),(R u63 Z2399 63),Z3774⟩,⟨Z643,Z1792,(R (R Z2747 u119 119) u125 125),(R Z3910 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1988,(R (R Z3093 u59 59) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4112,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),Z2235,Z3619⟩,⟨Z518,Z1545,Z2513,Z3828⟩,⟨(R Z695 u46 46),Z1852,(R Z2805 u120 120),Z3929⟩,⟨(R (R Z938 u20 20) u23 23),Z2039,(R (R Z3225 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨Z332,Z4130,Z332,Z332⟩,Z1369,(R u110 Z2311 110),Z3680⟩,⟨Z547,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3860⟩,⟨Z751,Z1892,Z2958,Z3947⟩,⟨(R (R Z1044 u22 22) u23 23),Z2080,Z3341,(R Z4028 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1059,Z2091,Z3445⟩,⟨⟨Z340,Z4135,Z340,Z340⟩,Z1381,(R u110 Z2358 110),Z3697⟩,⟨Z557,(R u34 (R Z1729 u2 2) 34),Z2630,Z3868⟩,⟨(R u95 Z767 95),(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4055,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u34 Z2137 34),Z3498⟩,⟨⟨(R Z403 u88 88),Z4155,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1447,(R u110 Z2378 110),Z3756⟩,⟨Z621,Z1768,(R Z2699 u120 120),(R Z3897 u8 8)⟩,⟨Z812,(R u98 Z1950 98),Z2998,Z3972⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4097,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1283,(R (R Z2218 u108 108) u111 111),Z3589⟩,⟨(R u65 Z449 65),(R u32 Z1504 32),Z2453,Z3791⟩,⟨Z653,(R u34 Z1801 34),(R (R Z2752 u119 119) u125 125),(R Z3916 u8 8)⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128),Z3995⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R u82 Z1332 82),Z2245,Z3637⟩,⟨Z528,(R u127 (R u95 Z1595 95) 127),Z2541,Z3833⟩,⟨Z718,Z1868,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3934⟩,⟨Z962,Z2052,Z3321,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4040,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,Z2100,Z3456⟩,⟨⟨Z345,Z4140,Z345,Z345⟩,(R u32 Z1400 32),(R u110 Z2363 110),Z3718⟩,⟨Z565,(R u98 Z1739 98),(R Z2644 u123 123),Z3876⟩,⟨(R u32 Z780 32),(R u34 Z1911 34),Z2969,Z3958⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,(R u110 (R u98 Z2160 98) 110),Z3517⟩,⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2385 63),Z3762⟩,⟨Z631,Z1779,(R (R Z2721 u55 55) u61 61),(R Z3901 u8 8)⟩,⟨Z821,Z1965,Z3007,Z3976⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4104,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1293 18),Z2224,Z3596⟩,⟨Z497,(R u32 Z1513 32),(R Z2460 u64 64),Z3801⟩,⟨Z664,(R u98 Z1826 98),Z2761,Z3920⟩,⟨(R u82 Z909 82),Z2013,Z3177,Z3999⟩⟩,⟨⟨⟨Z315,Z4122,Z315,Z315⟩,Z1349,Z2294,Z3644⟩,⟨Z532,(R (R u95 Z1600 95) u96 96),(R u34 (R u18 Z2561 18) 34),Z3841⟩,⟨Z729,Z1877,Z2932,Z3939⟩,⟨(R u82 Z998 82),(R Z2063 u120 120),Z3327,(R Z4020 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4044,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1120 82),Z2109,Z3465⟩,⟨⟨Z351,Z4144,Z351,Z351⟩,(R u32 Z1407 32),(R u110 Z2368 110),Z3725⟩,⟨Z608,Z1746,(R u56 Z2652 56),Z3881⟩,⟨(R u32 Z787 32),(R u110 (R u98 Z1936 98) 110),Z2978,Z3962⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,Z1260,Z2174,Z3559⟩,⟨⟨(R u1 Z423 1),Z4167,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u95 Z1474 95),(R u63 Z2394 63),Z3769⟩,⟨Z637,Z1789,Z2732,(R Z3907 u8 8)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1983 u55 55),Z3085,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1303 18),Z2230,Z3615⟩,⟨Z513,Z1532,Z2499,Z3823⟩,⟨Z671,(R u98 Z1838 98),Z2788,Z3924⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2019 56),(R (R (R Z3201 u46 46) u61 61) u64 64),Z4005⟩⟩,⟨⟨⟨Z329,Z4126,Z329,Z329⟩,(R (R Z1366 u31 31) u59 59),(R Z2302 u61 61),Z3665⟩,⟨Z543,(R u32 (R u24 Z1623 24) 32),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R Z748 u31 31),Z1886,(R (R Z2938 u59 59) u61 61),(R Z3943 u23 23)⟩,⟨(R u82 Z1012 82),Z2070,Z3335,(R Z4025 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1169 95),(R u34 Z2119 34),Z3491⟩,⟨⟨Z388,Z4150,Z388,Z388⟩,Z1436,(R u110 Z2374 110),Z3735⟩,⟨(R Z615 u108 108),Z1763,Z2681,Z3885⟩,⟨Z805,(R u98 Z1943 98),Z2992,Z3967⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4085,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1274,(R Z2195 u59 59),Z3575⟩,⟨(R u65 Z441 65),(R u95 Z1487 95),(R u63 Z2401 63),Z3784⟩,⟨Z645,(R Z1794 u97 97),(R (R Z2748 u119 119) u125 125),(R Z3911 u8 8)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1991,(R (R Z3094 u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4113,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2236,Z3620⟩,⟨Z519,Z1546,Z2525,Z3829⟩,⟨Z702,Z1854,(R u56 Z2871 56),Z3930⟩,⟨(R (R Z940 u20 20) u23 23),Z2041,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4011⟩⟩,⟨⟨⟨Z333,Z4131,Z333,Z333⟩,Z1370,Z2320,Z3682⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3861⟩,⟨Z755,Z1893,(R (R Z2959 u123 123) u125 125),Z3949⟩,⟨(R (R Z1046 u22 22) u23 23),Z2083,Z3384,(R Z4029 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
