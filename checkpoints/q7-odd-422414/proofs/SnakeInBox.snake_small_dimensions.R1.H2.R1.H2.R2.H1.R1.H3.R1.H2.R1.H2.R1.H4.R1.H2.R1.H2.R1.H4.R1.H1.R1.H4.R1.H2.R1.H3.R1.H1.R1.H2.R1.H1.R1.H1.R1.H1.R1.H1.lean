import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s493945 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15101198496) (lf 141838208024582) (lf 141838208024582)) (node (lf 1288081172622163982) (lf 1666395641519816754) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 16241819827) (lf 3490077) (lf 16241819827) (lf 16241819827)) (node (lf 129206509478091) (lf 3449251) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 13624369291) (lf 128108608643271) (lf 13624369291) (lf 13624369291)) (node (lf 160532187676712) (lf 136905641320661) (lf 160532187676712) (lf 160532187676712)) (node (lf 170427658059798) (lf 3408183) (lf 170427658059798) (lf 170427658059798)) (node (lf 1712209) (lf 1277980) (lf 1712209) (lf 1712209))) (node (node (lf 26939175854089) (lf 1925227) (lf 26939175854089) (lf 26939175854089)) (node (lf 7181000715) (lf 2072701) (lf 7181000715) (lf 7181000715)) (node (lf 499765) (lf 3547567) (lf 499765) (lf 499765)) (lf 123709085524113)) (node (node (lf 237595) (lf 139104396091627) (lf 237595) (lf 237595)) (node (lf 96768433111182) (lf 8657969249) (lf 96768433111182) (lf 96768433111182)) (node (lf 1745097) (lf 3359083) (lf 1745097) (lf 1745097)) (lf 14698561738))) (node (node (node (lf 1105927) (lf 15101198496) (lf 1105927) (lf 1105927)) (node (lf 270365) (lf 134706483585203) (lf 270365) (lf 270365)) (node (lf 7852171285) (lf 3490079) (lf 7852171285) (lf 7852171285)) (node (lf 6241755211) (lf 3391869) (lf 6241755211) (lf 6241755211))) (node (node (lf 1171471) (lf 66528037642343) (lf 1171471) (lf 1171471)) (node (lf 1368103) (lf 139104933028021) (lf 1368103) (lf 1368103)) (node (lf 466969) (lf 3359035) (lf 466969) (lf 466969)) (node (lf 53331750363153) (lf 1884262) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 12013756563) (lf 1630362445917274154) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 14020102025498287898684) (lf 3288703019) (lf 3288703019)) (node (lf 8389107765) (lf 3391835) (lf 8389107765) (lf 8389107765)) (lf 1522279351851835410)) (node (node (lf 120407060603027) (lf 1135037413930401964) (lf 120407060603027) (lf 120407060603027)) (node (lf 3288670225) (lf 3187075) (lf 3288670225) (lf 3288670225)) (node (lf 127007486189767) (lf 3408241) (lf 127007486189767) (lf 127007486189767)) (lf 68725987057755))) (node (node (node (lf 7305658333200028598407) (lf 133606435250403) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2214830105) (lf 133605831098546) (lf 2214830105) (lf 2214830105)) (node (lf 12685090997) (lf 3260709) (lf 12685090997) (lf 12685090997)) (node (lf 14027432139) (lf 3383707) (lf 14027432139) (lf 14027432139))) (node (node (lf 5301723147) (lf 136905372803303) (lf 5301723147) (lf 5301723147)) (node (lf 7046832169) (lf 13872528070710125199416) (lf 7046832169) (lf 7046832169)) (node (lf 136901614280857) (lf 3506491) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709085573321) (lf 2031736) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 188435) (lf 129758144512202) (lf 188435) (lf 188435)) (node (lf 15906250925) (lf 139104597409980) (lf 15906250925) (lf 15906250925)) (node (lf 103915929829532) (lf 3408225) (lf 103915929829532) (lf 103915929829532)) (lf 133055135768722)) (node (node (lf 103914654638235) (lf 13577380161132188991536) (lf 103914654638235) (lf 103914654638235)) (node (lf 16174686381) (lf 3350935) (lf 16174686381) (lf 16174686381)) (node (lf 5973286983) (lf 3391859) (lf 5973286983) (lf 5973286983)) (lf 794719))) (node (node (node (lf 2885804043) (lf 1892455) (lf 2885804043) (lf 2885804043)) (node (lf 123705863938193) (lf 68727597867093) (lf 123705863938193) (lf 123705863938193)) (node (lf 1396146674166186006) (lf 3244331) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 114363102478534) (lf 3506559) (lf 114363102478534) (lf 114363102478534))) (node (node (lf 13892722831) (lf 136905372803273) (lf 13892722831) (lf 13892722831)) (node (lf 15637815465) (lf 136905574121656) (lf 15637815465) (lf 15637815465)) (node (lf 172627352502298) (lf 3408193) (lf 172627352502298) (lf 172627352502298)) (lf 123709085573265)) (node (node (lf 84626873552489231146975240) (lf 1941613) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1450155) (lf 8658067569) (lf 1450155) (lf 1450155)) (node (lf 1441222253529661472) (lf 3309923) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 66526963769429)) (node (node (lf 6375612439) (lf 132506990739632) (lf 6375612439) (lf 6375612439)) (node (lf 434227) (lf 3547567) (lf 434227) (lf 434227)) (node (lf 15638077641) (lf 3252619) (lf 15638077641) (lf 15638077641)) (lf 106390194929471084095537184)))) (node (node (node (node (lf 1204359) (lf 1843360) (lf 1204359) (lf 1204359)) (node (lf 1288081172622131214) (lf 1666395641519685682) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 133052988022930) (lf 3359007) (lf 133052988022930) (lf 133052988022930)) (node (lf 129207314800843) (lf 3187075) (lf 129207314800843) (lf 129207314800843))) (node (node (lf 13624500363) (lf 127558852821190) (lf 13624500363) (lf 13624500363)) (node (lf 1482921) (lf 136905641320629) (lf 1482921) (lf 1482921)) (node (lf 1515577) (lf 3424567) (lf 1515577) (lf 1515577)) (node (lf 62128917192783) (lf 1687630) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 7674638256168252833928) (lf 59930565173291) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1342130966025822218) (lf 14020102025498824900700) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 499757) (lf 3293509) (lf 499757) (lf 499757)) (lf 132506252353681)) (node (node (lf 221203) (lf 132507057873101) (lf 221203) (lf 221203)) (node (lf 1450033) (lf 1056881) (lf 1450033) (lf 1450033)) (node (lf 1745101) (lf 3457387) (lf 1745101) (lf 1745101)) (lf 14698561690))) (node (node (node (lf 2617368583) (lf 1859683) (lf 2617368583) (lf 2617368583)) (node (lf 270361) (lf 134156727894226) (lf 270361) (lf 270361)) (node (lf 12416622771) (lf 3522847) (lf 12416622771) (lf 12416622771)) (node (lf 6241787981) (lf 3416479) (lf 6241787981) (lf 6241787981))) (node (node (lf 1140973579) (lf 62129454243913) (lf 1140973579) (lf 1140973579)) (node (lf 1324114368224616454) (lf 1135041812513849524) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 991289) (lf 3391803) (lf 991289) (lf 991289)) (node (lf 62128917192721) (lf 1917034) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 14161240211) (lf 1630361895557480490) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 16980541676) (lf 7315267629) (lf 7315267629)) (node (lf 8389107765) (lf 3490139) (lf 8389107765) (lf 8389107765)) (lf 133605361361107)) (node (node (lf 120407060603019) (lf 1135039063399170220) (lf 120407060603019) (lf 120407060603019)) (node (lf 7583703081) (lf 3195139) (lf 7583703081) (lf 7583703081)) (node (lf 113812943986823) (lf 3457393) (lf 113812943986823) (lf 113812943986823)) (lf 68725987057749))) (node (node (node (lf 110511187435657) (lf 15705358563) (lf 110511187435657) (lf 110511187435657)) (node (lf 6509830169) (lf 2007157) (lf 6509830169) (lf 6509830169)) (node (lf 16443187381) (lf 3309861) (lf 16443187381) (lf 16443187381)) (node (lf 15906480331) (lf 3408255) (lf 15906480331) (lf 15906480331))) (node (node (lf 5301723143) (lf 132506789404873) (lf 5301723143) (lf 5301723143)) (node (lf 12416524455) (lf 13872528070710125068344) (lf 12416524455) (lf 12416524455)) (node (lf 4094058523) (lf 3522875) (lf 4094058523) (lf 4094058523)) (node (lf 132505178595529) (lf 2064508) (lf 132505178595529) (lf 132505178595529))) (node (node (lf 188423) (lf 129758144512170) (lf 188423) (lf 188423)) (node (lf 15906349229) (lf 1056863) (lf 15906349229) (lf 15906349229)) (node (lf 1441184869865881632) (lf 3490145) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 7852466261)) (node (node (lf 846764701413228692) (lf 13577380161132188794928) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11879653521) (lf 3449251) (lf 11879653521) (lf 11879653521)) (node (lf 5973352521) (lf 3424627) (lf 5973352521) (lf 5973352521)) (lf 778331))) (node (node (node (lf 2885902347) (lf 57731273482279) (lf 2885902347) (lf 2885902347)) (node (lf 123705863905425) (lf 68727597867061) (lf 123705863905425) (lf 123705863905425)) (node (lf 170428060811302) (lf 3309867) (lf 170428060811302) (lf 170428060811302)) (node (lf 114363102478478) (lf 3539327) (lf 114363102478478) (lf 114363102478478))) (node (node (lf 13892706443) (lf 136905372803241) (lf 13892706443) (lf 13892706443)) (node (lf 15637881001) (lf 16712106168) (lf 15637881001) (lf 15637881001)) (node (lf 172627352436762) (lf 3440961) (lf 172627352436762) (lf 172627352436762)) (lf 132506252353741)) (node (node (lf 828750302635278484) (lf 68727060930667) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1450151) (lf 1056893) (lf 1450151) (lf 1450151)) (node (lf 1441222253261226016) (lf 3342691) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 66526963769417)) (node (node (lf 6375563287) (lf 132506990543024) (lf 6375563287) (lf 6375563287)) (node (lf 417811) (lf 3383707) (lf 417811) (lf 417811)) (node (lf 15638012041) (lf 3375481) (lf 15638012041) (lf 15638012041)) (lf 106390194929471084095471648)))) (node (node (node (node (lf 1204363) (lf 15101198496) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 1666395090623021106) (lf 1318945) (lf 1318945)) (node (lf 16241811602) (lf 3408159) (lf 16241811602) (lf 16241811602)) (node (lf 120410416439435) (lf 3219847) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 95118293082253) (lf 127558852821158) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482925) (lf 139104664576213) (lf 1482925) (lf 1482925)) (node (lf 466997) (lf 3506487) (lf 466997) (lf 466997)) (node (lf 62128917192781) (lf 1785946) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 12013707411) (lf 1630362445917470794) (lf 12013707411) (lf 12013707411)) (node (lf 15772000427) (lf 14020102025498824900668) (lf 15772000427) (lf 15772000427)) (node (lf 499741) (lf 3342661) (lf 499741) (lf 499741)) (lf 1728595)) (node (node (lf 221195) (lf 132507057873069) (lf 221195) (lf 221195)) (node (lf 3288702993) (lf 1056865) (lf 3288702993) (lf 3288702993)) (node (lf 14228750536) (lf 3285391) (lf 14228750536) (lf 14228750536)) (lf 14698496154))) (node (node (node (lf 2617434119) (lf 63229100089443) (lf 2617434119) (lf 2617434119)) (node (lf 270353) (lf 134156727894194) (lf 270353) (lf 270353)) (node (lf 12685058227) (lf 3178789) (lf 12685058227) (lf 12685058227)) (node (lf 7315529805) (lf 3539325) (lf 7315529805) (lf 7315529805))) (node (node (lf 1140973575) (lf 66528037642313) (lf 1140973575) (lf 1140973575)) (node (lf 15503515783) (lf 1135043461982617780) (lf 15503515783) (lf 15503515783)) (node (lf 8120639513) (lf 3440955) (lf 8120639513) (lf 8120639513)) (node (lf 123709085573325) (lf 1966192) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 14161436819) (lf 130307900334283) (lf 14161436819) (lf 14161436819)) (node (lf 15906218155) (lf 16980541628) (lf 15906218155) (lf 15906218155)) (node (lf 139100905971869) (lf 3318163) (lf 139100905971869) (lf 139100905971869)) (lf 133605361344659)) (node (node (lf 85772310036618) (lf 62129722499121) (lf 85772310036618) (lf 85772310036618)) (node (lf 7583703057) (lf 3293443) (lf 7583703057) (lf 7583703057)) (node (lf 127007486173319) (lf 3482023) (lf 127007486173319) (lf 127007486173319)) (lf 68725987057741))) (node (node (node (lf 900812294115631238) (lf 16242229475) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 88521223381137) (lf 68727597867123) (lf 88521223381137) (lf 88521223381137)) (node (lf 3825623079) (lf 3326245) (lf 3825623079) (lf 3825623079)) (node (lf 15906513101) (lf 3441023) (lf 15906513101) (lf 15906513101))) (node (node (lf 9961593089371192508422) (lf 136904835915977) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416589993) (lf 13872528070709319761976) (lf 12416589993) (lf 12416589993)) (node (lf 1414163271698956314) (lf 3350935) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 114912858284177)) (node (node (lf 10201784466) (lf 129758144315562) (lf 10201784466) (lf 10201784466)) (node (lf 15906218125) (lf 25636634718) (lf 15906218125) (lf 15906218125)) (node (lf 1441222253529727024) (lf 3514795) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 7852433429)) (node (node (lf 846763051944411276) (lf 132507057856721) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16174686377) (lf 3482023) (lf 16174686377) (lf 16174686377)) (node (lf 14027399367) (lf 3309941) (lf 14027399367) (lf 14027399367)) (lf 778319))) (node (node (node (lf 10403045515) (lf 1612345848116297798) (lf 10403045515) (lf 10403045515)) (node (lf 88521156264080) (lf 13724918087124272185396) (lf 88521156264080) (lf 88521156264080)) (node (lf 170428060811286) (lf 3244337) (lf 170428060811286) (lf 170428060811286)) (node (lf 114363102445710) (lf 1179664) (lf 114363102445710) (lf 114363102445710))) (node (node (lf 13892706439) (lf 1080992019110232232) (lf 13892706439) (lf 13892706439)) (node (lf 1400875) (lf 16712007864) (lf 1400875) (lf 1400875)) (node (lf 172626681348122) (lf 3473729) (lf 172626681348122) (lf 172626681348122)) (lf 123709085556881)) (node (node (lf 828746454143238280) (lf 68727060930637) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1450127) (lf 8658034785) (lf 1450127) (lf 1450127)) (node (lf 178126521466952) (lf 3359079) (lf 178126521466952) (lf 178126521466952)) (lf 66526963769369)) (node (node (lf 1288047087359016974) (lf 132506722107568) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 942131) (lf 3211535) (lf 942131) (lf 942131)) (node (lf 1663051) (lf 3408249) (lf 1663051) (lf 1663051)) (lf 106390194929471083827036192)))) (node (node (node (node (lf 9799024774) (lf 15101198496) (lf 9799024774) (lf 9799024774)) (node (lf 2214830105) (lf 134706483716275) (lf 2214830105) (lf 2214830105)) (node (lf 7852204085) (lf 3440927) (lf 7852204085) (lf 7852204085)) (node (lf 1679437) (lf 3375485) (lf 1679437) (lf 1679437))) (node (node (lf 918828891648401546) (lf 1908841) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12081004712) (lf 139104664576181) (lf 12081004712) (lf 12081004712)) (node (lf 466985) (lf 3522871) (lf 466985) (lf 466985)) (node (lf 62128917192777) (lf 1835104) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 12013723795) (lf 1630362445917470762) (lf 12013723795) (lf 12013723795)) (node (lf 128654404575370) (lf 14020102025498824769596) (lf 128654404575370) (lf 128654404575370)) (node (lf 1024061) (lf 3277139) (lf 1024061) (lf 1024061)) (lf 1522266157712302098)) (node (node (lf 745499) (lf 139104396091565) (lf 745499) (lf 745499)) (node (lf 7583703085) (lf 3162371) (lf 7583703085) (lf 7583703085)) (node (lf 1630279) (lf 3375473) (lf 1630279) (lf 1630279)) (lf 53332555817037))) (node (node (node (lf 13355835527) (lf 194621209395299) (lf 13355835527) (lf 13355835527)) (node (lf 794657) (lf 134156727763122) (lf 794657) (lf 794657)) (node (lf 16443154611) (lf 3227941) (lf 16443154611) (lf 16443154611)) (node (lf 7315628109) (lf 3359103) (lf 7315628109) (lf 7315628109))) (node (node (lf 5301739535) (lf 66528037642281) (lf 5301739535) (lf 5301739535)) (node (lf 1384489) (lf 2039929) (lf 1384489) (lf 1384489)) (node (lf 8120639529) (lf 3473723) (lf 8120639529) (lf 8120639529)) (node (lf 132505178595533) (lf 1982578) (lf 132505178595533) (lf 132505178595533))) (node (node (lf 204823) (lf 129207851638955) (lf 204823) (lf 204823)) (node (lf 12685025453) (lf 16980476092) (lf 12685025453) (lf 12685025453)) (node (lf 139100905906333) (lf 3375457) (lf 139100905906333) (lf 139100905906333)) (lf 119860996235410)) (node (node (lf 85837127663781805736280084) (lf 13577380161132188991568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11216124826914660876304) (lf 3326211) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 126457260597382) (lf 3359091) (lf 126457260597382) (lf 126457260597382)) (lf 68725987057693))) (node (node (node (lf 1138699) (lf 16242262243) (lf 1138699) (lf 1138699)) (node (lf 123705863938201) (lf 68727329415253) (lf 123705863938201) (lf 123705863938201)) (node (lf 3825623063) (lf 3309863) (lf 3825623063) (lf 3825623063)) (node (lf 15906480269) (lf 3473791) (lf 15906480269) (lf 15906480269))) (node (node (lf 113809185431687) (lf 136904835915945) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653513) (lf 16712106216) (lf 11879653513) (lf 11879653513)) (node (lf 172627352502314) (lf 3375425) (lf 172627352502314) (lf 172627352502314)) (lf 132506252353743)) (node (node (lf 10201784454) (lf 129207784521898) (lf 10201784454) (lf 10201784454)) (node (lf 11879669927) (lf 8658067577) (lf 11879669927) (lf 11879669927)) (node (lf 1441222253529727008) (lf 3539297) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16443416787)) (node (node (lf 2214813719) (lf 132506990739664) (lf 2214813719) (lf 2214813719)) (node (lf 1466419) (lf 3514795) (lf 1466419) (lf 1466419)) (node (lf 15638012103) (lf 3342709) (lf 15638012103) (lf 15638012103)) (lf 1843297))) (node (node (node (lf 11476885643) (lf 1612345848116297766) (lf 11476885643) (lf 11476885643)) (node (lf 368681) (lf 139104933028083) (lf 368681) (lf 368681)) (node (lf 170428060712982) (lf 3359031) (lf 170428060712982) (lf 170428060712982)) (node (lf 113813011087502) (lf 1245208) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 1187857) (lf 1117020816129196200) (lf 1187857) (lf 1187857)) (node (lf 7181017131) (lf 136905574121656) (lf 7181017131) (lf 7181017131)) (node (lf 1548349) (lf 3522881) (lf 1548349) (lf 1548349)) (lf 132506252353737)) (node (node (lf 1269787) (lf 68727060930605) (lf 1269787) (lf 1269787)) (node (lf 1400975) (lf 1056889) (lf 1400975) (lf 1400975)) (node (lf 1679561) (lf 3457383) (lf 1679561) (lf 1679561)) (lf 12765570287955625000986)) (node (node (lf 1288081172622163990) (lf 1990771) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 12081062034) (lf 3490073) (lf 12081062034) (lf 12081062034)) (node (lf 120410416455883) (lf 3424633) (lf 120410416455883) (lf 120410416455883)) (lf 1843408)))))
set_option maxRecDepth 65536 in
private def p493945 : Prog := (q (q (q (q (q (q (q (q (w 0xed60cf81750335 0xc0a1aec39106b9 0xede19b83038722 0x1fa1dcc391066d) (w 0xbe419f43bb80ce 0xdfe1c0837e867f 0x84411143bd8676 0x23c0f881fc877f)) (q (w 0xbec1c782d48783 0xf161c8838e8787 0x7f41e3c2d5069e 0xca61c8832883fb) (w 0x2841a1834d0625 0xbd41af43c982ba 0xf161e2837a86bf 0xc2a1e5c18303c1))) (q (q (w 0xe6416a43cd85f2 0xb5417c839a8733 0x19c040430b8616 0xf46095811a879f) (w 0xb121e9c14702a9 0x52616b829b0292 0xcda085c10b01fd 0xbec1c342d78652)) (q (w 0xd4e1aa835285f7 0xce2179c2f30645 0xcaa191c3890716 0xf56182832b8716) (w 0x7921cac39505a9 0x6b40b243d782fe 0xf660fa83a2835b 0xaca18fc391063d)))) (q (q (q (w 0xc7c19b43bd877a 0xc1a1eec11f07b7 0x4ac1d8430785e6 0xf861c5838887bf) (w 0xc5217bc2f70611 0xaea178c0a105e2 0xa7c1464309853e 0xf8e1088252862b)) (q (w 0xea21a4c38b0691 0xe921f2c3ad0462 0xee41c743e783e6 0xe9a1c7c2d502b2) (w 0xc2c04143b983e2 0xfae17a836a87d3 0x6721b0c39106c1 0xe041b943ed82da))) (q (q (w 0xdba1c0c32d06e7 0xc8c0ab43918722 0xfc61b0838687df 0xdf217dc2fb06dd) (w 0xb5c09c436f87c2 0xe0c17342d782ae 0xdf60508001061a 0xdc21c1c1dd0565)) (q (w 0xb9c00043718716 0x5d40b742e785d2 0xda61f0836885d3 0x67e0cf82e90335) (w 0xcca174c1b302c9 0x4b41c142f985f2 0xcce12c82c4825b 0xb5a17ac2f50679))))) (q (q (q (q (w 0xdaa16bc2d3028a 0x98416542f585ea 0xe0e1ed811c84c3 0xdb41b143f382ae) (w 0xfd617c813686c7 0xb221fbc1b703fd 0x96c13943f984b6 0x7600e819a87f7)) (q (w 0x9dc13d80b9047d 0xaf408982aa847f 0x4340a84113856e 0x89c14982b68557) (w 0xaec05d823c87fb 0x6c40d643ff856e 0x6c60df8164835b 0xaea0dfc1830331))) (q (q (w 0x56a05dc2b70176 0x2021edc11d07b6 0x51c046813907aa 0xb541e282b287ab) (w 0xf161e381f88567 0x100608e83070105 0xef616f83bd02ad 0xb52201c25b0489)) (q (w 0xdb61b68397872e 0x720d8c1bb0361 0x69c137401d8042 0x2140ab40218456) (w 0x1fc183811c834f 0x8ae1c982d48377 0xc1e1c4838b0725 0xb0e161838985aa)))) (q (q (q (w 0x1fa1a2c34502b9 0xc8c164430b8616 0x9d613a82b68647 0x81a1b5c36d06d5) (w 0xbe41cd436d8136 0xe4e16a813d0717 0xe6c193c341064d 0x6621a0c2d5023a)) (q (w 0xb12007c19b001e 0x3a183c2d5060e 0x3c0b74405836e 0x8a410e416f8332) (w 0x89405982bc8333 0x8c415b40b3846e 0x101e14f82ca846f 0x5ba204c1ad03fd))) (q (q (w 0x6060b281ad0302 0xd2a0aec34302b9 0xe2c16a434386aa 0x8c413b434b8272) (w 0xbe01780808717 0x4b21e0c2e50781 0x7cc1dd412d85ba 0xbb6176800085bb)) (q (w 0x2177c2ef0001 0xc34050400185d6 0xc3618780a085d7 0x282187c3110141) (w 0xe6c16a40a18626 0xbfe1aa82fe85ab 0x2180c3550601 0xde41864001870a)))))) (q (q (q (q (q (w 0xc3e1b2830e861b 0x572176c34d05d9 0xcd4177415d869a 0xc4616d83d285df) (w 0xcda189c32b0271 0xdac13943358786 0xd36030813884e7 0xc121aac17f02dd)) (q (w 0x75c14843058626 0x3441344313851a 0x8da1b2c27704fa 0x8b41e4436b8542) (w 0xcd40ad422d845e 0xde61918158845f 0xb121c2c20b0521 0x714147436986d2))) (q (q (w 0x96407183788737 0xde6118827704fa 0x9ea1ddc33502ad 0x3f40dd43d384b2) (w 0x95c066826a8377 0x96c183425184a2 0x97c12e83c8860f 0xf2612d826e84bb)) (q (w 0x782205c05f03c5 0x942206c1c502fa 0x24c0ab42518306 0x5dc0ba82768127) (w 0x63c0c48244881f 0x79402581d08313 0x7460d881fe831f 0x51c1c7441182c2)))) (q (q (q (w 0x4bc07581548827 0xb1c14d829904ba 0x8cc1b2412f8592 0x714141415582be) (w 0xae220bc1e3082b 0x55c16381230526 0xd5c1a8833f07c2 0x8c41bc81a103f6)) (q (w 0xd5e1e381fa86a3 0x782111c2350445 0x1a40f1418f831e 0xde60a38158846b) (w 0x44e0b081790225 0xb1a1e3c26d0591 0x13c03f43ef87de 0x68e0d183c88833))) (q (q (w 0x58e1288163031d 0x58a0c7c1d70795 0x3ac17841638306 0xdd414e41d781ce) (w 0x6bc174425182ba 0x6cc11c8364835f 0xa4c14741b382ca 0x8d60e6823485d3)) (q (w 0x6720b4c1690445 0xa9c166416b82d6 0xa6c14c825c8447 0xa9e19a831084bb) (w 0xbba17ac2f507f5 0x9ea177c06300ca 0x12c0f0437581ba 0x6e4102404b83ca))))) (q (q (q (q (w 0xf261728398840b 0x33e06780d1059d 0xf2e169812907e5 0x4a41ed43f3828a) (w 0xfee1ee815a87b7 0xa44145810f01fd 0x4a41ee815681ff 0xf6a1eec2d3028a)) (q (w 0xbd41bc43db85a6 0x2441ee42f581da 0xa4c1b4827086f3 0xda615e82bb044e) (w 0xf2a1eec0fd0235 0xdbc162441b828e 0x107610183b886df 0xa2c026810b0575))) (q (q (w 0x64c12b410b851a 0xfd416a428b84a6 0xdbc15843f5828e 0x9f40ca826886df) (w 0xa4c1cd419584f2 0x6f40e0816484d3 0x5840d88154837b 0x586118827882ab)) (q (w 0x706131823302c9 0x66a119c1830335 0xe7a01cc1b90072 0x40a0eec3a703ba) (w 0x1360878289009a 0xb12081c1dd0761 0x65c01341dd85f6 0xb8c0768272804f)))) (q (q (q (w 0x21e0438418832f 0xba139c2d907f1 0x7cc1e7402f83ea 0xa260f883c883e7) (w 0x68a049c2e50125 0xb8c17a41a385c2 0x24604883f285eb 0xfba0afc15f06a9)) (q (w 0xb641b442fb85b6 0x154001805686ab 0x86170802080ab 0xfd202bc2db0825) (w 0xb941a842e185b6 0xc4c156828c86a3 0x8060de8200855b 0x9ae129828b04d5))) (q (q (w 0xa561d782950765 0xe1c0ef8269058d 0x9a61cc83c30686 0x4721a1c3d30589) (w 0x774140436981fa 0x77616d814701fa 0xae2169c2d307f5 0x13c1cf439b853e)) (q (w 0x760d6801c809f 0x21a16cc2d9072d 0x22c0ab43c980c2 0x6c061408b8252) (w 0xeca061c1370272 0x1841a543cf859a 0xb6c19143d387b2 0xb6c15343238622))))))) (q (q (q (q (q (q (w 0x8be095822e854f 0xf620ddc04f0375 0xd5a0b1c3e702c6 0xf1e1e18387078e) (w 0x7b40f5810704a1 0x96c13982c502ae 0x7b40f58344820f 0x6940e9825083db)) (q (w 0x7b41ab82c3078a 0x84083814b03ae 0xf0c19b8367070e 0xf7c0ab402184b6) (w 0x30c04f80aa820f 0xda407e83dd001a 0x8b204fc329063e 0x52413880bf0532))) (q (q (w 0xfac1238189058a 0xce419e836107c2 0x51c1888323066e 0xdc1f640ab84b6) (w 0xd140c5826e806f 0x5c40eb825d025e 0xac415a829b0532 0xcfc1f0837f0332)) (q (w 0x8ac1ca83eb06be 0x51c07582d905aa 0x8d41d0412f8452 0x5260f481ef074a) (w 0x1a0a5c363048d 0x2941564189801e 0xf401d80068317 0xbac03282e68077)))) (q (q (q (w 0x39c07580fb0276 0xb5402b82e105f2 0x23c0f8814705b6 0x39e11882b8807b) (w 0xf9c1da81cb0301 0xaec1ef40eb87b2 0x51c16d83ba834b 0x6920e9c08f03e2)) (q (w 0x8b60e981a58246 0x14c08f800b0105 0xc7c194813b05de 0x76c19b81ed0606) (w 0xf7c1de815705f6 0x7c40a382db0762 0x844059411f811e 0x7a403382688167))) (q (q (w 0x9760f8814705b6 0x32c032803306f9 0x45c162813b0106 0xbdc1c382f901f6) (w 0xf0c16a82e100ae 0x51c16d83a30512 0xce092808f03e2 0x6bc004803d0759)) (q (w 0x60c06f8233033e 0x49412e83a50066 0x2cc1d580bd03a6 0xa8c15080a7015e) (w 0x2f41168293023e 0xb82004c3ab018a 0x7c400483af01fa 0xcd40454009817a))))) (q (q (q (q (w 0x19c0f283a4807b 0xbe409d80b380be 0x84406f80eb05aa 0xb6c146828f049e) (w 0x32e1d580bd028e 0x45e0d680df0465 0x80c03080970741 0xbe4045813b073e)) (q (w 0xb6c1e182d5066e 0x45a0e9c0bd028e 0x45e1ec83e7031e 0x241d380cb03a6) (w 0x69c10140cb8756 0x69e16d83df031f 0x74e0d381310575 0xca419b80bb034d))) (q (q (w 0x51c1d780fd026e 0x69c0e980a6834f 0xca419b808b073e 0xb6c1d780fd026e) (w 0x45c17041a7828e 0x32c1d780fd034e 0x31405e8009074e 0xf7c1dd40098756)) (q (w 0x23c0f8814705b6 0x5840668194818b 0x32e10c83ad07ca 0x33612d814b05b1) (w 0x31406682370759 0x672062c0bd03e2 0x6dc13e81178442 0xe740e1827a8297)))) (q (q (q (w 0x55c123808d04b2 0xf0c1cb833706c6 0xeb410580bd01b2 0x2f40a382db019a) (w 0x8c00341958416 0x37c0d6819b07da 0xf641f381cd0396 0x48c07383de8337)) (q (w 0x66c0668195075a 0x82c05e80c5074e 0x32a062c2410426 0x31414740cd81b2) (w 0x9ea062c009051a 0x49c0198259035e 0x840ab82c5075a 0x15c19b838701c6))) (q (q (w 0x51c16d83a90786 0x29a019c08f03e2 0x69e07a80e781e2 0xcc18383ad0196) (w 0x47c15782a30542 0x51c16d82c103e2 0xa4c13f8241017a 0x7c0f281ce823f)) (q (w 0x29406380050046 0xb041898291055a 0x91c1f882c48047 0x37c0a583ad04b6) (w 0x84c0ca83d901b2 0xb6c1ef80230416 0xa4c12080bd028e 0x24062811f074e)))))) (q (q (q (q (q (w 0xe1c06c83428047 0x31e0a382db0786 0xf641f3815f0365 0x31e16081b1018e) (w 0x6b400780df033d 0xf0c12483d902fa 0x96c162838706c2 0x51c16d80c7075a)) (q (w 0xe12063c241017a 0xd841e182470336 0x33412d82c5070e 0xe9c01182a1018e) (w 0x51c16d82c1023e 0xa4c0048241017a 0x23c1dd4023818a 0x1e416a40c583e2))) (q (q (w 0xb6c1ef836902ae 0xf9a03cc3af028e 0xb841258285081a 0xdcc1978363041a) (w 0x2f40a38137065a 0x32c06b8224818f 0x1b2065c3a907ca 0x7940258097003e)) (q (w 0xee41f3817d083a 0xd8c12d82e10492 0x2f40a38137065e 0xb0406380ca803f) (w 0xe7c03c801f0482 0xbe417983370116 0x3f409b832d0652 0x90401183af042e)))) (q (q (q (w 0x51c16d80bd0012 0x79403581888013 0x7e0f483a50292 0xdd411f840f0339) (w 0x6dc208816e8047 0x9f407183108097 0xefc1c68175067e 0xa4c0b281c1058a)) (q (w 0x964131828d0626 0x51c16d83e30422 0x8c126804a80f3 0xcdc0c7404b836e) (w 0x32e1ec80c78786 0x51c06283a70096 0x33603c828d05b6 0x60c16283e70711))) (q (q (w 0x12c011825704b2 0x32c0a382db036e 0xb6c0a380c5074e 0x8e03c80cd0526) (w 0xa9a025c18b04d5 0x3aa03cc2db025e 0xf9c0c181cd0076 0xdbc174803b87b2)) (q (w 0xf9c0c1825504b2 0x3141d3807907b2 0x82c10883a90452 0xf7c01183ad0096) (w 0x51c16d82c10762 0x9ec13280a68047 0xaec05d81c30262 0x55c1cf808d073a))))) (q (q (q (q (w 0xa9c19b80e30116 0xe9c147803b0786 0x12e16d8147018a 0xe9c02582a103a1) (w 0x12e0a382db018a 0x3c412a819104f5 0x8e4053816504ca 0xaf415182a10476)) (q (w 0x12e02581230576 0x4c40218025014d 0xadc05d81790026 0x2241d083ff0576) (w 0x55c1ce839f010a 0xcdc07180ed0116 0xa3c01d83c3054e 0x51c06283a7075a))) (q (q (w 0x214100401385b6 0xcdc0768157073a 0x10241ec83c3054e 0x3141d380130542) (w 0x4e1d6814705b6 0x83c012c1710439 0x9b41ad81ed0782 0x15c16282c703ae)) (q (w 0x23c1a7838706be 0xee41d383c3072e 0x30a01dc14705b6 0x82c18c821f022a) (w 0x96412f8253061a 0xe1c17c835f058a 0xb6c1e182d5072e 0x10e0928127028e)))) (q (q (q (w 0x6040d68177037d 0xec02183d907ce 0xaf414982a1044e 0x4c09181250576) (w 0xeac1d4804b075a 0xf641e1401384fe 0x5941628169070e 0x42c14583130526)) (q (w 0x4c1f1821104b2 0xeac0a382db0046 0x8e19383dc8027 0xbb418b831b013d) (w 0x4e400680510036 0xca408d8369026e 0xe32006c0fd063e 0xb140ee821b0046))) (q (q (w 0xec41ef829506de 0xebc0a382db0582 0xda403d81388037 0xb6c18f83290786) (w 0x8e1d780fd028e 0x2ec08982750479 0x2141498209056e 0xcdc1c38157058a)) (q (w 0xb0406283a70046 0xee12c814705b6 0xf0c1ec818307cd 0xaec14982c5070e) (w 0x96400d803b0246 0xea410a825304ae 0xd0200dc14705b6 0x8141ec834b00ee)))))))) (q (q (q (q (q (q (q (w 0x55c042808d073a 0x31400683a7066e 0xebc07e814705b6 0xc3418c80c2801b) (w 0x23c17c80570192 0xee41d382d505c2 0x58a01dc14705b6 0xe441e182810416)) (q (w 0xa041c080c28087 0x94c186820b0632 0xe1c162825904be 0x8c41f282930086) (w 0x49c09282bd0576 0x864006812307be 0x51c16d82c10036 0x4c1d780fd0756))) (q (q (w 0x9dc1ba8116801b 0x8141ce4013836e 0x23c04683a70037 0x3b41ce4043810a) (w 0xf6418984088097 0xe9c06382410426 0x1e60a382db018a 0x6a4113802503f9)) (q (w 0xc740f6827901de 0xbc412c8243075a 0xb1c0718021061a 0xd7c02b80bf058a) (w 0xe5c0478033070e 0xb6c1dc83a70786 0xf62012c3a9028e 0x39c13d40338812)))) (q (q (q (w 0x96c1d681b10476 0xf0c1c382c504b2 0xa8c01282bd0066 0x49414683130526) (w 0x48c1ef812b024e 0x51c16d821300f2 0xd92012c27f0482 0xb0400f838b0326)) (q (w 0x7e0f783a10462 0xd4400f836b035d 0x69c0b0401f811e 0xa4c15182c504b2) (w 0xb1203cc2db046e 0xeb412d81a307fa 0xe9a03cc2db00f2 0x31a03dc2db018a))) (q (q (w 0x1a044c14705b6 0x10140f2809f803a 0x72c0e6816502fe 0xa4c19980128187) (w 0xf84061828f0522 0x55402181570672 0x1a009c2db0582 0xe7401c8037030a)) (q (w 0x73405581ad01da 0xa34147820b0396 0x23400d403785b6 0xe3419f8157010a) (w 0xb6c01b8293058a 0x90400983ad04b6 0x3c04f401b828e 0xd84201817d03ca))))) (q (q (q (q (w 0x81a007c1ad066e 0x3c01bc157010a 0x82c0e581cd035a 0x3e16d828d051e) (w 0x6b41c6833f006d 0x3c14982a1058a 0xeb412d801b0762 0x2241ec83e70026)) (q (w 0x3e120814705b6 0x6e41ce808d05e9 0x3c03d40138342 0xddc14e400f828e) (w 0xf1c0eb82c503d6 0xe8c00f83ad04b6 0x15c1b3838700f2 0x9040a382db0786))) (q (q (w 0xe9c04783b904fe 0x7e092812b0037 0x3b41ce81bd06d9 0xa841f2825b06aa) (w 0xe7c00f82bb057a 0x3c09183df0252 0x340a380250432 0xcdc0c783a6801f)) (q (w 0x51c16d8023018a 0xa5c1a381c6803f 0x19c1408285061e 0xd2c1b880bf00c6) (w 0x51c16d822b05c2 0xeb400981fe8047 0x8c1dc83d907ee 0x83400f8127024a)))) (q (q (q (w 0x4e1d780fd0752 0xd0419b807702ad 0xfa2011c3c30696 0xdf402981210016) (w 0xc9c06080bf00c6 0xb54170834b011e 0x51c16d83b9074e 0x8141ec402581fa)) (q (w 0xe741c3809b0786 0x96c1aa80ed058a 0xaf415d83e50526 0x494094839f004a) (w 0x7c09183df024e 0x3c1d780130432 0x51c16d8009001a 0x3610183a68013))) (q (q (w 0xd2a007c085011e 0x4e1d283e700ce 0x6340b981d504a1 0xb240fd806f058e) (w 0x22a01bc1ef03f2 0xe7c02781290706 0x494072837c8073 0x55c0ac8051024e)) (q (w 0xac17b833700fe 0xf541988329005a 0x10e0a382db0272 0x56419f83b905a9) (w 0x1be04282db01c6 0xe8403780970071 0xcdc194813900c2 0x2407b80e302b2)))))) (q (q (q (q (q (w 0x1be042814705b6 0xb9c029802d07d1 0x3a4072812505d6 0x51c16d8057018a) (w 0x10c031806500ef 0x2541dc83a7073a 0x21400480f7012e 0x2a405e80e08087)) (q (w 0x4dc03dc02900f3 0xc7c19480830232 0x106c041c3370606 0xe7c02781290116) (w 0xda044c14705b6 0x7441d6403783e2 0xe7415d80ed0542 0x49401b83a70136))) (q (q (w 0x56409183df0256 0xd4c19b838702ae 0x4e419883290602 0x22402183a100c2) (w 0x2407b808500de 0xde13f814705b6 0xc741d4802101dd 0xec18680770036)) (q (w 0x49c092806300ca 0xd2c06483df0256 0xb6c02b82e1018a 0x7c40fb827f028e) (w 0xdc006800901ee 0x9401d400d801e 0x5ec04d80148037 0x6c02e805b057e)))) (q (q (q (w 0x11c02280a3021e 0xf7c09381250006 0x41408080390246 0x3dc00683af003e) (w 0xe0a382db0012 0x260a6814f014d 0x2d41cd822f0761 0xb941d980090172)) (q (w 0xc241ef400d81c6 0xbc1d140158246 0x7e11180a68037 0xb3419f829f020d) (w 0xe9c17283b905aa 0xe9c1dc800c8043 0xa7c09683b0801b 0x3416680258526))) (q (q (w 0xb940ad833b06fe 0x38c09483b3074e 0xec408182b2801b 0xde1dc8293053e) (w 0xe618581330681 0xe9c1e483b70125 0xee0a281290772 0xeaa021c0970405)) (q (w 0x82c0be824d048a 0xb941dd404784b2 0x10c09f83b9074e 0x10c0104057802a) (w 0xdec05882b08043 0xb9c11783c305d6 0x1440a0814300ca 0x16e16f803900a6))))) (q (q (q (q (w 0x5740e481e703bd 0x2c418780a1068e 0xd240ed81d90562 0xf0c11582b306f6) (w 0x5aa02ec2df045e 0xe741d18165036a 0xac0188187000e 0x284173815d002e)) (q (w 0x204058802905d6 0xf340ed81d90562 0xf0c16a82b306f6 0xe9411a82df045e) (w 0x144029805b00ba 0x9fc1dc83a70072 0x10c0a0814305be 0xa941d883df0042))) (q (q (w 0x15c1668293053e 0x7a00bc0030766 0x6b40b5401f8012 0x6140e58165000e) (w 0x860f281e307ae 0x4ec1388243041d 0xea40a182290332 0x59c0b682eb06b2)) (q (w 0xb400882e705da 0x1ac03e80070056 0x8d41ec802100be 0xe9407c80fb0786) (w 0xd741f582dd023a 0xcf4181831f0652 0xb8c1d8815b066e 0x2dc1d6839b073a)))) (q (q (q (w 0x3d405c80b501e6 0x34067801f015e 0xecc07180db01ba 0xb2a006c12904fe) (w 0x94008c28d008e 0xd841bf807f0166 0xee419b833b0606 0xdc1664021874e)) (q (w 0xb94010808b027e 0xe7c094804f074e 0x79403882028043 0xf0a012c2dd074a) (w 0x9400882a50066 0x22c19b830306c2 0x4fc010839f009e 0xec414f80ba804b))) (q (q (w 0x96004802505be 0x4a402780390079 0xec416f8033073e 0x94166829f054a) (w 0x5c00183b30042 0xee400a83ba802f 0xe840a283a705ca 0x1b200ac0030766)) (q (w 0x7340e581e5003a 0x441e183d907ce 0xf7c0ab833706c2 0x5c14783a1028a) (w 0xec416f80030766 0x34c0a881110576 0xc1d982cd0596 0xe72008c017002a))))))) (q (q (q (q (q (q (w 0xc0c04d81ad0036 0x55c19b820303fe 0xa941d883df05be 0xecc00a8011053e) (w 0xe8403081450006 0x2741014011802e 0x417e8035007e 0x2c09d80fb0032)) (q (w 0x1f40fa809105a6 0xcdc1818329010e 0x4a4030814502a6 0x61d0839f0076) (w 0xde401480790275 0xc0c194808700fa 0x84a005c061028a 0xa7c18a8261046e))) (q (q (w 0xb7c17183b1075a 0x38c00583370116 0xe841cf81450002 0xecc00b8011009e) (w 0x6417340018006 0x7cc1c9805100a6 0x65a005c06705ba 0x3cc1d6839d0356)) (q (w 0x96406880a701ea 0xec41e782a9059e 0xee41d382e5045e 0x10c09f80e30766) (w 0x5602183b88023 0x6e1728043074d 0x540718011071e 0x3f40d280228023)))) (q (q (q (w 0x2ec1d8401d875e 0xb34004801d05be 0xdc402f8416803b 0x6c009822b0696) (w 0xebc07e801d0526 0x4e00183b3002a 0x49c07080a90235 0xe4c1758029017a)) (q (w 0xbdc033800b03e6 0x2e16a83270732 0xdf4054812707b9 0x2f4014801901c2) (w 0xe4c040805100a6 0xe940f1805f0616 0xc9c14181c50016 0xe6416a837105ee))) (q (q (w 0x6c1d780fd0456 0x50c0a082cd0526 0x540088013027e 0x2e00080030766) (w 0xfdc04d804b0759 0xf4c0ac83b90406 0xca419b832b0456 0xebc07e80610272)) (q (w 0x70c1044011828a 0x66017839d0136 0xe9c1d683f70746 0xbdc00882e505c6) (w 0x51403081390662 0xebc07e800b0742 0x5416a400b8002 0x6e0718159067e))))) (q (q (q (q (w 0xca400d834d0741 0x6e0718159066e 0x29c086810f0599 0xb8c1d680f101ea) (w 0x6e07b83b30036 0x7607b83df0045 0xa7c16680bb0011 0xecc00a8013003a)) (q (w 0x4d2004c0030016 0xca404083d100f6 0xb5c19b8303063e 0x1841d883df02ae) (w 0xb3406982aa802b 0x4400a829f080e 0x3dc1d980090742 0x26001800b0036))) (q (q (w 0xa7c20382750411 0xc1d98013012e 0xb941d382e3075a 0x4600482df0762) (w 0x4e419882f70031 0xe8c00883a100c2 0xb8c1d383ad07ee 0x2c07b800905ca)) (q (w 0xb4404a80268013 0x294087807300ea 0x4040028049008a 0x3540134011820a) (w 0x1cc03a80950027 0x3fc0028049008a 0xb341678287009a 0x4fc0a283a10022)))) (q (q (q (w 0xc1d9800b0012 0x3f400083ae8013 0xe0c0a9400181ee 0xe7c094804f01c6) (w 0x4a4041808a8017 0x461cf804f0796 0x101c13380bb003d 0x16200ac3b1053e)) (q (w 0x104016837d0212 0x264141839d01d2 0x78c1d78203038a 0x18c03283a50192) (w 0x4dc0a9801500be 0xdc419b807f05ba 0xc7c17f82f70656 0xe9c1d683250642))) (q (q (w 0xb7c171811d0802 0xecc005801105ca 0xe7c02783cb0252 0x18418283c88017) (w 0x13c1e5800b0742 0xa4c20a400b873e 0xdc41d282cd03c6 0x6ec190805f00ce)) (q (w 0x341ed83af06d2 0x13c02a83b301c6 0xe8409f839f0252 0x4a006c00b028a) (w 0x1cc03a80370132 0x14024804505be 0xa7c02680ff0762 0x5c16682cf050e)))))) (q (q (w 0x4fc1cf81290766 0x2400581450742 0x6ea002c0030002 0x2b407040118816) (w 0x83401480bd0752 0xeac03e813d000e 0x6140c1805f00d2 0xe941ec81e303c2)) (q (w 0xa0c0e2801105ba 0xe9416682930502 0xbdc195837105ba 0xebc1b483250642) (w 0x5141d0800d000a 0x13c094800b027e 0xc1d98009073e 0xf0002))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok493945 : (runProg 5 (evenMask 217) (s493945,get4 s493945 0) p493945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  intro h23 h43 h55 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u29 := (R (R (R Z4054 u43 43) u93 93) u107 107)
  have u32 := (R (R (R Z4068 u43 43) u96 96) u107 107)
  have good : Claims4 f s493945 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z2483 u108 108) u110 110) u111 111),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u15 Z748 15) u31 31),(R (R Z2934 u59 59) u61 61),(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z3456,(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩,⟨Z1881,Z3861,Z1881,Z1881⟩⟩,⟨⟨(R u65 Z238 65),Z2623,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2994,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3574,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z2011,(R (R Z3950 u43 43) u107 107),Z2011,Z2011⟩⟩,⟨⟨Z359,Z2700,Z359,Z359⟩,⟨(R u29 Z1043 29),Z3177,(R u29 Z1043 29),(R u29 Z1043 29)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z3620,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,Z2055⟩,⟨⟨(R u29 (R u15 Z621 15) 29),Z2781,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨(R (R u87 Z1178 87) u119 119),(R u63 Z3272 63),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R u98 Z1736 98),Z3801,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R (R Z2323 u110 110) u111 111) u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R Z2487 u108 108) u110 110) u128 128),Z88,Z88⟩,⟨(R u32 (R u15 Z780 15) 32),Z2948,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u18 Z1308 18),Z3465,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u34 Z1910 34),Z3874,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z300,Z2652,Z300,Z300⟩,⟨Z917,Z3004,Z917,Z917⟩,⟨(R u32 (R u27 Z1400 27) 32),Z3589,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨Z2029,(R (R Z4118 u43 43) u107 107),Z2029,Z2029⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2724 u55 55) u61 61),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u18 Z1077 18),(R Z3201 u61 61),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u29 Z1507 29),Z3735,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2088 u33 33) u43 43)⟩,⟨⟨Z651,(R Z2804 u114 114),Z651,Z651⟩,⟨(R u32 Z1199 32),Z3318,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1778,Z3827,Z1778,Z1778⟩,Z2332⟩⟩,⟨⟨⟨Z139,Z2525,Z139,Z139⟩,⟨(R u32 Z789 32),(R (R Z2964 u123 123) u125 125),(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u82 Z1325 82),Z3493,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1932 98),Z3881,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u15 Z315 15),Z2678,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z983 18),(R Z3093 u59 59),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1436,Z3595,Z1436,Z1436⟩,⟨Z2042,(R (R Z4122 u43 43) u107 107),Z2042,Z2042⟩⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R (R Z2747 u119 119) u125 125),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z1115 82),(R (R Z3229 u110 110) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R Z1547 u93 93) u96 96),Z3759,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,(R (R Z2114 u97 97) u107 107)⟩,⟨⟨Z700,(R Z2881 u55 55),Z700,Z700⟩,⟨(R u87 Z1212 87),Z3328,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u34 Z1801 34),Z3835,(R u34 Z1801 34),(R u34 Z1801 34)⟩,(R u63 (R u15 Z2392 15) 63)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z2594,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z818,Z2977,Z818,Z818⟩,⟨(R (R u27 Z1362 27) u31 31),Z3521,(R (R u27 Z1362 27) u31 31),(R (R u27 Z1362 27) u31 31)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3885,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩,⟨⟨(R u87 Z336 87),Z2690,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u82 Z1009 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z3615,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,Z2046⟩,⟨⟨Z586,Z2753,Z586,Z586⟩,⟨(R u95 (R u87 Z1157 87) 95),(R u63 Z3266 63),(R u95 (R u87 Z1157 87) 95),(R u95 (R u87 Z1157 87) 95)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z3773,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,Z2235⟩,⟨⟨(R u15 Z731 15),(R (R Z2907 u119 119) u128 128),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z3339,(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨(R u98 Z1837 98),Z3854,(R u98 Z1837 98),(R u98 Z1837 98)⟩,Z2458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z2935 u59 59) u61 61),(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,⟨(R (R Z1286 u81 81) u93 93),Z3460,(R (R Z1286 u81 81) u93 93),(R (R Z1286 u81 81) u93 93)⟩,⟨Z1892,Z3866,Z1892,Z1892⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2641 u119 119) u123 123),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z907 82),Z2995,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1394,Z3575,Z1394,Z1394⟩,⟨Z2019,(R (R Z4103 u43 43) u107 107),Z2019,Z2019⟩⟩,⟨⟨Z405,Z2707,Z405,Z405⟩,⟨(R (R Z1046 u17 17) u23 23),(R Z3198 u61 61),(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z3639,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,Z2057⟩,⟨⟨(R u29 (R u15 Z630 15) 29),Z2782,(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,⟨Z1182,(R u63 (R u32 Z3273 32) 63),Z1182,Z1182⟩,⟨(R u98 Z1739 98),Z3806,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R (R (R Z2325 u110 110) u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2488,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2959 u123 123) u125 125),(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1316 82),Z3467,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 Z1916 34),Z3875,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨(R u15 Z302 15),Z2653,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z940 u17 17) u23 23),(R Z3016 u114 114),(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z3591,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2031,(R (R Z4119 u43 43) u107 107),Z2031,Z2031⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2726 u55 55) u61 61),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u18 Z1089 18),(R (R (R Z3224 u110 110) u125 125) u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u32 Z1513 32),Z3739,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2096⟩,⟨⟨Z653,(R Z2805 u114 114),Z653,Z653⟩,⟨(R u32 Z1200 32),Z3319,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1779,Z3829,Z1779,Z1779⟩,Z2341⟩⟩,⟨⟨⟨Z185,(R (R (R Z2537 u81 81) u97 97) u114 114),Z185,Z185⟩,⟨(R u32 Z796 32),Z2965,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u82 Z1329 82),Z3495,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1937 98),Z3882,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨(R u15 Z318 15),Z2679,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u82 Z998 82),(R Z3094 u59 59),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u29 Z1453 29),Z3596,(R u29 Z1453 29),(R u29 Z1453 29)⟩,⟨Z2043,(R (R Z4123 u43 43) u107 107),Z2043,Z2043⟩⟩,⟨⟨(R u27 (R u15 Z529 15) 27),(R (R Z2748 u119 119) u125 125),(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u82 Z1120 82),(R u63 Z3235 63),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z3762,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u34 Z2131 34)⟩,⟨⟨(R Z720 u110 110),(R Z2883 u55 55),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u87 Z1214 87),Z3333,(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨(R u34 Z1810 34),Z3837,(R u34 Z1810 34),(R u34 Z1810 34)⟩,(R u63 (R u15 Z2398 15) 63)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2598,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z821,Z2978,Z821,Z821⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3524,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R (R Z2008 u111 111) u119 119),Z3886,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩⟩,⟨⟨(R u87 Z342 87),Z2691,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u82 Z1011 82),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),Z3616,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,Z2051⟩,⟨⟨(R Z614 u108 108),Z2755,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u95 (R u87 Z1160 87) 95),(R u63 (R u32 Z3268 32) 63),(R u95 (R u87 Z1160 87) 95),(R u95 (R u87 Z1160 87) 95)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z3774,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,Z2240⟩,⟨⟨(R u15 Z737 15),(R (R Z2909 u119 119) u128 128),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u29 (R u27 Z1247 27) 29),Z3341,(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨(R u98 Z1841 98),Z3858,(R u98 Z1841 98),(R u98 Z1841 98)⟩,Z2459⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z2485 u110 110) u111 111) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z777,(R (R Z2938 u59 59) u61 61),Z777,Z777⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z3462,(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩,⟨Z1893,Z3868,Z1893,Z1893⟩⟩,⟨⟨Z287,(R (R Z2642 u119 119) u123 123),Z287,Z287⟩,⟨(R u82 Z910 82),Z2997,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z3578,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨Z2025,(R (R Z4114 u43 43) u107 107),Z2025,Z2025⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2721 u55 55) u61 61),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1053 87),(R Z3199 u61 61),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z3641,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,Z2064⟩,⟨⟨(R u29 (R u15 Z632 15) 29),Z2783,(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u32 Z1196 32),(R u63 (R u32 Z3274 32) 63),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3823,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R (R (R Z2326 u110 110) u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2499,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R Z2960 u123 123) u125 125),(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1319 82),Z3488,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u34 Z1917 34),Z3879,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R u15 Z305 15),Z2664,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u87 Z962 87),(R Z3017 u114 114),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u27 Z1404 27),Z3593,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2039,(R (R Z4120 u43 43) u107 107),Z2039,Z2039⟩⟩,⟨⟨(R u65 Z452 65),Z2732,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u82 Z1109 82),(R (R (R Z3226 u110 110) u125 125) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1545,Z3756,Z1545,Z1545⟩,Z2109⟩,⟨⟨(R (R Z665 u79 79) u93 93),Z2875,(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,⟨(R u32 Z1202 32),Z3325,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1791,Z3830,Z1791,Z1791⟩,Z2343⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z814,Z2966,Z814,Z814⟩,⟨(R u27 Z1343 27),Z3496,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R u98 Z1943 98),Z3883,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R Z323 u23 23),Z2681,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u82 Z1007 82),(R Z3096 u59 59),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R u29 Z1468 29) u31 31),Z3613,(R (R u29 Z1468 29) u31 31),(R (R u29 Z1468 29) u31 31)⟩,Z2044⟩,⟨⟨(R (R (R Z561 u79 79) u91 91) u107 107),(R (R Z2750 u119 119) u125 125),(R (R (R Z561 u79 79) u91 91) u107 107),(R (R (R Z561 u79 79) u91 91) u107 107)⟩,⟨(R u82 Z1121 82),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3763,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u34 Z2137 34)⟩,⟨⟨(R Z722 u110 110),Z2897,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u87 Z1215 87),Z3335,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u98 Z1826 98),Z3848,(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R u63 (R u15 Z2402 15) 63)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2615 u55 55) u59 59),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z824 u79 79) u96 96),(R Z2989 u50 50),(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z3547,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨(R (R Z2009 u111 111) u119 119),(R (R Z3907 u43 43) u107 107),(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩⟩,⟨⟨(R u87 Z345 87),(R Z2696 u114 114),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1023,(R (R (R Z3122 u108 108) u123 123) u128 128),Z1023,Z1023⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z3617,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,Z2052⟩,⟨⟨(R Z615 u108 108),Z2767,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u95 (R u87 Z1163 87) 95),(R u63 Z3270 63),(R u95 (R u87 Z1163 87) 95),(R u95 (R u87 Z1163 87) 95)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3784,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2242⟩,⟨⟨(R (R u15 Z745 15) u31 31),(R (R Z2910 u119 119) u128 128),(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z3384,(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1852,Z3859,Z1852,Z1852⟩,Z2460⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z778 15),Z2947,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u18 Z1303 18),Z3463,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1905,Z3873,Z1905,Z1905⟩⟩,⟨⟨(R Z296 u66 66),Z2647,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2998,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z3579,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨Z2028,(R (R Z4115 u43 43) u107 107),Z2028,Z2028⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2722 u55 55) u61 61),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1074 u81 81) u93 93),(R Z3200 u61 61),(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z3703,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,(R (R Z2086 u33 33) u43 43)⟩,⟨⟨(R u29 (R u15 Z634 15) 29),Z2794,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨(R u32 Z1197 32),Z3317,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1746,Z3826,Z1746,Z1746⟩,Z2331⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 (R u15 Z787 15) 32),(R (R Z2961 u123 123) u125 125),(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u82 Z1323 82),Z3491,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1922 34),Z3880,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R u15 Z309 15),Z2665,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z970,Z3071,Z970,Z970⟩,⟨(R u32 Z1412 32),Z3594,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2040,(R (R Z4121 u43 43) u107 107),Z2040,Z2040⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z2745,(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z1113 82),(R (R (R Z3227 u110 110) u125 125) u128 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1546,Z3758,Z1546,Z1546⟩,(R (R Z2112 u97 97) u107 107)⟩,⟨⟨Z694,(R Z2880 u55 55),Z694,Z694⟩,⟨(R Z1205 u23 23),Z3327,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z1796 u97 97) u107 107),Z3833,(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩,Z2345⟩⟩,⟨⟨⟨Z194,(R (R (R Z2539 u81 81) u97 97) u114 114),Z194,Z194⟩,⟨Z816,Z2971,Z816,Z816⟩,⟨(R u27 Z1344 27),Z3505,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u98 Z1950 98),Z3884,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z333,Z2682,Z333,Z333⟩,⟨(R u82 Z1008 82),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3614,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,Z2045⟩,⟨⟨(R (R (R Z563 u79 79) u91 91) u107 107),(R (R Z2752 u119 119) u125 125),(R (R (R Z563 u79 79) u91 91) u107 107),(R (R (R Z563 u79 79) u91 91) u107 107)⟩,⟨(R u87 Z1156 87),(R u63 Z3265 63),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z3764,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u98 Z2151 98)⟩,⟨⟨(R u15 Z725 15),(R (R Z2906 u119 119) u128 128),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1235,Z3337,Z1235,Z1235⟩,⟨(R u98 Z1828 98),Z3849,(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2435⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z2616 u55 55) u59 59),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z890 18),Z2992,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z3572,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨(R (R Z2010 u111 111) u119 119),(R (R Z3929 u43 43) u107 107),(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩⟩,⟨⟨Z353,(R Z2697 u114 114),Z353,Z353⟩,⟨(R u29 Z1032 29),(R (R Z3123 u108 108) u128 128),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1500,Z3619,Z1500,Z1500⟩,Z2054⟩,⟨⟨Z618,Z2768,Z618,Z618⟩,⟨(R u95 (R u87 Z1169 87) 95),(R u63 (R u32 Z3271 32) 63),(R u95 (R u87 Z1169 87) 95),(R u95 (R u87 Z1169 87) 95)⟩,⟨(R u98 Z1735 98),Z3789,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R Z2299 u61 61)⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z2912,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z3437,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1880,Z3860,Z1880,Z1880⟩,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p493945 ok493945)
