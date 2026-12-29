import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416524425) (lf 1728595) (lf 3383707)) (node (lf 936845490254913676) (lf 63225878470707) (lf 12765570287955625001034) (lf 133053390143546)) (node (lf 101715094462613) (lf 11584834534455804051498) (lf 1925227) (lf 101715094462613)) (node (lf 1302559) (lf 14564335817) (lf 3457327) (lf 1302559))) (node (node (lf 891803995751907463) (lf 129204227498123) (lf 133605361344659) (lf 133050571571216)) (node (lf 14161240211) (lf 1089973376620322962) (lf 121510733455517) (lf 133056342933606)) (node (lf 32437673631771) (lf 12684992669) (lf 7047094321) (lf 32437673631771)) (node (lf 2214830097) (lf 129206375243915) (lf 3342661) (lf 2214830097))) (node (node (lf 13624254603) (lf 15906218155) (lf 16443482325) (lf 102265050841116)) (node (lf 47832447000599) (lf 16443220149) (lf 1585318752055656480) (lf 47832447000599)) (node (lf 102814874558603) (lf 630857) (lf 16443654356) (lf 102814874558603)) (node (lf 12081004712) (lf 13758980237) (lf 3318163) (lf 12081004712))) (node (node (lf 5301854225) (lf 11745444006) (lf 1777753) (lf 1294366)) (node (lf 100615985488019) (lf 100617260679318) (lf 1612345298024710182) (lf 100615985488019)) (node (lf 1286173) (lf 127008023060679) (lf 3514795) (lf 1286173)) (node (lf 127005338427527) (lf 13960339654) (lf 3285391) (lf 127005338427527)))) (node (node (node (lf 9799024774) (lf 1400875) (lf 63227757748243) (lf 3506559)) (node (lf 1812111379) (lf 100617462112403) (lf 120410684874907) (lf 126457662455886)) (node (lf 119309428007063) (lf 103916399583387) (lf 129207851638955) (lf 119309428007063)) (node (lf 86441664369572614550798358) (lf 14564270217) (lf 3424567) (lf 86441664369572614550798358))) (node (node (lf 92919001391241) (lf 129205167022219) (lf 1744981) (lf 95667712540696)) (node (lf 15944596496403) (lf 4094107701) (lf 121510666272924) (lf 15944596496403)) (node (lf 32437673615379) (lf 4228341791) (lf 64329148555347) (lf 32437673615379)) (node (lf 10805829789) (lf 129207314768011) (lf 3342667) (lf 10805829789))) (node (node (lf 909820593553113227) (lf 15906349229) (lf 103366625961301253300994070) (lf 126454307012636)) (node (lf 30238650327047) (lf 11437260579666835947558) (lf 63229100089443) (lf 30238650327047)) (node (lf 120407194820755) (lf 1745101) (lf 206715166064696) (lf 120407194820755)) (node (lf 30239724199943) (lf 15906611405) (lf 3490145) (lf 30239724199943))) (node (node (lf 3154370567) (lf 3288719377) (lf 5973401625) (lf 102266795671606)) (node (lf 118208171532423) (lf 3825639449) (lf 127558852821158) (lf 118208171532423)) (node (lf 103914386186389) (lf 127007486173319) (lf 3277077) (lf 103914386186389)) (node (lf 1035927981128999046) (lf 5436465225) (lf 3482023) (lf 1035927981128999046)))) (node (node (node (lf 581639) (lf 58827831894059) (lf 12470512453668838203410) (lf 86871082516496)) (node (lf 10134659219) (lf 133602810945683) (lf 120960977551514) (lf 126458199326806)) (node (lf 119309428007049) (lf 103366643761306) (lf 129207784521898) (lf 119309428007049)) (node (lf 10738720922) (lf 58829979639883) (lf 3391803) (lf 10738720922))) (node (node (lf 900812294115631238) (lf 1053944578930204810) (lf 7852499029) (lf 117657945423896)) (node (lf 99516339658901) (lf 12416622771) (lf 778319) (lf 99516339658901)) (node (lf 50031738740763) (lf 1548473) (lf 134156727894226) (lf 50031738740763)) (node (lf 88521223381137) (lf 5436448843) (lf 3277139) (lf 88521223381137))) (node (node (lf 112710479093899) (lf 3288719399) (lf 119311441748167) (lf 100066161770526)) (node (lf 100615582834835) (lf 101717107957927) (lf 133606435250403) (lf 100615582834835)) (node (lf 120409073868947) (lf 56630151028807) (lf 3187075) (lf 120409073868947)) (node (lf 100617059377319) (lf 5436465227) (lf 3342691) (lf 100617059377319))) (node (node (lf 3288473613) (lf 97318524493969) (lf 729161) (lf 126456051843126)) (node (lf 7895918115861830975622) (lf 12416639145) (lf 1908841) (lf 7895918115861830975622)) (node (lf 103914386137229) (lf 1035945575462789254) (lf 3359007) (lf 103914386137229)) (node (lf 7046897705) (lf 663629) (lf 3252619) (lf 7046897705)))) (node (node (node (lf 13355786375) (lf 96218878664843) (lf 120410819158163) (lf 117657408552976)) (node (lf 10403111059) (lf 133603213598867) (lf 6241869901) (lf 126458467762266)) (node (lf 7969822186296669536392) (lf 12685107373) (lf 130307900154029) (lf 7969822186296669536392)) (node (lf 2214846493) (lf 129206509478091) (lf 3547567) (lf 2214846493))) (node (node (lf 352267) (lf 7315365933) (lf 14295916693) (lf 133051108442136)) (node (lf 954862087519273109) (lf 12685090997) (lf 6376087583) (lf 954862087519273109)) (node (lf 102815008792731) (lf 1515697) (lf 133605831098546) (lf 102815008792731)) (node (lf 160532187676712) (lf 7315628109) (lf 3490135) (lf 160532187676712))) (node (node (lf 918828892453707914) (lf 96768768688294) (lf 118761685926086) (lf 119857371365406)) (node (lf 118208171548823) (lf 828762948696850582) (lf 1892455) (lf 118208171548823)) (node (lf 8043618172539944263826) (lf 12027664488512367419398) (lf 3293443) (lf 8043618172539944263826)) (node (lf 127005875314855) (lf 114912858300615) (lf 3506535) (lf 127005875314855))) (node (node (lf 114910844690577) (lf 797232803100295312) (lf 119311441666201) (lf 117660227125306)) (node (lf 84628054144109948558278664) (lf 12416524441) (lf 860233) (lf 84628054144109948558278664)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 3309861) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 114912858284177) (lf 3187075) (lf 15637749927))))) (node (node (node (node (lf 1138823) (lf 15637881001) (lf 50033618231379) (lf 3408255)) (node (lf 936845490254913672) (lf 63225610002451) (lf 12765570287955625000986) (lf 1523770)) (node (lf 119307280507029) (lf 11584834534455804051482) (lf 1630362445917470794) (lf 119307280507029)) (node (lf 2214846491) (lf 15638077641) (lf 3522863) (lf 2214846491))) (node (node (lf 1122313) (lf 102816082649227) (lf 981902380739747986) (lf 1179664)) (node (lf 14161436819) (lf 1482805) (lf 121510733389981) (lf 1884262)) (node (lf 50029859676187) (lf 851282596235411612) (lf 202317388120144) (lf 50029859676187)) (node (lf 2214797329) (lf 129207314800843) (lf 3211591) (lf 2214797329))) (node (node (lf 11476885643) (lf 12685025453) (lf 14832803989) (lf 113260167282716)) (node (lf 30238650327059) (lf 9002857885867424759956) (lf 1585318752055590944) (lf 30238650327059)) (node (lf 120407060603019) (lf 178126521466952) (lf 16443408564) (lf 120407060603019)) (node (lf 1368103) (lf 14832771277) (lf 3375457) (lf 1368103))) (node (node (lf 5301985297) (lf 1450033) (lf 5973401685) (lf 100067235512366)) (node (lf 118208171532435) (lf 1515577) (lf 128108608643271) (lf 118208171532435)) (node (lf 85835946946058649289785356) (lf 118210990497927) (lf 3547567) (lf 85835946946058649289785356)) (node (lf 127005875298439) (lf 13893189830) (lf 3375473) (lf 127005875298439)))) (node (node (node (lf 1105927) (lf 32438747504683) (lf 63228026183699) (lf 3539327)) (node (lf 5570224147) (lf 133602945179827) (lf 120960977617098) (lf 133054732320846)) (node (lf 119307817394325) (lf 102816351084699) (lf 129758144512202) (lf 119307817394325)) (node (lf 88521357615255) (lf 15638012041) (lf 3473719) (lf 88521357615255))) (node (node (lf 110511187435657) (lf 837765199746654346) (lf 5973385299) (lf 100065759117336)) (node (lf 10182981059645553156114) (lf 3825639445) (lf 121510263619740) (lf 10182981059645553156114)) (node (lf 50029859659795) (lf 4228309039) (lf 1666395641519816754) (lf 50029859659795)) (node (lf 88521357598865) (lf 981897982156300426) (lf 3359055) (lf 88521357598865))) (node (node (lf 86321394720907) (lf 8707709976289488486540) (lf 12617996333166656897046) (lf 128653330300956)) (node (lf 47830836371463) (lf 11437260579666835947542) (lf 194620672491619) (lf 47830836371463)) (node (lf 102815008776331) (lf 14228750536) (lf 778303) (lf 102815008776331)) (node (lf 56628540203047) (lf 14832738445) (lf 3514795) (lf 56628540203047))) (node (node (lf 5301854215) (lf 11879702701) (lf 5973401625) (lf 113261912113206)) (node (lf 118209782210711) (lf 3825541145) (lf 1044962122311188646) (lf 118209782210711)) (node (lf 121506572230805) (lf 127008023044231) (lf 3522841) (lf 121506572230805)) (node (lf 1035927981531652230) (lf 663631) (lf 3506545) (lf 1035927981531652230)))) (node (node (node (lf 4765048839) (lf 58827831861259) (lf 120410953392339) (lf 100065222246416)) (node (lf 10403094675) (lf 102816619585683) (lf 120410617757850) (lf 128657222615126)) (node (lf 6789122479188201341064) (lf 102816283967642) (lf 1941613) (lf 6789122479188201341064)) (node (lf 10738720918) (lf 58829979607051) (lf 3473723) (lf 10738720918))) (node (node (lf 900812294652502150) (lf 4094009387) (lf 14564368595) (lf 119856968712216)) (node (lf 117108525703317) (lf 12685058227) (lf 778271) (lf 117108525703317)) (node (lf 85232590957988797898440714) (lf 12685025441) (lf 134156727894194) (lf 85232590957988797898440714)) (node (lf 10805813401) (lf 6241755211) (lf 3342675) (lf 10805813401))) (node (node (lf 95118293082253) (lf 3154468903) (lf 119311441748119) (lf 102265185058846)) (node (lf 118207768879251) (lf 101717107957911) (lf 15705358563) (lf 118207768879251)) (node (lf 120409073868939) (lf 56630687948871) (lf 3195139) (lf 120409073868939)) (node (lf 96218610196615) (lf 5436465223) (lf 3359079) (lf 96218610196615))) (node (node (lf 97316510998665) (lf 11879702673) (lf 5973286937) (lf 128655075131446)) (node (lf 7896026202252887867526) (lf 12416639129) (lf 860263) (lf 7896026202252887867526)) (node (lf 121506572181645) (lf 1646665) (lf 3490079) (lf 121506572181645)) (node (lf 11879653543) (lf 663625) (lf 3375481) (lf 11879653543)))) (node (node (node (lf 11208417415) (lf 129204361732267) (lf 133605361377491) (lf 119856431841296)) (node (lf 12013723795) (lf 837769598330101906) (lf 6241869853) (lf 128657491050586)) (node (lf 7969822190145161576584) (lf 12685107357) (lf 15906717900) (lf 7969822190145161576584)) (node (lf 2214846489) (lf 113813212455051) (lf 3178821) (lf 2214846489))) (node (node (lf 614411) (lf 11879686315) (lf 14832836821) (lf 1245208)) (node (lf 1237015) (lf 12416622741) (lf 6376054815) (lf 1237015)) (node (lf 120407194837147) (lf 1515681) (lf 2007157) (lf 120407194837147)) (node (lf 1417385) (lf 14027432139) (lf 3359067) (lf 1417385))) (node (node (lf 5301739531) (lf 96768768688294) (lf 118761685926038) (lf 126454441230366)) (node (lf 100615582834823) (lf 101167352135846) (lf 1612345848116297798) (lf 100615582834823)) (node (lf 8043618172539944263818) (lf 12027736546106405347334) (lf 3326211) (lf 8043618172539944263818)) (node (lf 127004935774343) (lf 114363102478534) (lf 3359083) (lf 127004935774343))) (node (node (lf 792721505079361672) (lf 1466419) (lf 119311374647496) (lf 119859250413626)) (node (lf 84628054252200188107210772) (lf 833265998702641304) (lf 860201) (lf 84628054252200188107210772)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 3211559) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 114912791199888) (lf 3219847) (lf 12416589993))))) (node (node (node (node (lf 1204359) (lf 15637749897) (lf 63228026216531) (lf 3441023)) (node (lf 7674638256168252833928) (lf 11289920815357093109778) (lf 12765570287955624935450) (lf 117661569302606)) (node (lf 101715094462601) (lf 11584834534455803985946) (lf 1630362445917470762) (lf 101715094462601)) (node (lf 2214846487) (lf 14027399305) (lf 3309875) (lf 2214846487))) (node (node (lf 84122371432583) (lf 129205167055019) (lf 1089988771796639890) (lf 85772107743256)) (node (lf 7748434236364146507923) (lf 3825639475) (lf 121510666338508) (lf 1917034)) (node (lf 32437539397651) (lf 4228341815) (lf 202317119488048) (lf 32437539397651)) (node (lf 88521357631641) (lf 120410416439435) (lf 3342663) (lf 88521357631641))) (node (node (lf 13624369291) (lf 15906250925) (lf 1761367) (lf 117658213859356)) (node (lf 47830836371475) (lf 1499191) (lf 1585318751787155488) (lf 47830836371475)) (node (lf 120409073885339) (lf 1679561) (lf 206715971502168) (lf 120409073885339)) (node (lf 30239724216359) (lf 15906513101) (lf 3440993) (lf 30239724216359))) (node (node (lf 3154370571) (lf 3288719405) (lf 5973401673) (lf 119858445107246)) (node (lf 118209782145171) (lf 3825655849) (lf 127008828350631) (lf 118209782145171)) (node (lf 85837127537679366701088780) (lf 127008023109831) (lf 3383707) (lf 85837127537679366701088780)) (node (lf 819750800968704134) (lf 1712209) (lf 3441009) (lf 819750800968704134)))) (node (node (node (lf 188423) (lf 58827831877675) (lf 12470404365078758055954) (lf 83572547584016)) (node (lf 3422773267) (lf 102816485367955) (lf 990912328639266970) (lf 1687630)) (node (lf 101715094446217) (lf 103366643826858) (lf 129758144512170) (lf 101715094446217)) (node (lf 87971601793174) (lf 8560262142083443769480) (lf 3522871) (lf 87971601793174))) (node (node (lf 110512261177481) (lf 1053944579064430763) (lf 6241820755) (lf 102264782405656)) (node (lf 86321931657363) (lf 7852204085) (lf 778331) (lf 86321931657363)) (node (lf 32437673615371) (lf 4228309023) (lf 1666395090623021106) (lf 32437673615371)) (node (lf 10805829785) (lf 1053955576194228362) (lf 3490127) (lf 10805829785))) (node (node (lf 95117487743115) (lf 1433647) (lf 12617996333166656798742) (lf 1277980)) (node (lf 47832447049751) (lf 11437260579666835849238) (lf 194621209362531) (lf 47832447049751)) (node (lf 120407194820747) (lf 1630279) (lf 25636356158) (lf 120407194820747)) (node (lf 56628540137479) (lf 8707854109071898132620) (lf 3539297) (lf 56628540137479))) (node (node (lf 5301985311) (lf 97318524526737) (lf 729173) (lf 117659958689846)) (node (lf 118209782145159) (lf 12416639157) (lf 127558852591782) (lf 118209782145159)) (node (lf 103914386186381) (lf 963883583378350214) (lf 3244315) (lf 103914386186381)) (node (lf 3825541159) (lf 5436465169) (lf 3424627) (lf 3825541159)))) (node (node (node (lf 10134560903) (lf 10994736874783114616842) (lf 133605092925651) (lf 102264245534736)) (node (lf 12013707411) (lf 133603213631667) (lf 1810525) (lf 133055269191766)) (node (lf 7969714099905612644488) (lf 1548349) (lf 7315742797) (lf 7969714099905612644488)) (node (lf 10671571094) (lf 12175256455500821782538) (lf 3522875) (lf 10671571094))) (node (node (lf 1138699) (lf 4094042157) (lf 14832804051) (lf 126454038577176)) (node (lf 954862087250813074) (lf 12148170901) (lf 6376087639) (lf 954862087250813074)) (node (lf 87421711769747) (lf 1548465) (lf 134156727763122) (lf 87421711769747)) (node (lf 10805813393) (lf 7315497035) (lf 3359063) (lf 10805813393))) (node (node (lf 112710479126669) (lf 11142112670088899674150) (lf 119311441649815) (lf 113260301500446)) (node (lf 87421443301511) (lf 101717107859607) (lf 16242229475) (lf 87421443301511)) (node (lf 6862900449933387776138) (lf 47834057990151) (lf 3227907) (lf 6862900449933387776138)) (node (lf 127005338443943) (lf 5302214727) (lf 3424615) (lf 127005338443943))) (node (node (lf 114910844559501) (lf 11879686289) (lf 729113) (lf 1490998)) (node (lf 7896026205551422750854) (lf 101717107875993) (lf 7047274569) (lf 7896026205551422750854)) (node (lf 121508719730837) (lf 5436416071) (lf 3522847) (lf 121508719730837)) (node (lf 12416524455) (lf 663569) (lf 3424633) (lf 12416524455)))) (node (node (node (lf 13355901063) (lf 102815948431499) (lf 120410953375891) (lf 126453501706256)) (node (lf 14161207443) (lf 1089971177462849682) (lf 6241820701) (lf 133055537627226)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 15906717868) (lf 7969822190145161560200)) (node (lf 2214846481) (lf 129207314784459) (lf 3195205) (lf 2214846481))) (node (node (lf 10403029131) (lf 12684992683) (lf 16443449557) (lf 86871887822876)) (node (lf 30238650343447) (lf 16443187381) (lf 6241853473) (lf 30238650343447)) (node (lf 102814874558611) (lf 1450145) (lf 1675403390463148084) (lf 102814874558611)) (node (lf 1482921) (lf 14832738507) (lf 3391835) (lf 1482921))) (node (node (lf 5301739527) (lf 11812593834) (lf 118761685827734) (lf 128653464518686)) (node (lf 118207768879239) (lf 101167352135830) (lf 1612345848116297766) (lf 118207768879239)) (node (lf 8043618171440365453450) (lf 118211393167559) (lf 3449251) (lf 8043618171440365453450)) (node (lf 100617059360903) (lf 114363102478534) (lf 3391851) (lf 100617059360903))) (node (node (lf 936836693155217544) (lf 32439284441139) (lf 119311240331416) (lf 126456320278586)) (node (lf 84628054252200188107210760) (lf 1531963) (lf 15638249672) (lf 84628054252200188107210760)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 3309863) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 114912791167120) (lf 3416479) (lf 11879653513))))) (node (node (node (node (lf 1204363) (lf 8560118009301034123400) (lf 50033618214931) (lf 3473791)) (node (lf 1204243) (lf 102816619602099) (lf 12765570287405265141786) (lf 119860592590926)) (node (lf 119307280507017) (lf 11584834533905444192282) (lf 1630361895557480490) (lf 119307280507017)) (node (lf 2080595991) (lf 15638143177) (lf 3359031) (lf 2080595991))) (node (node (lf 92918464454791) (lf 129204361715851) (lf 1089990970819895442) (lf 86871619387416)) (node (lf 1220629) (lf 4094074931) (lf 121510666338460) (lf 1982578)) (node (lf 50031738724379) (lf 4228341807) (lf 1990771) (lf 50031738724379)) (node (lf 88521357631633) (lf 129206509461643) (lf 3244363) (lf 88521357631633))) (node (node (lf 13624500363) (lf 12684992653) (lf 12617996333166656897094) (lf 119857237147676)) (node (lf 47832446984211) (lf 30239992635415) (lf 1859683) (lf 47832446984211)) (node (lf 102815008776339) (lf 1745097) (lf 206715971371064) (lf 102815008776339)) (node (lf 56628540153895) (lf 14027432077) (lf 3473761) (lf 56628540153895))) (node (node (lf 5301854219) (lf 3288719401) (lf 729175) (lf 1425454)) (node (lf 100615985488007) (lf 3825655833) (lf 127558852821190) (lf 100615985488007)) (node (lf 121506840682651) (lf 118211393151111) (lf 3244303) (lf 121506840682651)) (node (lf 1035923583082487942) (lf 5436465229) (lf 3457393) (lf 1035923583082487942)))) (node (node (node (lf 319495) (lf 32438747488267) (lf 12470512451469814947858) (lf 85771570872336)) (node (lf 5570256915) (lf 133603213615283) (lf 120960977617050) (lf 119861129461846)) (node (lf 119309428007061) (lf 103366643826842) (lf 129758144315562) (lf 119309428007061)) (node (lf 87971601793174) (lf 1663051) (lf 3359035) (lf 87971601793174))) (node (node (lf 900803498022609030) (lf 1053937981860438154) (lf 7852433491) (lf 113259898847256)) (node (lf 117108257235091) (lf 7852236853) (lf 778327) (lf 117108257235091)) (node (lf 50029859659787) (lf 4228243487) (lf 133605898215603) (lf 50029859659787)) (node (lf 10805829777) (lf 1053962173263995018) (lf 3162451) (lf 10805829777))) (node (node (lf 95118293049483) (lf 3288719403) (lf 12617996332616565440534) (lf 95668115193886)) (node (lf 87421443301523) (lf 11437260579116744491030) (lf 194621209395299) (lf 87421443301523)) (node (lf 120409073901723) (lf 47834058006599) (lf 3162371) (lf 120409073901723)) (node (lf 10847144907794660253702) (lf 1695823) (lf 3309923) (lf 10847144907794660253702))) (node (node (lf 9961593105863934033926) (lf 11879702697) (lf 5973385241) (lf 119858981978166)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 127008761233574) (lf 6715326495144419672198)) (node (lf 103914654638229) (lf 1035941177416278150) (lf 3522845) (lf 103914654638229)) (node (lf 3825606697) (lf 5436465169) (lf 3309941) (lf 3825606697)))) (node (node (node (lf 11208302727) (lf 102816082665643) (lf 133605361361107) (lf 113259361976336)) (node (lf 14161191059) (lf 133602945163411) (lf 6241869909) (lf 1753174)) (node (lf 7969822190145161576596) (lf 12685107381) (lf 7315742765) (lf 7969822190145161576596)) (node (lf 1318945) (lf 120410416455883) (lf 3350935) (lf 1318945))) (node (node (lf 221195) (lf 7315267629) (lf 16443416787) (lf 128653061865496)) (node (lf 954862087519248530) (lf 16443154611) (lf 6376087631) (lf 954862087519248530)) (node (lf 87421711769739) (lf 1548449) (lf 1099011914909499570) (lf 87421711769739)) (node (lf 10805780625) (lf 6241787981) (lf 3424599) (lf 10805780625))) (node (node (lf 918828891648401546) (lf 97318524510375) (lf 118211661586583) (lf 117658348077086)) (node (lf 100615985504407) (lf 100617327796375) (lf 16242262243) (lf 100615985504407)) (node (lf 8043492070650799079562) (lf 56630687883271) (lf 3260675) (lf 8043492070650799079562)) (node (lf 100616656707719) (lf 12322848423588720623686) (lf 3457383) (lf 100616656707719))) (node (node (lf 114910844559497) (lf 11879653521) (lf 119311441764505) (lf 113262180548666)) (node (lf 1253401) (lf 12416622745) (lf 7047274537) (lf 1253401)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 3178789) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 114912858316945) (lf 3449251) (lf 11342766217)))) (node (node (node (lf 13356032135) (lf 129205167038635) (lf 133605092909203) (lf 128652524994576)) (node (lf 12013756563) (lf 1089973376486105234) (lf 6241755165) (lf 1785946)) (node (lf 1269787) (lf 12685058205) (lf 15906472108) (lf 1269787)) (node (lf 2214830105) (lf 120410282221707) (lf 3293509) (lf 2214830105))) (node (node (lf 11476770955) (lf 11611234445) (lf 14564368533) (lf 100066027552796)) (node (lf 47830836387863) (lf 12685058197) (lf 1585318752055656528) (lf 47830836387863)) (node (lf 120407060603027) (lf 103366442483872) (lf 134706483601589) (lf 120407060603027)) (node (lf 1482925) (lf 15906480331) (lf 3490139) (lf 1482925))) (node (node (lf 3154370577) (lf 11812593830) (lf 118211594469526) (lf 133051511095326)) (node (lf 118209782161559) (lf 101167352037526) (lf 1612345848116068390) (lf 118209782161559)) (node (lf 8043618172539877081226) (lf 127007486189767) (lf 3482023) (lf 8043618172539877081226)) (node (lf 127005875364007) (lf 13960339658) (lf 3457387) (lf 127005875364007))) (node (node (lf 936845489248239752) (lf 32439284424723) (lf 1794139) (lf 128655343566906)) (node (lf 84122774184073) (lf 32439015923739) (lf 15638003880) (lf 84122774184073)) (node (lf 8117414157133615890572) (lf 13490512009) (lf 3309867) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 114912656949392) (lf 3359103) (lf 15637815465))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5a354c41b08b1 0xd2a355c3eb0962 0xf941ef46ad8702 0xf8c1bc83de8d5f) (w 0x1ace1a684588d63 0x174a35ac05f0c39 0x18042b845d38c02 0x1ade23a86348ae3)) (q (w 0x17d235cc3f707bd 0xe0423e46bb8bee 0x1afe26884e68d7b 0x1712360c4790695) (w 0x17d62fa86c38bee 0x13cc2a246c5898a 0x1a64098867c8d8f 0x1b2e2b885c28d93))) (q (q (w 0x15962b285ff0a99 0x170a366c6010be5 0x18042ff46cf8c02 0x1314368c54d0b86) (w 0x163e300858e8da7 0x15e236ac3f50c39 0xd0c0dc859f0b82 0x1b662b285f28daf)) (q (w 0x157c2eb46db8a8e 0x1b1a36fc4e10dbb 0x1b342c346d98db2 0x1b361d1848a8b0f) (w 0xf8a370c34d07c5 0x7e427f46e388ae 0x1b9e1b383e28dcb 0x1ab2374c41b0915)))) (q (q (q (w 0x1bb61f086eb8776 0xd2a377c3bb07c1 0xd2a378c3f707f2 0xa5c16e46f3879a) (w 0x158c2ba46f581a2 0x1bde11282608aeb 0xb7237cc1cb04a9 0xf941f046fb852a)) (q (w 0x1bfe14a830c8dfb 0x1584380c6090a99 0x1c161a683e08e07 0x1c1e0c980990321) (w 0x64a384c3f907c1 0x68c262470b81aa 0x1bc41ed470d87ea 0x1c4606e845c8e1f))) (q (q (w 0x1c4e25684af0d1d 0xf8a38ac149091d 0xe941f146ed8dda 0x1c660f084ec8e2f) (w 0x1a6238dc2990011 0x65238ec68f06ca 0x10f4298471f81d6 0x150a390c41508b6)) (q (w 0xe0422e42bd857a 0xac414d472386f2 0x1c9e19d81928e4b 0x64a394c1df09d1) (w 0x172c2e4472b81b2 0x16b62e585ac8e5b 0x130a2aec55d0b11 0xc9432945898d96))))) (q (q (q (q (w 0x4fc0a180088e5f 0x16ee30085ba8e63 0x1cc433d47338b86 0x1cde0a080088e6b) (w 0x1cd639a8739827a 0x153239dc36507b5 0x11dc36046058c0a 0x16062af85808d83)) (q (w 0x56239ec1ad0321 0x1a7a0acc15b000e 0x161c166415b895a 0x1d062fb85b68e7f) (w 0x3d22dac6010b69 0x158c2c147438132 0x1d1610c825c8b07 0x11343a3c5b50b85))) (q (q (w 0x15862b085728e93 0x7022b9c14b0321 0x1d36333874b84d6 0x1d343a7c26f0ccd) (w 0x1d462cd83428e9b 0xc323a9c0cf031d 0x6523aac30f0086 0x12bc33c4757829e)) (q (w 0x1d6e0a380088eb3 0x52c0ca475d8296 0x1d86112850e8ebf 0x63a3b1c0eb0325) (w 0x77c12f47658292 0x16ae30085aa8ecf 0xf822dec5fd0b79 0xd741f0476986ca)))) (q (q (q (w 0x1db61d2848a8ed7 0x1a623b7c1df09d9 0x137a3b8c6a1080a 0x132432e477389e6) (w 0x1dde15a80b68eeb 0x18223bcc22304b9 0xa1c18646098b96 0xa4c16e477b862e)) (q (w 0xffa3bfc0d10efb 0xf841f183810776 0x179e2af85e68f03 0x1e0e11e82490a1d) (w 0xffa3c2c3c50a3d 0x176a3c3c3470692 0xda41f045db8c02 0x6ec0df82fa8c03))) (q (q (w 0x17b62fb85ec85f7 0xf823c4c03f00f5 0x72c34c478b86ce 0x17cc2a4478d8cde) (w 0x163e2c785f28f1f 0x3a43c8c0e30011 0xac415c830e8f27 0x1b861c786e08f2b)) (q (w 0x15dc3cbc5f90a9d 0x151a3ccc1b90002 0x10fc05b479b88ea 0x1e7e1c480308f3b) (w 0x153e2a8854f0001 0x6422a8c37906e1 0x741f047a18352 0xb342c385488f47)))))) (q (q (q (q (q (w 0xf8c2a883de8b0f 0x1e9611d82308aa3 0x123a3d3c4b10d19 0x12c434347a9829e) (w 0xa0418347ab895a 0x158c2ca47ad8a96 0x1656173879a8ac7 0x6523cdc0e30329)) (q (w 0x72c27047af8176 0x157e2af858a8f63 0x14422c5c3a707c5 0xf8a3d9c043008a) (w 0x12bc34247b58746 0x1ede25887130746 0x9823dcc4f30a91 0x1ef60e187bb8412))) (q (q (w 0x14923dfc22504b9 0x2740ca47c187ea 0x1f1602181908f87 0x1f1e0a8841d0925) (w 0x123a3e4c09d031d 0x17a42ef47cb82a2 0x1eb428385930bbf 0x8f4121825c8bd3)) (q (w 0x1f360f9825c8487 0x17722afc55f0bad 0x9dc03d45d78bfa 0x1f3e2b183008bbb) (w 0x16ba3e8c4ad0d31 0x17e62cd85af8bf2 0x124a3e9c3a30925 0x17dc2ea47d58836)))) (q (q (q (w 0x17de1b283e28bab 0x117a3e2c7c504b9 0xd2a3ebc01b003e 0x1c8c22d87d98876) (w 0x10c12e47db8786 0x1f7e0a481948fbb 0x1f8621e83890695 0x117a2f4c4c90bd1)) (q (w 0x10d41a547e386ce 0x1f9e02283de8fcb 0x79a3f4c22704c1 0x1fae17082dd03ea) (w 0xd0c00087970b35 0x9f413f87988b37 0x1fb616085428f2f 0x1fbe027832102ed))) (q (q (w 0x14ca3f8c14d0321 0xa5417047f3898e 0x1fde0a481908feb 0xc423fcc2950625) (w 0x163c3dc47fb8632 0xb6016834a8b1f 0x12a23fec37b06d9 0x1312253c4a70692)) (q (w 0x1141f144a987ea 0x20062e585ea8fff 0x1c42401c41b08b5 0x110429847118d82) (w 0x201e20b848f100b 0x184a404c3a307b5 0x972405c66300be 0xef4247480d84e6))))) (q (q (q (q (w 0x2fc0c4480f8926 0xa5429c48118976 0x205627284d49027 0x130240bc28905b9) (w 0x16f430148198da2 0x20762a684811037 0x123c24580450759 0x20860a7830e903f)) (q (w 0x208e00c837f0065 0x1d1c26248258402 0xca40c44827889a 0x100c2cd48298262) (w 0xb04186482b880e 0x1b2c262482d856e 0xca40908188905f 0x11d436285489063))) (q (q (w 0xd9422f46c589e6 0x1f363e682609067 0x1302301c6030a99 0x16fa41ac4830e66) (w 0x6ac0c947038e06 0x172640085c8906f 0x642400c2950a65 0x4ec0c848398272)) (q (w 0x20ee06c88368277 0x16de2db86c30981 0x1fe2361c82f0311 0xfa426247f98452) (w 0x20f623a84c0905f 0x16e20c6c1af0319 0x1826226854d0c12 0xbd60eb82f505bd)))) (q (q (q (w 0x44a2d0c5a10685 0xcb4331483f804a 0x181e303854c8cc7 0x17fe2ff86cf097d) (w 0x18222dcc5cb0b71 0x182a304c0cd065a 0x1b3e2a683070ac6 0x642420c3a70011)) (q (w 0x16642c64843832e 0x1534165860b0b1b 0x116400e845a908b 0xf6e1f283da908f) (w 0x1fa424c1af0325 0x16341674027804e 0x211c1b784589097 0x14e415b8542909b))) (q (q (w 0x6c0f3484f8a62 0x214e16d82dd10a3 0xb6c16e81bd10a1 0x2156268884e90a3) (w 0x14f242bc7330985 0x3340c4453d855a 0x216e27984da90b3 0x21762e287410895)) (q (w 0xdb242fc2f105b5 0x218627384e9003e 0x13ba431c36909dd 0x180a372c4e70dca) (w 0xc142c8c5910bfa 0x21961d383de8bfb 0x1212433c131060d 0x1d1c25f48698262))))))) (q (q (q (q (q (q (w 0x167c1a1486b889a 0x21b61ce848a8b3f 0x1532437c5f50a89 0x17e41a145ff8bfe) (w 0x16fe2e585be8bf3 0xb2a2e5c1530925 0x11c1d54871819a 0x64a439c50d0a16)) (q (w 0x1644181487581ae 0x193e331864e8b23 0x198e0c8811f0905 0x206e2a6881b0905) (w 0x116243bc31b061d 0x70c26e487986ca 0x1dde04a877690f7 0x20a243ec4410fd9))) (q (q (w 0x36c17a48298972 0x2166196885885eb 0x21aa413c4af104d 0x12cc361486b895e) (w 0x20d625688348d87 0x22acc5590001 0x154c000455b8ab6 0x15562aa80008aa7)) (q (w 0x6e2000c5570001 0x15e40dc45578aee 0xd0e2ce83428373 0x15aa2a6c60b0a99) (w 0x16642b7456b8b32 0x154e2fd85528adf 0x15521a1c5fb0685 0x178400045558be2)))) (q (q (q (w 0x15662e085588003 0x156a2bbc5c10b3d 0x12ec42c455b8b2e 0x165e25d86088af3) (w 0x8ba2ccc39b07bd 0x2743f5459d8086 0x8f4117459f800a 0x16122e0c313061e)) (q (w 0x47c0c845858ab2 0x17c621a88048bc3 0x17ee29984370a71 0x642304c01d0325) (w 0x150c29a460b826e 0x21660f182de900b 0x64a43fc755045d 0x140ae488181d2))) (q (q (w 0xa5c07082dc9107 0x47c200848e910b 0xdac22f48878896 0x1c042b081889113) (w 0x39c07080089117 0x223e120851e911b 0x112a448c50b0a22 0x2ec0c948938182)) (q (w 0x225e0738192912b 0x1c163a087050899 0x22660a681490011 0x167a448c3a31121) (w 0xd3422f459f8146 0x103e2fc840e9137 0x17fa2fcc3911039 0x100422c481d87d6))))) (q (q (q (q (w 0x1aae3558481069a 0x117422c809d084d 0x227e268850a913b 0x14f62a2853d0a91) (w 0x2222450c31f0381 0xd3422e488981da 0xee41d985029147 0xee601482068767)) (q (w 0x13a2281c7770231 0x1302452c4ef06fa 0xaf4428485d90ba 0xef443948518a86) (w 0x1172453c4d1113e 0xacc14e48a986d6 0x22b618988ab8622 0xc422c4c5890311))) (q (q (w 0x22c611488af8282 0x22ce06e80d30011 0xc4245ac09f05b9 0x227245bc319043e) (w 0x124245cc34706c2 0xa5416d48bb875a 0x47404880b6917b 0x12841a540918236)) (q (w 0xf2444740b78946 0x22a2251c50b0a22 0x3a422e488f81d2 0x230636884c2917f) (w 0xa7a461c2470101 0x231617082df0562 0x1baa463c0e703c6 0x10c11546eb8866)))) (q (q (q (w 0x232628585110a32 0x1ab2454c0ed1151 0x123a356c43b0786 0x27c14e48cb827e) (w 0x1212466c30d0622 0xc32399c4c10e66 0x1aaa467c295043e 0x21622d5c5ab0b76)) (q (w 0xf0c1a546ab81b6 0x2346029807a90b3 0xf7a469c29510a5 0xd9427348d58746) (w 0xd061a0835a91af 0xd6e1a684c909b5 0x1b3246cc05302ed 0x224a21bc441086e))) (q (q (w 0xf94460489388d2 0x9043c288d491b7 0x17fa46ec50b0a22 0x17d426045ff87ca) (w 0xd0e1a185a28beb 0x71e27b81c709b9 0x1f6227bc3a30d5d 0x27c24746af877a)) (q (w 0x10840a8849291bf 0x1ae61cc86b891c3 0x11ea471c41f08b5 0x642472c3450692) (w 0x23a61f188e7808a 0x20da475c2b30535 0xa64189483781aa 0x1f961de87e491db)))))) (q (q (q (q (q (w 0x13122bbc5770bdd 0x1312477c5230b92 0x10cc21348f188ce 0x28404c883291e7) (w 0x139c1c386e491eb 0x21be43784c491ef 0x14921e2c3c50695 0x17261fa84a90b92)) (q (w 0x111a47cc4050895 0x13cc29248fb880a 0x23fe38d830e91fb 0x1162480c0e1031d) (w 0xf0402b490386ba 0x13ec175854880af 0x152604e800889f7 0x78426949058036))) (q (q (w 0x652483c22504be 0x4dc004490981d2 0x1344288490b8322 0x243e139825e921b) (w 0x24461f183f7075d 0x1f8c1b3848907c5 0x117421986ec9227 0x3a448ac7e306ce)) (q (w 0x24661148312922f 0x246e094812d0ab5 0x784277850904c1 0xc441598312923b) (w 0x24860a28310923f 0x248e21e84330a61 0x33c0ca492589a2 0x1f340f48260924f)))) (q (q (q (w 0x2052495c2271253 0x1e94130492d8a4e 0x28424547a584be 0x754274492f8922) (w 0x151635d85449263 0x20aa499c3bb075d 0xa3c186482b80b6 0x14341df83aa926b)) (q (w 0x15dc29e43ab8a22 0x24de14c830e8aef 0x1f404081fd1045 0x24ee19088a09273) (w 0x24e0be809302fd 0x70249ec1d504b5 0xc3249fc319062e 0x7024a0c311013e))) (q (q (w 0xd2a4a1c2f705f2 0x12cc330494586be 0x251e0d0863c8967 0x1ee24a4c1c309dd) (w 0x3b4004473f8e7e 0x175426e494b81ca 0x253e1e183fe929b 0x1172228c4510dd9)) (q (w 0x161a4a8c459120a 0x139c27784f10386 0x157e2af84e08b0f 0x97a4a9c0e30fbd) (w 0xcf412e4955867a 0x2566479845c92af 0x21624adc09b0011 0x21662498491086a))))) (q (q (q (q (w 0x25761f183df06f2 0x6c1f187b70f49 0x12cc00180e9003a 0x7a40dd82308f6f) (w 0xa6a4afc7a51252 0x258629c8531056e 0x257e494804312bd 0x258e0c9804312ad)) (q (w 0x24ce1f1893307c1 0x1e9613080430f49 0x1bae1f086eb08b9 0x24a209bc1370f41) (w 0x11402183e306ca 0x53400449658322 0x64c4b3c19101d2 0x38c3b2496992a6))) (q (q (w 0x116c1bd836e8ecb 0x106c29c436f88be 0x14c415b853892d7 0x8cc3cc42b78836) (w 0xadc14d853892db 0x88c456496f8836 0x254e4a9800892e3 0x25724b9c1df05bd)) (q (w 0x25de3d38975874a 0x254c4bcc4af0d2d 0x25524a9c4b312ee 0x6544a989778036) (w 0x1a524a9c4b30322 0x6fc14d85390bd2 0x1a4c33682090462 0xe8c24484d312ae)))) (q (q (q (w 0x7841f18691071e 0x1d644aa81dd003e 0x1edc0c9811f095e 0x53c0a681490012) (w 0x244c25987a712a6 0x5340a480090f6e 0x12cc3d38953029e 0x12cc4ab81928bd3)) (q (w 0x1a5639382dc8d27 0x1a74173858f0f59 0x142436085390c66 0x1a54337895f0732) (w 0x19ec08f86930412 0x23d43e8809f0eba 0x24050845b08c2 0x1e9c0ca8917008a))) (q (q (w 0x12b42f4868f0966 0x13cc2914399895e 0x142c2c985130bce 0x47c34e84d50f5a) (w 0x144e1f2875d0cf6 0x144c29a843d0a85 0x19bc4af81e9037a 0xf8c1b283df0eba)) (q (w 0x245c00480a1013e 0x255434982090d2a 0x2404f80a108b6 0x1a3c48b81950326) (w 0x12cc1cc83e30e3a 0x1e9c25685e9095e 0xe66259819512c6 0xa04264855f059d)))))))) (q (q (q (q (q (q (q (w 0x6f414d85390d3a 0xd9422b81e909a6 0x1a6c1f1834d0e3a 0x19ec0e18227008e) (w 0xcf43bc825f04ba 0x3ac33780bb0a96 0x245c1cc80e30012 0x12b42f484af0d1e)) (q (w 0x244b284b30f4e 0x245c1cc80eb01c6 0x12b43d385e90d1e 0x64a0f4c4b3095e) (w 0x12cc47483998f26 0x144e38987ab06ca 0x139c27781f903c9 0x1c4c3b184b283cb))) (q (q (w 0x163e19c807a8abf 0x152c17384750e7d 0x64c05d80d90c66 0x1f442af866f0396) (w 0x7a425986650a26 0x11720f4c4ad0e26 0x144e1b387e30866 0x13ba2afc0e3031d)) (q (w 0xd34270459386ca 0x17a60c984b289c3 0xd2a349c7f10011 0x259c4bc469586c2) (w 0x1fdc0f484b30bd2 0x7920f4c1e90966 0xa7c16e45e986ca 0x23140f381bd03ea)))) (q (q (q (w 0x12cc44c815a8d37 0x7a4259818b122a 0xd0e1a183588d3b 0xf8c1ef835d129d) (w 0xe9400447138922 0x7a40d787130e3b 0x1a740ca80e901c6 0x160c12a41e98966)) (q (w 0x1a7614082c88967 0x20ca0adc1e902b5 0x7a61b285f70dd6 0x13b2228c43308a1) (w 0x56c3d346eb86ca 0x1c4e124851e82b7 0x1daa39fc4611145 0x5243e147598e46))) (q (q (w 0x1eae00e84ee8f4f 0x172c21284350921 0xc00380f28f5b 0x1ede19b830e81e7) (w 0x12420adc15b12f1 0x1f0e44884a31192 0xb7c16d80e712b5 0x1f8e21a84248fa3)) (q (w 0xdc23fbc09d0a69 0xc2c170489186f6 0xefc28842e184c2 0x1b430843bf8a1a) (w 0x17c30b48c980c6 0x1492464c8c90caa 0xfac477491387de 0xcbc195865091df))))) (q (q (q (q (w 0x2596066844a92a7 0x190a4b3c0550109 0x25e633b86550242 0xc424bdc8c90ccd) (w 0x1c4e1df850d0e26 0x12123e7c7cf0a99 0x215e2a5849b10ae 0x1d2a2bfc5590afd)) (q (w 0x1cbc328474b84de 0x25f60a487528e5f 0x20d24bfc4671069 0xca43344981880a) (w 0x254c3274983865a 0x254e10b81c08c9f 0xc444c2c2230011 0x1cbe4c1872e930f))) (q (q (w 0x260e29985fb0579 0x215e1c883ed10ad 0xc422a3c5f50a8d 0x22941b645f58486) (w 0x262626884ee86db 0x96a4c5c2b90619 0x25fa0fac1fb03ea 0x10d421141fb880a)) (q (w 0x17d610b85f492ff 0x19324c5c2b11315 0x215c33d498d8936 0x19fc33b86150c82) (w 0x47c0a5814d131f 0x51c0a4898e9323 0x263e4c88009023e 0x1c9a4c8c1dd04bd)))) (q (q (q (w 0x11d4312499381d6 0x265e23a8632932b 0x19d24ccc49b0c81 0x1a0c4c9899b864a) (w 0x26762e884cc9327 0x157a1ebc39107ad 0x107c1b7499f826a 0x268e3ee80089343)) (q (w 0x25622afc1470abd 0xeb24d2c7d7003e 0x221d6c493101e 0x26a60c989a781d2) (w 0x264c111833b0abe 0x26ac19c825c9357 0x1e5414e830e9357 0x26b64c6869e8f2b))) (q (q (w 0x26be30d80630d0d 0x26a22a3c54b0a8d 0x264c19d855f0ae6 0x26c619586749327) (w 0x16dc47c49b38cce 0x26d626486708b6f 0x1ec04183c700b1 0x21762a5885c936f)) (q (w 0x18ea4dcc32b0ccd 0x74c12f49bb8e16 0x26fe0f08260937b 0x270633a832d0cc1) (w 0x15cc00449bb9376 0x270438389bb1382 0xeae11283aa9377 0x1bdc4e1c01b0325)))))) (q (q (q (q (q (w 0x271e00d86f6938b 0x26cc35289c50011 0xb0a4e2c1910296 0x15ac29d80fb014e) (w 0x130417385cd0a8e 0x152c234819f0936 0x67c42b40a78c9a 0x29c34286450c32)) (q (w 0x24cc130830b0d3e 0x2ec074801d0036 0x26ec33a83390326 0x53c0a5811f1072) (w 0x9cc4e285010322 0x29e4d9874b062e 0xcfa07dc19f03f5 0x97c184801b0e4e))) (q (q (w 0x26cc0c880a704ba 0x29e0c8814b0012 0x6420fdc46910d5 0xeb2053c0a7028e) (w 0x27022a3c0070f92 0x78412f40a7814e 0x9c40e982588c8b 0x9c600d825e83a7)) (q (w 0x1c9e28680470a15 0xfee1fd834507f9 0x130a1fec043061d 0xac08a47c987d6) (w 0x121242bc1b71073 0x514247486b8722 0x27161c384fe9377 0x1afa4e4c2110a09)))) (q (q (q (w 0x224e5c38706f6 0xea400449cd883e 0x27464c182dc939f 0x274e29985fb0a85) (w 0x1fc0da803f00b1 0x27561a2837f0106 0x1b7e26486df0c0d 0x13fa4ebc26b04b9)) (q (w 0x11d431849d98706 0xe4435249db88ce 0x18bc234868493bb 0x11641be884c93bf) (w 0x26ae4d589da93c3 0xb7c16d809b053d 0x279623a862693c7 0x2840ee89630011))) (q (q (w 0x3ac38f845b05be 0x279423089ab13b6 0x18a24b1c99b0652 0x18a6193896308ea) (w 0x19d443ac1ad10e9 0xca433083250c52 0x18a6113825c864b 0x258e0ff81f904bd)) (q (w 0x1ac24d5c75d0e3d 0x1df24f3c345075e 0xd4c413477d81c2 0xc44111895a93d3) (w 0x123c4d649eb861e 0xdfc01849ed892a 0x27be22e811b003e 0x70202cc04100b1))))) (q (q (q (q (w 0xc24f8c27504ee 0x2c408e4015802a 0x1684032855a93e7 0x15e020805693eb) (w 0x2592434c4b910d1 0x12d447c44bb8976 0x23be25888ee91f3 0x151a463c005118d)) (q (w 0x12bc44945478292 0x12d625a88fa895f 0x25c23e4c4b10f91 0x12c440e4893800e) (w 0x17e625b85f8903b 0x1be2aa856700dd 0x5522b3c1990c99 0x209a0aac003000a))) (q (q (w 0x125424747af8f5e 0x23ee16081c0904f 0x127424f82390dad 0x494054816502c6) (w 0x16e02d87988153 0x49619281271301 0x220a0b1c4c909b9 0xe8c4ae41658006)) (q (w 0x1a341f686228473 0xbc417681c08daf 0x259607088169107 0xb7400480a306dd) (w 0x140f349719326 0xd4c3514981853e 0xb724fcc68d13ef 0x4d448049fb8566)))) (q (q (q (w 0x24cc4f3837093fb 0x2806023855093ff 0x49247dc24311f5 0x7744d141258936) (w 0x264c16e82df013e 0x13a445284fe9327 0x27a61f589e89347 0x1a8a501c3290cc1)) (q (w 0x22d44804a0589e6 0xc840e048b581c2 0x281e16a81929203 0x7743e288b50011) (w 0x280c4cd825f140e 0x52424d861a940f 0x38439681950982 0x11c26f80090bb2))) (q (q (w 0xf841ef825d069a 0xfd430b860f09e6 0xc942a586d507d6 0x97c0ef81dd0386) (w 0x6bc0d481971336 0xdc22ecc3e5140e 0x10c1f186b10e3e 0x220c4b246d5808e)) (q (w 0x279c4b2c21b0382 0x264c0a481d106e2 0x1b5400480e1032a 0x97c0ee81df04ba) (w 0x25944994a099336 0x3840ca81491412 0x74412e86d50012 0x266c12f81df03ba))))))) (q (q (q (q (q (q (w 0x38400389708dab 0x1dc40a487ae92cb 0x174c2da84470ee6 0x1dc62a584c50b86) (w 0x1a8409287df0d31 0x1a32092c99b01c2 0x1dc409286a186a6 0x266c0ef86d5064a)) (q (w 0x281c0cb825f0386 0xcec44241258bb2 0x496503899b024a 0x148c174823700b5) (w 0x13cc362805d0a4a 0x1a44342861909f6 0x179c35d81250c62 0x259426285c70b8a))) (q (q (w 0x774192854b010e 0x65c4cd825f03be 0x176450381af035a 0x264c38f405b8daa) (w 0x77c348808781d6 0x1dca092c99b04be 0x170c2e986a30d42 0x70c192854b098a)) (q (w 0x77c50385d9032e 0x13ee4cd825f0daa 0x2a2043c0871335 0xd4411b879900e2) (w 0x179c02e87730a4a 0xbac174856f0ba6 0x1b142e685c30b8e 0x1a1430c84c511de)))) (q (q (q (w 0x152c01a80870c62 0x17640d681c3064a 0x65c0d786d509e6 0x13ec092825f140e) (w 0x97c0ee805b0012 0x281c0d4864d1336 0xc9c33383290cc2 0x142c023822a80b7)) (q (w 0xc9c333405d8a1a 0x21e073800880e3 0xf7c0c88193008a 0xcf43088617116a) (w 0x22054c2730672 0x1cca092c7d103ba 0xca405442378936 0xfac038805b1336))) (q (q (w 0x1372054c3e507ea 0x1fa400442e98fe6 0xc9e1d186b085d7 0x147a194c5450bc9) (w 0x14921a8c50d077e 0x16c13183250652 0xdb427743298152 0xc1d3855086db)) (q (w 0x13ee19e8190877f 0x16c285c33d0325 0x1c3431045239406 0x131c29485370c72) (w 0x9cc50180d709ba 0xb5c038805b0386 0x17ac39685d31336 0x178c2da844b0802))))) (q (q (q (q (w 0xc942a585230176 0x18d2194c3290a76 0xca429bc61d0e1a 0x77c1398a0301ae) (w 0x1cb44cd807100b6 0xc942a585230bd6 0xca427985368653 0xc942a585eb0e5a)) (q (w 0x77c1398a0301ae 0x266c291807100b6 0xca450285248653 0x16c0ef80a904c6) (w 0x1c32194c99b00e2 0x13cc29285eb0e5a 0xca430c86310d22 0x98c192854b03be))) (q (q (w 0x148c07580d70152 0x1c41398a031336 0x10c27d40a980b6 0x1c402d800904c2) (w 0x280c29180e701c2 0x141a02dc0a91336 0x152c11b40718722 0x35e04c830e8153)) (q (w 0xc5c0df887f0ef5 0xc9606f82dc846f 0x134a194c2951305 0x22f427dc9d303b2) (w 0x7cc45e4523852a 0xa1c0e0453791a6 0xc4402281568a8b 0x7c1f0454b9282)))) (q (q (q (w 0x176620d85308adf 0x172a2f2c41b108d 0x9dc2a245cb8752 0xf9404045eb84ea) (w 0x22f400d82dc8c2f 0x151416e46a1852a 0x2236ac01b03ae 0xdec3ec473384e2)) (q (w 0x13723b8c45b08be 0x91428647af89e6 0x9a430847df86a2 0x21fe0ff89a28fe7) (w 0x124a4b2c0990011 0x39416e4971871e 0x209e20088269327 0x15124cdc04707bd))) (q (q (w 0x280e16e82df03b2 0xb2a503c26f1279 0x7d40e04a098502 0x11c3ea41f59316) (w 0x1dac1a54a0b8086 0x283617881c08ed7 0x283e34481cb0cd5 0x284609881210c8d)) (q (w 0x188631080630d15 0x18c606680bd0c61 0x1a2e33482110ce5 0x284e0d0819f0c19) (w 0x18f234ec05b0d39 0x190250ac1270262 0x2fc3364a178246 0x1532315c6310c56)))))) (q (q (q (q (q (w 0x1dc424744b38966 0x1aa2318c41b101e 0x27821bec37d070e 0x138c04d8009074a) (w 0x17c42f286a90a6a 0xdf41a586af0882 0x123c40786310faa 0xe44b6437d8836)) (q (w 0xb8c19f438784aa 0x164602d85908cdb 0x6524b6c2250f99 0x1b5416f49e181ce) (w 0x286613f82ce8dab 0xb7250dc7df04b9 0x6e23fbc2970fee 0x2250ec1ed055a))) (q (q (w 0x10f42a04a1f81ba 0x5dc02a84a49443 0xcbc3304a2382f6 0x33e0678192944b) (w 0xb4618682d104b5 0x1bfe18c821d0dfd 0x289e051809b08b5 0x1df63bc877d0249)) (q (w 0x492514c15b0ac9 0x286a092c7c5116a 0x8fc1184a2b844a 0x2414114882c8463) (w 0x204c37d88bd13a6 0x1bee1948801052a 0x218a409c471105d 0x77c43f482d83c2)))) (q (q (q (w 0xc3a394c7670e52 0x268a417c13d051a 0x1d4a431c4e912c6 0x10843e54135826a) (w 0x1f2e24d88c08ea7 0x141243fc315067d 0xe8c49745058bbe 0x23761d188dc945b)) (q (w 0x2412430c4ff10c1 0x4e43d04a2f874a 0x28c600f89328f43 0x28ce13089290006) (w 0x28d629c85fb0845 0xf7a51bc0c90a9d 0x1f2a4a7c6b1129e 0x1b434247cb80b6))) (q (q (w 0x28ee02f86189473 0x28f617281c50591 0x28da51fc187059d 0x8443e74a378186) (w 0x1942ac47cf80b6 0x18ac32b4a4180d2 0x1a1403186189487 0x1444021895c8d0b)) (q (w 0x8ec122850e948b 0x29261088300948f 0x141a525c4951031 0x293626486030bae) (w 0xae615982b905b5 0x278a527c05b0ac9 0xe1408a4a5183a2 0xa162c2828494a7))))) (q (q (q (q (w 0x22ba2c2c05f0cc1 0x15b409948af8446 0x1b434641338aaa 0x15a600085688adb) (w 0x94452ac25f0ccd 0xa12128c2630386 0x1464287408d811a 0x1466136825c850b)) (q (w 0x23c252bc05f0c45 0x30431348f18dae 0x27d252cc4450c56 0x102c21583b100d2) (w 0x16f41bb8483090a 0x126c30188c11032 0x12742d043778246 0x1b4329449d893e))) (q (q (w 0x7644f1449f8cee 0x1a3c066866e93eb 0x16f41d884848d1f 0xec624c86031182) (w 0x1f252dc3e50b11 0x2cc0bc4a5d8056 0x12c03d4a5f8942 0xbbc145832494c3)) (q (w 0x1646140859085df 0x12ca531c0290225 0x110c08a4a658386 0xa3c1874a678876) (w 0x1a34031862294d3 0xa04202852c80c7 0x29b6068800894d7 0x141a537c7890455)))) (q (q (q (w 0x844433424f849e 0x4bc1c9848690cf 0x29c611d81c0825f 0x58a539c1990c81) (w 0x6743074a758396 0x159c3304a778332 0x230e461832294f3 0x140e06f85030649)) (q (w 0x251e53b89470c21 0x198253dc1991061 0x188a53ec62300c2 0x17c30645858b0a) (w 0x66c0cc862494ff 0x189c0cf863c9503 0x11d4317463d9502 0x18940d1860e9503))) (q (q (w 0x90444f460f9426 0x11d431d4241921a 0x227e23a862c8c4b 0x284e31286d70989) (w 0x130426183eb1501 0x6740d186269503 0x18440cd860c9507 0x67c3214a839506)) (q (w 0x68c31d46438c5e 0x278a543c623150b 0x110c05a42b98572 0x1592544c17702fa) (w 0xcfa545c5c3144a 0x2a3e0da8a8d84ea 0x18144458741110d 0x1c163828604910f))))))))) (q (q (q (q (q (q (q (q (w 0x9d44684a91817e 0x1b4c1f287049527 0x1b44bc888a8e0b 0x10c42bb4a95944a) (w 0x15de26886fa8863 0x15b237dc319119d 0x11a40cd8a250e0a 0x14bc2514a97817e)) (q (w 0x135254cc4910926 0x25aa54dc1bd13ea 0x268c42a872105ae 0xdba54ec41b09a2) (w 0x2a7e16f845f003e 0x12540c486cb1501 0x2a64365c48b023e 0x2a841d4895a9543))) (q (q (w 0x214c54f80bb01da 0x289434b841b153a 0x93407b819b152e 0x1b2e36584929543) (w 0x23240da843b0955 0x1f8446486bd00fa 0xe7c020843d103e 0x139400486cb0d52)) (q (w 0xb6c29c85350176 0x222451282dd1326 0x1b44bc44ab8836 0x173405b85750312) (w 0xb5c2768a8106c2 0x207c318837d092a 0x2894365839f008a 0xa5c20d88890012)))) (q (q (q (w 0x1f86491884e86fb 0xb7c401845f09ca 0x106c255837d0176 0xd1c21e884c86fb) (w 0x134c2ec884f0957 0x2a8434b841b06fa 0x2a8607b819b152e 0x2322255c4ab0579)) (q (w 0x2dc21f817f00a6 0xdbc0aa836308fa 0xb4c401863108be 0x106c25585350382) (w 0xd24220881e8957 0xf243b84aa3857a 0x11401e848b0496 0xb4c00486311416))) (q (q (w 0x2a8c29a81c1052e 0x106c2558889153a 0x1a5c19d83390662 0x2a5c07b8aa105da) (w 0x201c02286ca8957 0x213c05d80ed12b6 0x2a861f586d28ee3 0xd4251cca971471)) (q (w 0x217c16f895b1416 0x6ec0ec888909a2 0x1b2a551c41b05e2 0x2ec07680e5139e) (w 0x106c1788aa3153e 0x2a7c3b885388d97 0x106c365837d09a6 0x289425582f11472))))) (q (q (q (q (w 0x1f9a1bec19b01ee 0xb7c4ad80bb14b6 0x12ae08f81e710a6 0x1f9a365c4370579) (w 0xa5c16980090fb6 0x125425586cb0a6a 0x1b3437387d5153a 0x22255c41b0746)) (q (w 0x20cc1b280e50e2e 0x256c4b546cb9112 0x1c842f885e50eda 0x1c5e269884f1246) (w 0x12ae20d84ab0d96 0x143a21bc4370a85 0x282c3f387718f0a 0x1b9c21b87f70012))) (q (q (w 0x1b2c38b83a30faa 0x12ac0de81bb05e2 0x9341be86970836 0xdf654b819b144a) (w 0x26b42b885c31079 0x12ae1908a8e886f 0x15c616f84e508bd 0x1b2e297845709dd)) (q (w 0x131438bc3f50c45 0x1854433861e8fb7 0x17342b1805f0c36 0x4c434f48678fb6) (w 0x11d443348898d06 0x29ec4ca48678336 0x10dc40c89cf913e 0x27641f04437935a)))) (q (q (q (w 0x296e1b284ed1473 0x219253dc0f70c49 0x10f443c4a8f87fe 0xfe41a584150a6a) (w 0xd942fb83e10776 0x13b44e28878953b 0xd9454e82d70d96 0x92c19b807a953b)) (q (w 0x70428d803304ea 0xeec023804107f2 0x92e1f183e1074e 0x1344d688db00fd) (w 0x208c0e082750956 0x214c14580090496 0x3b40728a57153a 0x1a5c0cd80f7049a))) (q (q (w 0x289454b837d0ada 0x146e47b845c8777 0x236e41983650a5e 0x254435ec6bd07c1) (w 0x79c00183670a26 0xeec16e82df11b6 0x2a5c07b824d0d2e 0x289421b43bb8ada)) (q (w 0x1f6a21bc19b01ee 0x9ec433451394f6 0x134c1be8a2513a2 0x20941c4845c94f7) (w 0x13403f48258066 0xffa54ec009104a 0x88414288650d62 0x2452d84d3074e)))))) (q (q (q (q (q (w 0x134411807a94b7 0x28340048a5b0496 0xb5407680e51306 0xcec17680f705a6) (w 0x24543f5424b8672 0xb564e884d105a7 0x162c142835d151d 0xa5c00483a70442)) (q (w 0x8860e0891505aa 0xd9420a847d08b9 0x8843ac8a7b1066 0x1a5c12582ed01ee) (w 0x9342b683bb152e 0x2094026807a8443 0xa5c0e089150012 0x7a4269482581ee))) (q (q (w 0x88441289d105aa 0x1a5c19d83390496 0x2a5c12683bb05da 0x292434142218ada) (w 0x4c430a424b8d4a 0xb560c4805f0c36 0xf8c3c384571009 0x6f41ddc3a710ca)) (q (w 0x201607280ed0012 0x5fc412c9ad1181 0x1e1c1ff80b5078e 0x2894432894f07ca) (w 0x81c19e8335074e 0xd741b2802f09fa 0x3dc40282d70b16 0x6f42b6837d0336)))) (q (q (q (w 0x884076800905e2 0xbe54b869701ca 0x22415585690155 0x15ac07e80f900d2) (w 0x189426286c30b9a 0x5840da807b0046 0x143c214803f104a 0x1ac41f287850696)) (q (w 0xbc13b88650d72 0x3940048035074e 0x66c07b80bb01da 0x8840dd856d06fa) (w 0x8e54b8a250d2e 0x11f402e852f08b5 0xd7443287870f0a 0x6d4412402f8b16))) (q (q (w 0xf943c2850f0f12 0x241d3802f10ca 0xa5c0fb81d703e6 0x93401182dd05be) (w 0x15b41be819b01ee 0x1a5c11082f10376 0x217a011ca97144a 0x1492017c1bd09f6)) (q (w 0x171c2ed85e7049e 0xf9426286a50b86 0x131c1c784f108c2 0x17dc276845907c2) (w 0x66c1b286cb0b26 0x47c1ec80488113 0x105449186c308b2 0xf941fb802d0c4a))))) (q (q (q (q (w 0x6d4025808100f6 0x9dc04484d3086e 0x39400482d710ce 0x66c07b80bb01da) (w 0x289434b856d06fa 0x9340dd822d152e 0x884011802f04f6 0xd2c1fb8598805b)) (q (w 0x242698a7b0e42 0xb7c46d875903ae 0x8c017802d052e 0x15b411082f10d2e) (w 0xeec36b4023952e 0xf44d6858900f6 0xcdc18d811f02a6 0x1d543fc81bd03ee))) (q (q (w 0x15dc00488530a6e 0xb7405d86971326 0x1bec44188bd0d42 0x273422f402d852a) (w 0x252c3fa84e503c6 0x274c26981c10dfe 0xa5401682370d2e 0x12417885228093)) (q (w 0x8c14a802d046e 0x2a5c0cd8a25049a 0xb60a1848c8047 0x1a32024c9ad1031) (w 0x146a044c4c507d6 0x84435240ab86ca 0x2a2c04440b58d06 0x22e4517873a81f3)))) (q (q (q (w 0x23dc37289d910f2 0x3f64d1836511ae 0x220b0c3a30f85 0x1b4c1f2822190ca) (w 0x66c512847501f2 0x12c02a83ae849f 0x123c28981b500fa 0xf7c22b882313da)) (q (w 0x125408f872d07c2 0x2064445870107ca 0x93c23a80f90da6 0x3dc05d80e501da) (w 0x2a5c51286970336 0xaae3688088849f 0x11d41bec19b01f1 0x117421986bc8777))) (q (q (w 0x3dc1dd883306ca 0xeee1278a970d2e 0x25416f833102f5 0x1a6c3f581e7013e) (w 0x295c4d6878b036a 0x206424a86d307ca 0x15bc34d43c7849a 0x237c3f543d9918a)) (q (w 0xf1c1ec80050b3e 0x1b4c40c83e5092a 0x1a5c011819b06fa 0xeec1278a97144a) (w 0x7c34d43c7849a 0x116c22e859f118a 0x93c1dd83c708c2 0x8c54b824d0d2e))))))) (q (q (q (q (q (q (w 0xf1e0de89f4849f 0x10428981b51271 0xf7c22b800913da 0x3940c4811f07c2) (w 0x66c07b8a250176 0x6d418a817a87ef 0x27b41a885130496 0x254003859f0456)) (q (w 0xb7434d827b013e 0x1cb42b1849507ee 0x153440c83e50ac2 0x1a5c1be86d30e02) (w 0x66c51289e303ae 0x2a6c0dd81bd152e 0x8c12782f1078e 0x8da011c475049a))) (q (q (w 0xff400441d7850e 0x92e143877b062e 0x15c2127c8b70381 0x114288881512b2) (w 0xa1c114824f02a6 0xa4c16f81e30012 0x87400443f785ba 0x3b4445811f0622)) (q (w 0x79a1fec3190176 0x15141fe82df122a 0xff2214c8530526 0x1e2c54e40e581ca) (w 0x1b4c1f283f50c46 0x70407282d30526 0x1a5c21482ed0672 0x289412683bb0ada)))) (q (q (q (w 0x8c54b819b01ee 0xc6c0da833e81cb 0x115c13b89ed01ef 0x47c02f83e10c46) (w 0x1b4c40c888b07ca 0x1fa169c2f10176 0x17c1ef86230082 0xa4c00486d307ca)) (q (w 0xb7436a81f703e6 0x1a5c1be82d305be 0x289407281bb05e2 0x8e0118a970336) (w 0x1442072c36508b9 0x11d401141f38452 0xb4e2b2878e8047 0xd94376437d89e6))) (q (q (w 0xff64cc867a8777 0x1982214c1b502f5 0x9940dc40238046 0x214c14581c08373) (w 0xfc41f98430886f 0x1b4c40c86d90be6 0xca21f8c4f30aca 0x1ff21f9c8cf09a6)) (q (w 0x18f2218c01d08aa 0x18ea246c1c1063e 0x24ec19f44fb8046 0xbbc43045138366) (w 0x147c0e08865068a 0x232228dc4d10f0a 0x292c0bf45238e0a 0x24058831f0096))))) (q (q (q (q (w 0x2a522b4c1c1036e 0x2ec2b5ca250e0a 0xbbc145869705ba 0x1bd451285690382) (w 0x15a652b84fb0d56 0x15be51286170da5 0x1aac37a8009009a 0x295c0db856904ea)) (q (w 0x91419f404d89f6 0x24393851b0492 0x146e35586f509a2 0xb6a2b4c19d0c45) (w 0x15c6145826314ca 0x1a5c177c2ef0381 0x144c10885708b13 0x12ac34186a50382))) (q (q (w 0x65c2b48a790a36 0x13627d8a25009a 0x298228dca250a45 0xc8c19f45238366) (w 0x9dc29181b70ae3 0x6ec0de851b0052 0x146e06f86970176 0xcfc03d804b0645)) (q (w 0x674311802904ee 0x76416f851b032e 0x2402681bd0376 0x13627d86f50d56) (w 0x47c08980bb1115 0x146e0bf817b00e6 0x125428d80b10381 0xcfc52b84ab1032)))) (q (q (q (w 0xf1c49d81b3078e 0x2894011804d0c76 0x1cc53681128a47 0x34440b45998096) (w 0x1a343f3800901a3 0x125425f881d07ca 0x170c2cc817f02ee 0x188c35580b10aca)) (q (w 0x24ec19f8523033a 0x2894011863b0366 0x12ac0e0804d078e 0x67402683c70c46) (w 0x235404445238a46 0x20644d685650b86 0x148c51286d307ca 0x1a5a2ccc52314f2))) (q (q (w 0x27ec19280bb0ad6 0x2d4259456b8566 0xcfc2b588c28b3f 0x1b4c1f2859f04c6) (w 0xf1c26b89a30386 0x16642918a57036e 0x2894011804d0c76 0x27ba026c52314f2)) (q (w 0x119c34b452381be 0x289c058829e8ad7 0x15ac06f8325022e 0xc415a81188b33) (w 0x11745138361053e 0x45c21c87768233 0x15ac06f832508b6 0x6cc01885028b3f)))))) (q (q (q (q (q (w 0x10540ec852306c2 0x22a422d82df08ba 0x119c53f8a3b01be 0x119c2c4436188c2) (w 0xa42ee45038956 0x1aac004804b0a06 0x6dc2cf81b70dea 0x1184011836109f6)) (q (w 0x22a408c4361809a 0x119c51d80df064a 0x4661e3846114fe 0x167c0db84610b31) (w 0xd8408c863b036e 0x136011804d08c2 0x13cc1fa82690a49 0x7c051869a8233))) (q (q (w 0xc9422e845b05be 0xd9c0f3436181be 0x37c54f845f05be 0xb7c00f81e6878f) (w 0x119c34b80df08ba 0xd842b5450388c2 0x2984004436188c2 0xbd617a802904ee)) (q (w 0x12ac0db86f5086e 0x29e42b74589849a 0x10dc13a833f048e 0x13452b81b70b12) (w 0x15c2123c4fb049a 0x15be0de81bb04ee 0xf1c34b8467048d 0x8f4124850d0a5e)))) (q (q (q (w 0x214c21b8275067e 0x13412685890ade 0x91e52b84fb036e 0xf1e429898113c5) (w 0x8ac01f804302ed 0x143618f80b106a2 0xa413b8a6f06a1 0x6dc255850d078e)) (q (w 0x25e4183435189aa 0x158c432806d093e 0x1534104822b0f0a 0xacc19f87df00ba) (w 0x214c1e3827b037e 0x91c26a83510ade 0x289412684fb036e 0x10da02eca57009a))) (q (q (w 0x1bd417a822b849a 0x1340d98a570956 0x140c1f8424789f6 0x15bc351824d0a4e) (w 0x91c27d8a57036e 0x190217ac04d144a 0xbd40cc864b0f9e 0x8ac13a833f062a)) (q (w 0x6dc2b7885304f6 0x134126824714ae 0x146a115c4fb00ba 0x60c36742479496) (w 0xd8412380b50d06 0xc7c058833f04f2 0x214c1e3827b037e 0x1a9a123c1b3049a))))) (q (q (q (q (w 0x13cc36384dd0a52 0x15942f986050baa 0xc9405d86970896 0x9e638085b905ba) (w 0xa7c16b80ad0225 0x7dc1b086a304f2 0x91c0de89e30386 0x174512824d0366)) (q (w 0x17611584fb009a 0x2ec06f88870d2d 0x12440c83d9092a 0xf1c14485030112) (w 0x159c2b285c310a6 0x178c279852507ca 0xcfc35182630aca 0x15bc42983c70566))) (q (q (w 0x8ac02e8a57036e 0x134512824d09f6 0xbcc31d40498cc2 0x1722011c0230092) (w 0x20a4323404984d2 0x1bfc0e0404d9062 0x15dc01782370012 0x5043fd402f852a)) (q (w 0x22c4004405d843a 0x7640ff84e88457 0x8ec39b87fa846f 0x75c18d833f0382) (w 0x8ac26b8237049a 0x1dfc18d81b3067e 0xfdc30c422b85e6 0x2ec1fa8467036e)))) (q (q (q (w 0x222c4608819067e 0x26b40e08249048a 0x47c02281530a1e 0x92c0048229049e) (w 0x9343bf802f0456 0x8c27d82f30d56 0x2ac30c4237944a 0x8ee3ed88c908ce)) (q (w 0xf940db82750101 0x26b402f88c10476 0x1fec16b803d02a6 0xc64004821d0eaa) (w 0x15944d185c30382 0x8ac11b81d709ae 0x1aac126877f005e 0x289401184fb05e6))) (q (q (w 0x119c38280f883af 0x280c05d80df0d2e 0x8c51281d70376 0x1a5a07cc4fb05e6) (w 0x75e2b285c311e2 0x15ac11bc7170da5 0xc6c0d9833e8477 0x9261148008848f)) (q (w 0x7042f58319067d 0xbcc127c853050e 0xf940414279836e 0x11842cf42898da6) (w 0x9dc01482470512 0xbcc52b81b704f2 0x934512802309f6 0xc6454640f981f2)))))))) (q (q (q (q (q (q (q (w 0x29dc01e807a84f3 0x134c0fb82470ff2 0xbc4e988d30a6e 0x1a843bf80090496) (w 0x65c1798295117a 0xbcc355822a805f 0x92e2b480f88457 0xbc0cc822b0c99)) (q (w 0x8c27d80f9049a 0x8c0cb824e805f 0x91c53c422b849a 0x92c017822b04ee) (w 0x8c27d82f301f2 0x276c40c40238cc2 0x1b5c369402f935a 0xf941f086d681f3))) (q (q (w 0x183c4ed82368457 0x2d413484b28497 0x46430640b58c46 0x124311424f88ea) (w 0x64c073890a8093 0x39e01188850352 0x3e440c81611359 0x704022824081f3)) (q (w 0x78c0ec80090e3e 0x3ac16e82df0516 0x93407c41d9910a 0x8c0ec89db09a2) (w 0x12207cc0e70c1e 0x3e4073860f140a 0x70c05a40498c4a 0x12412580eb05be)))) (q (q (q (w 0x1a0a024c02301ce 0x12602480b580b6 0x242a073c1a91215 0x231c0d480f993fa) (w 0x8da024c0490046 0x126024860f0c4a 0x1d8c4ed8a870fb5 0x15942e180230352)) (q (w 0x8dc12786b68483 0x181c2f382410c1e 0x64a024c0b50092 0x6bc3058885010e) (w 0x9064d6881c810f 0x6440ae85ff0fcd 0x276c01782410c86 0x53451a402f935a))) (q (q (w 0x240c9819105ae 0x13440ec89a303c6 0x78c3e841d9910a 0xd34474424b8012) (w 0xe442da8677089a 0x67c26080a90b86 0x18b4320867f0cf6 0x1a5c4ed802f00b6)) (q (w 0x26b405d80eb023e 0x92c3f881930322 0x21c2b7888503b2 0xbe0248023035e) (w 0x26b440c82410c85 0x67c4f440a993b6 0x18b4320867d0cee 0x276c2a880a900b6))))) (q (q (q (q (w 0xb7c05d80eb0d2e 0x240f387f111ce 0x2214043856f005e 0x1240d78897049a) (w 0x225c07c402f8046 0x21e0118049035e 0x18ec40c819f0c99 0x19ea054c9ad13b6)) (q (w 0x18b4340864101f6 0x26b408f80a900b6 0x1a5c00487f10322 0x207432140a9835e) (w 0x1d8c05440f99032 0x21c0178897116a 0x21d40248023035e 0x27f4004402f8046))) (q (q (w 0x4dc44b80230352 0x1542024c0230352 0x5343184087808a 0x3ee19d802e8153) (w 0x766341805b046d 0xbcc024860f13b6 0x3ec0118763005e 0x2407081928093)) (q (w 0x8c02481af112e 0x2041c2803281c3 0x220c13a803380f6 0xbcc0708191007a) (w 0x6bc44b802f05e2 0x702017c0230092 0x16dc342404984ea 0x20ba070c9af0c42)))) (q (q (q (w 0x9b43a240fb863a 0x4d60d2813483cf 0xc0a120c2c514b1 0x16c182424b80b6) (w 0x9b602d8300849f 0x4ba144c4b707ad 0x69c305412f8972 0x35e04d80d685eb)) (q (w 0x2752180c4b11025 0x16c367430386f2 0xc1e02d85fc860b 0x28fa18ec05b131d) (w 0x12b41bb4351865e 0xdde0d6872a86c3 0x28f21bcc05b1411 0xcb443843c78656))) (q (q (w 0xf5e25b886a865b 0x1eda1b0c19906c1 0xcec14a82dd0316 0x1c743d6800887b3) (w 0x8c0d7806287ef 0xd343a487da886f 0x135c05d82d709de 0xc441498249032a)) (q (w 0x1a5c19b89e1061e 0x6b44ed81af032e 0x926011802f07b2 0x22ea1fbc3f7086d) (w 0xeb421284350692 0x223450080e0884b 0xc441fb80bb135a 0xcdc187829313c2)))))) (q (q (q (q (q (w 0x276c0cb81a9035e 0xbc1ec8249035a 0x38601181950046 0x1a7c41a84050d4d) (w 0x6b40cb869713b6 0x53c4d683d9023e 0x8c0d4802f01c2 0x225c3ae819081c3)) (q (w 0x38401780230493 0x53c4d289aa81c3 0xb74149871f01d6 0x8c19d80eb05be) (w 0x3ac0c980e1005e 0x1d6a1ecc02301c2 0x1bfc1f9830f03c6 0x1fd416e88830632))) (q (q (w 0x38407583d9052a 0x18b2011c023005e 0x20c2017c6150346 0x281416940bf817e) (w 0x78e18d892081c3 0x113447c83530d31 0xa1e143874a87b3 0x75a1f9c4670cf1)) (q (w 0x26416c41d7832e 0xc3c12b822302ae 0x4844084157861a 0x16c34b86610c76) (w 0x16c38085610c9a 0x24fc34142d98d06 0x24fc16c43f780b6 0x75e38281d6886f)))) (q (q (q (w 0x12b631184f30f81 0x18d432480bf0cb5 0xb6a05fc6910cfa 0x9a430e44b190f6) (w 0xd662d2835884d3 0xb5c051889b09bd 0xacc4f1829f0386 0x16c30285d50962)) (q (w 0x1a8c50286830992 0x183214fc6a70d4a 0x2942258c47507ea 0x7e407e44b7837a) (w 0x2ae46b85930156 0x199a07ec26f0ecd 0x74416d40238046 0x12de17884b68973))) (q (q (w 0x13ee18a820904d9 0x18643088a910c19 0x1b4c25483e50dae 0x18da281c7010e5a) (w 0x6b422e863906b6 0x228c26d40eb81d6 0x18dc41884c90176 0x11844ca86270c72)) (q (w 0xd340e1877286b7 0x37c179845d05be 0xecc03083428a1b 0x12c430680131182) (w 0x13240da84db09ba 0x189c31c863706b6 0x111427980eb0a1a 0x11b423a819708c2))))) (q (q (q (q (w 0x175c380856108e2 0x16c30285d50c06 0x3ae14989928027 0x216a1a1c19d0951) (w 0x26144ab435b869a 0x27aa1d9c33d1322 0xb74258c0f10132 0x1df41d982930efe)) (q (w 0xcdc19d833d1322 0x92601182490677 0x9ac137854505b5 0x12e2138c27103ba) (w 0x12c407884370526 0x1f7c19f427184e2 0x9c64a382708527 0x1dfc004815313d5))) (q (q (w 0xa1c0ab443781b6 0x220abc33f086e 0x55c19a82878ef2 0x924138877f01b6) (w 0x24fa06dc0230676 0xcfc139825f03a2 0x8c19d80db04e6 0x55e135854481b7)) (q (w 0x7440ab893f067d 0xcec06d82df05ba 0x95c18640db8046 0x9ac137854505b6) (w 0x36c18d8157867e 0xb4206dc0230676 0xce4178833112a6 0x8c06d824985da)))) (q (q (q (w 0xcd44c8828681b7 0x36c07583b302ae 0x36e01182490046 0x3ae2f384ad0d45) (w 0x98c06d80b50c0e 0x1b5a0abc02304e6 0x2192124c3e510ca 0x8da12bc3a70ee2)) (q (w 0x1a5c05a819708ce 0x8dc00986a284e3 0x36c02d8271032e 0x289c23082368027) (w 0x264400986290012 0x65c138868300b6 0x36c0118157067e 0x10cc35e82aa846f))) (q (q (w 0xd3422e845f08c2 0x2d430285d509be 0xb6412f81c305ae 0x6bc0db86a309e6) (w 0x65c0118237036a 0x8de06d8157067e 0x2d4233819703ad 0x1a0a138c69703af)) (q (w 0x264c00486290026 0xcfc011899104e2 0xb7405d80db02ae 0x25744d64013846e) (w 0x1cb44e784c10112 0x11c05a87010ac2 0x264c004825d0086 0x6bc0db866105b2))))))) (q (q (q (q (q (q (w 0xb7405d8013036a 0x8c4c880db046e 0x4e0ab833f032e 0x97c0e887450381) (w 0xa2c4c882970012 0x22601181570026 0x1b5c1ef804704b9 0x36c0eb423787ca)) (q (w 0xb7405d8157067e 0xba20ebc6970112 0x21bc2e1853b0ba6 0x18b444f84f30e1a) (w 0x9c602d867d0c2a 0x8dc13886250da5 0x75c19289930012 0x36c04482db0386))) (q (q (w 0xcfc0cb80231322 0x702044c01302ae 0xa5c145800903ce 0x1aec36380be83af) (w 0x13042e685c50aea 0x27404c853b13da 0x6dc4ed80f10fee 0x97c0e881d705ba)) (q (w 0x4c04481b5035e 0x55c4c8833f032e 0x159205fc02301b6 0xf8c54085c3016a) (w 0x134c4d6853908ae 0x9741138a0b008e 0xb7405f89930012 0x6dc12f81d103ae)))) (q (q (q (w 0x65c0098089036a 0x8c0ab833f1322 0xfdc11d401381b6 0x24ec4a34089896e) (w 0x36c25b8089024a 0x8c0098335066e 0x8dc37a80088113 0x2d44c886d30a06)) (q (w 0x49434b846701b6 0x4c19a8089066e 0x74449d40898046 0x2244a3825f017f) (w 0x4c19a8337024a 0x36c0ec40898046 0x11d4291863a81e3 0xcdc078815788c2))) (q (q (w 0x4c04482b9096e 0x2d2078c02301b6 0xa5c4c941d781b6 0x75c0ab86d283b3) (w 0x97c0e88237066e 0x3c40ec89910012 0x8c00983350112 0x37c05f82de81e3)) (q (w 0x1d8c07889471506 0x4c19b80230112 0x1b4c01f86168113 0xc0c1b840bf84ba) (w 0xaac12e824307c2 0x119c1fb86d307ca 0xcd44c880db096e 0x1a5c04480230026))))) (q (q (q (q (w 0x2447d87f681bf 0xcdc23380b5017e 0x97c0e886971322 0x4c19a808901be) (w 0xa7a05fc02301b6 0x90c0e040df81b6 0x18a400489930566 0x97c0e8899101be)) (q (w 0x8c0098335017e 0xfc177803281bf 0x76400481e704ba 0x2fc12f81d101be) (w 0x4c19a8991066e 0xc1a019c0890046 0x144c42c86411422 0x11c01f802b0102))) (q (q (w 0x97410487890086 0xcd418a81e7091a 0x70205fc199066e 0x1932068c48d01a2) (w 0x2fc00480d10642 0xcdc09286610332 0x22400983351322 0x8c06d84b70066)) (q (w 0x2fe05f866081a3 0x1bd416089010c79 0x2fc00440df8fee 0x49412f81d101be) (w 0x264419b80db01a2 0x2240118013066a 0xbac26b40138066 0x25cc04d874b0516)))) (q (q (q (w 0x77c39482db0ece 0x188a019c0130046 0x13142e385e71226 0x13c44ec83df0d1a) (w 0x276c3b7891d0456 0x1aac076801d1506 0x3f406d8033118e 0xa2c26b827304c6)) (q (w 0xb6c3b389730e96 0x4c01181df0e52 0x2d431280e08027 0x4c17982e301b6) (w 0x4c19c80230ece 0xf7c12287848027 0x89c1d3825d0a1e 0xe8c251892e8067))) (q (q (w 0x2fe1fc83dc8113 0x34605681b10225 0x1184233845b0d2d 0x37e0d8817681b7) (w 0x3b608b879f0225 0x18a2078c49b0c91 0xf6a07ec2270fbe 0x28429c4125871e)) (q (w 0x17c42524157813e 0x75e19486a083a3 0x76600381530f59 0x77e40f839f0915) (w 0x128a0f3c2411485 0x8ae2f8884f0fca 0x238a11bc46b0c5d 0x1804004423b81c6)))))) (q (q (q (q (q (w 0x90e21087148483 0x22fa122c6950d51 0x88c494427186ce 0xa2e1d783e2850f) (w 0x1a7a14bc70b0011 0xa7e352868d07ae 0x196432a85f90cb9 0x56c09884828557)) (q (w 0xae6074895a8567 0x1292168c2e70b0d 0x1caa16bc345068e 0xf240e841a5834a) (w 0xaca0e8c8a709a2 0x66c54042b38e06 0xb660ad86550c5e 0x16aa16dc3d510b5))) (q (q (w 0x69454242dd82b6 0x223c00482f50c46 0x1c0c43441a58476 0x170c3e481a50cc2) (w 0x744352839105ba 0x1a7c02d8495094e 0x198a0d2c15b0d1a 0x12540d486030b7a)) (q (w 0x198216ec15b00b6 0x213420082dd0566 0x12540d284a705ae 0x6960ad869f00b6) (w 0x2072159c3eb0d0d 0x1a34230805b092a 0xd8c38841a5834a 0x1cb441e863685bb)))) (q (q (q (w 0xb7e0ad87010bf2 0xba60ad89971031 0x116c4b0809b0a71 0xa6c39289f285d7) (w 0x200414a885085db 0x18740e58612852b 0xbc6147895285df 0x2302179c8af11fd)) (q (w 0xbc4187430382b6 0x1c6c2e042f18622 0xca609e8008864b 0x198219dc96309fd) (w 0xdac38c436380da 0xdac0f084ee86e3 0x22bc19482f2873f 0xca603e88c885e7))) (q (q (w 0xdac0f0833b09d9 0xcee341831b05e6 0x11f21b1c3630d19 0x211c22f843b01ba) (w 0x1e841b186668767 0x129c16b833b0d06 0x4e4484433b834a 0xf5e17c824687ab)) (q (w 0x2a2416c819705bd 0xbc4147874b07ae 0x170c241811f061e 0x270430185650b7a) (w 0xc6c26982f303ae 0xd4433541d782b6 0xc3c13d806d141e 0x16f42ae8483023e))))) (q (q (q (w 0xaac33386030c0a 0x1e840eb82951382 0x1a0c25283cb0636 0x100425381a5092a) (w 0x134c2f8884f083e 0x19920ebc15b0676 0x75c34f429580da 0xaae0d2868283af)) (q (w 0xb661e483bd0ec1 0xb7e21a843b1099 0xb5c0e882d9094a 0x44a19dc2ab03ae) (w 0x11f415e801908aa 0x100442685350766 0x59c0b587390906 0xc6c24a830f023e))) (q (q (w 0xca20b3c15b05be 0xecc23e80190366 0x1e84115852f109a 0x1c6c1e583c305be) (w 0x16f40b3831b1162 0x1e8432786670c06 0xb5c16f84a502b6 0x129c15581d703a2)) (q (w 0x56c19d80230676 0x129416c82948033 0xb5c0e8865905be 0x1a1c0eb84a70f42) (w 0x6600c81a50cf6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,1499230),(10,900812294585450633),(12,1094496220117393614),(19,7674638261116055158919),(22,8117553796212875042955),(23,837753103238774817),(25,129206509232267),(36,98967926145169),(38,708167594684214036332414230550),(43,111611974123661),(44,918845935957803149),(45,516155),(46,102815948316811),(49,13825605679),(55,2877899250978227568646),(56,13355924648408021327914),(67,8486466158036507517062),(68,1058470171944542355),(70,34456525915544701768908806),(72,534854176828936409132123234440),(73,8117414157133615882380),(83,102816552321087),(84,8966104026349407748235),(85,1089998118585032911),(90,1523775),(91,121510733349021),(95,932356187030601873),(103,87971601784979),(104,55616380669045303061651592),(107,103366643605651),(109,14094090329),(111,56825306493165181198278796),(112,1035879597247807544),(114,1040450275608486038),(115,87421711696006),(117,233661657120816),(118,455612715245090992391564951686),(120,1035913683048046683),(121,963870386017198219),(123,842274297200484497),(124,62265435778903226459029566),(125,102816485187731),(126,129207784300683),(140,202317052108817),(146,113812741693515),(151,12765628834200420605963),(153,27202970889757340920266758),(154,87421711753363),(155,10671595659),(157,120407261962397),(170,837756402579759239),(171,133605830647955),(172,981886983952629915),(173,95),(176,8670987648569691291822),(177,13208386729564038815782),(178,981886983818403975),(198,87421510402193),(220,1819482840048721960),(227,1612345298024587305),(233,788223404620783751),(236,8929210537655118815371),(239,8634067138824709456011),(241,120409073991837),(242,8523413684433464967302),(243,7896026205551489114135),(244,127008023109782),(249,1058470170803527819),(250,842274846889312426),(253,3394592766715301666838),(272,1058460275534086278),(280,1053944578862850186),(283,927825092095434830),(284,129207314800794),(285,1094493471136538771),(288,1040445877024604298),(289,1094495670428229779),(290,73450766923757856256327884),(291,842274297200484505),(292,129202281078865),(293,1414163272303001626),(295,1414163272302936090),(296,401447),(299,1058459723429658763),(308,1035907085977919535),(310,1414163272303001642),(312,972895730904850567),(316,842274296999182481),(322,1058458625931321514),(323,8486344547104015343750),(324,12322906976431257542726),(325,8634058125027982229642),(329,8670987631525717426336),(331,720663361822539914),(335,12766200861180407021594),(345,119860592590929),(347,1094498968963571893),(348,968372336846889098),(360,571996609763960917596508987414),(361,468426044199125048),(362,47524322875161557932398246693529968662),(363,14832845001),(365,1612345298024783947),(366,968386083560824967),(368,6899906538517589876886),(372,8043465013864300003360),(373,73450582442805770187129014),(374,4381461043096104420541146531512456),(375,8486322008206566809616),(376,8965964399368870363290),(377,8965964399368870273158),(378,87421711687819),(381,101717040799896),(384,193519348686880),(385,50582904094752),(386,423370803921633306),(387,423371354281426970),(398,4746593926611233867846538387513376),(402,73450877460084016599351430),(403,129207314800841),(406,11437373169657520209951),(416,12027736546106740891654),(417,1585318751786754065),(424,93693780387187691532574747),(428,15052930516600733884422),(429,196825936879714),(432,4243160998607302418461),(433,13825720367),(438,8523413693231168536710),(439,8486470663288824971398),(440,1044962121572802695),(443,14429708441),(444,11437499272096421175318),(446,463922444571754552),(451,50179614501320403205255507223513284614),(460,118208238706826),(463,1040455773166362759),(469,71032730812578761746538634),(470,8634062630277010899082),(472,3468397755758845100058),(476,70124486732194071539032209),(477,1040450825364340943),(479,1058472370632253579),(482,130306356682952),(483,1396146124410445865),(490,968376734893449351),(491,842269898684211353),(492,6937153602757642903437406078885910),(504,4206321571250349522976),(505,117660227149882),(509,14027440272),(510,981886983817895994),(519,34457559077345613054541842),(530,599233709255209296722970951818),(532,8117414155484147122321),(536,119310837670039),(552,119311441748175),(590,224306613780509),(591,927843788423381039),(593,129207784677578),(596,1585318751786762257),(597,101166680875153),(599,1540278906819895321),(601,3468267135425726201894),(602,12618090910408166268998),(605,12617969311018801094687),(624,1612398074918617126),(635,129207314800721),(637,1414234198319259698),(642,1914089222441812010),(645,11879571606),(649,828759099734991001),(652,96218878656657),(670,13873626945170107465812),(675,8634062628074900676755),(676,116008611299462),(677,65893947393870761792094364),(678,28991799358),(679,213856219643910),(680,1035945575932575878),(681,216055242899462),(682,218254266155014),(683,213308745809960),(684,222652312666118),(685,224851335921670),(686,3449143),(687,968376734960574611),(688,3514655),(689,3547451),(691,10469253151),(692,9663946783),(693,1753177),(694,13824811039),(697,102815075917963),(698,3547423),(700,10551929453568162258970),(703,164378196393990),(704,3481903),(705,3547439),(706,10604380207),(709,129206509420683),(710,3547447),(711,833253901725696136),(712,4243174508307478405146),(713,1040455773166624934),(714,206715971100697),(715,396364600662482975),(717,3099395317538511470598),(718,1053937981860438171),(720,224306009833544),(726,3514703),(727,3187027),(732,3514711),(733,3383643),(734,3416411),(735,3514715),(736,8633918497494601515146),(741,1058466323049701515),(746,3449191),(747,3416427),(748,1099011914909573335),(750,761196307687768200),(751,3481963),(752,10738720795),(754,1094495120471548039),(756,69823804979453883109982342),(758,3449203),(760,133605831188693),(762,102816082665626),(763,127008023109834),(765,133605831123122),(768,127007553347719),(769,27918057534),(770,28186492990),(771,28454928446),(772,109412145684615),(773,87971601817739),(775,85772108693537),(786,1245273),(789,963870386016215063),(792,1094495120403939478),(798,86871888822305),(802,127005405601927),(822,103365905481785),(837,8633913996085943459883),(839,8043744286519219970071),(841,986376289995866246),(846,11437499272096421175334),(852,1094495120471548102),(854,14832836817),(855,121510599155912),(856,13893189833),(857,118761685925959),(858,1035907085977903135),(859,126454038577241),(860,129206509478033),(861,3449209),(863,1094503917638443206),(864,119311441690777),(866,3800452661533363929113),(868,8486484160886587252763),(870,1058466873409683663),(873,423386748853665824),(875,13825605713),(877,522469239727571000),(878,3481959),(879,34760565381074805980643366),(880,13892149319),(881,968389932254576791),(882,127008761249990),(883,118211393175687),(884,1094495670428688586),(885,1044962121573064870),(886,119311240388806),(887,113813212455110),(888,116562259992721),(889,71334740879533037279838348),(891,129205167055014),(892,91277699689437103546294314),(894,13893156945),(896,28723363902),(899,10738720915),(900,113812943978641),(901,87971601784967),(903,954876934013632657),(905,1058470169796755610),(907,1179729),(908,1044962120431952007),(909,1094477525801844870),(910,986402131471908998),(913,118211527385238),(914,837771247731761298),(917,118208238706841),(918,3514721),(919,102266796490815),(920,120407060603014),(921,792729751819272330),(922,707150362641645626),(924,102814874558598),(926,10671571097),(927,118207567044679),(928,3449175),(929,7896026205551691227270),(931,2892119),(933,12081045679),(934,12081045550),(935,11879653422),(936,213310893555784),(937,1094495670428459155),(938,103366643826827),(939,120409073901718),(942,102815008776326),(943,102815008735371),(944,1062978718233223343),(946,986406526632845459),(948,127008023118031),(949,968390482077540556),(950,990912328639307915),(953,196819494158374),(954,8633787858466026315806),(956,102816149790859),(960,119310904770704),(961,129206173802669),(962,15906513068),(963,14295900304),(965,118211460325511),(966,8486484158686758821927),(968,968361341193633926),(969,118208171532426),(970,73146948904731627220058258),(971,17833685210871661313736710),(972,1918659564040838266886),(973,118208171557011),(974,977380085656101010),(976,12550660253),(977,114363102060679),(978,1053944579131490459),(979,120410684514451),(980,990912328639144095),(981,1040455769877831815),(983,196819494387750),(984,13208332681418425950255),(985,129207784136843),(986,129207314800838),(988,206715098955832),(989,11745411115),(990,11744403495),(991,129205167063215),(994,792729752423358603),(995,986406529451647123),(996,193520221151264),(997,3468397757407911215133),(998,11745444009),(1001,1058466323049865370),(1002,1094495120404332698),(1003,118211594215559),(1004,121510599164104),(1006,96768768565387),(1007,129207784317098),(1008,133605831155922),(1009,1089992620221554834),(1011,114363102093451),(1012,129204361674891),(1014,16443408573),(1015,6383294111765882896523),(1016,120407261962379),(1017,711647909250457630),(1021,102815948423322),(1023,113812742299787),(1025,1094495120471548054),(1027,1094498968963555482),(1028,1058466322915647686),(1029,819750799357165599),(1030,11745443985),(1031,120410617782426),(1036,423388948413792288),(1037,3468402267056396288026),(1038,50583441104958),(1040,986391685037965471),(1041,109412682498185),(1043,120406858768467),(1044,10551947470165694996502),(1045,225331384349031170608812138502),(1046,1040455772629491847),(1049,1040449725517127830),(1050,3394610785512663023642),(1051,87421443252359),(1052,65289410570967669760229521),(1053,118208171548817),(1055,55616491349509745386070151),(1056,1058459725509836934),(1057,10671570977),(1058,3468267139824309649430),(1059,118761685926023),(1060,10671538321),(1061,15975159621249294188566),(1063,133605831114962),(1066,1094503917571178706),(1067,7969898747490334834833),(1069,196819494387782),(1070,27808540869951695685419030),(1073,127008761045158),(1078,1058466873409683661),(1081,8707921672962785788108),(1083,102816283861146),(1084,1040450275608510671),(1086,16443482301),(1087,101166882226237),(1088,118208238706823),(1092,119859249930267),(1093,3468267126628559306774),(1096,1035947225669755014),(1097,8929066404873044705419),(1098,10738720791),(1100,120407194820742),(1102,8929206035155875692742),(1104,103915392925853),(1106,127008761258150),(1109,73146911988722182323912850),(1110,8929066404872709161106),(1112,1058449279075721355),(1113,118207768879242),(1119,972895730300870791),(1124,113260302041135),(1125,990912328638898323),(1126,8929070911221921120426),(1128,6494033124652764766344),(1130,129207314809039),(1131,1044962122311327951),(1132,56825896815999337094086801),(1134,129207784661199),(1136,1094495119531794579),(1138,14564376781),(1139,111611168940171),(1140,932353985255563403),(1141,851282596369686674),(1142,1094477525197996179),(1143,486445940266885152),(1145,1089990971155439762),(1146,1040449725315375251),(1147,127008761389254),(1148,12618090910408166268950),(1150,202317052379184),(1153,972895731106570441),(1154,116009685147786),(1155,8375664079363223412871),(1156,118208171556999),(1158,1094503917571096746),(1159,11745411217),(1160,70730204169238078947467402),(1162,118211392749703),(1163,118211392823431),(1164,1058448728715903115),(1165,1842004685268148230),(1167,102816485294234),(1170,1094503917571219669),(1171,87421510426771),(1172,1035927981598785670),(1173,8671005642625087791238),(1174,124807925784691),(1176,1044962122311000233),(1177,1053962173465280650),(1178,1094478076094881962),(1179,1094478076094660755),(1181,12684951709),(1182,1040428282691272873),(1183,12685107368),(1184,103366643761299),(1185,12416549017),(1186,1040448076048335047),(1187,86871888756769),(1188,127008761233447),(1190,1896072624640639014),(1191,121509928059024),(1192,972895730300936330),(1194,11745411233),(1195,11745444001),(1197,98416425255046),(1198,120410416431258),(1199,70730646787499311108415622),(1200,8966135548799832473746),(1201,15637799081),(1202,85222285721734),(1203,62871706577752443885592712),(1204,120410952958111),(1205,1094498968963571890),(1206,129205167055017),(1207,73450582456316567458594962),(1208,120410617364555),(1210,120410416038027),(1211,96218073194631),(1212,7600896314770914394139),(1213,113261375897744),(1214,986376289995923603),(1215,995415378779332754),(1217,133605830893746),(1218,842269349062525062),(1219,6936818041062713081990),(1220,1094503917571063974),(1221,102816753819818),(1222,10469744731),(1226,85772108242972),(1227,119856968712281),(1229,114363102224523),(1230,224308023312483),(1231,968361891486474387),(1232,73450730012249808406995078),(1233,127008760987814),(1235,968361341193699466),(1236,968361891486384266),(1238,14631010397),(1240,12214329391),(1241,12215238719),(1242,8486321992267675230262),(1243,53199082463666751790989448),(1244,11677458487),(1245,990912328639144093),(1246,96768768680071),(1247,127005338452103),(1248,12215107647),(1249,91819959640199),(1250,15638143144),(1251,1058448728514551943),(1252,13355929156955920621615),(1253,1094503917571219657),(1257,133605830852786),(1259,11745468586),(1260,15638077608),(1261,14362542169),(1262,128648968003659),(1263,963883580156223566),(1266,86871619870750),(1267,1053962173465305226),(1269,6936818041062713122950),(1270,115459191160925),(1271,4381532844222440085561630317002896),(1272,12081045649),(1273,65288783476248604570755208),(1275,126449676312647),(1276,126457662332999),(1279,70730646931632093517660294),(1280,8486466158037581258886),(1282,1884265),(1283,127005338452137),(1287,8486430115490425069607),(1288,981870484633411611),(1289,12987435652987310817312),(1290,711654509138894875),(1291,6862891406993494630427),(1292,93694038682141518159069203),(1293,129207784300714),(1294,1819518574713471015),(1295,968358042658816138),(1296,16443654361),(1297,539805937133561809179447034001),(1299,118761685672083),(1300,3383358),(1301,129207784399023),(1302,1058466873409659027),(1304,8634058125025498710151),(1305,70730646931628243549544618),(1306,8966135553199758000274),(1307,1751930493697449994),(1308,128106997792936),(1312,222654258995218),(1314,8670987648569691422859),(1315,129206173704365),(1318,34760565381074806249078826),(1319,27716730939),(1321,65289705903524282327285908),(1322,11812519982),(1323,9664061471),(1326,7674750846159474008204),(1327,66196547657538609962229900),(1329,55616823422429918951276689),(1331,8154420235271450837128),(1332,1094478076094881946),(1333,111829881506892948957519927),(1336,98967926169768),(1337,837755296490463263),(1338,108203104088588605979025455),(1340,10604478497),(1342,10604380239),(1344,12987435652983955357728),(1345,86871620321313),(1347,10201727009),(1353,779210707002597512),(1356,8966176086145354850458),(1360,423386748786556960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x622011c15b1035 0x56c223416782b6 0x6260ad84c482d7 0x12120d2c15b0981) (w 0x56c24141d182b6 0x8ae0ad848083af 0x12fa14ac15b0985 0x56c22642ab82b6)) (q (w 0xb660ad844e857b 0x121a16fc15b0895 0x56c224432982b6 0xece0ad88188677) (w 0x1b121dec15b0951 0x56c42243cb82b6 0xfde0ad86da87b7 0x18121fcc15b0a99))) (q (q (w 0x56c301443782b6 0x11260ad8700888f 0xc12225c15b0c0d 0x56c445430582b6) (w 0x113e0ad8a4e889b 0x1b7a235c15b0da5 0x56c3e5447d82b6 0x120e0ad8a4c8903)) (q (w 0xec2242c15b0965 0x56c18343b182b6 0x121e0ad8a80860f 0xfc2246c15b0b21) (w 0x56c07043f182b6 0xdf60ad837c81c3 0x1321ecc15b07b1 0x56c16a404d82b6)))) (q (q (q (w 0x129e0ad8a1285ab 0x3e2169c15b05a5 0x56c00940f982b6 0x12a60ad8aa08027) (w 0x11220adc15b0685 0x16e415e43438b7e 0x18ac0f38650895b 0x12c6036866683cf)) (q (w 0x12ce0b38829142d 0x12de112854b0a21 0x168225cc04b02f1 0xe62237c46f08e6) (w 0x126414a43998c16 0x23c2cd43e787ce 0x1cb4155408f885a 0x11ce233842d8892))) (q (q (w 0x47225fc943067d 0x212260c1790d5a 0x5fa261c1150d5a 0x52c48c407580ea) (w 0x136e1088304898b 0x2022281c4750349 0x24a21c0c38106f6 0x1014011450d844a)) (q (w 0x148e20283288a37 0x149611780031401 0x762294c98b1199 0xb3a0ecc22f008e) (w 0x76411645378502 0x8b620281d683b3 0x13602684b30cf5 0x1462057c0af0239))))) (q (q (q (q (w 0xc6c188421b8436 0x146610b89d68967 0x25122a2c5df0895 0x1bc41ef83e1072e) (w 0xfd61fa82948a9b 0x11222b2c3eb0311 0x1674186456f8b5a 0xe441944571861e)) (q (w 0x19ac3398391880a 0xe4432f45778cde 0xe4632a86590cba 0x118e23184650b41) (w 0x23e2232c4690311 0x161e23481890e8e 0xd4c256c4ad0891 0xf841bd86ae8b13))) (q (q (w 0x16e4224437b87be 0x15162a285068b23 0x12d415e868f0cb1 0x4c19b80a6896b) (w 0x131411488aa8b33 0x166e42583f8898b 0x10422cec2810609 0x104615e82d90856)) (q (w 0x20e2215c3a31489 0xe243ec459f8362 0x5da1c4c113022e 0xfac1e545a5827a) (w 0x1d603c80748797 0x18ea03cc1b70109 0x65c0cf8a7912fa 0x253421b45ab8c9a)))) (q (q (q (w 0x196c0cd86348b5b 0x16de234860c8b6b 0x1d041d9882705bd 0xf0402c45c5886e) (w 0xe861d0850e80b3 0xa2a075c0eb0895 0x30415e428b8692 0x7c4aa43c188d2)) (q (w 0x62c4bb89ea8b8f 0x17263bc87328317 0x62e2e483330315 0x29c0c5833701ad) (w 0x171c05340d7858a 0x8944ab418b858a 0x240c589330667 0x6543af814f028e))) (q (q (w 0x2d416280a701ae 0x35e4dc868d0cc2 0x35c0c5c0130ce9 0x21e001808681af) (w 0xb160d782730f89 0x27022e3c4551121 0x35c0c085c98026 0x173637783e281af)) (q (w 0x1bc41f045d38696 0x179e23381a48bb7 0xcfa2f5c79d0235 0x1a4a2fcc27705f2) (w 0x6dc2fc45fd906e 0x17fe19586f88bf3 0xb720efc76d03bd 0xcbc16a42dd868a)))))) (q (q (q (q (q (w 0xd1622284b485ab 0xd8225ac0070989 0x742e3432f865e 0x131643e853486c3) (w 0x1c6432281ff1471 0xdac00445c786d2 0x2a4318845f0292 0x2c453840a98836)) (q (w 0x1ac41e283de8c07 0x181629d83f6878b 0x11aa303c9db08d5 0x276c0c446118dae) (w 0x186628f88728c2f 0x57c0ac803d02fd 0x18cc0cd82e882b3 0x7fc49e42e98cb2))) (q (q (w 0xa6429c46219262 0xe343794629883e 0x18ae4ee869e871b 0xb34046c2a50119) (w 0x9bc4bd42a5859e 0x121c39684488c73 0x1916009872e8c87 0xf2a068c0d301a1)) (q (w 0x5640bd43cb85ce 0x5ae1a9816a82b3 0x124a1b3c3671265 0x137a325c4910fc6) (w 0x72c29083dd069a 0x208a1eec3e50bfe 0x1fe040807f0362 0x137e33880cd0cb5)))) (q (q (q (w 0x18d20fdc0c103f5 0x5ac16f86710182 0x116c4b2848e82d7 0x1ba420d88470752) (w 0x148605685a48753 0x4522d2c02511a1 0x190208dc11b0576 0x284433d8123142a)) (q (w 0x190610883068577 0x2682327c7d50031 0x31c50c465f800a 0x7c40f684dc818f) (w 0x1376268815683e3 0x198e20a847708b5 0x11aa332c9b50ce5 0x8442ff466b88ce))) (q (q (w 0x1a0618b8a688cf3 0xd2a342c3171269 0x232a348c9251396 0x1f4a20cc419016e) (w 0xa1a349c09d0132 0x164416c42878006 0x1084403884e85b3 0x1f84423469582ae)) (q (w 0x1a8600d87aa8d37 0x13fa355c1e110c5 0x652102c38b040a 0x13120eec1dd05c2) (w 0xd942e942e191d6 0x5721c5c879082a 0x131626884dd0f66 0x64c0ca81a902c9))))) (q (q (q (q (w 0x6bc383416581d2 0x286c34284d489bb 0x174e11287bf0e96 0x22357c1af0321) (w 0xcd41dc46bd8296 0x1b0e0a288768773 0x1ed21e9c3d308d5 0x22c19446c5803a)) (q (w 0x11242df812b089a 0xd4c23382bc8117 0xaf617382cc8257 0x1b1e1f180471265) (w 0x1b2e22084350a69 0x1a9a144c56f0511 0x12643a8456f9312 0x267c0044497892e))) (q (q (w 0x1daa367c2f51102 0x65c09d46d18de2 0x1b564b586a68da7 0xf82013c277004d) (w 0x46431a46d98f0e 0x101434b41198c1a 0x14e629c86a68c1b 0x98236dc01d1265)) (q (w 0x23b435346df8fae 0x197e32f86a68ddf 0x14cc2fd87ed126d 0x6922fdc29902ae) (w 0x80c08e46f381b6 0x45a101c20509fe 0x27cc0588385002a 0x2dc0164015837a)))) (q (q (q (w 0x94c2cd402d874a 0xcae195859d0502 0x1a9a1c2c5271199 0xa3c353441b8836) (w 0xa4614886a6851f 0x1a9a29fc53f0d4d 0x14c435345338a66 0x14d629a86a68a63)) (q (w 0x1502268c4d10d4d 0x1c6c35345418a4e 0x135e29384d68b37 0xa72297c52f0d4d) (w 0x149c213429d8a4e 0x105620a86a6884f 0x1a9a20bc4170d4d 0x107c35344218842))) (q (q (w 0xa8629382a0883f 0x1a9a14cc2990d4d 0x149c26a46f58faa 0x1be640386a689ab) (w 0x1a9a37dc84f0d4d 0x149c44e46ff90aa 0x1afe35f86a68e03 0x1a9a2f8c5f10d4d)) (q (w 0x238435346a98d52 0x1c164b786a68e07 0x22b215bc2b70d4d 0x149c449470d8a4e) (w 0x1c5649b86a68e23 0x1a9a38cc5270f29 0x274c353471b9306 0x17962f286a68e3f))))))) (q (q (q (q (q (q (w 0x1a9a2ecc5d90d4d 0x200c353472192c2 0x18c631886a68e4f 0x1a9a394ca350d4d) (w 0x1d4c353472f921a 0x2ae29380aa8e67 0x1a9a39bca990d4d 0x64353415782ae)) (q (w 0xbce17986a68033 0x1a9a175c2eb0d4d 0xbc435346e98dd2 0x91612286a685e3) (w 0x1a9a11dc23b0d4d 0x90c3534325864a 0x76629381d88487 0x14a2212c5270849))) (q (q (w 0x149c1c845298a4e 0x12d629384b48723 0x23ca39dc5271441 0x149c32547458a4e) (w 0xea61d486a68a4f 0x1a9a325c64f0d4d 0x1a0435346298c52 0x1a0634286a68c9f)) (q (w 0x1a9a054c0a90d4d 0x131435346858d22 0xb8617086a6898b 0x1a9a1c5c38b0d4d) (w 0x1a6c35346638cc6 0x1a5634a86a68d23 0x1a9a34dc6cb0d4d 0xf2c34c45fb8bf6)))) (q (q (q (w 0x16ec0eb866f0c66 0x7721e5c4870b86 0xc1b341dd81d2 0x22fc3a287d686cf) (w 0x1a9e00f814f000a 0x118441a83cb0d0d 0x14e44a88401135a 0xc12e830b0d4e)) (q (w 0xddc0ee8197023e 0x7c0f084d307aa 0x24240a783670326 0x3a40c9833d01d2) (w 0xccc074819312aa 0x261a00fc0e90326 0x77600f83370e2a 0x4c0ca87110f25))) (q (q (w 0x1af20eec19103ba 0x7e0ee8147003e 0x2e20eec3430651 0x42c21f816f057e) (w 0x1c5420f845b014a 0x296071855f0532 0x141205cc0031255 0x19f2085c44b0992)) (q (w 0x5f20b7c67f08fa 0x58a0afc09302be 0x29d4334416389e6 0x136a15fc67f0cfa) (w 0x181429a43338502 0x49e093851a866f 0x1ea1a1c59111f1 0x110c1c4436782e2))))) (q (q (q (q (w 0xc7c4f843898692 0x9ec29a407580ea 0xf5620086fa8797 0x191a21fc4d11455) (w 0x60c19545058332 0x26c318455f830a 0x26e38286d502ae 0x11ba0abc53b0795)) (q (w 0x25414e43cb8ab6 0x11be187817b056a 0x181606083430d3d 0x27cc0bc82d70061) (w 0xfc10c81c10162 0x101620284ae8d4f 0x1d7c0a5873d01e5 0x10963d38424895f))) (q (q (w 0x5e22c8c59105bd 0xf8c35ec041008a 0x6c60d884b88d97 0x12e61e780d705b1) (w 0xf3c06b84670b21 0x1c1634b84010176 0x1c1420a84570bb5 0x1d160ce861a8e23)) (q (w 0x27406e884107c5 0x199a3a4c70508ae 0x11323a9c7110b0a 0x35c33087599112) (w 0x1c4454180bb079e 0x1d240778753138e 0x5e2388c09d0026 0x27450f41798366)))) (q (q (q (w 0x265c23547498e0a 0x18ea3a9c3cf01ae 0x8ac23584990796 0x16fc01b87530116) (w 0xf3c06b8449089a 0x1e2c1f2800b0176 0x198422b83e3071e 0x274009874901de)) (q (w 0x18b2045c4010e0a 0x12321e5c6530336 0x18ca24cc6610262 0x56232cc6590336) (w 0x65c17e8499062a 0x77224cc6590c7a 0xf2c18d817b023e 0x35c31e86590932))) (q (q (w 0xe3c0cb8439079e 0x27421a874907c6 0x1c0404580130cea 0x1c14388845308ae) (w 0x1c1422b858b0802 0x22e38284570f6a 0x187a0eec6e30e09 0x10dc2ea805f02c6)) (q (w 0x199c35a880b0396 0x162e3dd85068933 0x4cc2ad849d07e9 0xa0c140858b0c3e) (w 0x17b451485c30a5a 0x4ce22385d7086e 0x1ada23ac4750c6d 0x4cc0c484750992)))))) (q (q (q (q (q (w 0x374541844d006e 0x28a42e180bb0016 0xf3c06b84d70b26 0xf841f286750012) (w 0x10041e780d70932 0xe3c23f8457013a 0x104c1cb834b06e6 0x7741d289050b26)) (q (w 0x106c009808b09ae 0x104c22b85db0e0a 0x1c34329400b8e0a 0x14b428382810412) (w 0x111c3ba85ed0bae 0x194432e865b086e 0xe9448285930016 0x135c0ee838f0912))) (q (q (w 0x10041e780d70836 0x22c3828013013a 0x4ce22b89328017 0x7aa0eec6c704c1) (w 0xf8c023880d0bd2 0x254400d83e10f0e 0x1c0404584d70026 0x2c382845308ae)) (q (w 0xb540d8804c86e7 0x75c19583fc809b 0x19d436582bb0a0a 0xf3c06b804d032e) (w 0x11242b085bf0ffe 0xc07781dd0cce 0x100405d83cf01ae 0x10d421c809d0cc2)))) (q (q (q (w 0x2c22984570e02 0x4c045870506e6 0x115c1458700809b 0x22c0d8c70508a6) (w 0x6c2026c00b009a 0x159a0d8c08b0016 0x1c320ebc1970d96 0x35c226811f008e)) (q (w 0x6c40eb83e3079e 0x1c0421c8435009a 0x114c009809d0176 0x1984382800b08ae) (w 0x1a417782a4809b 0xa1c333880b00be 0xbf401a83cf01ae 0x35c1fc844d0b1a))) (q (q (w 0x14bc18941b1879e 0xe2c023838311ae 0x6c43ff83e107c6 0x198422980bb0bb6) (w 0x1c1422b804d082a 0x35c3ac41b18026 0x2c05d81b1079e 0x2c43a541b18cc2)) (q (w 0xf8c36386bd04ba 0x75c52b866683af 0x22c00586f1128e 0x115c02684150cc2) (w 0x27400180ef0e0a 0x6c600981b1032e 0xe6c0208a5d0695 0x6c41f040418e1e))))) (q (q (q (q (w 0x12920d8c70508ae 0x2c0d883e30736 0x1c1422b804d082a 0x1063788040809b) (w 0x134005808b0265 0x115c474400b8e0a 0x6243a3833a809b 0xd241cb84228117)) (q (w 0x35c4ed85908267 0x1a5c20080bb079e 0x3a404e871c8363 0x1e4c00541d78016) (w 0x14ec2ca811883bb 0x10dc35d84d30a66 0x8aa08cca290bc6 0xb3c3c681cb01e2))) (q (q (w 0x11242df811904f6 0xfd2078c4370aba 0x184c337863f0936 0x199c39680f10233) (w 0xf3c06b89290892 0xf944d6830281e3 0x6bc0d480f10ed2 0x77402280470322)) (q (w 0x100405d83cf01ae 0x1c04074838f0026 0x6c40eb845308ae 0x6bc36c40f18016) (w 0xd241d780450322 0x115c00581d701e2 0xe9c3c940f18362 0x3c600581b101e2)))) (q (q (q (w 0x3c406a809d1081 0x11439e41b18016 0x3c406c8133075e 0x2760d8809d0016) (w 0x3c404e84890e79 0x1a5a04ec3e30016 0x2741a6845705b2 0x100405d83cf01ae)) (q (w 0x35407489da813b 0xf3c06b85910016 0x3a434b84010176 0x3ca078c5490016) (w 0x2740cb8013009a 0x23a2026c00b01e2 0xd3425c4133832e 0x3c420080bb0266))) (q (q (w 0x2c02680d90d2e 0x14dc345400b813a 0x19440e5816f04aa 0x187a026c7f30cb6) (w 0x19d40e5805f08fa 0x10dc2ae804d0d6a 0x266a026c3f90b06 0xc4438c829d002a)) (q (w 0x50407781b30eaa 0xffa00ac31b0006 0x743d185cd13ce 0x1acc026409d8012) (w 0x21e405d809d002a 0x1361e780d70016 0x13404ec0e901cd 0x3c636d8008809b)))))))) (q (q (q (q (q (q (q (w 0x5bc13682810ce9 0xc54137825f0386 0x250c1a6817d0d4e 0x11c10c86c7129e) (w 0x257c0d98209007e 0xc00a80ef1252 0x134333809d01e2 0xf3c06b83f90ac6)) (q (w 0x144a026c00b10f2 0x9cc12f807b03ee 0x8644a1803f0366 0x27402682ea813b) (w 0xa1c494822709a6 0x2c001801310f2 0x115423b86ec809b 0x1ac4016804c813b))) (q (q (w 0x27443c8929008e 0xb600580030026 0x1361d281430925 0x1162078c00b1205) (w 0xb840bb41338016 0x6c60d9801302f2 0x1a6433e81310655 0x1dca0ebc65b0ce2)) (q (w 0x17540eb86750396 0x37a0ebc013086e 0xcfc02583110c06 0x540a085f90e32) (w 0x6cc05d81d70636 0xd341e780d70cce 0x2c0268879005a 0x4c00180f501de)))) (q (q (q (w 0x1bec220817c802b 0xc44269803f0a62 0x13618d81411162 0x2c42a182ed0a69) (w 0x5f40bb844301fe 0x13c01f825683af 0xffc08288d083bb 0x6ec52382850a26)) (q (w 0x6cc3f3804304ae 0x3fc10381c08433 0xc7c3c18331066a 0x77410c81d70362) (w 0x13f402682eb09a6 0xb443c81eb0366 0x2c00980f10006 0x3d40778133002a))) (q (q (w 0x1162016c0130006 0x11425982eb002a 0xb41d384d3008e 0xc07a800b10f2) (w 0x3bc07a809d0026 0x14d200ac0130006 0x640ac88eb0fda 0x22840ac402d8026)) (q (w 0x1f403d83c304ee 0x5040a180510956 0xf34190851c809b 0x1254155409d82b2) (w 0x11243968511013a 0x1b5c1fd864509aa 0xe8426b88f681e3 0x1fa2099c0430792))))) (q (q (q (q (w 0x704464866703aa 0x56404e831f0642 0x118401680f10266 0x10c0a1804500a2) (w 0x6cc02683fb0282 0x10b2016c6c108ee 0x5e424a84610dae 0x6cc0bb831b0c8a)) (q (w 0x1e2022c6c100a2 0xc840e0804504ee 0xb40bb84c1063e 0x42408386c100a2) (w 0x3d421884530206 0x4c00180ef0366 0x232452a402d802a 0xa40fb81fd002a))) (q (q (w 0x116009800301de 0x1aa415085410585 0x1462138018809b 0xb5c009870d0099) (w 0xd1c1bf80570c96 0x6cc0bd81770062 0x13c01f81c10096 0x414022893b02ee)) (q (w 0xc07781b301ea 0xfe01680150026 0xfc08e87ef1285 0x4c00180ef0366) (w 0x12ac4bd403f805a 0x1160d9833f04d6 0x1140e085f90c71 0x40400a81b3067e)))) (q (q (q (w 0xc077803f0162 0xd340b740458026 0x147438f838d0502 0x974113804709a6) (w 0xc8405d8675059e 0x15740fc81c307f6 0x9bc12f81d5086e 0x2c4059817112f6)) (q (w 0x24ec00a802d01fe 0xfc0ba800301de 0xc6c322801311d6 0x24ec0b885dd008a) (w 0x6cc01f80ff008a 0xfe009800301de 0x7dc0fe825912f5 0x5a44a1811d0052))) (q (q (w 0x10c0d983211276 0x17e431c833e808b 0x562026c1b305f2 0x27cc058803105ae) (w 0x97413589430382 0x1344bd81b30006 0x5040218015008a 0x3bc016803f0286)) (q (w 0x1502027c0130006 0x6415082c30882 0xce407f81c102b2 0x6cc040807d04ea) (w 0x504022804d007a 0x54016803f0286 0x4c00180f501de 0x1dc4f981c080af)))))) (q (q (q (q (q (w 0x1e60d9833f0956 0x15c03c81050b1d 0x114026803d0366 0x3bc00a802d007e) (w 0x5602780130006 0x26c431d86050ce9 0xf6158871a805b 0x1a5a01fc0c10579)) (q (w 0x2c072404583d2 0x21f429a404d90f2 0x2dc09f817a809f 0x1e6452834a80af) (w 0x1f6268843f0135 0x702040c4230dfd 0x8944b685f5123e 0x3961d186f4813b))) (q (q (w 0xb7a077c5030c4d 0x1c5c0c4408f811e 0x3fe51485c301e3 0xd341b285970d2d) (w 0x4160cd86608207 0xecc235849b0565 0x1a5c05d81e8820f 0x47609281d08213)) (q (w 0x1722092c0131365 0x16c3418125003e 0x1cf4385889880b7 0x10941d64133835a) (w 0x12bc0a780d7079e 0x16c2e48013016a 0x2d42e4814f013a 0x161c34f4125824a)))) (q (q (q (w 0x49433a863b0182 0x65c0d781ad0dae 0x172434b80b5014e 0x4c06b83cf00b6) (w 0x24fc18e82f080b7 0x13bc0fc812583c2 0x65c06b83cf09ce 0x16c21f81a9035e)) (q (w 0x20aa0b4c013014e 0x23bc34f86230a2a 0xf3c0ea812482df 0x6a40d7819701ae) (w 0x4c053805b087e 0x18ec4d681fa824b 0x14bc41041718cea 0x53c25783ad0b32))) (q (q (w 0x13b41a6817102eb 0x1b5c0d481ad09d2 0x1a5c0d780d7079e 0x29c02d843f003e) (w 0xdb20bcc1250026 0x35c1e784e30d56 0x5ec0ba816882f7 0xf3c21f812502f2)) (q (w 0x16c009801f01ae 0xd540b7885c824b 0x5c423480c1069e 0x19d431d89ad0d4a) (w 0x10fc0bc84f1024a 0x6a40d6819700b6 0x6bc06b83cf0dae 0x4c00f8697014e))))) (q (q (q (q (w 0x1a5c4fb80d680b7 0x5aa092c05b003e 0x276c06b81890e8e 0x53c25783ad0802) (w 0x6b40cb812502e2 0x35c1e786d70352 0x7c34b80a7035e 0x16c2e9805b0026)) (q (w 0x4c4d980131382 0x6b4385405b816a 0x2d602d85ac814f 0x181c30883ed0b6d) (w 0x16c33540d780b6 0x5a602d846a824b 0x19c0b5ca37092d 0x16c23583b307d2))) (q (q (w 0x16c1e984ac82df 0x28740e6855882e3 0x16c066832d059e 0x96c27d833e82eb) (w 0x5ee02d83b282f3 0xfe02d81cb007d 0x116a0c4c05b07ed 0x16c12a41b181a6)) (q (w 0x59e02d8166839b 0xb320ebc05b0595 0x16c16441dd80b6 0x7ee02d82ce83ef) (w 0x28a20fec05b07b5 0x16c40e420780b6 0x89e02d83f88433 0x111a12ac05b086d)))) (q (q (q (w 0x16c224425980b6 0x9ae02d844a84b7 0x11f2136c05b0899 0x16c181426f80b6) (w 0xa2e02d8386850b 0x1212152c05b0905 0x16c1d842b180b6 0xaee02d83f08567)) (q (w 0xdf2070c05b01c1 0x16c16942bd80b6 0x3e602d80f88593 0xb42165c05b0951) (w 0x16c01142cd80b6 0xb3e02d851a8047 0x1622168c05b08e5 0x16c2a242d380b6))) (q (q (w 0xb5e02d85c485ab 0x181a170c05b0959 0x16c30842ed80b6 0x3ae02d80ea85df) (w 0x31a181c05b0c85 0x16c17440c780b6 0xa2602d828885d3 0x49a16cc05b05b1)) (q (w 0x16c085412780b6 0xc7602d83368217 0x3fa190c05b0c09 0x16c1a140ff80b6) (w 0x16e02d8106865b 0x41e0c4815703f9 0x25fa00ac0070029 0xc2a8405180a2))))))) (q (q (q (q (q (q (w 0x10c4944157874a 0x4c1d285f70006 0x22a0c4c3a512ba 0x11ec08d81e708ce) (w 0x100434b833d0e96 0xf0c4a380310916 0xd34358834b0de2 0x3d40a183df07ca)) (q (w 0x1f340098007029a 0x6241f180430fba 0x1e1a045c3a50006 0x1f741ef808b04e6) (w 0x22e1d2895d074a 0x1e1208dc3e50509 0x1ba434d829b037e 0x23541df84d5078a))) (q (q (w 0xe94003842b0a1e 0x25d40a980430026 0x134c04d80868313 0x4c4ba81530312) (w 0x16a428a8394810f 0x19a42ad89c905aa 0x31433286730d16 0xa6e12c85d7019a)) (q (w 0x156c27a835904dd 0xccc33e82bf0396 0x62c06186a504df 0x9b42ea800d0536) (w 0x11fc1e7808704aa 0x22c333811f006a 0x4c4ba81530312 0xd5c00684108537)))) (q (q (q (w 0x1a5c2ab87970b5e 0x9fc11a85b904ce 0x96c158809b054e 0x72c19983050c82) (w 0x197432d86530422 0xa9e269847f0ca2 0x72c137828303f5 0xcac33e867f00d2)) (q (w 0x9542ea82270b1a 0x21c0ab8445030a 0x624153829b0cea 0x199c0098035079e) (w 0x5340a9811f0116 0xcac539403592ea 0x199c0a18153023e 0x1a5c33a80cd0116))) (q (q (w 0x25d41d280350bee 0x1c9429a40878026 0x105c0ef84410712 0x1c4a3863d0a9a) (w 0x17dc3a181530286 0x65c001814d0026 0x25d402183a50e5e 0x21c330408b806a)) (q (w 0x21e4ba814d0116 0x22e4ba814d0cc1 0x53633a80cd04d9 0x1a5c0458087023e) (w 0x25d41d280350bee 0x106c24740358026 0x22e314809a810f 0x55e15e873f0ee5))))) (q (q (q (q (w 0x4961f681250d2d 0x6b4385897d0011 0xb9c3174189806a 0xa0e268871a84df) (w 0x1b3214dc9c30011 0x1c82153c401016e 0x23640e042bf89a2 0x89a182c291013e)) (q (w 0x47c2ce43358b1a 0x23e425e82ce866f 0x5aa0c2c1850306 0x5ae39680670602) (w 0x156a19cc7bf0ccd 0x3420585a10726 0x9b401182b303a2 0x8e12d85bf0246))) (q (q (w 0x28dc0b7846d0ea1 0x29cc329412380ce 0xcee0e581f682df 0xd0e4ca89ad01f1) (w 0x267c31182f51351 0x67c0d181970686 0x65c4b441a3820a 0x772082c1050346)) (q (w 0x89c324858d0396 0xb1447386670bee 0xb9c05d80e30012 0x18f430788811092) (w 0x4c33a819f032e 0x65c1cc41a3820a 0x7a415e865a858b 0xb14173819b13ca)))) (q (q (q (w 0x4c33a81050346 0xbd6487866683d3 0x16d40ee81c30dd5 0xb2415e858d09e2) (w 0x27940f480bb044e 0x68c16282e70336 0x4160098675020a 0x68e009855f0ce9)) (q (w 0x7a600982fb0955 0x199a082c1050c75 0x83c3cc42bd8b8e 0x83c3cb42c58416) (w 0x158c12583070416 0xad43aa420f844e 0x92e18f804b02ee 0x22164c32b093d))) (q (q (w 0x44a17dc0dd002a 0xbe406882fb06ce 0x41413b85f90052 0x1c8c1a5431f832e) (w 0x40403d808300aa 0xcfc0ac80b3021a 0x4062d280088107 0x702195c31f1275)) (q (w 0xcac19f82f7063e 0x2121a1c105032e 0x5dc05b810d0e46 0x40400a814302fa) (w 0xcfc082834300a6 0x215a0bec1970656 0x34c056805708f2 0x65c082832b02fa)))))) (q (q (q (q (q (w 0x284088845a82fb 0x14c0af80df0986 0x1c06980ad0382 0x1bc402a807e81bf) (w 0x167c21a80510696 0x1560ac845b08ba 0x1b0408886ad12cd 0x21202ac15900aa)) (q (w 0x20c0b980510de2 0x2cc087810d08b6 0xcfc17b80df00aa 0xcfc17b80df05f6) (w 0x5f418f8197020a 0x402028c31f1276 0x704029852100ba 0x144123831b05ee))) (q (q (w 0x14618f8197020a 0x92a029c0dd107d 0x2c402980090282 0xc7c0cb804905ee) (w 0x702024c10500a2 0x9d418f804901f6 0xdec00c404980a2 0x5dc04f82c30e76)) (q (w 0x1cc03b80570126 0x34c06881170056 0x1f9c00c402b8162 0x1cec16140198d5a) (w 0x5fc0a180190542 0x54025811702ee 0x2c4029802b0012 0x1240e0801305ee)))) (q (q (q (w 0x9d418f8197020a 0x100429c401980a2 0xc7c49d80188057 0x2ec0ee401994f2) (w 0x251a024c1cb02ae 0x674330404b8e62 0x1cac00c80518c46 0xf7a00cc197020a)) (q (w 0x34c32f40538de2 0x15e0d386ce80ab 0x1ce22e845108bd 0xc30083691221) (w 0x1fe005819280ef 0xb5a041c46702f5 0x38c22d4085823e 0xa040fd4093883a))) (q (q (w 0x7bc0f681cc813f 0x34e4b6866681a3 0x199a06fc5190ccd 0x17d433340e3842e) (w 0x406355866681f7 0x23a04ec09d0ccd 0xdd40088037076e 0xb84136817b0b72)) (q (w 0x1a1a008c16904b6 0x15f2047c32d07b2 0x154a082c1cf0ab2 0xb940e7857b00ce) (w 0x1634140837903f6 0x33404f4067844e 0x4362bc8576813f 0x19d2087c2bb0ce1))))) (q (q (q (q (w 0x9ec0154111819a 0x156c2e8402b85b2 0x9743334143899e 0xa141e881d082af) (w 0x19a4180812282b3 0x48e12d872d07ce 0x9b40ac816b0ce9 0x1341f9415984b6)) (q (w 0x334022415f88c2 0x1c2437240458176 0x15fc10a41738206 0x173c035855882fb) (w 0x123c200852d0996 0x2fa0bfc501092a 0x252404f40bf86be 0x125408f8086834f))) (q (q (w 0x1e8a0e6c17b04da 0x18c434b41cf87ca 0x119c042826c83a3 0x7be34b80cd010b) (w 0x96c2df813102b1 0x496092862282b3 0x74605d80cd03a1 0x1ae431a86630da1)) (q (w 0x2ec338861d017a 0x118424a83a8842b 0x28da10bc5650f92 0x474168412f825e) (w 0x91e1f58676823b 0x412125c4a30921 0x2224136410583da 0x5660ac869e8543)))) (q (q (q (w 0x19da170c68d0026 0xa84170867b0246 0x9cc53e41238026 0x6042ce820904ba) (w 0x1a0c03681870cce 0x1ac09480668543 0x1a0c26c826d00da 0xb2a033c68d0542)) (q (w 0x48c05d872708c2 0x1a34066869700ce 0x1f400a83ac80d7 0x1f6009841b0c62) (w 0x1f434b846702e1 0x9b408f81210c9a 0xfca03ec1230302 0x5a408f8495010e))) (q (q (w 0x1f4123826d050a 0x1ac03384b10246 0x1184250824480fb 0x106c0e68087101e) (w 0x47c4bc80850d2e 0x1ac03e818104da 0x7ea033c12300ce 0xa041bc8129020a)) (q (w 0x19e033818a80d7 0xf940b44045808a 0xd94230807d87c2 0x119c0084085809a) (w 0x19c04280118d2e 0x40c03e4045808a 0x62a03ec56b00cf 0x156c4ce4045808a))))))))) (q (q (q (q (q (q (q (q (w 0xc2042c21105aa 0xcc435f830506be 0x45c10282010506 0xc605681b3022a) (w 0x14e2082c8e50d09 0xb3208ac00b12b6 0x2b41014117869a 0x2423089db0646)) (q (w 0x7fc1b48103067e 0x268c27781bd0376 0x640cb88a509d2 0x2b600980450cea) (w 0x27c1bc81c305c6 0x9542ae84d7019a 0x11433a80190d2e 0x48e01a86830026))) (q (q (w 0x69a0b8c4670205 0x57c19641bd89ae 0x5c40de81cd8cf6 0x1a5c12a855d019a) (w 0x4c02286750032 0xb1419b41238246 0x100420482ad0fa6 0x14b429581c9038a)) (q (w 0x7f42ae85ed013e 0x6f6066828104aa 0x19d40af81030f69 0x6434b81bd02bf) (w 0x4c0b084c70cea 0x48e0918667008a 0x1a5c12a855d034d 0x4c02286750032)))) (q (q (q (w 0x7340d18044834f 0x1a5c0098675019a 0x199c09180450032 0x1f4c487804a8247) (w 0x131c26b852d0802 0x27c0e185c7015a 0x7f42ae85ed05c6 0x3340c0828104aa)) (q (w 0x6434b80130cea 0x12e01a8123008a 0x9cc52f823104b9 0x20b430a87350a9a) (w 0xf2c0b7819d09ae 0x604009804b02be 0x11fc0918045032e 0x25c529404b806a))) (q (q (w 0x2fc3e988091506 0x2dc09f835f0702 0x25e34983a3032e 0x131c056ca6b0d3d) (w 0x5c42f681cd034e 0x4c33a80cd04aa 0x12c02280190d2e 0x6040c182c88097)) (q (w 0x1a5c0098675019a 0x12e02580450032 0x5e405fc27300a1 0x158c171809f0386) (w 0x95411381fd0aba 0x3340cb81810502 0x6434b80130cea 0x12c33380450d06))))) (q (q (q (q (w 0x23440b684be8097 0x18ea03dc02500f6 0x41e4ed810705ce 0x41c059807500f5) (w 0x106424780090c02 0x15341a384170942 0x12c01a80cd032e 0x11433a80190d2e)) (q (w 0x159c02240758026 0x1ec03a805080f7 0x118a03ac0450302 0xf8c4e48103076a) (w 0x2142e7838f099a 0x136c13f8a410ab6 0x1a412c85d709b2 0x4c43a2407b80ca))) (q (q (w 0x1a940c1807a8167 0x1ee33a80190d2e 0x15a4268846702e5 0x4c33a866700f6) (w 0x12c02280190d2e 0xd34272802a80f7 0x9740e186c703f6 0x9542ae827304be)) (q (w 0x19d4066818100a2 0x11400c86970026 0xae03a804b00f6 0xa4419f82c10a65) (w 0x86c0ea81c1007a 0xf6268827304be 0xf45418031128d 0x20b40048115020a)))) (q (q (q (w 0x1ec01584d101fa 0x11400c81970302 0xae333856d0096 0x7ec17181c302f1) (w 0x158c12a855d03fa 0xb8c43f4031844e 0x8240ee824f007b 0x65c12f825d0386)) (q (w 0x158c12a855d019a 0x19d400c8697044e 0x2fc0c1804b8026 0x1a0c01580450302) (w 0x11617181fc8057 0xd44028c1cb0d45 0x157433a82810666 0x1a94009802b04aa))) (q (q (w 0xd440368a0e80eb 0x2fe3c6835080f7 0x99c132879703f5 0x4b435186790396) (w 0x160c12a855d0d4a 0x1a42bc80cd044e 0x40e333825b0ac2 0x41613382650f2d)) (q (w 0x26c34b81030315 0x4c269866700ea 0x19b40ee41038056 0x45633c81cb04c6) (w 0x60c32083150d46 0x89c2c182550aba 0x48e0098675032e 0x21420883410729)))))) (q (q (q (q (q (w 0x4542d885a70b46 0xc5400085550aa6 0x1904034806504fe 0x3340c1806d09b6) (w 0x160c08181970cea 0x95411385b90aba 0x11fc04d869704b6 0x1a9401584d30026)) (q (w 0xac203ac66700ea 0xb1c0328211020a 0x222413684db0192 0x1d433386a50316) (w 0x19d4066812280eb 0x199c03a80190d2e 0x1d6352802b0026 0x1032042c02b0d45))) (q (q (w 0x40e296852b085e 0x246c2d980850992 0x9542f680cd0192 0x48e14081290262) (w 0x287428b820d0215 0x156403584c90a56 0x48c1bc81fb001e 0x9542f6855d049a)) (q (w 0x3e1408129025a 0x4c007809b03dd 0x62c03a86a509a6 0x1a8a007c8890056) (w 0x16c4081806b8992 0xa042ce82130002 0x17b4009847f0136 0x155a000c69704aa)))) (q (q (q (w 0x14ac51b82af038e 0x167426482330426 0x17b42ea848d0502 0x1d42081c26d04aa) (w 0x11c4236840f025e 0x40c34f82b30576 0x15842bc85bf0d4a 0x1a8c13680c304b6)) (q (w 0x9b406180c90002 0x1a94269800f0af2 0xac0c5825b0ac2 0x8341c782a48003) (w 0x14ac20081750926 0x1a5c14084c90a5a 0x47c00986750032 0xf52007c129025a))) (q (q (w 0x1a5c2b584bb0df2 0x3c00986750032 0x96c2dc86a509a6 0x412a85ed0aba) (w 0x2224042811f0056 0x16743de809e801f 0x188a042c2550aba 0x12e0ce804b04e6)) (q (w 0x603a8001001e 0xe8c344817f0f91 0x47c26a82810496 0x81c2e18129025a) (w 0x1a22007c2550bda 0x170c0f780e5042e 0xac0098671040e 0x4c338811f001e))))) (q (q (q (q (w 0x3e000802b0d92 0x94448786d711f9 0x178c0c381fb0386 0xa0412a855d089e) (w 0x47c12583a3001e 0x2224000802b09aa 0x22007c0130cea 0x2dc18182dd00aa)) (q (w 0x21c3268015092a 0x7bc0c080e50c62 0x48408f88890056 0x4c33a8001001e) (w 0xe4119817c801f 0x34246859d0186 0x934007826d0cea 0x3600980010a02))) (q (q (w 0x1b3428486df06dd 0x11840bd84950dd2 0x5604d841b0e4e 0x2ec00a81110d2d) (w 0xac009800d04da 0x2200ac001001e 0x36c48a8033083e 0x9b405d82bb0d1a)) (q (w 0x33434b81590d46 0x4006826d002a 0x62c007802b0026 0x1b450781fa801b) (w 0x13540b0807a801f 0x9542ae82810002 0x4c015800d0cce 0xaa41e38556802b)))) (q (q (q (w 0x1941058a370d3a 0x1b4246859d141e 0x4c0b0800f002a 0x9542ae86670002) (w 0xa0401584d5001a 0x4c09880be802b 0xac12a855d0cce 0xf1c16240338502)) (q (w 0x324129869d0552 0x9b4246859d0186 0x199c14080150066 0x5600682550aba) (w 0xce17f81050bfd 0x1a411c800f0d12 0x47c09681d100da 0x89c2c182550aba))) (q (q (w 0x21b4360862e801f 0x11840bd84950d9a 0x2f434b87270836 0x1b413685790176) (w 0x3e12d8561001e 0x61c0fd80690065 0x4c409686c90f1a 0x160c12a855d0026)) (q (w 0x1eba019c02b044e 0x9542ea8689141e 0x72c270403980da 0x50c01c821500e6) (w 0x30c06480650d2e 0x17c13685790176 0x4c00a800f0066 0x158433380010a02))))))) (q (q (q (q (q (q (w 0x3412a85d504b6 0x1a5a006c18b0056 0x119c2cb801913f2 0x19d4007c0190d2e) (w 0xa9c16c40158026 0x1ed42a8834d02aa 0x541d18239064e 0x6434b80cd0302)) (q (w 0xac00680130cea 0x60c00640158002 0x31c0a187ae8067 0x15740098689141e) (w 0x1a403682550baa 0x9cc059403980ca 0x68c33380850062 0x1a5c06681970502))) (q (q (w 0x3400c80150cea 0xf40ee40318026 0x97c10481c3060e 0xf612a855d04ba) (w 0x17bc24b84f90a79 0x100c08e8a410a9e 0x165c16f834d080e 0x81c2f9869908ce)) (q (w 0x1a412d85bf0b72 0x6434b80cd00ca 0xa2a02ac0130cea 0x7c41078797046a) (w 0x774063827d0286 0x19402a81cb03f6 0x12c333803900d2 0x17542c180310066)))) (q (q (q (w 0x140412a82270aba 0x1a5c066802b0002 0x5400986750032 0x772000c683001a) (w 0x72c03481fb011a 0x15d42c68167006e 0x9bc11b87b8801b 0x64433040158d12)) (q (w 0x1982015c001023e 0x7400440318002 0xc442486930f6a 0xb8c1494033806a) (w 0x16741bc83150412 0xf201bc4d5091a 0x35430b403984e6 0xf940ae800900ae))) (q (q (w 0xf604c83e111d2 0xf41a687b10d45 0x1c8426380390cce 0x1cb40098683006e) (w 0x1754113858d04b6 0x2ec019802b04aa 0x64442480990016 0x102434b40378062)) (q (w 0x2429682c502ca 0x9d43ef8257098e 0xaa40f6833f0392 0xc540fd820905c6) (w 0xa042ce83790cce 0xafc3418039091a 0x2ec0058099006e 0xcc01888490322))))) (q (q (q (q (w 0x17b4113858d0026 0xc72019c02b04aa 0x18ec3c989db05ce 0xccc26d827b0312) (w 0x2c34180390cce 0xd401888490176 0xde01986a50056 0x4dc34b89ad0bcd)) (q (w 0x1dc1c780090bee 0x1c8426384d305aa 0xe433383330422 0x2ec00587070d06) (w 0x1a9401b86611092 0x4009802b0066 0x63a015c25b0e5a 0x1e92019c1490d26))) (q (q (w 0xde0c887070536 0x18b434b86fd08c9 0x1c2c0c9801d01d2 0x1784199403d9132) (w 0x1cb401e81908097 0x22540fd403d84b6 0x17e2b580fe80ab 0x6445198043006d)) (q (w 0x1964d6811a8087 0x64401b81370fce 0x23a43c8845e80d3 0xd940b283bb0866) (w 0x1b140c94073809a 0xce01a80330012 0x1a9401ec04b0079 0x1a5403f872080eb)))) (q (q (q (w 0x199c00984d300ea 0x198401a8033006e 0xf433340758002 0x269a01ec035006e) (w 0x1ee01a80a90eca 0xf9424a82430481 0x1a5c233816902f6 0x1a9403a803d00f6)) (q (w 0xd400086610066 0x1c1c07e80088067 0x199c0288054807b 0x89c2c68165007a) (w 0xa0426a80010cc2 0x118407f403d8d06 0x2201ec03d009a 0x193203ac7070172))) (q (q (w 0x2409b82490902 0x1ee07f84610476 0x186c1de872b132d 0x594341803d00f6) (w 0x412d872d0cc2 0x118403f82ea807b 0x12c03984d301fe 0xf435280690cce)) (q (w 0x4c341866100be 0x19d4019802b0002 0x119c165402b8026 0xf634b80338d1a) (w 0x12e015803112d2 0x1a7c24380571319 0x1cb40c980d9094e 0x4015866104b6)))))) (q (q (q (q (q (w 0x6015803d0096 0xa12015c6a10325 0x15e4d6804b8e2e 0x17e230804d0d6d) (w 0x24c034c2710011 0x11840784073806a 0x1ce12d872d00e6 0x15c039871705d9)) (q (w 0xc40d481af035a 0x189417740578002 0x401881af035a 0x13dc4d6400180ae) (w 0x96c39681a502d2 0x18ec202869e80af 0xbbc06b89de80e7 0x10044b882d480f7))) (q (q (w 0x21612a85ed0a5a 0x199a02fc05f13b5 0xfbc144408784e6 0x188c34689f90d3e) (w 0x24e12681ea811b 0x199a04dc2250ccd 0x934117409f83c2 0x2ce13086668153)) (q (w 0x199a05cc2230ccd 0x1de433340bf83aa 0x3263e68666818f 0x199a06bc7610ccd) (w 0x9340f240d9920e 0x39612685e881b7 0x199a074c1d30ccd 0x1bdc33340f18756)))) (q (q (q (w 0x3fe4f5866681fb 0x199a081c7c50ccd 0x26f4333410592c6 0x4460fa86668217) (w 0x199a08dc9570ccd 0xbc4333411d85e6 0x48e12685c08243 0x199a094c24d0649)) (q (w 0xdc4333412d873e 0x4c61268524825f 0x199a09fc24d03b1 0x9342b84143896e) (w 0x5564df86668293 0x199a0acc6210ccd 0xa1c333415f9466 0x596515866682c3))) (q (q (w 0x199a0b6c9c70ccd 0x7c333416f930a 0x5c62868666803f 0x199a0b9ca070ccd) (w 0x1d43334037806e 0x10e021866680eb 0x1a5a01cc0390ccd 0x167439041758032)) (q (w 0xf8c01782090a12 0x6c00e82f50166 0x1d40c9811f0e16 0x4c0c8870700fe) (w 0x6e0188001032e 0x152017c13501cd 0x16340cb86830502 0x1560e58001044e))))) (q (q (q (q (w 0x1c8426384f30169 0x4c42487070016 0x40cb80550396 0x188a00dc0310036) (w 0x1c2c01740558342 0x1543268a87005f 0x40cb80310036 0x119c169401b8d46)) (q (w 0x5d40cb81930176 0x17541a9877280ab 0x72c0ba82550d1a 0xc402a868c80ff) (w 0x6e351801b0002 0x64c31680d51131 0x19dc1a983c10322 0x10c01a803680ab))) (q (q (w 0x10e02a867c806f 0x47c0c980bb0071 0xa5c30740398322 0x10c01c813b032e) (w 0x5d42a3825b0b72 0x1fc400d8013006e 0xe600081970062 0xbd426e81030535)) (q (w 0xdc01c808d010e 0x40ba81970026 0xde00d86a50062 0x2ec32083150229) (w 0x160c0c88193023e 0x1a0c35182270b1a 0xc400d86a5006e 0xc8200dc001032e)))) (q (q (q (w 0x1dc004403788d2 0xe60c888490132 0x212404c87e702b9 0x17f431140438322) (w 0x1560cb85ab0c76 0x152046c9db01f1 0x1b4c326819f0342 0x2d6018800100ab)) (q (w 0xf02015c02b0011 0x18ec26880c1022e 0x13140c8407380e6 0xbc32689ad024e) (w 0x65c34f856b00e6 0x1a0c018801b0032 0x40ba82550e82 0x2a1a039c6a5016a))) (q (q (w 0x65c09b802f0072 0x188c1f28042805f 0x19344d681a105a2 0xc400d8197005e) (w 0x5d405a80730a02 0x4d4015402f8002 0xdc056863b098e 0x35420081068057)) (q (w 0x47c05d80090652 0x6440c987070056 0x17b434f868d0c56 0x140412c85bd04aa) (w 0x6c0cb801902ea 0xbc03986830062 0x65c3058001016a 0x86200dc0010062)))))))) (q (q (q (q (q (q (q (w 0x6c4d6868d08ce 0x40ba80b5005e 0x70c05940018316 0xae04b8a2c8037) (w 0x3ca017c3a30a4d 0x108429c40318356 0x10e1dd804c8073 0x23a039c9ad0509)) (q (w 0x2047c25b0b72 0x5c4000409785fa 0x426a8164815b 0x30606481c0816b) (w 0x404d80df0d02 0x27400040c9816a 0x6e00d8162813b 0x216a035c06b0109))) (q (q (w 0x1b7426482d50dc2 0x1a94351820904d6 0x3560cc8660810b 0x132434682db05a9) (w 0x1a94351826b0dba 0x216042820901cf 0x1b7400dc01b0d45 0x78c00040f984d6)) (q (w 0x21407c86a48207 0x1d340ab40858192 0x41e146800081f3 0x208ac28f0001) (w 0x87c0004117862e 0x4d61148000824f 0x204dc09b0001 0x54c00041378b36)))) (q (q (q (w 0x5460a880008277 0x20a2c1450001 0x52c000414f829e 0x54e18580008297) (w 0x20a0c1410001 0x51c00041398272 0x57618d8000828f 0x209ec13d0001)) (q (w 0xc440004163861a 0x5e6187800082e3 0x20bec3130001 0x2e400040e381c6) (w 0x5fe18c80008173 0x20c0c2990001 0xc240004183843a 0x62e3ae80008313))) (q (q (w 0x2063c0c70001 0x1c0c000418f9162 0x35e06b8000833f 0x206cc0d90001) (w 0x250400041a38dde 0x6a63898000834f 0x20d5c7150001 0x3c400041bd8ff6)) (q (w 0x3f607e800081e3 0x207dc0fb0001 0x262c00041c39376 0x3fe07f8000838b) (w 0x20e3c5cb0001 0x24fc00041c98a96 0x4460888000839b 0x20e8c7330001))))) (q (q (q (q (w 0x9e400040f781ee 0x7563af800083a7 0x208ec11d0001 0x48400041d98e72) (w 0x7761eb80008243 0x20f0c7a10001 0x4a400041238246 0x78e0f980008253)) (q (w 0x20f2c5290001 0x50c00041eb870a 0x7b63d480008287 0x20f7c4b30001) (w 0x52400041f190ee 0x7ce19c80008293 0x2069c0d30001 0x12d400040df81be))) (q (q (w 0x7f6386800083eb 0x20ffc6290001 0x1a0400042018c9e 0x5860b080008407) (w 0x20b2c1650001 0x5b4000420b8d86 0x8362fd800082db 0x2107c91f0001)) (q (w 0x5bc00042118eae 0x84e237800082df 0x2052c0a50001 0x15cc000401f803e) (w 0x85e3e38000842b 0x32000c05d0001 0x3ec060400d812e 0x1d34085405d841e)))) (q (q (q (w 0x57408e82010242 0x4dc01c4097828a 0x7043a7810b02de 0xe605c80e30402) (w 0x1a5c33a85790cc1 0xe408f81530daa 0x32426982270aea 0x1a4400440c1810a)) (q (w 0x3e2045c41b0116 0x30404280f98406 0x150c2f881de8183 0xadc2ec841b0116) (w 0x21404b8a7881f7 0x1a32042c0130182 0x28c452a4097824a 0x11c423680228183))) (q (q (w 0x26b4326817b0d3e 0x1c5a011c66102ba 0x3840b482e301ee 0x1bca070c1dd0c4a) (w 0x28c0e080e1135a 0x3040b780ff020e 0x2e407182070b86 0x28e26a816502f2)) (q (w 0x28c131808701d5 0x59404286a50046 0xd34499402389aa 0x8c0ba8467068a) (w 0x2e4042825b0b72 0x129a011c4d502ca 0x39a051c1b3036a 0x82401184d502ca)))))) (q (q (q (q (q (w 0x59400d86a48047 0x6e13586dd09aa 0x6a070c1ef0c99 0x7fc4ff40238046) (w 0x7043a780c102de 0x38c0b080850402 0x174011809b09a6 0x1d3408581c081cf)) (q (w 0x5bc07180eb8402 0x8c019869703fe 0xce073809b09a6 0x3fe3a781dd0c99) (w 0x16d40f3812b0029 0x5633a81750032 0x38c10080ff0381 0x16e401980d5002a))) (q (q (w 0x8c103825b0be6 0x31c004401581ce 0x70414286d701d2 0x7bc0de874d135a) (w 0x83c0d180e7010a 0x382011c023002a 0x5600a802301aa 0x1a8c264835b1265)) (q (w 0x1a940b0826b0dba 0x5ba011c0850136 0x43a019c1ff122a 0xcc34b8467019a) (w 0x26c269826d0176 0x8c00a811f0cc2 0x165c1a686c68047 0x5d423386610136)))) (q (q (q (w 0x8e04280230cea 0x6e01180f90036 0xa7a011c7b301e1 0x16fc34f868d02d6) (w 0x198433a826d04b6 0x5408f80850192 0x3c33040158036 0x3e00d80150cea)) (q (w 0x26c0b681c50225 0x16fc291868e802b 0x6e34b825b04da 0x156c159846302b5) (w 0x1a3c06280cb00de 0x1a5c00d81670076 0x81c2e182270aea 0x3e009800e8037))) (q (q (w 0x53c16b81ad13b5 0x1a5c0ca81910176 0x210c007801f029e 0x142a019c00f029e) (w 0x24cc4ff80c1003a 0x7c01980b502c2 0x7c01e403b801e 0xee007803b00df)) (q (w 0x584499860913fd 0x7540044085803e 0x18ec05d870b019e 0x1a5c33a8037011e) (w 0x7c05a8197010a 0x7c01d869708ce 0x172019c00f0066 0x53c04e84d30072))))) (q (q (q (q (w 0x1ca201bc00f0066 0x65400284d302a6 0x24cc00f89ff003a 0xdc064816102be) (w 0x3c037800f0066 0xe64ed817a8067 0xee00788430065 0x1be042816d00e9)) (q (w 0x23203ac16d0159 0x16fc14f40858e16 0x4e44d6811f04b6 0xec0c9806f00ea) (w 0x3c0198197006e 0x5c07e400f8026 0xce0de81c0802f 0xde0a8813b0011))) (q (q (w 0x70405f874f14a9 0x3c07181170077 0x41427f406f82f2 0xda41f084eb0706) (w 0x4040b74075813e 0x27626b800f011f 0xea037c06f02f9 0x26c04e403b820e)) (q (w 0x3c03780e30076 0xec07581368077 0xee03780b901c6 0x1b5c14a80a31359) (w 0xee01d805c80df 0x74202ec1730399 0x1982027c421009e 0x5bc0a883cf0036)))) (q (q (q (w 0x135c00780ab00ea 0x6e01d811f0136 0x135c0078151011d 0x27604d803b011f) (w 0x193422d846100b5 0x26409e805b8142 0xec007812d02de 0x27404d801b09ae)) (q (w 0x1a5c08683908147 0x15842df809d0146 0xec08f801b04b6 0x4f453c401b8136) (w 0x135c007807502de 0x26c04740758136 0x250c04380f6811f 0x61432686330c36))) (q (q (w 0x38c06a819d0336 0x16fc047839102ea 0x5d403a825b0b72 0x26c01d811f0036) (w 0x1a5c4d680828037 0x5bc08e815111ea 0x6c01d8189057a 0x4144e24075801e)) (q (w 0x82047c5e5025e 0x5ba010c26d0176 0x23e0078151011e 0xdac10280210cc1) (w 0x16a010c09f025e 0x840b7811d0132 0xec0c4811f011e 0xf400d8075001e))))))) (q (q (q (q (q (w 0x47453c402180ea 0x29e201ec00f057a 0x1c430d405b828a 0x1a3403086a505ea) (w 0x474394809f098e 0x3c0c48209027a 0x54c13585df0032 0x62401e86610136)) (q (w 0x8453c803b00b6 0x24b41f1401b8036 0x1740a181c90166 0x3c0aa803703b2) (w 0xea010c01b0076 0x6c0078155006e 0x37c08b81c0806f 0x79a02dc0d3007b))) (q (q (w 0x9b405d845f01da 0x109c043811b0cc2 0x35c496851f0692 0x7240df82b501fa) (w 0x7ac0b181a703ca 0x764069805b03e6 0xdc011801b023e 0x3c0aa803b0042)) (q (w 0x53433040218036 0x47c00780ab0d2e 0x8e01084d70076 0x5a417b846113dd) (w 0x1d3403786d7094e 0x2ec12d872d010e 0x1a5c059815702b2 0x47c007826d021a)))) (q (q (q (w 0xdc26b801b0076 0x8c12d85bf0ac2 0x52010c6610042 0x2a0c4a381d9002e) (w 0xcfc0b18087056a 0x37c0e08111007a 0xec0cb800f02e6 0x76200ac0210036)) (q (w 0x135c53c800f0202 0x3e401d80150042 0x65200ac0130036 0x26b4042400b8016) (w 0x40406c801f067a 0x51c0048155057a 0xec0a781390296 0x265a007c015001e))) (q (q (w 0xa140b489950936 0x1640138584802b 0x66414283e507be 0x7043268661135a) (w 0x49c46e81f10012 0xa7400784d5026a 0xd400c8064802f 0x5fc09181311336)) (q (w 0x5c00dc17902ba 0x24200bc00f053a 0x250c01481b7015e 0x66402b84610c4a) (w 0x57409381c10cc2 0x8aa00fc15d0c9a 0xba41c78a270c1a 0x288c24a84a30876))))) (q (w 0x16fc26a81b50852 0x49c0e085f904b6 0xba2010c179012a 0x26b431e80ef065e) (w 0x96c39680210c9a 0x7c09381c10bf2 0x7e2c284d50112 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11611119755),(5,116012369567898),(6,1072090532207275337998464704534),(7,46),(8,117649891909654),(9,183),(10,981870490874937376),(11,4665466771028914735476246955835507),(12,1761313),(13,70730646882072703991496751),(15,39050737842952327886275059006682587183),(21,581901642010817710317032857633),(22,65893172468450491483480111),(23,71032472540147878844317811),(24,64684246689392452439253131),(25,98967456383130),(26,14698537099),(28,117657945473056),(31,11437445244293988343833),(32,64080706283422559432220811),(33,127008023150799),(34,101708516966422),(36,108210298805165559550238767),(37,9664430112),(38,127008090284239),(39,986392234189545586),(40,126447528566823),(41,116562125734033),(42,14698143777),(43,1058459722355245088),(47,113809654857817),(49,13825605679),(50,119860794458144),(51,8523328055558881411103),(52,7969961827572535935114),(53,69521314995363034043924522),(57,119857237065760),(59,8634116677870652891271),(60,1040455772965273766),(61,7896134288643474513952),(62,8523359646177214857247),(63,927798151778525217),(64,71032915280023898566049906),(65,6174728224),(69,8338914727844826398834),(70,963883580425175132),(73,1035927981061619759),(75,117661569777696),(82,968361341395034226),(83,10671562887),(84,1053936882281431087),(91,121510733349021),(103,87971601784979),(104,1360118426701742121),(109,8523413684433464639535),(114,69823804979453883109654575),(121,963870386017198219),(123,101166882201745),(125,8634094160422809026674),(129,14698234013),(132,127007485247511),(138,12148170866),(139,1548469),(140,106393515726244408491163680),(145,1053940179675463727),(148,8633769856713981050927),(152,70730646913613844368941103),(153,14698143897),(155,98415552807026),(156,10671595675),(157,14698111115),(158,10537361555),(159,70730241085224981237751855),(160,10537361547),(162,14698127515),(164,1053945678844493871),(165,10671579275),(167,14698143899),(168,14698111123),(174,1548445),(184,12617859226),(186,704545),(188,12617924762),(189,6174736416),(192,12013690994),(193,11611234443),(197,10671579270),(198,87421510402193),(199,129205234016395),(207,120410080436338),(210,193520221224992),(212,129207784259738),(213,103364428980338),(216,972895731106128019),(220,1819482840048721960),(222,11611226266),(225,120960977617053),(227,129207314825355),(231,113809588019281),(233,101166680899729),(235,1396146674501828630),(240,1302685),(241,129207784521867),(243,963870386419859479),(244,95118293139601),(246,120960977617055),(248,11946664090),(250,8670789457197181001843),(251,1396146674501828646),(253,1396146124410372118),(254,819748601005752435),(255,124259243548786),(256,12147966066),(257,12148097138),(259,413),(261,14698299549),(262,15167807602),(263,12148097178),(264,14698143894),(265,66497856874319423049252979),(266,10738720907),(267,120410953302163),(272,1058460275534086278),(275,432),(278,12765664863547799822362),(284,129207314800794),(285,972895727683526770),(298,420),(301,428),(308,1035907085977919535),(309,424),(310,17594266632214),(322,6174670880),(330,193520221159456),(334,819754100241612915),(341,193520221225040),(344,26391433527334),(348,968372336846889098),(359,517964540790104090),(360,6174728272),(363,8080367507011749019670),(407,517963988081041437),(410,311),(413,11437445227251558137903),(432,126458401448087),(433,13825720367),(443,14429708441),(476,70124671235663605653512337),(494,7261850416460390495037289012781098),(523,120410819158130),(525,120410953375858),(527,118211661160562),(579,1585380328733376544),(616,129208120270962),(618,15436898419),(619,15705333875),(623,8486322015906839584791),(666,134154512908402),(671,134704470073458),(686,3449143),(688,3514655),(690,193519952715808),(691,10469253151),(693,1753177),(694,13824811039),(695,1058472919313989746),(698,3547423),(700,10551929453568162258970),(704,3481903),(705,3547439),(706,10604380207),(710,3547447),(722,53199119357155449502834823),(730,1035914785915191329),(732,3514711),(733,3383643),(746,3449191),(757,3732409073848838952774638649884808),(764,103365435662481),(768,127007553347719),(775,85772108693537),(780,8670987648019868516524),(792,986406526230118514),(798,86871888822305),(855,10671571089),(863,1058473471284658290),(870,1058466873409683663),(875,13825605713),(878,3481959),(883,118211393175687),(888,116562259992721),(892,1017933926604423282),(911,124256894992498),(916,8338910223695174844530),(918,3514721),(923,8670956114024571551858),(960,119310904770704),(973,118208171557011),(977,114363102060679),(985,129207784136843),(986,129207314800838),(1011,114363102093451),(1049,1040449725517127830),(1051,87421443252359),(1053,118208171548817),(1057,10671570977),(1060,10671538321),(1088,118208238706823),(1113,118207768879242),(1130,129207314809039),(1146,1040449725315375251),(1148,12618090910408166268950),(1156,118208171556999),(1162,118211392749703),(1163,118211392823431),(1171,87421510426771),(1185,12416549017),(1197,98416425255046),(1229,114363102224523),(1235,968361341193699466),(1238,14631010397),(1243,53199082463666751790989448),(1260,15638077608),(1261,14362542169),(1266,86871619870750),(1270,115459191160925),(1273,65288783476248604570755208),(1282,1884265),(1312,222654258995218),(1329,55616823422429918951276689),(1331,8154420235271450837128),(1336,98967926169768),(1338,108203104088588605979025455),(1340,10604478497),(1345,86871620321313),(1353,779210707002597512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573322 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5da010c06b0d49 0xcbc34f4023836a 0x254011864d0042 0x8fc104801b04f6) (w 0x161400380a9047a 0x3c00b801f0cc2 0x5e1b1800e800f 0x13540d44007800e)) (q (w 0x6dc5314007800e 0x281453a401b85f2 0x1b7433a86a30d4a 0x3c003801f84d6) (w 0x34452081b8800f 0x72c13585810562 0x72c0fb81fb0186 0xa8c35182550aba))) (q (q (w 0x5e4104827b0cc2 0x3c0038117041e 0x118402b40078cea 0x2409e80a108b6) (w 0x1a3426a87b3122a 0x2ec03685790d2e 0x47c12d856104da 0x198433a800f000e)) (q (w 0x42200fc00f003e 0x89c2ba826d0af2 0x8e2b6800e8043 0x44026846100cd) (w 0x7c00b8021030e 0x1a7c2b588f88023 0x19d40088660803f 0xe9c0f140118026)))) (q (q (q (w 0x19d4066801e8043 0x4200fc25b0b72 0xac01740278ace 0xae0a280110032) (w 0x139c0dd89d90c01 0xac26b813f01b6 0x57410980b706be 0x3c01381450206)) (q (w 0x4c0088019032e 0x5142b340278046 0x440098027000e 0x5d4009801e800f) (w 0x198400880070032 0x7d43cd8008800f 0x65401881908023 0xa740df80a8803f))) (q (q (w 0x1a013c12303fa 0x22015c1970322 0xb2018c00703ea 0x48a016c69713b6) (w 0xde007803512b6 0x1ca01dc005004d 0x1abc031403d8dae 0x62c02cc007001e)) (q (w 0x6bc440405b800e 0x53c09c803c80bb 0x1c02d805d00b2 0x20dc36b8284807b) (w 0x16c01e89ad005a 0x3c02c814f0272 0x85a01ec013000e 0x4c00840598746))))) (q (q (q (q (w 0x842008c0071212 0x16e4848037806e 0xac414283dd04d1 0x464023820900a2) (w 0x78400481fd135a 0x89c2c1825b0e5a 0x4c00782550baa 0x16c01e80070d5e)) (q (w 0x4c00784d701ca 0x1c01e89090022 0x1a008c0070f36 0x4401e89170316) (w 0x276c02b4011800e 0x4c0088031124e 0xc600381e1007a 0x65401780650f45))) (q (q (w 0x1c0f08031000a 0x3ca017c011007a 0x4c0ca8215035a 0xbc013800e8063) (w 0x1c00880310026 0xf40178036804f 0x26b401c4037800e 0x9c493801103c2)) (q (w 0xc401d8037000e 0x4c003800f005e 0x1c0c580278022 0x16ec116869e805f) (w 0x1a5c4ed81a50b86 0x4e401780a7135a 0x44013811f029e 0x9e0158011800e)))) (q (q (q (w 0x186a015c0130059 0x5d416786470342 0x47c015818b106e 0x640a78139135a) (w 0x3c0038011004e 0x18c40e389a6800f 0x460a7841b014a 0xfa013c0bd0c75)) (q (w 0x7e44ec402b866a 0x18041b486bf0ade 0x1344010820d0012 0x53c11c4021800e) (w 0x170c4f28564805b 0x8e0118655040e 0x8c26c805f00cd 0x8e00986750cc2))) (q (q (w 0xe8c02c86e70011 0x9c006402f806a 0x1c00782270d46 0x12432b400d8046) (w 0xac173855d0baa 0x34313865b04aa 0x4c33a8023001e 0x8e05d818c801b)) (q (w 0x170c013c9ad090d 0x8ec1104031840e 0x5ec00a846107ca 0x3448b801103c2) (w 0x444d68031000e 0x46006800703c2 0x1a5c03d802305ad 0xb400ac00d029e)))))) (q (q (q (q (q (w 0x26b40bd4023801a 0x78400889db0046 0x60c0de4011801a 0x26b4357804a8047) (w 0x1184034402d83c2 0x52c00381ff02f6 0x7844d684d3005a 0x106c4f68486805b)) (q (w 0x340f08027029e 0x9e00382070b86 0xae410a81af0f01 0x10cc22f843d0a6a) (w 0x9c02683650086 0xb2018c007001a 0xc4269802701f6 0x440068013000e))) (q (q (w 0x53c00580148023 0x5ec24a89ad03da 0x340f0801113b6 0xe740ed80788017) (w 0x45439b81c10df2 0x1c268820b028a 0x18641a48080801b 0x13441068009001a)) (q (w 0x63c0058019000e 0x1fc2da400d82ba 0x4c33a800f001a 0x2c31e8a8303d2) (w 0x9dc02280f6801b 0x52413d81150382 0x1c007800d0023 0x4c00c81e70cea)))) (q (q (q (w 0x18f454181e902ba 0xac31d400d8016 0x5d400780210b6a 0x3400580130cea) (w 0x18f40ae81e90022 0x19d4003800f1506 0x4c005801903ce 0x644d6808c801b)) (q (w 0x3402a800a8023 0x21240e7818a802b 0x276c00888430556 0x26b410385c30c1e) (w 0x340f0800b0032 0x107c0d8400b802a 0x2a006c0070016 0x8040e040119076))) (q (q (w 0x9e003813b002b 0xa400d815d0bd5 0x8c01389430bf2 0x3d4004813b0402) (w 0x2c0db8013000e 0x60402781aa8037 0x3dc4db4023800e 0x944a181c104ee)) (q (w 0xe00581b70006 0x137a011c0230035 0xb8c13d81d70676 0x3c0df81d30e3e) (w 0x4c00581b7000e 0xa60418696804f 0xae00b81330015 0x7e004814b003d))))) (q (q (q (q (w 0x33c00988370022 0x4600b800b035a 0x25c00b83770015 0x20dc00f40118022) (w 0x2c0d680cf0026 0x1b5c168401f8032 0x5d401589ad003e 0x4600b81e10022)) (q (w 0x22c26988b31065 0x2c003841b005e 0x5e00880350026 0x4433a807d0cc1) (w 0x54400d401f8026 0x5c00f401b8046 0xae25081c28047 0x105c00e8a670d99))) (q (q (w 0x235401286f10f6a 0x1c1d1819f0012 0x4401a800b036e 0x4a40a88008803b) (w 0xa016c007001e 0xb401381310406 0x1a5c0088035000e 0x89c2c6801d09a6)) (q (w 0x19d400b800f0046 0xac53c40238026 0x6c30086f1082e 0x8c00b8011000e) (w 0x8e53c80228037 0x4dc0988a710b49 0x82c08185f9022a 0x6dc003800f02ba)))) (q (q (q (w 0x6c01180350016 0x5e0088017003a 0x10400488f50251 0x3c026836508ee) (w 0x84003800b036e 0x440108077003e 0x34110401b802e 0x15c142846107ca)) (q (w 0x3600b89ad0022 0x3400ec0dd1229 0xee2006c00b0022 0x5c401984fd1286) (w 0x1f9c101835d037a 0x24c003899b07c2 0x4c007800b003a 0x4c1f282948027))) (q (q (w 0x96c0ff872d0012 0x26b400e800d09a6 0x5c00d80110016 0x4f40f8400d800e) (w 0x74009c1370012 0x1c008800b031e 0x400a401f82ba 0x22000c0070282)) (q (w 0x134c0ff8001003a 0x340ae85f9003e 0x6c008800b000e 0x5c4d68029001b) (w 0x4e0038012802b 0x1424089836107c5 0x2c44f987290292 0xc4a181150406))))))) (q (q (w 0x4c00280251526 0x540ae85f90002 0x1c007801b001a 0x5c00581b70022) (w 0x14a006ca790007 0x52428482c30a7e 0x45410180b10e52 0x9454981c11286)) (q (w 0x17e40008013000a 0xc00c800d02ba 0x1c00781b7002e 0x3a000c0110016) (w 0x22000c0010b0a 0x6b405380cf042a 0xb0002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h48 h55 h59 h61 h62 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u56 := (R (R (R Z4164 u62 62) u120 120) u126 126)
  have u60 := (R (R (R Z4167 u62 62) u124 124) u126 126)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1010 82),Z2064,Z3881⟩,⟨(R Z403 u71 71),Z1248,(R Z2297 u61 61),Z4062⟩,⟨Z594,(R Z1469 u61 61),Z2700,Z594⟩,⟨Z724,(R u98 Z1836 98),Z3540,Z724⟩⟩,⟨⟨(R Z139 u71 71),Z1059,Z2109,Z3915⟩,⟨(R u65 Z450 65),(R Z1287 u81 81),Z2362,Z4155⟩,⟨Z621,(R u96 Z1540 96),(R u56 Z2878 56),Z621⟩,⟨(R u48 Z792 48),Z1888,Z3641,(R u48 Z792 48)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1109 82),(R u98 Z2160 98),Z3945⟩,⟨Z522,(R u82 Z1332 82),(R (R u48 Z2458 48) u64 64),Z522⟩,⟨Z652,(R u34 Z1719 34),(R (R (R Z3012 u114 114) u124 124) u126 126),Z652⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1938 98),Z3756,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z1181 u71 71) u95 95) u119 119),Z2223,(R (R Z3980 u62 62) u126 126)⟩,⟨Z550,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z550⟩,⟨Z671,Z1780,Z3337,Z671⟩,⟨Z962,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3823,Z962⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1023,Z2080,Z3885⟩,⟨(R u1 Z411 1),Z1264,Z2320,Z4108⟩,⟨Z601,Z1481,Z2745,Z601⟩,⟨Z747,(R u98 Z1840 98),Z3575,Z747⟩⟩,⟨⟨Z184,Z1069,Z2117,Z3922⟩,⟨Z460,(R u18 Z1299 18),(R (R Z2379 u112 112) u126 126),Z460⟩,⟨Z630,(R u63 Z1569 63),Z2920,Z630⟩,⟨(R u96 Z806 96),Z1898,Z3670,(R u96 Z806 96)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1120 82),Z2192,Z3955⟩,⟨Z529,(R Z1363 u59 59),Z2499,Z529⟩,⟨Z657,(R u98 Z1739 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z657⟩,⟨Z934,(R u98 Z1948 98),Z3762,Z934⟩⟩,⟨⟨(R u7 Z317 7),(R u56 Z1192 56),(R u48 Z2230 48),Z4034⟩,⟨Z556,(R u60 Z1410 60),(R (R Z2642 u119 119) u123 123),Z556⟩,⟨Z703,Z1791,Z3417,Z703⟩,⟨(R Z967 u81 81),(R u48 Z2016 48),Z3830,(R Z967 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1038,(R Z2089 u33 33),Z3897⟩,⟨(R u65 Z434 65),Z1271,(R (R Z2326 u111 111) u125 125),Z4118⟩,⟨Z611,(R (R Z1497 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z611⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1866,Z3591,(R (R (R Z774 u71 71) u95 95) u111 111)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1074 u81 81),(R u34 Z2134 34),Z3929⟩,⟨Z497,(R u82 Z1316 82),(R u63 (R u48 Z2390 48) 63),Z497⟩,⟨Z634,(R u128 (R u96 Z1645 96) 128),(R (R Z2959 u123 123) u125 125),Z634⟩,⟨Z814,(R u34 Z1906 34),Z3703,Z814⟩⟩,⟨⟨Z282,(R u7 Z1135 7),Z2198,Z3964⟩,⟨Z541,Z1369,Z2525,Z541⟩,⟨Z663,Z1752,Z3318,Z663⟩,⟨Z948,(R u7 Z1962 7),Z3774,Z948⟩⟩,⟨⟨(R u7 Z356 7),Z1214,(R u60 (R u48 Z2240 48) 60),Z4044⟩,⟨Z560,(R u96 Z1425 96),Z2647,Z560⟩,⟨Z714,(R Z1796 u97 97),Z3460,Z714⟩,⟨(R u18 Z985 18),(R u56 (R u48 Z2025 48) 56),Z3854,(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1052,Z2097,Z3907⟩,⟨(R u65 Z443 65),Z1280,(R u48 Z2331 48),Z4127⟩,⟨Z615,(R u96 Z1528 96),Z2789,Z615⟩,⟨(R u48 Z781 48),Z1881,Z3620,(R u48 Z781 48)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u18 Z1094 18),(R u98 Z2152 98),Z3937⟩,⟨(R Z511 u66 66),(R u82 Z1325 82),(R u63 Z2398 63),(R Z511 u66 66)⟩,⟨Z647,(R u128 (R u96 Z1650 96) 128),(R (R Z2964 u123 123) u125 125),Z647⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),Z3722,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1176 u71 71) u95 95),(R (R Z2217 u111 111) u123 123),Z3971⟩,⟨Z545,(R Z1388 u95 95),Z2594,Z545⟩,⟨Z667,(R Z1768 u33 33),Z3325,Z667⟩,⟨Z952,Z1985,Z3791,Z952⟩⟩,⟨⟨Z399,(R Z1231 u120 120),Z2258,Z4054⟩,⟨Z587,(R u96 Z1437 96),(R u60 (R u56 Z2664 56) 60),Z587⟩,⟨Z719,(R u98 Z1826 98),Z3495,Z719⟩,⟨(R u82 Z1000 82),Z2044,Z3866,(R u82 Z1000 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1011 82),Z2065,Z3882⟩,⟨(R Z404 u71 71),Z1251,(R Z2299 u61 61),(R (R Z4064 u62 62) u126 126)⟩,⟨Z595,(R Z1470 u61 61),(R (R Z2721 u55 55) u61 61),Z595⟩,⟨(R u7 Z726 7),(R u98 Z1837 98),Z3543,(R u7 Z726 7)⟩⟩,⟨⟨Z141,Z1063,(R Z2112 u97 97),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u65 Z452 65),Z1288,Z2364,(R (R Z4157 u62 62) u126 126)⟩,⟨Z622,(R Z1551 u126 126),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z622⟩,⟨(R u48 Z795 48),Z1892,Z3644,(R u48 Z795 48)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1113 82),(R u98 Z2161 98),Z3949⟩,⟨Z524,Z1337,(R (R u48 Z2459 48) u64 64),Z524⟩,⟨Z653,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z3017 u114 114) u124 124) u126 126),Z653⟩,⟨Z917,(R u98 Z1942 98),Z3758,Z917⟩⟩,⟨⟨(R u7 Z310 7),Z1182,(R u48 Z2224 48),Z4017⟩,⟨Z551,Z1394,Z2623,Z551⟩,⟨Z692,Z1781,Z3339,Z692⟩,⟨Z963,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3826,Z963⟩⟩⟩,⟨⟨⟨Z88,Z1025,Z2083,Z3886⟩,⟨(R u1 Z421 1),Z1265,(R (R Z2323 u111 111) u125 125),Z4111⟩,⟨Z604,Z1490,(R (R Z2747 u119 119) u125 125),Z604⟩,⟨Z751,(R u98 Z1841 98),Z3577,Z751⟩⟩,⟨⟨Z185,(R Z1070 u81 81),(R u34 Z2119 34),Z3923⟩,⟨(R Z484 u2 2),(R u18 Z1302 18),(R (R Z2381 u112 112) u126 126),(R Z484 u2 2)⟩,⟨Z631,(R u63 Z1571 63),(R (R Z2934 u59 59) u61 61),Z631⟩,⟨Z808,(R Z1900 u97 97),Z3680,Z808⟩⟩,⟨⟨Z275,Z1126,(R Z2193 u59 59),Z3956⟩,⟨Z530,(R Z1364 u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z530⟩,⟨Z658,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3246 63),Z658⟩,⟨Z935,(R u98 Z1949 98),Z3763,Z935⟩⟩,⟨⟨(R u7 Z318 7),(R u96 Z1210 96),(R u60 Z2233 60),Z4038⟩,⟨Z557,(R u60 Z1414 60),(R Z2643 u119 119),Z557⟩,⟨Z704,Z1792,Z3439,Z704⟩,⟨(R Z969 u81 81),(R u56 (R u48 Z2019 48) 56),Z3831,(R Z969 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1043,Z2091,Z3901⟩,⟨(R u65 Z437 65),Z1273,(R (R Z2328 u111 111) u125 125),Z4119⟩,⟨Z612,(R (R Z1499 u95 95) u125 125),Z2753,Z612⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1872,Z3594,(R (R (R Z775 u71 71) u95 95) u111 111)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1081 18),(R u98 Z2145 98),Z3930⟩,⟨Z498,(R u82 Z1319 82),(R u63 (R u48 Z2392 48) 63),Z498⟩,⟨Z643,(R u96 Z1646 96),(R (R Z2960 u123 123) u125 125),Z643⟩,⟨(R u96 Z815 96),(R u34 Z1910 34),Z3706,(R u96 Z815 96)⟩⟩,⟨⟨Z287,(R u7 Z1141 7),Z2200,Z3965⟩,⟨Z542,Z1370,(R (R (R Z2537 u81 81) u97 97) u114 114),Z542⟩,⟨Z664,Z1763,Z3319,Z664⟩,⟨Z949,(R u7 Z1965 7),Z3784,Z949⟩⟩,⟨⟨Z391,(R u96 Z1216 96),(R u48 Z2241 48),Z4045⟩,⟨Z562,(R u96 Z1426 96),(R u60 (R u56 Z2652 56) 60),Z562⟩,⟨Z715,Z1799,Z3465,Z715⟩,⟨(R u82 Z997 82),(R u56 (R u48 Z2028 48) 56),Z3858,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1053,Z2102,Z3908⟩,⟨(R u65 Z446 65),(R Z1282 u81 81),(R u48 Z2333 48),Z4128⟩,⟨Z616,(R u96 Z1529 96),(R (R (R Z2800 u114 114) u120 120) u126 126),Z616⟩,⟨(R u48 Z784 48),Z1882,Z3632,(R u48 Z784 48)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u82 Z1103 82),(R u98 Z2154 98),(R (R Z3939 u62 62) u126 126)⟩,⟨Z512,(R u82 Z1328 82),(R u63 Z2401 63),Z512⟩,⟨Z648,(R u128 (R u96 Z1651 96) 128),Z2965,Z648⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3733,(R u82 Z906 82)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3975⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z546⟩,⟨Z668,(R Z1769 u33 33),Z3327,Z668⟩,⟨Z953,(R (R Z2005 u111 111) u119 119),Z3801,Z953⟩⟩,⟨⟨(R Z400 u71 71),Z1235,(R (R Z2270 u112 112) u124 124),Z4055⟩,⟨Z588,(R Z1444 u124 124),(R u60 (R u56 Z2665 56) 60),Z588⟩,⟨Z720,(R u98 Z1827 98),Z3500,Z720⟩,⟨(R u82 Z1007 82),(R (R Z2061 u112 112) u120 120),Z3868,(R u82 Z1007 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1012 82),Z2076,Z3883⟩,⟨Z405,(R Z1260 u17 17),(R Z2300 u61 61),Z4103⟩,⟨Z599,(R Z1471 u61 61),(R (R Z2722 u55 55) u61 61),Z599⟩,⟨(R u7 Z729 7),(R u98 Z1838 98),Z3560,(R u7 Z729 7)⟩⟩,⟨⟨Z172,Z1064,(R Z2114 u97 97),Z3918⟩,⟨Z455,(R u18 Z1290 18),(R (R Z2376 u112 112) u126 126),(R (R Z4161 u62 62) u126 126)⟩,⟨Z624,(R u63 Z1566 63),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z624⟩,⟨Z804,Z1893,Z3651,Z804⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1115 82),Z2170,Z3950⟩,⟨Z525,Z1341,(R (R u48 Z2460 48) u64 64),Z525⟩,⟨Z654,(R u98 Z1735 98),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z654⟩,⟨Z922,(R u98 Z1943 98),Z3760,Z922⟩⟩,⟨⟨(R u7 Z314 7),(R u56 Z1186 56),(R u48 Z2228 48),Z4024⟩,⟨Z554,(R u60 Z1403 60),Z2636,Z554⟩,⟨Z693,Z1789,Z3341,Z693⟩,⟨(R Z964 u81 81),Z2011,Z3828,(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1032,(R Z2086 u33 33),Z3895⟩,⟨(R u1 Z423 1),Z1267,(R Z2324 u111 111),(R (R Z4113 u62 62) u126 126)⟩,⟨Z605,(R (R Z1495 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z605⟩,⟨(R (R Z771 u71 71) u95 95),Z1850,Z3579,(R (R Z771 u71 71) u95 95)⟩⟩,⟨⟨Z186,(R Z1071 u81 81),(R u34 Z2122 34),Z3924⟩,⟨Z486,(R u18 Z1303 18),(R u63 (R u48 Z2385 48) 63),Z486⟩,⟨Z632,(R u63 Z1572 63),(R (R Z2938 u59 59) u61 61),Z632⟩,⟨(R u96 Z809 96),(R Z1901 u97 97),Z3686,(R u96 Z809 96)⟩⟩,⟨⟨Z276,Z1129,(R Z2195 u59 59),(R (R Z3960 u62 62) u126 126)⟩,⟨Z531,(R Z1366 u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z531⟩,⟨Z659,Z1746,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z659⟩,⟨Z937,Z1955,Z3764,Z937⟩⟩,⟨⟨(R u7 Z320 7),Z1211,(R u60 (R u48 Z2235 48) 60),Z4039⟩,⟨Z558,(R u96 Z1421 96),(R (R Z2645 u119 119) u123 123),Z558⟩,⟨Z705,(R Z1794 u97 97),Z3445,Z705⟩,⟨(R u18 Z972 18),(R u48 Z2020 48),Z3837,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1046 u17 17),Z2093,Z3902⟩,⟨(R u65 Z440 65),Z1274,Z2329,Z4121⟩,⟨Z613,Z1500,(R u56 Z2756 56),Z613⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z1874 u33 33),Z3596,(R (R (R Z776 u71 71) u95 95) u111 111)⟩⟩,⟨⟨Z194,(R u18 Z1087 18),(R u98 Z2148 98),Z3934⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),(R u63 Z2394 63),(R Z509 u66 66)⟩,⟨Z645,(R u128 (R u96 Z1647 96) 128),(R (R Z2961 u123 123) u125 125),Z645⟩,⟨(R u96 Z817 96),(R u34 Z1911 34),Z3716,(R u96 Z817 96)⟩⟩,⟨⟨Z288,(R Z1151 u55 55),Z2205,Z3969⟩,⟨Z543,Z1375,(R (R (R Z2538 u81 81) u97 97) u114 114),Z543⟩,⟨Z665,Z1764,Z3321,Z665⟩,⟨Z950,(R u7 Z1971 7),Z3787,Z950⟩⟩,⟨⟨Z395,(R u96 Z1222 96),(R u60 (R u48 Z2242 48) 60),(R (R Z4049 u62 62) u126 126)⟩,⟨Z564,Z1428,(R u56 Z2653 56),Z564⟩,⟨Z716,(R u34 Z1800 34),Z3467,Z716⟩,⟨(R u82 Z998 82),(R u56 (R u48 Z2031 48) 56),Z3860,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1057,Z2103,Z3912⟩,⟨(R u65 Z447 65),(R Z1285 u81 81),(R u48 Z2342 48),Z4130⟩,⟨Z617,Z1532,(R (R (R Z2801 u114 114) u120 120) u126 126),Z617⟩,⟨(R u48 Z786 48),Z1886,Z3633,(R u48 Z786 48)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1107 82),(R u98 Z2157 98),Z3940⟩,⟨Z518,(R u82 Z1329 82),(R u48 Z2448 48),Z518⟩,⟨Z650,(R u128 (R u96 Z1652 96) 128),(R (R Z2990 u50 50) u62 62),Z650⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3735,(R u82 Z907 82)⟩⟩,⟨⟨(R u7 Z307 7),(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3976⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z547⟩,⟨Z669,Z1777,Z3333,Z669⟩,⟨Z960,(R (R Z2006 u71 71) u111 111),Z3803,Z960⟩⟩,⟨⟨(R Z401 u71 71),Z1236,(R (R Z2275 u112 112) u124 124),Z4059⟩,⟨Z590,Z1447,(R (R (R Z2694 u114 114) u120 120) u124 124),Z590⟩,⟨Z721,(R u98 Z1828 98),Z3505,Z721⟩,⟨(R u82 Z1008 82),(R (R Z2062 u112 112) u120 120),Z3875,(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1021,Z2077,Z3884⟩,⟨Z406,Z1262,(R Z2302 u61 61),Z4104⟩,⟨Z600,(R Z1473 u61 61),(R (R Z2726 u55 55) u61 61),Z600⟩,⟨(R u7 Z735 7),(R u98 Z1839 98),Z3572,(R u7 Z735 7)⟩⟩,⟨⟨Z173,Z1065,(R Z2115 u97 97),Z3919⟩,⟨Z459,(R u18 Z1293 18),(R (R Z2378 u112 112) u126 126),(R (R Z4166 u62 62) u126 126)⟩,⟨Z628,(R u63 Z1568 63),Z2912,Z628⟩,⟨Z805,Z1894,Z3665,Z805⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1119 82),(R Z2191 u59 59),Z3951⟩,⟨Z528,Z1355,Z2488,Z528⟩,⟨Z656,(R u98 Z1736 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z656⟩,⟨Z926,(R u98 Z1944 98),Z3761,Z926⟩⟩,⟨⟨(R u7 Z315 7),(R u56 Z1189 56),(R u60 (R u48 Z2229 48) 60),(R (R Z4033 u62 62) u126 126)⟩,⟨Z555,(R u60 Z1404 60),(R (R Z2641 u119 119) u123 123),Z555⟩,⟨Z701,Z1790,Z3385,Z701⟩,⟨(R Z966 u81 81),(R u48 Z2013 48),Z3829,(R Z966 u81 81)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1037,(R Z2088 u33 33),Z3896⟩,⟨(R u1 Z424 1),Z1268,(R (R Z2325 u111 111) u125 125),Z4114⟩,⟨Z607,(R (R Z1496 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z607⟩,⟨(R (R Z773 u95 95) u111 111),Z1852,Z3589,(R (R Z773 u95 95) u111 111)⟩⟩,⟨⟨(R Z189 u66 66),(R Z1072 u81 81),(R u34 Z2125 34),Z3928⟩,⟨Z489,(R u18 Z1306 18),(R u63 (R u48 Z2388 48) 63),Z489⟩,⟨Z633,(R u63 Z1573 63),Z2958,Z633⟩,⟨(R u96 Z811 96),(R Z1903 u97 97),Z3697,(R u96 Z811 96)⟩⟩,⟨⟨Z281,(R u7 Z1132 7),(R Z2196 u59 59),Z3963⟩,⟨Z539,(R Z1367 u59 59),(R (R (R Z2513 u17 17) u33 33) u50 50),Z539⟩,⟨Z660,Z1751,Z3317,Z660⟩,⟨(R Z940 u17 17),Z1958,Z3773,(R Z940 u17 17)⟩⟩,⟨⟨(R u7 Z323 7),(R u96 Z1213 96),(R u48 Z2236 48),Z4040⟩,⟨Z559,Z1423,(R (R Z2646 u119 119) u123 123),Z559⟩,⟨Z709,(R Z1795 u97 97),Z3458,Z709⟩,⟨(R u18 Z981 18),(R u56 Z2021 56),Z3848,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1051,Z2096,Z3906⟩,⟨(R u65 Z441 65),Z1277,(R u48 Z2330 48),(R (R Z4123 u62 62) u126 126)⟩,⟨Z614,(R u96 Z1527 96),(R u56 Z2757 56),Z614⟩,⟨Z777,Z1880,Z3613,Z777⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u18 Z1089 18),(R u98 Z2151 98),Z3935⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),(R u63 Z2396 63),(R Z510 u66 66)⟩,⟨Z646,(R u128 (R u96 Z1648 96) 128),(R Z2962 u123 123),Z646⟩,⟨(R u96 Z820 96),(R u34 Z1916 34),Z3719,(R u96 Z820 96)⟩⟩,⟨⟨(R Z296 u66 66),Z1156,Z2211,Z3970⟩,⟨Z544,Z1381,(R (R (R Z2539 u81 81) u97 97) u114 114),Z544⟩,⟨Z666,Z1766,Z3323,Z666⟩,⟨Z951,(R Z1979 u55 55),Z3789,Z951⟩⟩,⟨⟨Z398,(R u96 Z1225 96),Z2253,Z4053⟩,⟨Z565,(R u96 Z1432 96),(R u60 Z2656 60),Z565⟩,⟨Z718,(R u34 Z1810 34),Z3488,Z718⟩,⟨(R u82 Z999 82),Z2041,Z3861,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1058,Z2106,Z3913⟩,⟨(R u65 Z449 65),(R Z1286 u81 81),(R u48 Z2344 48),(R (R Z4132 u62 62) u126 126)⟩,⟨Z618,(R u96 Z1538 96),(R (R (R Z2805 u114 114) u120 120) u126 126),Z618⟩,⟨(R u48 Z790 48),Z1887,Z3639,(R u48 Z790 48)⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1108 82),(R u98 Z2158 98),Z3944⟩,⟨Z519,(R u82 Z1331 82),(R (R u48 Z2456 48) u64 64),Z519⟩,⟨Z651,(R u96 (R Z1653 u95 95) 96),Z3001,Z651⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3739,(R u82 Z910 82)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3978⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z548⟩,⟨Z670,Z1778,Z3335,Z670⟩,⟨Z961,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3806,Z961⟩⟩,⟨⟨(R Z402 u71 71),Z1247,Z2276,Z4060⟩,⟨Z593,Z1464,(R (R (R Z2699 u114 114) u120 120) u124 124),Z593⟩,⟨Z723,(R u98 Z1829 98),Z3524,Z723⟩,⟨(R u82 Z1009 82),(R (R Z2063 u112 112) u120 120),Z3880,(R u82 Z1009 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
